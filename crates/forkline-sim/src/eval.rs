use std::borrow::Cow;
use std::hash::Hasher;
use std::sync::Arc;

use forkline_base::{FastHashMap as HashMap, FxHasher, Span, Symbol};
use forkline_elab::{ElabProcKind, ElaboratedDesign, ImplicitAttrKind, InstId, ProcId, SigId, ValueLayout};
use forkline_hir::*;
use forkline_sema::ConstVal;
use forkline_sema::const_eval::time_unit_fs;

use crate::state::{EventKind, ExecFrame, ForceEntry, ResolvedSubprog, SimState, WaitCond, WaitSense};
use crate::value::{
    Logic9, SimVal, SmallBits, decode_signal, decode_signal_with_interner, encode_signal,
    encode_signal_with_interner, is_boolean_enum, parse_bit_string_literal,
};

#[derive(Debug)]
pub enum StepOutcome {
    Done,
    Suspended,
    Stopped,
    Return(Option<SimVal>),
    ExitLoop,
    NextLoop,
}

const NESTED_HAS_SUB: u8 = 1;
const NESTED_HAS_OP: u8 = 2;

/// IEEE 1164 `std_ulogic` character literals are strictly uppercase.
fn logic9_from_std_logic_char(s: &str) -> Option<Logic9> {
    let mut chars = s.chars();
    let c = chars.next()?;
    if chars.next().is_some() {
        return None;
    }
    match c {
        'U' => Some(Logic9::U),
        'X' => Some(Logic9::X),
        '0' => Some(Logic9::Zero),
        '1' => Some(Logic9::One),
        'Z' => Some(Logic9::Z),
        'W' => Some(Logic9::W),
        'L' => Some(Logic9::L),
        'H' => Some(Logic9::H),
        '-' => Some(Logic9::Dash),
        _ => None,
    }
}

pub struct EvalCtx<'a> {
    pub design: &'a ElaboratedDesign,
    pub state: &'a mut SimState,
    pub proc_id: ProcId,
    pub inst_id: InstId,
    pub file_idx: usize,
    pub quiet: bool,
    pub active_prot_type: Option<Symbol>,
    /// Active lexical stack of enclosing declarations `(file_idx, decls, flags)` where
    /// `flags` uses `NESTED_HAS_SUB` / `NESTED_HAS_OP`.
    /// Uses `Cow::Borrowed` for zero-clone subprogram/protected calls; `Cow::Owned` only when
    /// restoring a suspended `ExecFrame::ProcCall`.
    pub nested_decls: Vec<(usize, Cow<'a, [Decl]>, u8)>,
    /// Optional coverage plan for statement/branch hit parity when executing in `EvalCtx`.
    pub cov_plan: Option<&'a crate::coverage::CoveragePlan>,
}

impl<'a> EvalCtx<'a> {
    #[inline]
    fn hit_cov_stmt(&mut self, span: Span) {
        let is_wait = self
            .design
            .processes
            .get(self.proc_id.0 as usize)
            .is_some_and(|p| matches!(p.sensitivity, forkline_elab::ElabSensitivity::WaitDriven));
        if !is_wait
            && let (Some(plan), Some(cov)) = (self.cov_plan, self.state.coverage.as_deref_mut())
                && let Some(id) = plan.lookup_stmt(self.proc_id, span) {
                    cov.hit_stmt(id);
                }
    }

    #[inline]
    fn hit_cov_branch(&mut self, span: Span, kind: crate::coverage::BranchKind) {
        if let (Some(plan), Some(cov)) = (self.cov_plan, self.state.coverage.as_deref_mut())
            && let Some(id) = plan.lookup_branch(self.proc_id, span, kind) {
                cov.hit_branch(id);
            }
    }
    fn hir(&self) -> &'a FileHir {
        &self.design.hir_files[self.file_idx]
    }

    fn sym_is_unsigned_local(&self, sym: Symbol) -> bool {
        let is_uns_tm = |st: &SubtypeInd| {
            st.type_mark
                .last()
                .map(|&s| self.design.interner.resolve(s))
                .is_some_and(|tm| matches!(tm, "unsigned" | "u_unsigned" | "unresolved_unsigned"))
        };
        for (_, decls, _) in self.nested_decls.iter().rev() {
            for d in decls.iter() {
                if let Decl::Variable { names, subtype, .. } = d
                    && names.contains(&sym)
                {
                    return is_uns_tm(subtype);
                }
            }
        }
        if let Some(proc) = self.design.processes.get(self.proc_id.0 as usize)
            && let ElabProcKind::Sequential { decls, .. } = &proc.kind
        {
            for d in decls {
                if let Decl::Variable { names, subtype, .. } = d
                    && names.contains(&sym)
                {
                    return is_uns_tm(subtype);
                }
            }
        }
        false
    }

    fn expr_is_numeric_unsigned(&self, file_idx: usize, expr_id: ExprId) -> bool {
        self.expr_is_numeric_unsigned_inner(file_idx, expr_id, 0)
    }

    fn expr_is_numeric_unsigned_inner(&self, file_idx: usize, expr_id: ExprId, depth: usize) -> bool {
        if depth > 24 {
            return false;
        }
        let hir = &self.design.hir_files[file_idx];
        match &hir.expr(expr_id).kind {
            Expr::Paren(inner) => self.expr_is_numeric_unsigned_inner(file_idx, *inner, depth + 1),
            Expr::Qualified { type_mark, .. } => type_mark
                .last()
                .map(|&s| self.design.interner.resolve(s))
                .is_some_and(|tm| matches!(tm, "unsigned" | "u_unsigned" | "unresolved_unsigned")),
            Expr::Name(sym) => {
                if self.sym_is_unsigned_local(*sym) {
                    return true;
                }
                if let Some(sid) = self.design.resolve_signal(self.inst_id, *sym) {
                    return self.design.signal(sid).is_unsigned;
                }
                false
            }
            Expr::Slice { prefix, .. } => {
                self.expr_is_numeric_unsigned_inner(file_idx, *prefix, depth + 1)
            }
            Expr::IndexedOrCall { prefix, args } => {
                let name_sym = match &hir.expr(*prefix).kind {
                    Expr::Name(s) => Some(*s),
                    Expr::Selected { field, .. } => Some(*field),
                    _ => None,
                };
                if let Some(sym) = name_sym {
                    let fname = self.design.interner.resolve(sym);
                    match fname {
                        "unsigned" | "u_unsigned" | "unresolved_unsigned" | "to_unsigned" => {
                            return true;
                        }
                        "signed"
                        | "u_signed"
                        | "unresolved_signed"
                        | "to_signed"
                        | "std_logic_vector"
                        | "std_ulogic_vector"
                        | "bit_vector"
                        | "to_stdlogicvector"
                        | "to_bitvector" => return false,
                        "resize"
                        | "shift_left"
                        | "shift_right"
                        | "rotate_left"
                        | "rotate_right"
                        | "to_01" => {
                            if let Some(ae) = args.first().and_then(|a| a.actual) {
                                return self.expr_is_numeric_unsigned_inner(
                                    file_idx,
                                    ae,
                                    depth + 1,
                                );
                            }
                            return false;
                        }
                        _ => {}
                    }
                }
                self.expr_is_numeric_unsigned_inner(file_idx, *prefix, depth + 1)
            }
            Expr::Unary { rhs, .. } => {
                self.expr_is_numeric_unsigned_inner(file_idx, *rhs, depth + 1)
            }
            Expr::Binary { op, lhs, rhs } => match op {
                BinaryOp::Sll
                | BinaryOp::Srl
                | BinaryOp::Sla
                | BinaryOp::Sra
                | BinaryOp::Rol
                | BinaryOp::Ror => self.expr_is_numeric_unsigned_inner(file_idx, *lhs, depth + 1),
                BinaryOp::Add
                | BinaryOp::Sub
                | BinaryOp::Mul
                | BinaryOp::Div
                | BinaryOp::Rem
                | BinaryOp::Mod
                | BinaryOp::And
                | BinaryOp::Or
                | BinaryOp::Xor
                | BinaryOp::Nand
                | BinaryOp::Nor
                | BinaryOp::Xnor
                | BinaryOp::Concat => {
                    self.expr_is_numeric_unsigned_inner(file_idx, *lhs, depth + 1)
                        || self.expr_is_numeric_unsigned_inner(file_idx, *rhs, depth + 1)
                }
                _ => false,
            },
            _ => false,
        }
    }

    pub(crate) fn eval_unary_port_conv(
        &mut self,
        fn_sym: Symbol,
        arg_val: SimVal,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> SimVal {
        let fname = self.design.interner.resolve(fn_sym);
        let vals = [arg_val];
        if let Some(res) = self.eval_builtin_fn(fname, &vals) {
            return res;
        }
        if let Some(sub) =
            self.resolve_subprogram_overload(fn_sym, SubprogKind::Function, &vals, &[], locals)
            && let StepOutcome::Return(Some(v)) = self.exec_blocking_subprogram(
                sub.file_idx,
                &sub.params,
                &sub.decls,
                &sub.body,
                &vals,
                &[],
                None,
                sub.is_nested,
                sub.ret_ty.as_deref(),
                locals,
            )
        {
            return v;
        }
        self.convert_to_type(fn_sym, vals[0].clone())
    }

    fn index_type_left(&self, type_mark: &[Symbol]) -> i64 {
        match type_mark
            .last()
            .map(|&s| self.design.interner.resolve(s))
            .unwrap_or("")
        {
            "positive" => 1,
            _ => 0,
        }
    }

    fn array_type_index_left(&self, prefer_file: usize, ty_sym: Symbol) -> Option<i64> {
        let n = self.design.hir_files.len();
        let order = std::iter::once(prefer_file).chain(0..n);
        for fi in order {
            if fi >= n {
                continue;
            }
            let hir = &self.design.hir_files[fi];
            for unit in &hir.units {
                let decls: &[Decl] = match &unit.unit {
                    UnitKind::Entity(e) => &e.decls,
                    UnitKind::Arch(a) => &a.decls,
                    UnitKind::Package(p) => &p.decls,
                    UnitKind::PackageBody(p) => &p.decls,
                    _ => continue,
                };
                for d in decls {
                    if let Decl::Type {
                        name,
                        def: Some(TypeDef::Array { indices, .. }),
                        ..
                    } = d
                        && *name == ty_sym
                        && let Some(RangeHir::Unconstrained { type_mark, .. }) = indices.first()
                    {
                        return Some(self.index_type_left(type_mark));
                    }
                }
            }
        }
        None
    }

    fn resolution_param_index_left(&self, sub: &crate::state::ResolvedSubprog) -> i64 {
        let Some(p) = sub.params.first() else {
            return 0;
        };
        let Some(&tm) = p.subtype.type_mark.last() else {
            return 0;
        };
        match self.design.interner.resolve(tm) {
            "bit_vector"
            | "std_logic_vector"
            | "std_ulogic_vector"
            | "integer_vector"
            | "boolean_vector"
            | "real_vector"
            | "time_vector"
            | "signed"
            | "unsigned" => 0,
            _ => self
                .array_type_index_left(sub.file_idx, tm)
                .unwrap_or(0),
        }
    }

    /// Call a user resolution function on an array of driving values.
    /// The array's index range uses the formal's index subtype `'left`.
    pub(crate) fn call_resolution_fn(
        &mut self,
        fn_sym: Symbol,
        contribs: Vec<SimVal>,
    ) -> Option<SimVal> {
        // Empty contribs are legal for a `bus` with every driver disconnected
        // (IEEE 1076 §14.7.3.2): the resolver is called with a null array.
        let mut locals = HashMap::default();
        // Probe overload with a dummy 1-to-N array, then rebuild using the formal's
        // index subtype 'left (`natural` → 0, `positive` → 1).
        let n = contribs.len() as i64;
        let probe = [SimVal::Array {
            elems: contribs.clone(),
            left: 1,
            dir: Dir::To,
            right: if n == 0 { 0 } else { n },
        }];
        let sub = self.resolve_subprogram_overload(
            fn_sym,
            SubprogKind::Function,
            &probe,
            &[],
            &locals,
        )?;
        let left = self.resolution_param_index_left(&sub);
        let right = left + n - 1;
        let vals = [SimVal::Array {
            elems: contribs,
            left,
            dir: Dir::To,
            right,
        }];
        match self.exec_blocking_subprogram(
            sub.file_idx,
            &sub.params,
            &sub.decls,
            &sub.body,
            &vals,
            &[],
            None,
            sub.is_nested,
            sub.ret_ty.as_deref(),
            &mut locals,
        ) {
            StepOutcome::Return(Some(v)) => Some(v),
            _ => None,
        }
    }

    /// Resolve a user-resolved composite from per-driver contribution buffers.
    /// A whole-type resolution function is applied to each driver's complete value
    /// (a field write updates that driver's last whole-record contribution).
    /// Otherwise each resolved field/element is resolved independently.
    pub(crate) fn resolve_user_drivers(
        &mut self,
        sig: SigId,
        drvs: &[(u32, crate::value::SmallBytes)],
        fallback: &[u8],
        width: usize,
    ) -> crate::value::SmallBytes {
        use crate::value::{
            UNDRIVEN_DRV_BYTE, decode_layout, encode_layout_bytes, encode_signal_with_interner,
        };
        let info = self.design.signal(sig);
        let interner = &self.design.interner;
        // Whole-type contributions: empty bytes are a null disconnect. Do not
        // use UNDRIVEN_DRV_BYTE here — INTEGER'left / -1 encode as 0xFF bytes.
        let driven: Vec<&crate::value::SmallBytes> = drvs
            .iter()
            .map(|(_, b)| b)
            .filter(|b| !b.is_empty())
            .collect();
        if let Some(fn_sym) = info.resolution_fn.or(info.resolver) {
            if driven.is_empty() {
                if info.guarded_kind == Some(forkline_hir::SignalKind::Bus) {
                    if let Some(val) = self.call_resolution_fn(fn_sym, Vec::new()) {
                        return encode_signal_with_interner(info, &val, interner);
                    }
                }
                return crate::value::SmallBytes::from_slice(fallback);
            }
            let contribs: Vec<SimVal> = driven
                .iter()
                .map(|b| crate::value::decode_signal_with_interner(info, b, interner))
                .collect();
            if let Some(val) = self.call_resolution_fn(fn_sym, contribs) {
                return encode_signal_with_interner(info, &val, interner);
            }
            return driven
                .last()
                .map(|b| crate::value::SmallBytes::from_slice(b))
                .unwrap_or_else(|| crate::value::SmallBytes::from_slice(fallback));
        }
        let mut out = if fallback.len() == width {
            crate::value::SmallBytes::from_slice(fallback)
        } else {
            let mut v = fallback.to_vec();
            v.resize(width, 0);
            crate::value::SmallBytes::from_slice(&v)
        };
        for (off, len, fn_sym, layout) in &info.elem_resolvers {
            let off = *off as usize;
            let len = *len as usize;
            if off + len > width {
                continue;
            }
            let mut contribs = Vec::new();
            for (_, buf) in drvs {
                if off + len > buf.len() {
                    continue;
                }
                let slice = &buf[off..off + len];
                if slice.iter().all(|&x| x == UNDRIVEN_DRV_BYTE) {
                    continue;
                }
                contribs.push(decode_layout(layout, false, false, slice, Some(interner)));
            }
            if contribs.is_empty() {
                continue;
            }
            let Some(val) = self.call_resolution_fn(*fn_sym, contribs) else {
                continue;
            };
            let enc = encode_layout_bytes(layout, &val, Some(interner));
            let n = len.min(enc.len());
            out[off..off + n].copy_from_slice(&enc[..n]);
        }
        out
    }

    pub fn eval_expr(&mut self, expr_id: ExprId, locals: &mut HashMap<Symbol, SimVal>) -> SimVal {
        self.eval_expr_in(self.file_idx, expr_id, locals, 0)
    }

    pub fn eval_expr_in(
        &mut self,
        file_idx: usize,
        expr_id: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> SimVal {
        if depth > 64 || self.state.stopped {
            return SimVal::Null;
        }
        let saved_fidx = self.file_idx;
        self.file_idx = file_idx;
        let out = self.eval_expr_in_inner(file_idx, expr_id, locals, depth);
        self.file_idx = saved_fidx;
        out
    }

    fn eval_expr_in_inner(
        &mut self,
        file_idx: usize,
        expr_id: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> SimVal {
        match &self.design.hir_files[file_idx].expr(expr_id).kind {
            Expr::IntLit(n) => SimVal::Int(*n),
            Expr::RealLit(r) => SimVal::Real(*r),
            Expr::CharLit(c) => {
                // IEEE 1164 `std_ulogic` literals are strictly UPPERCASE ('U','X','0','1','Z','W','L','H','-');
                // lowercase 'x','u','z','w','l','h' are VHDL `character` literals!
                let logic = match *c {
                    'U' => Some(Logic9::U),
                    'X' => Some(Logic9::X),
                    '0' => Some(Logic9::Zero),
                    '1' => Some(Logic9::One),
                    'Z' => Some(Logic9::Z),
                    'W' => Some(Logic9::W),
                    'L' => Some(Logic9::L),
                    'H' => Some(Logic9::H),
                    '-' => Some(Logic9::Dash),
                    _ => None,
                };
                if let Some(l) = logic {
                    SimVal::Logic(l)
                } else {
                    SimVal::Str(c.to_string())
                }
            }
            Expr::StringLit(s) => SimVal::Str(s.clone()),
            Expr::BitStringLit(s) => parse_bit_string_literal(s),
            Expr::PhysicalLit {
                int_val,
                real_val,
                is_int,
                unit,
            } => {
                let mult = self.physical_unit_mult(*unit);
                let fs = if *is_int {
                    int_val.saturating_mul(mult)
                } else {
                    (*real_val * mult as f64) as i64
                };
                SimVal::TimeFs(fs)
            }
            Expr::Null => SimVal::Access(0),
            Expr::Paren(inner) => self.eval_expr_in(file_idx, *inner, locals, depth + 1),
            Expr::Qualified { type_mark, expr } => {
                let last = type_mark.last().copied();
                if let Expr::Aggregate(elems) = &self.design.hir_files[file_idx].expr(*expr).kind
                    && elems.len() == 1
                    && elems[0].choices.len() == 1
                    && let Some(tm) = last
                    && let Some(v) = self.qualified_range_slice_agg(file_idx, tm, *expr, locals, depth)
                {
                    return v;
                }
                let v = self.eval_expr_in(file_idx, *expr, locals, depth + 1);
                if let Some(l) = last {
                    return self.convert_to_type(l, v);
                }
                v
            }
            Expr::Name(sym) => {
                let sym = *sym;
                // Ultra-fast path: innermost local variable / parameter shadows outer declarations.
                if let Some(lv) = locals.get(&sym) {
                    match lv {
                        SimVal::Int(n) => return SimVal::Int(*n),
                        SimVal::Real(r) => return SimVal::Real(*r),
                        SimVal::Bool(b) => return SimVal::Bool(*b),
                        SimVal::Logic(l) => return SimVal::Logic(*l),
                        SimVal::TimeFs(t) => return SimVal::TimeFs(*t),
                        SimVal::Protected(oid) => return SimVal::Protected(*oid),
                        SimVal::Access(aid) => return SimVal::Access(*aid),
                        SimVal::SignalRef(_)
                        | SimVal::SignalElemRef(_, _) | SimVal::SignalSubRef(..)
                        | SimVal::SubprogSigAlias(..) => {}
                        other => return other.clone(),
                    }
                }
                if let Some((afidx, aexpr, asub_opt, asig_opt)) =
                    self.design.resolve_alias(self.inst_id, sym)
                    && asig_opt.is_none()
                {
                    let raw = self.eval_expr_in(afidx, aexpr, locals, depth + 1);
                    if raw != SimVal::Null {
                        return if let Some(sub) = asub_opt {
                            self.materialize_typed_var(afidx, &sub, Some(raw), locals)
                        } else {
                            raw
                        };
                    }
                }
                if !locals.contains_key(&sym)
                    && self.design.resolve_signal(self.inst_id, sym).is_none()
                    && let Some((cfidx, cexpr, tsym, crange)) =
                        self.design.resolve_const_expr(self.inst_id, sym)
                    && (crange.is_some()
                        || tsym.is_some_and(|ts| {
                            matches!(
                                self.design.interner.resolve(ts),
                                "signed" | "u_signed" | "unresolved_signed"
                            ) || self.design.vector_subtypes.get(&ts) == Some(&true)
                                || self.design.array_index_types.contains_key(&ts)
                        }))
                {
                    return self.eval_const_expr_typed(
                        cfidx,
                        cexpr,
                        tsym,
                        crange.as_ref(),
                        locals,
                        depth + 1,
                    );
                }
                let mut v = self.eval_name(sym, locals);
                if !matches!(v, SimVal::Null) && !locals.contains_key(&sym)
                    && let Some(ts) = self.type_mark_of_const(file_idx, sym)
                {
                    v = self.materialize_record(v, Some(ts));
                }
                if v == SimVal::Null {
                    // 0. Architecture/block-local constant expressions (arrays, records, etc.)
                    if let Some((cfidx, cexpr, tsym, crange)) =
                        self.design.resolve_const_expr(self.inst_id, sym)
                    {
                        return self.eval_const_expr_typed(
                            cfidx,
                            cexpr,
                            tsym,
                            crange.as_ref(),
                            locals,
                            depth + 1,
                        );
                    }
                    // 0. Inside a protected body, private 0-arg functions shadow package names
                    //    (e.g. `next31` inside `t_tbf_rand`): check via O(1) cache BEFORE package scans!
                    if self.active_prot_type.is_some()
                        && let Some(rv) = self.call_protected_private_subprog(
                            sym,
                            SubprogKind::Function,
                            &[],
                            &[],
                            locals,
                        )
                    {
                        return rv;
                    }
                    // 1. File-scoped package/package-body constant first (prevents `c_Name` collisions!)
                    if let Some(&cexpr) = self.design.pkg_file_consts.get(&(file_idx, sym)) {
                        return self.eval_cached_pkg_const(file_idx, sym, cexpr, depth + 1);
                    }
                    // 1b. Package-level object/signal/constant/enum alias (`alias ca is c`, `alias s_q is pkg.s_q [return t_state]`)
                    if let Some(&tsym) = self.design.pkg_aliases.get(&sym) {
                        if let Some(sig) = self.design.pkg_alias_sigs.get(&sym) {
                            if let Some(ev) = self.resolve_signatured_enum_alias(tsym, sig) {
                                return ev;
                            }
                        } else if tsym != sym {
                            let mut aliased = self.eval_name(tsym, locals);
                            if aliased == SimVal::Null {
                                if let Some(&cexpr) = self.design.pkg_file_consts.get(&(file_idx, tsym)) {
                                    aliased = self.eval_expr_in(file_idx, cexpr, locals, depth + 1);
                                } else if let Some(&(cfidx, cexpr)) = self.design.pkg_consts.get(&tsym) {
                                    aliased = self.eval_expr_in(cfidx, cexpr, locals, depth + 1);
                                } else if let Some((idx, raw)) = self.design.pkg_enums.get(&tsym) {
                                    aliased = SimVal::Enum(*idx, raw.clone());
                                }
                            }
                            if aliased != SimVal::Null {
                                if let Some((sfidx, sub)) =
                                    self.design.pkg_alias_subtypes.get(&sym).cloned()
                                {
                                    aliased =
                                        self.materialize_typed_var(sfidx, &sub, Some(aliased), locals);
                                }
                                return aliased;
                            }
                        }
                    }
                    // 1c. Constants imported from an instantiated generic package via `use inst_pkg.all;`
                    for psym in self.active_imported_pkg_insts(file_idx) {
                        if let Some(cv) = self
                            .pkg_consts_of(psym)
                            .and_then(|m| m.get(&sym))
                        {
                            return const_to_simval(cv);
                        }
                    }
                    // 2. Packages explicitly imported into this file via `use`/`context` (most recent wins)
                    if let Some(imported) = self.design.file_imported_pkgs.get(file_idx) {
                        for &psym in imported.iter().rev() {
                            if let Some((idx, raw)) = self.design.pkg_scoped_enums.get(&(psym, sym)) {
                                return SimVal::Enum(*idx, raw.clone());
                            }
                            if let Some(&(cfidx, cexpr)) =
                                self.design.pkg_scoped_consts.get(&(psym, sym))
                            {
                                return self.eval_cached_pkg_const(cfidx, sym, cexpr, depth + 1);
                            }
                        }
                    }
                    // 3. Global package-level enum literal / constant fallback
                    if let Some((idx, raw)) = self.design.pkg_enums.get(&sym) {
                        return SimVal::Enum(*idx, raw.clone());
                    }
                    if let Some(&(cfidx, cexpr)) = self.design.pkg_consts.get(&sym) {
                        return self.eval_cached_pkg_const(cfidx, sym, cexpr, depth + 1);
                    }
                    // 0-argument user-defined or package VHDL function (e.g. `f_Ns`, `tbf_failures`, nested `take_s`)
                    if let Some(sub) =
                        self.resolve_subprogram_overload(sym, SubprogKind::Function, &[], &[], locals)
                    {
                        let qpkg = self.infer_active_pkg_inst(sub.file_idx, sym);
                        let res = self.exec_blocking_subprogram(
                            sub.file_idx,
                            &sub.params,
                            &sub.decls,
                            &sub.body,
                            &[],
                            &[],
                            qpkg,
                            sub.is_nested,
                            sub.ret_ty.as_deref(),
                            locals,
                        );
                        if let StepOutcome::Return(Some(rv)) = res {
                            return rv;
                        }
                    }
                    match self.design.interner.resolve(sym) {
                        "right" => return SimVal::Enum(0, "right".to_owned()),
                        "left" => return SimVal::Enum(1, "left".to_owned()),
                        "read_mode" => return SimVal::Enum(0, "read_mode".to_owned()),
                        "write_mode" => return SimVal::Enum(1, "write_mode".to_owned()),
                        "append_mode" => return SimVal::Enum(2, "append_mode".to_owned()),
                        "open_ok" => return SimVal::Enum(0, "open_ok".to_owned()),
                        "status_error" => return SimVal::Enum(1, "status_error".to_owned()),
                        "name_error" => return SimVal::Enum(2, "name_error".to_owned()),
                        "mode_error" => return SimVal::Enum(3, "mode_error".to_owned()),
                        _ => {}
                    }
                }
                v
            }
            Expr::Selected { prefix, field } => {
                let prefix = *prefix;
                let field = *field;
                // Zero-clone fast path for `rec.field` and `ptr.field` on local variables.
                if let Expr::Name(sym) = self.design.hir_files[file_idx].expr(prefix).kind
                    && self.design.interner.resolve(field) != "all"
                    && let Some(lv) = locals.get(&sym)
                {
                    let target_ref = match lv {
                        SimVal::Access(id) => self.state.heap.get(*id),
                        other => Some(other),
                    };
                    if let Some(SimVal::Record(fields)) = target_ref {
                        return fields
                            .iter()
                            .find(|(k, _)| *k == field)
                            .map(|(_, fv)| fv.clone())
                            .unwrap_or(SimVal::Null);
                    }
                }
                let pv = self.eval_expr_in(file_idx, prefix, locals, depth + 1);
                if self.design.interner.resolve(field) == "all" {
                    if let SimVal::Access(id) = pv {
                        return self.state.heap.get(id).cloned().unwrap_or(SimVal::Null);
                    }
                    if let SimVal::Line(s) = pv {
                        return SimVal::Str(s);
                    }
                }
                let pv_deref = match pv {
                    SimVal::Access(id) => self.state.heap.get(id).cloned().unwrap_or(SimVal::Null),
                    other => other,
                };
                if let SimVal::Protected(oid) = pv_deref
                    && let Some(rv) = self.call_protected_method(oid, field, &[], locals) {
                        return rv;
                    }
                if let SimVal::Record(ref fields) = pv_deref {
                    return fields
                        .iter()
                        .find(|(k, _)| *k == field)
                        .map(|(_, fv)| fv.clone())
                        .unwrap_or(SimVal::Null);
                }
                // Positional record constants (and array-of-record elements) are folded as
                // `SimVal::Array` of field values. Select by the prefix's declared record type
                // only — never by scanning every record of matching arity (that mis-reads
                // `ieee.math_complex` / float_pkg arrays as `re`/`im` records; NVC issue843).
                if let SimVal::Array { elems, .. } = &pv_deref
                    && let Some(tsym) = self.type_mark_of_prefix(file_idx, prefix, locals)
                    && let Some(rfields) = self.record_fields_of_type(tsym)
                    && rfields.len() == elems.len()
                    && let Some(i) = rfields.iter().position(|&(fnm, _)| fnm == field)
                {
                    return elems[i].clone();
                }
                let pkg_sym_opt = match self.design.hir_files[file_idx].expr(prefix).kind {
                    Expr::Name(s) => Some(s),
                    Expr::Selected { field: s, .. } => Some(s),
                    _ => None,
                };
                if let Some(psym) = pkg_sym_opt {
                    if let Some(cv) = self
                        .pkg_consts_of(psym)
                        .and_then(|m| m.get(&field))
                    {
                        return const_to_simval(cv);
                    }
                    if let Some((idx, raw)) = self.design.pkg_scoped_enums.get(&(psym, field)) {
                        return SimVal::Enum(*idx, raw.clone());
                    }
                    if let Some(&(cfidx, cexpr)) = self.design.pkg_scoped_consts.get(&(psym, field))
                    {
                        return self.eval_expr_in(cfidx, cexpr, locals, depth + 1);
                    }
                    if let Some(sid) = self.design.lookup_pkg_signal(self.inst_id, psym, field) {
                        let sig = self.design.signal(sid);
                        return decode_signal_with_interner(
                            sig,
                            self.state.sig_bytes(self.design, sid),
                            &self.design.interner,
                        );
                    }
                    if let Some(oid) = self.lookup_pkg_shared_var(psym, field) {
                        return SimVal::Protected(oid);
                    }
                    if let Some(sub) = self.resolve_subprogram_overload_ex(
                        field,
                        SubprogKind::Function,
                        &[],
                        &[],
                        locals,
                        false,
                        Some(psym),
                        None,
                    ) {
                        let res = self.exec_blocking_subprogram(
                            sub.file_idx,
                            &sub.params,
                            &sub.decls,
                            &sub.body,
                            &[],
                            &[],
                            Some(psym),
                            sub.is_nested,
                            sub.ret_ty.as_deref(),
                            locals,
                        );
                        if let StepOutcome::Return(Some(rv)) = res {
                            return rv;
                        }
                    }
                }
                if let Some(v) = self.design.resolve_const(self.inst_id, field) {
                    return const_to_simval(v);
                }
                self.eval_name(field, locals)
            }
            Expr::Aggregate(elems) => self.eval_aggregate(file_idx, elems, locals, depth),
            Expr::Unary { op, rhs } => self.eval_unary_expr(file_idx, *op, *rhs, locals, depth),
            Expr::Binary { op, lhs, rhs } => {
                self.eval_binary_expr(file_idx, *op, *lhs, *rhs, locals, depth)
            }
            Expr::Attr { prefix, attr, arg } => {
                self.eval_attr(file_idx, expr_id, *prefix, *attr, *arg, locals, depth)
            }
            Expr::Slice { prefix, range } => {
                // Zero-clone fast path for slicing a local array/vector/string (or access handle to one).
                if let Expr::Name(sym) = self.design.hir_files[file_idx].expr(*prefix).kind
                    && locals.get(&sym).is_some_and(|v| {
                        !matches!(
                            v,
                            SimVal::SignalRef(_)
                                | SimVal::SignalElemRef(_, _) | SimVal::SignalSubRef(..)
                                | SimVal::SubprogSigAlias(..)
                        )
                    })
                {
                    let (l, dir, r) = self.eval_range_bounds(file_idx, range, locals, depth);
                    if let Some(lv) = locals.get(&sym) {
                        if let SimVal::Access(id) = lv {
                            let cloned =
                                self.state.heap.get(*id).cloned().unwrap_or(SimVal::Null);
                            return self.checked_eval_slice(
                                file_idx, Some(sym), &cloned, l, dir, r,
                            );
                        }
                        if self.state.strict_runtime
                            && let Some(msg) = self.slice_bounds_error(
                                file_idx, Some(sym), lv, l, dir, r,
                            )
                        {
                            self.state.report_runtime_error(msg);
                            return SimVal::Null;
                        }
                        return eval_slice(lv, l, dir, r);
                    }
                }
                let raw_pv = self.eval_expr_in(file_idx, *prefix, locals, depth + 1);
                let pv = match raw_pv {
                    SimVal::Access(id) => self.state.heap.get(id).cloned().unwrap_or(SimVal::Null),
                    other => other,
                };
                let (l, dir, r) = self.eval_range_bounds(file_idx, range, locals, depth);
                let psym = match self.design.hir_files[file_idx].expr(*prefix).kind {
                    Expr::Name(s) => Some(s),
                    _ => None,
                };
                self.checked_eval_slice(file_idx, psym, &pv, l, dir, r)
            }
            Expr::IndexedOrCall { prefix, args } => {
                let v = self.eval_indexed_or_call(file_idx, *prefix, args, locals, depth);
                if self.state.stopped {
                    let sp = self.design.hir_files[file_idx].expr(expr_id).span;
                    self.state.attach_span_to_last_error(sp);
                }
                v
            }
            Expr::ExternalName { class, path, subtype } => {
                let class = *class;
                let path = path.clone();
                let subtype = subtype.clone();
                let val = if class == ObjectClass::Constant
                    && let Some(cv) = self.design.resolve_external_const(self.inst_id, &path)
                {
                    const_to_simval(cv)
                } else if let Some(sid) = self.resolve_probe_path(&path) {
                    let sig = self.design.signal(sid);
                    decode_signal_with_interner(
                        sig,
                        self.state.sig_bytes(self.design, sid),
                        &self.design.interner,
                    )
                } else if let Some(cv) = self.design.resolve_external_const(self.inst_id, &path)
                {
                    const_to_simval(cv)
                } else {
                    SimVal::Null
                };
                self.check_external_name_subtype(file_idx, &path, &subtype, &val, locals);
                val
            }
            Expr::Allocator(inner) => {
                let inner_kind = self.design.hir_files[file_idx].expr(*inner).kind.clone();
                let val = match &inner_kind {
                    Expr::Slice { prefix, range } => {
                        let (left, dir, right) =
                            self.eval_range_bounds(file_idx, range, locals, depth + 1);
                        let len = match dir {
                            Dir::To => (right - left + 1).max(0) as usize,
                            Dir::Downto => (left - right + 1).max(0) as usize,
                        };
                        let prefix_sym = match self.design.hir_files[file_idx].expr(*prefix).kind {
                            Expr::Name(s) => Some(s),
                            Expr::Selected { field, .. } => Some(field),
                            _ => None,
                        };
                        let pname = prefix_sym
                            .map(|s| self.design.interner.resolve(s).to_string())
                            .unwrap_or_default();
                        if pname.eq_ignore_ascii_case("string") {
                            SimVal::Str(" ".repeat(len))
                        } else if matches!(
                            pname.as_str(),
                            "std_logic_vector"
                                | "std_ulogic_vector"
                                | "unsigned"
                                | "u_unsigned"
                                | "unresolved_unsigned"
                        ) {
                            SimVal::LogicVec {
                                bits: SmallBits::filled(Logic9::U, len),
                                left,
                                dir,
                                right,
                                signed: false,
                            }
                        } else if matches!(
                            pname.as_str(),
                            "signed" | "unresolved_signed"
                        ) {
                            SimVal::LogicVec {
                                bits: SmallBits::filled(Logic9::U, len),
                                left,
                                dir,
                                right,
                                signed: true,
                            }
                        } else if pname.eq_ignore_ascii_case("bit_vector") {
                            SimVal::LogicVec {
                                bits: SmallBits::filled(Logic9::Zero, len),
                                left,
                                dir,
                                right,
                                signed: false,
                            }
                        } else {
                            let elem = if let Some(sym) = prefix_sym
                                && let Some((efidx, esub)) =
                                    self.design.array_elem_subtypes.get(&sym).cloned()
                            {
                                self.materialize_typed_var(efidx, &esub, None, locals)
                            } else {
                                SimVal::Int(i32::MIN as i64)
                            };
                            SimVal::Array {
                                elems: vec![elem; len],
                                left,
                                dir,
                                right,
                            }
                        }
                    }
                    Expr::Name(sym) => self.default_allocated_value(*sym, locals),
                    _ => self.eval_expr_in(file_idx, *inner, locals, depth + 1),
                };
                match self.state.heap.try_alloc(val) {
                    Some(id) => SimVal::Access(id),
                    None => {
                        self.state.report_runtime_error(format!(
                            "access heap limit ({}) exceeded",
                            self.state.heap.max_cells
                        ));
                        self.state.stopped = true;
                        self.state.exit_code = 1;
                        SimVal::Access(0)
                    }
                }
            }
            Expr::Error => SimVal::Null,
        }
    }

    fn eval_cached_pkg_const(
        &mut self,
        cfidx: usize,
        sym: Symbol,
        cexpr: ExprId,
        depth: usize,
    ) -> SimVal {
        if let Some(v) = self.state.pkg_const_cache.get(&(cfidx, sym)) {
            return v.clone();
        }
        let mut empty_locals = self.state.locals_pool.take();
        let val = self.eval_expr_in(cfidx, cexpr, &mut empty_locals, depth);
        self.state.locals_pool.put(empty_locals);
        if !self.state.stopped {
            self.state.pkg_const_cache.insert((cfidx, sym), val.clone());
        }
        val
    }

    #[inline(never)]
    fn eval_unary_expr(
        &mut self,
        file_idx: usize,
        op: UnaryOp,
        rhs: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> SimVal {
        let rv = self.eval_expr_in(file_idx, rhs, locals, depth + 1);
        if self.state.stopped {
            return SimVal::Null;
        }
        let check_op_overload = self.state.has_user_op_subprogs
            || self.state.has_subprog_sig_alias
            || self.nested_decls.iter().any(|(_, _, f)| (*f & NESTED_HAS_OP) != 0);
        if check_op_overload {
            let op_str = match op {
                UnaryOp::Plus => "\"+\"",
                UnaryOp::Minus => "\"-\"",
                UnaryOp::Abs => "\"abs\"",
                UnaryOp::Not => "\"not\"",
                UnaryOp::RedAnd => "\"and\"",
                UnaryOp::RedOr => "\"or\"",
                UnaryOp::RedNand => "\"nand\"",
                UnaryOp::RedNor => "\"nor\"",
                UnaryOp::RedXor => "\"xor\"",
                UnaryOp::RedXnor => "\"xnor\"",
                UnaryOp::Cond => "\"??\"",
            };
            if let Some(op_sym) = self.design.interner.lookup_vhdl(op_str)
                && self.may_have_subprog(op_sym, locals)
            {
                let vals = [rv.clone()];
                if let Some(sub) = self.resolve_subprogram_overload(
                    op_sym,
                    SubprogKind::Function,
                    &vals,
                    &[],
                    locals,
                ) {
                    let qpkg = self.infer_active_pkg_inst(sub.file_idx, op_sym);
                    if let StepOutcome::Return(Some(v)) = self.exec_blocking_subprogram(
                        sub.file_idx,
                        &sub.params,
                        &sub.decls,
                        &sub.body,
                        &vals,
                        &[],
                        qpkg,
                        sub.is_nested,
                        sub.ret_ty.as_deref(),
                        locals,
                    ) {
                        return v;
                    }
                }
            }
        }
        if matches!(rv, SimVal::Record(_))
            && let Some(cv) = self.eval_complex_unary(op, &rv)
        {
            return cv;
        }
        if self.state.strict_runtime
            && let SimVal::Int(n) = rv
            && check_i32_unary(op, n).is_none()
        {
            self.state
                .report_runtime_error(format!("integer overflow in unary operation on {n}"));
            return SimVal::Null;
        }
        eval_unary(op, rv)
    }

    /// Integer overflow in `lhs op rhs`: NVC wording, snippet over the whole operation.
    #[cold]
    #[inline(never)]
    fn int_overflow_cold(&mut self, op: BinaryOp, a: i64, b: i64, lhs: ExprId, rhs: ExprId, file_idx: usize) {
        let hir = &self.design.hir_files[file_idx];
        let (ls, rs) = (hir.expr(lhs).span, hir.expr(rhs).span);
        let msg = int_op_error_msg(op, a, b);
        if ls.file == rs.file && ls.start <= rs.end && ls != forkline_base::Span::DUMMY {
            let sp = forkline_base::Span { file: ls.file, start: ls.start, end: rs.end };
            self.state.report_runtime_error_at(msg, sp);
        } else {
            self.state.report_runtime_error(msg);
        }
    }

    #[inline(never)]
    fn eval_binary_expr(
        &mut self,
        file_idx: usize,
        op: BinaryOp,
        lhs: ExprId,
        rhs: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> SimVal {
        let mut lv = self.eval_expr_in(file_idx, lhs, locals, depth + 1);
        if self.state.stopped {
            return SimVal::Null;
        }
        // IEEE 1076-2008 §9.2.2: short-circuit evaluation for predefined `and`, `or`, `nand`, `nor`
        // on `BOOLEAN` and `BIT` so RHS (e.g. `raw(i - 1)` when `i = 0`) is never evaluated.
        if matches!(
            op,
            BinaryOp::And | BinaryOp::Or | BinaryOp::Nand | BinaryOp::Nor
        ) {
            match &lv {
                SimVal::Bool(b) => match (op, *b) {
                    (BinaryOp::And, false) => return SimVal::Bool(false),
                    (BinaryOp::Or, true) => return SimVal::Bool(true),
                    (BinaryOp::Nand, false) => return SimVal::Bool(true),
                    (BinaryOp::Nor, true) => return SimVal::Bool(false),
                    _ => {}
                },
                SimVal::Enum(ord, s) if s == "'0'" || s == "'1'" => match (op, *ord) {
                    (BinaryOp::And, 0) => return lv,
                    (BinaryOp::Or, 1) => return lv,
                    (BinaryOp::Nand, 0) => return SimVal::Enum(1, "'1'".to_owned()),
                    (BinaryOp::Nor, 1) => return SimVal::Enum(0, "'0'".to_owned()),
                    _ => {}
                },
                _ => {}
            }
        }
        let mut rv = self.eval_expr_in(file_idx, rhs, locals, depth + 1);
        if self.state.stopped {
            return SimVal::Null;
        }
        // Named array aggregates in a relational context take the other operand's
        // index bounds and direction (`y : bit_vector(1 to 4)` vs `(1 => '1', 2 to 4 => '0')`).
        if matches!(
            op,
            BinaryOp::Eq
                | BinaryOp::Neq
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge
        ) {
            if let SimVal::LogicVec {
                left,
                dir,
                right,
                signed,
                ..
            } = &lv
                && self.expr_is_aggregate(file_idx, rhs)
            {
                let (l, d, r, s) = (*left, *dir, *right, *signed);
                rv = self.eval_expr_for_vec_target(file_idx, rhs, l, d, r, s, locals);
            } else if let SimVal::LogicVec {
                left,
                dir,
                right,
                signed,
                ..
            } = &rv
                && self.expr_is_aggregate(file_idx, lhs)
            {
                let (l, d, r, s) = (*left, *dir, *right, *signed);
                lv = self.eval_expr_for_vec_target(file_idx, lhs, l, d, r, s, locals);
            } else if let (SimVal::Record(_), SimVal::Record(_)) = (&lv, &rv)
                && let Some(agg_rhs) = (if self.expr_is_aggregate(file_idx, rhs) {
                    Some(true)
                } else if self.expr_is_aggregate(file_idx, lhs) {
                    Some(false)
                } else {
                    None
                })
                && let Some(msg) = self.record_agg_field_len_mismatch(&lv, &rv, agg_rhs)
            {
                self.state.report_runtime_error(msg);
                return SimVal::Null;
            }
        }
        let check_op_overload = self.state.has_user_op_subprogs
            || self.state.has_subprog_sig_alias
            || self.nested_decls.iter().any(|(_, _, f)| (*f & NESTED_HAS_OP) != 0);
        if !check_op_overload {
            match (&lv, &rv) {
                (SimVal::Int(a), SimVal::Int(b)) => {
                    let (a, b) = (*a, *b);
                    match op {
                        BinaryOp::Eq => return SimVal::Bool(a == b),
                        BinaryOp::Neq => return SimVal::Bool(a != b),
                        BinaryOp::Lt => return SimVal::Bool(a < b),
                        BinaryOp::Le => return SimVal::Bool(a <= b),
                        BinaryOp::Gt => return SimVal::Bool(a > b),
                        BinaryOp::Ge => return SimVal::Bool(a >= b),
                        BinaryOp::Add => {
                            let res = a.wrapping_add(b);
                            if self.state.strict_runtime && (res < i32::MIN as i64 || res > i32::MAX as i64) {
                                self.int_overflow_cold(op, a, b, lhs, rhs, file_idx);
                                return SimVal::Null;
                            }
                            return SimVal::Int(res);
                        }
                        BinaryOp::Sub => {
                            let res = a.wrapping_sub(b);
                            if self.state.strict_runtime && (res < i32::MIN as i64 || res > i32::MAX as i64) {
                                self.int_overflow_cold(op, a, b, lhs, rhs, file_idx);
                                return SimVal::Null;
                            }
                            return SimVal::Int(res);
                        }
                        BinaryOp::Mul => {
                            if let Some(res) = a.checked_mul(b) {
                                if self.state.strict_runtime && (res < i32::MIN as i64 || res > i32::MAX as i64) {
                                    self.int_overflow_cold(op, a, b, lhs, rhs, file_idx);
                                    return SimVal::Null;
                                }
                                return SimVal::Int(res);
                            } else if self.state.strict_runtime {
                                self.int_overflow_cold(op, a, b, lhs, rhs, file_idx);
                                return SimVal::Null;
                            }
                            return SimVal::Int(a.wrapping_mul(b));
                        }
                        BinaryOp::Div => {
                            if b == 0 {
                                if self.state.strict_runtime {
                                    self.state.report_runtime_error("division or modulo by zero");
                                    return SimVal::Null;
                                }
                                return SimVal::Int(0);
                            }
                            let res = a.wrapping_div(b);
                            if self.state.strict_runtime && (res < i32::MIN as i64 || res > i32::MAX as i64) {
                                self.int_overflow_cold(op, a, b, lhs, rhs, file_idx);
                                return SimVal::Null;
                            }
                            return SimVal::Int(res);
                        }
                        BinaryOp::Mod => {
                            if b == 0 {
                                if self.state.strict_runtime {
                                    self.state.report_runtime_error("division or modulo by zero");
                                    return SimVal::Null;
                                }
                                return SimVal::Int(0);
                            }
                            let r = a % b;
                            let res = if (r < 0 && b > 0) || (r > 0 && b < 0) { r + b } else { r };
                            return SimVal::Int(res);
                        }
                        BinaryOp::Rem => {
                            if b == 0 {
                                if self.state.strict_runtime {
                                    self.state.report_runtime_error("division or modulo by zero");
                                    return SimVal::Null;
                                }
                                return SimVal::Int(0);
                            }
                            return SimVal::Int(a % b);
                        }
                        _ => {}
                    }
                }
                (SimVal::Real(a), SimVal::Real(b)) => {
                    let (a, b) = (*a, *b);
                    match op {
                        BinaryOp::Add => return SimVal::Real(a + b),
                        BinaryOp::Sub => return SimVal::Real(a - b),
                        BinaryOp::Mul => return SimVal::Real(a * b),
                        BinaryOp::Div => {
                            if b == 0.0 && self.state.strict_runtime {
                                self.state.report_runtime_error("division or modulo by zero");
                                return SimVal::Null;
                            }
                            return SimVal::Real(a / b);
                        }
                        BinaryOp::Eq => return SimVal::Bool(a == b),
                        BinaryOp::Neq => return SimVal::Bool(a != b),
                        BinaryOp::Lt => return SimVal::Bool(a < b),
                        BinaryOp::Le => return SimVal::Bool(a <= b),
                        BinaryOp::Gt => return SimVal::Bool(a > b),
                        BinaryOp::Ge => return SimVal::Bool(a >= b),
                        _ => {}
                    }
                }
                (SimVal::Bool(a), SimVal::Bool(b)) => match op {
                    BinaryOp::Eq => return SimVal::Bool(a == b),
                    BinaryOp::Neq => return SimVal::Bool(a != b),
                    BinaryOp::And => return SimVal::Bool(*a && *b),
                    BinaryOp::Or => return SimVal::Bool(*a || *b),
                    BinaryOp::Xor => return SimVal::Bool(*a ^ *b),
                    BinaryOp::Xnor => return SimVal::Bool(*a == *b),
                    BinaryOp::Nand => return SimVal::Bool(!(*a && *b)),
                    BinaryOp::Nor => return SimVal::Bool(!(*a || *b)),
                    _ => {}
                },
                _ => {}
            }
        }
        if check_op_overload
            && let Some(op_sym) = self.design.interner.lookup_vhdl(op.operator_symbol())
            && self.may_have_subprog(op_sym, locals)
        {
            let vals = [lv.clone(), rv.clone()];
            if let Some(sub) =
                self.resolve_subprogram_overload(op_sym, SubprogKind::Function, &vals, &[], locals)
            {
                let qpkg = self.infer_active_pkg_inst(sub.file_idx, op_sym);
                if let StepOutcome::Return(Some(v)) = self.exec_blocking_subprogram(
                    sub.file_idx,
                    &sub.params,
                    &sub.decls,
                    &sub.body,
                    &vals,
                    &[],
                    qpkg,
                    sub.is_nested,
                    sub.ret_ty.as_deref(),
                    locals,
                ) {
                    return v;
                }
            }
        }
        if (matches!(lv, SimVal::Record(_)) || matches!(rv, SimVal::Record(_)))
            && let Some(cv) = self.eval_complex_binary(op, &lv, &rv)
        {
            return cv;
        }
        if self.state.strict_runtime {
            if matches!(op, BinaryOp::Div | BinaryOp::Rem | BinaryOp::Mod)
                && !matches!(&lv, SimVal::LogicVec { bits, .. } if bits.is_empty())
            {
                let is_zero = match &rv {
                    SimVal::Int(0) => true,
                    SimVal::Real(r) if *r == 0.0 => true,
                    SimVal::TimeFs(0) => true,
                    SimVal::LogicVec { bits, .. } => {
                        !bits.is_empty()
                            && !bits_has_meta(bits)
                            && bits.iter().all(|b| b.to_x01() == Logic9::Zero)
                    }
                    _ => false,
                };
                if is_zero {
                    self.state.report_runtime_error("division or modulo by zero");
                    return SimVal::Null;
                }
            }
            if let (SimVal::Int(a), SimVal::Int(b)) = (&lv, &rv)
                && (!matches!(op, BinaryOp::Div | BinaryOp::Rem | BinaryOp::Mod) || *b != 0)
                && check_i32_binary(op, *a, *b).is_none()
            {
                self.int_overflow_cold(op, *a, *b, lhs, rhs, file_idx);
                return SimVal::Null;
            }
        }
        if matches!(op, BinaryOp::Eq | BinaryOp::Neq)
            && (matches!(
                (&lv, &rv),
                (SimVal::LogicVec { .. }, SimVal::LogicVec { .. })
                    | (SimVal::LogicVec { .. }, SimVal::Str(_))
                    | (SimVal::Str(_), SimVal::LogicVec { .. })
            ))
            && (matches!(&lv, SimVal::LogicVec { signed: true, .. })
                || matches!(&rv, SimVal::LogicVec { signed: true, .. })
                || self.expr_is_numeric_unsigned(file_idx, lhs)
                || self.expr_is_numeric_unsigned(file_idx, rhs)
                || self.file_imports_numeric_slv(file_idx))
        {
            let to_bits = |v: &SimVal| -> Option<(SmallBits, bool)> {
                match v {
                    SimVal::LogicVec { bits, signed, .. } => Some((bits.clone(), *signed)),
                    SimVal::Str(s) => {
                        if let Some(SimVal::LogicVec { bits, .. }) = SimVal::from_bin_str(s, false)
                        {
                            Some((bits, false))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            };
            if let (Some((lb, ls)), Some((rb, rs))) = (to_bits(&lv), to_bits(&rv)) {
                let strict_meta_false = self.file_imports_numeric_slv(file_idx);
                if strict_meta_false || (!bits_has_meta(&lb) && !bits_has_meta(&rb)) {
                    let is_s = ls || rs;
                    let eq = if lb.is_empty()
                        || rb.is_empty()
                        || bits_has_meta(&lb)
                        || bits_has_meta(&rb)
                    {
                        numeric_std_cmp_warn(self.state, op, &lv, &rv);
                        false
                    } else {
                        logicvec_cmp(&lb, is_s, &rb, is_s) == Some(std::cmp::Ordering::Equal)
                    };
                    return SimVal::Bool(if op == BinaryOp::Eq { eq } else { !eq });
                }
            }
        }
        if matches!(op, BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge)
            && let (
                SimVal::LogicVec {
                    bits: lb,
                    signed: false,
                    right: lr,
                    ..
                },
                SimVal::LogicVec {
                    bits: rb,
                    signed: false,
                    right: rr,
                    ..
                },
            ) = (&lv, &rv)
            && *lr >= 0
            && *rr >= 0
            && !self.expr_is_numeric_unsigned(file_idx, lhs)
            && !self.expr_is_numeric_unsigned(file_idx, rhs)
            && !self.file_imports_numeric_slv(file_idx)
            && !self.file_imports_numeric_bit(file_idx)
        {
            let ord = lb.iter().map(|b| *b as u8).cmp(rb.iter().map(|b| *b as u8));
            let ok = matches!(
                (op, ord),
                (BinaryOp::Lt, std::cmp::Ordering::Less)
                    | (BinaryOp::Le, std::cmp::Ordering::Less | std::cmp::Ordering::Equal)
                    | (BinaryOp::Gt, std::cmp::Ordering::Greater)
                    | (
                        BinaryOp::Ge,
                        std::cmp::Ordering::Greater | std::cmp::Ordering::Equal
                    )
            );
            return SimVal::Bool(ok);
        }
        let eff_op = if matches!(op, BinaryOp::Sla | BinaryOp::Sra)
            && (self.expr_is_numeric_unsigned(file_idx, lhs)
                || self.file_imports_numeric_slv(file_idx))
        {
            if op == BinaryOp::Sla {
                BinaryOp::Sll
            } else {
                BinaryOp::Srl
            }
        } else {
            op
        };
        if self.state.numeric_std_warn {
            numeric_std_cmp_warn(self.state, eff_op, &lv, &rv);
        }
        eval_binary_logical_array(self.state, eff_op, lv, rv)
    }

    fn array_arg_elem_range(
        &mut self,
        file_idx: usize,
        args: &[forkline_hir::Assoc],
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<(i64, i64)> {
        let ae = args.first().and_then(|a| a.actual)?;
        let prefix = match &self.design.hir_files.get(file_idx)?.expr(ae).kind {
            Expr::Name(s) => *s,
            _ => return None,
        };
        let arr_ty = self
            .nested_decls
            .iter()
            .rev()
            .find_map(|(_, ds, _)| type_mark_of_named_object(ds, prefix))
            .or_else(|| type_mark_of_named_object_in_file(&self.design.hir_files, file_idx, prefix))?;
        let (_efidx, elem_ind) = self.design.array_elem_subtypes.get(&arr_ty).cloned()?;
        let elem_ty = elem_ind.type_mark.last().copied()?;
        let (rfidx, range) = self.design.scalar_type_ranges.get(&elem_ty).cloned()?;
        let (left, _dir, right) = self.eval_range_bounds_in(rfidx, &range, locals, 0, Some(elem_ty));
        Some((left.min(right), left.max(right)))
    }

    /// IEEE 1076-2008: `minimum` of a null array is `E'high`, `maximum` is `E'low`.
    #[cold]
    #[inline(never)]
    fn eval_null_array_minmax(
        &mut self,
        is_max: bool,
        file_idx: usize,
        args: &[forkline_hir::Assoc],
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<SimVal> {
        let (lo, hi) = self.array_arg_elem_range(file_idx, args, locals)?;
        let n = if is_max { lo } else { hi };
        Some(SimVal::TimeFs(n))
    }

    fn physical_unit_mult(&self, unit: Symbol) -> i64 {
        if let Some(fs) = time_unit_fs(self.design.interner.resolve(unit)) {
            return fs;
        }
        if let Some(&m) = self.design.physical_units.get(&unit) {
            return m;
        }
        1
    }

    fn file_imports_numeric_slv(&self, file_idx: usize) -> bool {
        self.design
            .file_imported_pkgs
            .get(file_idx)
            .is_some_and(|pkgs| {
                pkgs.iter().any(|&p| {
                    matches!(
                        self.design.interner.resolve(p),
                        "numeric_std_unsigned"
                            | "numeric_bit_unsigned"
                            | "std_logic_unsigned"
                            | "std_logic_signed"
                            | "std_logic_arith"
                    )
                })
            })
    }

    fn file_imports_numeric_bit(&self, file_idx: usize) -> bool {
        self.design
            .file_imported_pkgs
            .get(file_idx)
            .is_some_and(|pkgs| {
                pkgs.iter()
                    .any(|&p| self.design.interner.resolve(p) == "numeric_bit")
            })
    }

    /// Type mark of a package or architecture/block constant named `sym`.
    fn type_mark_of_const(&self, file_idx: usize, sym: Symbol) -> Option<Symbol> {
        if let Some((_, _, ts, _)) = self.design.resolve_const_expr(self.inst_id, sym)
            && ts.is_some()
        {
            return ts;
        }
        self.design
            .pkg_const_types
            .get(&(file_idx, sym))
            .copied()
            .flatten()
            .or_else(|| {
                self.design
                    .pkg_consts
                    .get(&sym)
                    .and_then(|&(fidx, _)| self.design.pkg_const_types.get(&(fidx, sym)).copied())
                    .flatten()
            })
    }

    /// Element or field type mark of `prefix` when it is a constant name, an index
    /// into an array-of-records, or a selected record field.
    fn type_mark_of_prefix(
        &self,
        file_idx: usize,
        prefix: ExprId,
        locals: &HashMap<Symbol, SimVal>,
    ) -> Option<Symbol> {
        match self.design.hir_files[file_idx].expr(prefix).kind {
            Expr::Name(sym) if !locals.contains_key(&sym) => self.type_mark_of_const(file_idx, sym),
            Expr::IndexedOrCall { prefix: p, .. } => {
                let at = self.type_mark_of_prefix(file_idx, p, locals)?;
                self.array_elem_type_mark(at)
            }
            Expr::Selected { prefix: p, field } => {
                let rec = self.type_mark_of_prefix(file_idx, p, locals)?;
                self.record_fields_of_type(rec)
                    .and_then(|fs| fs.iter().find(|(n, _)| *n == field).and_then(|(_, t)| *t))
            }
            _ => None,
        }
    }

    fn array_elem_type_mark(&self, arr_ty: Symbol) -> Option<Symbol> {
        self.design
            .array_elem_subtypes
            .get(&arr_ty)
            .and_then(|(_, sub)| sub.type_mark.last().copied())
    }

    fn record_fields_of_type(&self, tsym: Symbol) -> Option<&[(Symbol, Option<Symbol>)]> {
        self.design
            .record_type_fields
            .get(&tsym)
            .map(|v| v.as_slice())
    }

    /// Turn a folded positional record aggregate (`SimVal::Array` of field values) into a
    /// `SimVal::Record` using `tsym`'s field list. For an array-of-records type, each element
    /// is materialised the same way. Leaves non-record values unchanged.
    fn materialize_record(&self, val: SimVal, tsym: Option<Symbol>) -> SimVal {
        let Some(ts) = tsym else {
            return val;
        };
        if let Some(rfields) = self.record_fields_of_type(ts) {
            return match val {
                SimVal::Array { elems, .. } if elems.len() == rfields.len() => SimVal::Record(
                    rfields
                        .iter()
                        .zip(elems)
                        .map(|(&(fnm, _), e)| (fnm, e))
                        .collect(),
                ),
                other => other,
            };
        }
        if let Some(et) = self.array_elem_type_mark(ts)
            && let SimVal::Array {
                elems,
                left,
                dir,
                right,
            } = val
        {
            return SimVal::Array {
                elems: elems
                    .into_iter()
                    .map(|e| self.materialize_record(e, Some(et)))
                    .collect(),
                left,
                dir,
                right,
            };
        }
        val
    }

    fn eval_const_expr_typed(
        &mut self,
        cfidx: usize,
        cexpr: ExprId,
        type_sym: Option<Symbol>,
        index_range: Option<&RangeHir>,
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> SimVal {
        let vec_signed_opt = type_sym.and_then(|tsym| match self.design.interner.resolve(tsym) {
            "std_logic_vector"
            | "std_ulogic_vector"
            | "bit_vector"
            | "unsigned"
            | "u_unsigned"
            | "unresolved_unsigned" => Some(false),
            "signed" | "u_signed" | "unresolved_signed" => Some(true),
            _ => self.design.vector_subtypes.get(&tsym).copied(),
        });
        // `type tmap_t is array (enum_t) of bit` has no index_constraint on the
        // constant's subtype indication; the index type's discrete range is the bounds.
        // This must win over `vector_subtypes` (arrays of bit are also tagged there).
        let index_type_bounds = type_sym.and_then(|ts| {
            let idx_ty = *self.design.array_index_types.get(&ts)?;
            self.bounds_of_discrete_index_type(idx_ty)
        });
        let mut val = if let Some((l, d, ri)) = index_type_bounds {
            self.eval_expr_for_array_target(cfidx, cexpr, l, d, ri, locals)
        } else if let (Some(r), Some(signed)) = (index_range, vec_signed_opt) {
            let (l, d, ri) = self.eval_range_bounds(cfidx, r, locals, depth + 1);
            self.eval_expr_for_vec_target(cfidx, cexpr, l, d, ri, signed, locals)
        } else if let (Some(r), None) = (index_range, vec_signed_opt) {
            let (l, d, ri) = self.eval_range_bounds(cfidx, r, locals, depth + 1);
            self.eval_expr_for_array_target(cfidx, cexpr, l, d, ri, locals)
        } else if let Some(tsym) = type_sym
            && let Some((rfidx, r)) = self.design.array_type_bounds.get(&tsym).cloned()
        {
            let (l, d, ri) = self.eval_range_bounds(rfidx, &r, locals, depth + 1);
            self.eval_expr_for_array_target(cfidx, cexpr, l, d, ri, locals)
        } else {
            self.eval_expr_in(cfidx, cexpr, locals, depth)
        };
        // Typeless bit aggregates fold as `n-1 downto 0` LogicVecs (first element at bits[0]).
        // Relabel them with the discrete index type's range without reversing storage
        // so `array (enum_t) of bit` indexes by enum position.
        if let Some((l, d, ri)) = index_type_bounds {
            match val {
                SimVal::Array { elems, .. } => {
                    val = SimVal::Array {
                        elems,
                        left: l,
                        dir: d,
                        right: ri,
                    };
                }
                SimVal::LogicVec { bits, signed, .. } => {
                    val = SimVal::LogicVec {
                        bits,
                        left: l,
                        dir: d,
                        right: ri,
                        signed,
                    };
                }
                _ => {}
            }
        }
        if let Some(r) = index_range {
            let (l, d, ri) = self.eval_range_bounds(cfidx, r, locals, depth + 1);
            let len = match d {
                Dir::To => (ri - l + 1).max(0) as usize,
                Dir::Downto => (l - ri + 1).max(0) as usize,
            };
            match val {
                SimVal::Array { elems, .. } => {
                    val = SimVal::Array {
                        elems,
                        left: l,
                        dir: d,
                        right: ri,
                    };
                }
                SimVal::LogicVec { bits, signed, .. } => {
                    val = SimVal::LogicVec {
                        bits,
                        left: l,
                        dir: d,
                        right: ri,
                        signed: vec_signed_opt.unwrap_or(signed),
                    };
                }
                SimVal::OthersLogic(b) if vec_signed_opt.is_some() => {
                    val = SimVal::LogicVec {
                        bits: SmallBits::filled(b, len),
                        left: l,
                        dir: d,
                        right: ri,
                        signed: vec_signed_opt.unwrap_or(false),
                    };
                }
                _ => {}
            }
        } else if let Some(s_flag) = vec_signed_opt {
            if let SimVal::Array { ref elems, .. } = val
                && elems
                    .iter()
                    .all(|e| matches!(e, SimVal::Logic(_) | SimVal::LogicVec { .. }))
            {
                let mut bits = SmallBits::new();
                for e in elems {
                    match e {
                        SimVal::Logic(b) => bits.push(*b),
                        SimVal::LogicVec { bits: sub, .. } => bits.extend_from_slice(sub),
                        _ => {}
                    }
                }
                let (l, d) = type_sym
                    .and_then(|ts| self.design.array_index_types.get(&ts).copied())
                    .and_then(|its| self.design.scalar_type_ranges.get(&its).cloned())
                    .map(|(rfidx, r)| {
                        let (il, id, _) = self.eval_range_bounds(rfidx, &r, locals, depth + 1);
                        (il, id)
                    })
                    .unwrap_or((0, Dir::To));
                let right = match d {
                    Dir::To => l + (bits.len() as i64) - 1,
                    Dir::Downto => l - (bits.len() as i64) + 1,
                };
                val = SimVal::LogicVec {
                    bits,
                    left: l,
                    dir: d,
                    right,
                    signed: s_flag,
                };
            } else if let SimVal::LogicVec { ref mut signed, .. } = val {
                *signed = s_flag;
            }
        }
        if let Some(tsym) = type_sym {
            if let Some(rfields) = self.design.record_type_fields.get(&tsym).cloned() {
                match val {
                    SimVal::Array { elems, .. } => {
                        let fields = rfields
                            .iter()
                            .enumerate()
                            .map(|(i, &(fnm, ftm))| {
                                let v = elems
                                    .get(i)
                                    .cloned()
                                    .unwrap_or_else(|| self.default_val_for_type_mark(ftm));
                                (fnm, v)
                            })
                            .collect();
                        return SimVal::Record(fields);
                    }
                    SimVal::OthersVal(inner) => {
                        let fields = rfields
                            .iter()
                            .map(|&(fnm, _)| (fnm, (*inner).clone()))
                            .collect();
                        return SimVal::Record(fields);
                    }
                    SimVal::OthersLogic(l) => {
                        let fields = rfields
                            .iter()
                            .map(|&(fnm, _)| (fnm, SimVal::Logic(l)))
                            .collect();
                        return SimVal::Record(fields);
                    }
                    _ => {}
                }
            }
            if let SimVal::Str(ref s) = val {
                let tname = self.design.interner.resolve(tsym);
                if matches!(
                    tname,
                    "std_logic_vector"
                        | "std_ulogic_vector"
                        | "unsigned"
                        | "signed"
                        | "u_unsigned"
                        | "u_signed"
                        | "unresolved_unsigned"
                        | "unresolved_signed"
                        | "bit_vector"
                ) {
                    let is_signed = matches!(tname, "signed" | "u_signed" | "unresolved_signed");
                    if let Some(lv) = SimVal::from_bin_str(s, is_signed) {
                        return lv;
                    }
                }
            }
            if let Some((efidx, erange, is_signed)) = self.design.array_elem_vec.get(&tsym).cloned() {
                let (el, edir, er) = self.eval_range_bounds(efidx, &erange, locals, depth + 1);
                if let SimVal::Array {
                    mut elems,
                    left,
                    dir,
                    right,
                } = val
                {
                    for item in &mut elems {
                        if let SimVal::Str(s) = item
                            && let Some(SimVal::LogicVec { bits, .. }) =
                                SimVal::from_bin_str(s, is_signed)
                            {
                                *item = SimVal::LogicVec {
                                    bits,
                                    left: el,
                                    dir: edir,
                                    right: er,
                                    signed: is_signed,
                                };
                            }
                    }
                    return SimVal::Array {
                        elems,
                        left,
                        dir,
                        right,
                    };
                }
            }
        }
        val
    }

    fn resolve_arch_shared_var_key(&self, sym: Symbol) -> Option<(InstId, Symbol)> {
        if self.state.arch_shared_vars.is_empty() {
            return None;
        }
        let mut cur = Some(self.inst_id);
        while let Some(iid) = cur {
            if self.state.arch_shared_vars.contains_key(&(iid, sym)) {
                return Some((iid, sym));
            }
            cur = self.design.instance(iid).parent;
        }
        None
    }

    fn eval_name(&self, sym: Symbol, locals: &HashMap<Symbol, SimVal>) -> SimVal {
        if let Some(v) = locals.get(&sym) {
            if let SimVal::SignalRef(sid) = v {
                let sig = self.design.signal(*sid);
                return decode_signal_with_interner(
                    sig,
                    self.state.sig_bytes(self.design, *sid),
                    &self.design.interner,
                );
            }
            if let SimVal::SignalElemRef(sid, idx) = v {
                let sig = self.design.signal(*sid);
                let full = decode_signal_with_interner(
                    sig,
                    self.state.sig_bytes(self.design, *sid),
                    &self.design.interner,
                );
                return eval_index(full, *idx);
            }
            if let SimVal::SignalSubRef(sid, off, layout) = v {
                return self.decode_sig_sub(*sid, *off, layout);
            }
            return v.clone();
        }
        if let Some(key) = self.resolve_arch_shared_var_key(sym)
            && let Some(v) = self.state.arch_shared_vars.get(&key)
        {
            return v.clone();
        }
        if let Some(&oid) = self.state.protected.shared_vars.get(&sym) {
            return SimVal::Protected(oid);
        }
        if let Some(sid) = self.design.resolve_signal(self.inst_id, sym) {
            let sig = self.design.signal(sid);
            return decode_signal_with_interner(
                sig,
                self.state.sig_bytes(self.design, sid),
                &self.design.interner,
            );
        }
        if let Some(&m) = self.design.physical_units.get(&sym) {
            // Unit names are physical values even if the const env still has an Int.
            return SimVal::TimeFs(m);
        }
        if let Some(cv) = self.design.resolve_const(self.inst_id, sym) {
            // Integer/enum/etc. stay on the thin const_to_simval path. Only typeless
            // string/bit-string actuals may need the formal vector range (issue72).
            if matches!(cv, ConstVal::Str(_) | ConstVal::Bits(_)) {
                return self.const_to_simval_named(sym, cv);
            }
            return const_to_simval(cv);
        }
        if let Some((idx, raw)) = self.design.resolve_enum(self.inst_id, sym) {
            return SimVal::Enum(*idx, raw.clone());
        }
        match self.design.interner.resolve(sym) {
            "true" => SimVal::Bool(true),
            "false" => SimVal::Bool(false),
            "math_cbase_1" => {
                let re = self.design.interner.lookup_vhdl("re").unwrap_or(sym);
                let im = self.design.interner.lookup_vhdl("im").unwrap_or(sym);
                SimVal::Record(vec![(re, SimVal::Real(1.0)), (im, SimVal::Real(0.0))])
            }
            "math_cbase_j" => {
                let re = self.design.interner.lookup_vhdl("re").unwrap_or(sym);
                let im = self.design.interner.lookup_vhdl("im").unwrap_or(sym);
                SimVal::Record(vec![(re, SimVal::Real(0.0)), (im, SimVal::Real(1.0))])
            }
            "math_czero" => {
                let re = self.design.interner.lookup_vhdl("re").unwrap_or(sym);
                let im = self.design.interner.lookup_vhdl("im").unwrap_or(sym);
                SimVal::Record(vec![(re, SimVal::Real(0.0)), (im, SimVal::Real(0.0))])
            }
            "now" => SimVal::TimeFs(self.state.now_fs as i64),
            "fs" => SimVal::TimeFs(1),
            "ps" => SimVal::TimeFs(1_000),
            "ns" => SimVal::TimeFs(1_000_000),
            "us" => SimVal::TimeFs(1_000_000_000),
            "ms" => SimVal::TimeFs(1_000_000_000_000),
            "sec" => SimVal::TimeFs(1_000_000_000_000_000),
            "min" => SimVal::TimeFs(60_000_000_000_000_000),
            "hr" => SimVal::TimeFs(3_600_000_000_000_000_000),
            "note" => SimVal::Enum(0, "note".to_owned()),
            "warning" => SimVal::Enum(1, "warning".to_owned()),
            "error" => SimVal::Enum(2, "error".to_owned()),
            "failure" => SimVal::Enum(3, "failure".to_owned()),
            "read_mode" => SimVal::Enum(0, "read_mode".to_owned()),
            "write_mode" => SimVal::Enum(1, "write_mode".to_owned()),
            "append_mode" => SimVal::Enum(2, "append_mode".to_owned()),
            "open_ok" => SimVal::Enum(0, "open_ok".to_owned()),
            "status_error" => SimVal::Enum(1, "status_error".to_owned()),
            "name_error" => SimVal::Enum(2, "name_error".to_owned()),
            "mode_error" => SimVal::Enum(3, "mode_error".to_owned()),
            "f_expect_count" => SimVal::Int(self.state.probe.expect_fifo.len() as i64),
            "f_glob_count" => SimVal::Int(self.state.probe.glob_results.len() as i64),
            // IEEE 1076.2 `ieee.math_real` constants
            "math_e" => SimVal::Real(std::f64::consts::E),
            "math_1_over_e" => SimVal::Real(1.0 / std::f64::consts::E),
            "math_pi" => SimVal::Real(std::f64::consts::PI),
            "math_2_pi" => SimVal::Real(std::f64::consts::TAU),
            "math_1_over_pi" => SimVal::Real(std::f64::consts::FRAC_1_PI),
            "math_pi_over_2" => SimVal::Real(std::f64::consts::FRAC_PI_2),
            "math_pi_over_4" => SimVal::Real(std::f64::consts::FRAC_PI_4),
            "math_sqrt_2" => SimVal::Real(std::f64::consts::SQRT_2),
            "math_1_over_sqrt_2" => SimVal::Real(std::f64::consts::FRAC_1_SQRT_2),
            "math_log_of_2" => SimVal::Real(std::f64::consts::LN_2),
            "math_log_of_10" => SimVal::Real(std::f64::consts::LN_10),
            // Native `tbf_abi_v1` zero-arg intrinsics
            "tbf_abi_version" => SimVal::Int(crate::tbf::TBF_ABI_VERSION as i64),
            "tbf_abi_caps" => SimVal::Int(crate::tbf::TBF_ABI_CAPS_ALL as i64),
            "tbf_abi_wall_ns" => SimVal::Int(crate::tbf::monotonic_wall_ns()),
            "tbf_hal_caps" => SimVal::Int((crate::tbf::TBF_ABI_CAPS_ALL & 0x7FFF_FFFF) as i64),
            // CHARACTER control literals (IEEE 1076 §16.3): `nul`, `lf`, `del`, `c128`, ...
            // if-let match guards are not in rustc 1.94 (official flN toolchain).
            n => {
                if let Some(code) = crate::value::control_char_code(n) {
                    SimVal::Str(char::from_u32(code).unwrap_or('\0').to_string())
                } else {
                    SimVal::Null
                }
            }
        }
    }

    fn eval_aggregate(
        &mut self,
        file_idx: usize,
        elems: &[AggElem],
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> SimVal {
        if elems.len() == 1 && elems[0].choices.iter().any(|c| matches!(c, Choice::Others)) {
            let v = self.eval_expr_in(file_idx, elems[0].value, locals, depth + 1);
            return match v {
                SimVal::Logic(l) => SimVal::OthersLogic(l),
                other => SimVal::OthersVal(Box::new(other)),
            };
        }
        // Single range-choice aggregate, e.g. `(cmd'range => ' ')` or `(0 to 7 => '0')`!
        // Note: HIR lowers `cmd'range` in a choice list as `Choice::Expr(Expr::Attr { attr: range })`.
        if elems.len() == 1 && elems[0].choices.len() == 1 {
            let range_opt: Option<RangeHir> = match &elems[0].choices[0] {
                Choice::Range(r) => Some(r.clone()),
                Choice::Expr(ce) => {
                    if let Expr::Attr { attr, .. } = self.design.hir_files[file_idx].expr(*ce).kind
                    {
                        let an = self.design.interner.resolve(attr);
                        if an == "range" || an == "reverse_range" {
                            Some(RangeHir::Attr {
                                expr: *ce,
                                span: forkline_base::Span::DUMMY,
                            })
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some(ref r) = range_opt {
                let (left, dir, right) = self.eval_range_bounds(file_idx, r, locals, depth + 1);
                let len = match dir {
                    Dir::To => (right - left + 1).max(0) as usize,
                    Dir::Downto => (left - right + 1).max(0) as usize,
                };
                let v = self.eval_expr_in(file_idx, elems[0].value, locals, depth + 1);
                if len > 0 {
                    return match v {
                        SimVal::Str(s) => SimVal::Str(s.repeat(len)),
                        SimVal::Logic(l) => SimVal::LogicVec {
                            bits: SmallBits::filled(l, len),
                            left,
                            dir,
                            right,
                            signed: false,
                        },
                        other => SimVal::Array {
                            elems: vec![other; len],
                            left,
                            dir,
                            right,
                        },
                    };
                }
                return match v {
                    SimVal::Str(_) => SimVal::Str(String::new()),
                    SimVal::Logic(l) => SimVal::OthersLogic(l),
                    other => SimVal::OthersVal(Box::new(other)),
                };
            }
        }
        // Named record aggregate `(field_a => val_a, field_b => val_b)`!
        // Note: a record field name can legally shadow a local variable/parameter of the same name
        // (e.g. `sel => sel` in Wishbone BFMs), so check that all choices are identifier names and
        // at least one choice is not an integer constant/local (arrays cannot mix field names & indices).
        let is_named_record = !elems.is_empty()
            && elems.iter().all(|el| {
                el.choices.len() == 1
                    && matches!(
                        el.choices[0],
                        Choice::Expr(ce)
                            if matches!(self.design.hir_files[file_idx].expr(ce).kind, Expr::Name(_))
                    )
            })
            && elems.iter().any(|el| {
                matches!(
                    el.choices[0],
                    Choice::Expr(ce)
                        if matches!(
                            self.design.hir_files[file_idx].expr(ce).kind,
                            Expr::Name(sym)
                                if !matches!(locals.get(&sym), Some(SimVal::Int(_)))
                                    && !matches!(
                                        self.design.resolve_const(self.inst_id, sym),
                                        Some(ConstVal::Int(_))
                                    )
                                    && !self.design.pkg_consts.contains_key(&sym)
                                    && self.design.resolve_enum(self.inst_id, sym).is_none()
                                    && !self.design.pkg_enums.contains_key(&sym)
                        )
                )
            });
        if is_named_record {
            let mut fields = Vec::with_capacity(elems.len());
            for el in elems {
                if let Choice::Expr(ce) = el.choices[0]
                    && let Expr::Name(sym) = self.design.hir_files[file_idx].expr(ce).kind {
                        let v = self.eval_expr_in(file_idx, el.value, locals, depth + 1);
                        fields.push((sym, v));
                    }
            }
            return SimVal::Record(fields);
        }
        // Indexed / range / multi-choice / `others` logic vector aggregate,
        // e.g. `(7 downto 4 => '1', 0 | 2 => '1', others => '0')`!
        let has_index_choices = elems.iter().any(|el| !el.choices.is_empty());
        if has_index_choices {
            let mut entries: Vec<(i64, Logic9)> = Vec::new();
            let mut others_bit: Option<Logic9> = None;
            let mut all_logic_choices = true;
            let mut min_idx = i64::MAX;
            let mut max_idx = i64::MIN;
            for el in elems {
                let v = self.eval_expr_in(file_idx, el.value, locals, depth + 1);
                let bit = match v {
                    SimVal::Logic(l) => l,
                    _ => {
                        all_logic_choices = false;
                        break;
                    }
                };
                if el.choices.is_empty() {
                    all_logic_choices = false;
                    break;
                }
                for ch in &el.choices {
                    match ch {
                        Choice::Others => {
                            others_bit = Some(bit);
                        }
                        Choice::Range(r) => {
                            let (l, dir, hi) = self.eval_range_bounds(file_idx, r, locals, depth + 1);
                            let (lo, hi) = if dir == Dir::To { (l, hi) } else { (hi, l) };
                            if lo <= hi && (hi - lo) <= 4096 {
                                min_idx = min_idx.min(lo);
                                max_idx = max_idx.max(hi);
                                for idx in lo..=hi {
                                    entries.push((idx, bit));
                                }
                            }
                        }
                        Choice::Expr(ce) => {
                            if let Some(idx) = self
                                .eval_expr_in(file_idx, *ce, locals, depth + 1)
                                .to_int()
                            {
                                min_idx = min_idx.min(idx);
                                max_idx = max_idx.max(idx);
                                entries.push((idx, bit));
                            } else {
                                all_logic_choices = false;
                                break;
                            }
                        }
                    }
                }
                if !all_logic_choices {
                    break;
                }
            }
            if all_logic_choices && min_idx <= max_idx {
                let lo = if others_bit.is_some() {
                    min_idx.min(0)
                } else {
                    min_idx
                };
                let hi = max_idx;
                let len = (hi - lo + 1) as usize;
                let mut bits = SmallBits::filled(others_bit.unwrap_or(Logic9::Zero), len);
                for (idx, b) in entries {
                    let pos = (hi - idx) as usize;
                    if pos < len {
                        bits[pos] = b;
                    }
                }
                return SimVal::LogicVec {
                    bits,
                    left: hi,
                    dir: Dir::Downto,
                    right: lo,
                    signed: false,
                };
            }
            // Non-`others` integer index/range choices for general arrays, e.g. `(1 => 6, 2 to 3 => 5)` or `(5 => 6)`.
            let has_others = elems
                .iter()
                .any(|el| el.choices.iter().any(|c| matches!(c, Choice::Others)));
            if !has_others {
                let mut arr_entries: Vec<(i64, SimVal)> = Vec::new();
                let mut amin = i64::MAX;
                let amax_mut = &mut i64::MIN.clone();
                let mut ok_arr = true;
                for el in elems {
                    if el.choices.is_empty() {
                        ok_arr = false;
                        break;
                    }
                    let v = self.eval_expr_in(file_idx, el.value, locals, depth + 1);
                    for ch in &el.choices {
                        match ch {
                            Choice::Range(r) => {
                                let (l, dir, hi) =
                                    self.eval_range_bounds(file_idx, r, locals, depth + 1);
                                let (lo, hi) = if dir == Dir::To { (l, hi) } else { (hi, l) };
                                if lo <= hi && (hi - lo) <= 4096 {
                                    amin = amin.min(lo);
                                    *amax_mut = (*amax_mut).max(hi);
                                    for idx in lo..=hi {
                                        arr_entries.push((idx, v.clone()));
                                    }
                                } else {
                                    ok_arr = false;
                                    break;
                                }
                            }
                            Choice::Expr(ce) => {
                                if let Some(idx) = self
                                    .eval_expr_in(file_idx, *ce, locals, depth + 1)
                                    .to_int()
                                {
                                    amin = amin.min(idx);
                                    *amax_mut = (*amax_mut).max(idx);
                                    arr_entries.push((idx, v.clone()));
                                } else {
                                    ok_arr = false;
                                    break;
                                }
                            }
                            Choice::Others => {
                                ok_arr = false;
                                break;
                            }
                        }
                    }
                    if !ok_arr {
                        break;
                    }
                }
                let amax = *amax_mut;
                if ok_arr && amin <= amax && (amax - amin) <= 4096 {
                    let len = (amax - amin + 1) as usize;
                    if arr_entries.len() == len {
                        let mut out = vec![SimVal::Null; len];
                        for (idx, v) in arr_entries {
                            let pos = (idx - amin) as usize;
                            if pos < len {
                                out[pos] = v;
                            }
                        }
                        if out.iter().all(|x| *x != SimVal::Null) {
                            if self.report_named_array_elem_len_mismatch(
                                file_idx, elems, &out, amin,
                            ) {
                                return SimVal::Null;
                            }
                            return SimVal::Array {
                                elems: out,
                                left: amin,
                                dir: Dir::To,
                                right: amax,
                            };
                        }
                    }
                }
            }
        }
        let mut bits = SmallBits::new();
        let mut arr = Vec::with_capacity(elems.len());
        let mut all_logic = !elems.is_empty();
        for el in elems {
            let v = self.eval_expr_in(file_idx, el.value, locals, depth + 1);
            match &v {
                SimVal::Logic(l) => bits.push(*l),
                _ => {
                    all_logic = false;
                }
            }
            arr.push(v);
        }
        if all_logic {
            SimVal::logic_vec(bits, false)
        } else {
            let right = arr.len() as i64 - 1;
            SimVal::Array {
                elems: arr,
                left: 0,
                dir: Dir::To,
                right,
            }
        }
    }

    fn nvc_process_path(&self) -> String {
        let name = &self.design.process(self.proc_id).name;
        let n = name.trim_start_matches('.').replace('.', ":");
        format!(":{n}")
    }

    fn nvc_sig_ident(info: &forkline_elab::SignalInfo) -> String {
        let s = if info.display_name.is_empty() {
            info.path.rsplit('.').next().unwrap_or("?")
        } else {
            info.display_name.as_str()
        };
        s.to_ascii_uppercase()
    }

    /// IEEE 1076 §16.2: `S'driving` is true iff the current process has a connected
    /// driver for every scalar subelement of `S`. It is an error if the process has
    /// no driver for `S` at all.
    fn eval_driving(&mut self, sid: SigId) -> SimVal {
        match self.driver_membership(sid) {
            None => {
                self.report_no_driver(sid);
                SimVal::Null
            }
            Some(is_whole) => {
                if !is_whole {
                    return SimVal::Bool(false);
                }
                if let Some(buf) = self.this_driver_buf(sid) {
                    // Empty buffer: disconnected by a null transaction (§14.7.3.2).
                    // A connected driver's contribution may contain 0xFF bytes (e.g.
                    // INTEGER'left as i64), so do not treat UNDRIVEN_DRV_BYTE as a
                    // disconnect of a whole-object driver.
                    SimVal::Bool(!buf.is_empty())
                } else {
                    // Planned driver, no contribution buffer yet: connected with the default.
                    SimVal::Bool(true)
                }
            }
        }
    }

    /// IEEE 1076 §16.2: `S'driving_value` is this process's contribution, not the
    /// resolved effective value. Error if the process has no driver for `S`.
    fn eval_driving_value(&mut self, sid: SigId) -> SimVal {
        if self.driver_membership(sid).is_none() {
            self.report_no_driver(sid);
            return SimVal::Null;
        }
        let sig = self.design.signal(sid);
        let bytes = if let Some(buf) = self.this_driver_buf(sid) {
            buf
        } else {
            self.state.sig_bytes(self.design, sid).to_vec()
        };
        decode_signal_with_interner(sig, &bytes, &self.design.interner)
    }

    fn driver_membership(&self, sid: SigId) -> Option<bool> {
        let i = sid.0 as usize;
        self.state
            .all_drivers
            .get(i)
            .and_then(|v| v.iter().find(|(p, _)| *p == self.proc_id.0).map(|(_, w)| *w))
    }

    fn this_driver_buf(&self, sid: SigId) -> Option<Vec<u8>> {
        let drvs = self.state.multi_drivers.get(&sid)?;
        drvs.iter()
            .find(|(p, _)| *p == self.proc_id.0)
            .map(|(_, b)| b.as_slice().to_vec())
    }

    #[cold]
    #[inline(never)]
    fn report_no_driver(&mut self, sid: SigId) {
        let proc = self.nvc_process_path();
        let sig = Self::nvc_sig_ident(self.design.signal(sid));
        self.state.report_runtime_error(format!(
            "process {proc} does not contain a driver for {sig}"
        ));
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_attr(
        &mut self,
        file_idx: usize,
        whole: ExprId,
        prefix: ExprId,
        attr: Symbol,
        arg: Option<ExprId>,
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> SimVal {
        let aname = self.design.interner.resolve(attr);
        // IEEE 1076 §16.2.3: `S'TRANSACTION` reads its implicit toggling BIT signal.
        if !self.design.transaction_signals.is_empty()
            && aname.eq_ignore_ascii_case("transaction")
            && let Some(tsig) = self.transaction_sig_of(file_idx, prefix, locals)
        {
            let info = self.design.signal(tsig);
            return decode_signal_with_interner(
                info,
                self.state.sig_bytes(self.design, tsig),
                &self.design.interner,
            );
        }
        // The HIR lowerer uses this placeholder when an attribute token was not interned.
        // Never stub it as a predefined attr; that hid gna issue273 (`av'subtype'left`).
        if aname == "<attr>" {
            self.state.report_runtime_error(
                "internal error: unresolved attribute name `<attr>` reached eval",
            );
            return SimVal::Null;
        }
        // Unwrap `T'base'attr`, `obj'subtype'attr`, and `A'element'attr` prefixes.
        // 'base tracks is_base (e.g. `natural'base` -> `integer`).
        // 'subtype is transparent: `av'subtype'left` is `av'left`.
        // 'element (IEEE 1076-2008 §16.2) is the element subtype of an array
        // prefix, so `A'element'length` is the length of one element, not of A.
        let mut prefix = prefix;
        let mut is_base = false;
        let mut element_depth: usize = 0;
        while let Expr::Attr {
            prefix: inner,
            attr: inner_attr,
            arg: None,
        } = self.design.hir_files[file_idx].expr(prefix).kind
        {
            match self.design.interner.resolve(inner_attr) {
                "base" => {
                    is_base = true;
                    prefix = inner;
                }
                "subtype" => prefix = inner,
                "element" => {
                    element_depth += 1;
                    prefix = inner;
                }
                _ => break,
            }
        }
        if matches!(aname, "path_name" | "instance_name" | "simple_name") {
            return self.eval_hier_name_attr(file_idx, prefix, aname);
        }
        let prefix_sym_opt = match self.design.hir_files[file_idx].expr(prefix).kind {
            Expr::Name(s) => Some(s),
            Expr::Selected { field: s, .. } => Some(s),
            // Character-literal prefixes (`'1''attr`) are keyed by the quoted token text.
            Expr::CharLit(c) => self.design.interner.lookup_vhdl(&format!("'{c}'")),
            _ => None,
        };
        let prefix_tname = prefix_sym_opt
            .map(|s| self.design.interner.resolve(s))
            .unwrap_or("");

        if aname == "image"
            && let Some(ae) = arg {
                let v = self.eval_expr_in(file_idx, ae, locals, depth + 1);
                if self.state.stopped {
                    return SimVal::Null;
                }
                let is_char_type = prefix_tname.eq_ignore_ascii_case("character");
                let img = match v {
                    // Per IEEE 1076-2008 §16.2:
                    // - enumeration character literals include surrounding single quotes (`"'1'"`)
                    // - identifier enumeration literals are lowercase (unless extended `\...\`)
                    // - `boolean'image` is `"true"` / `"false"`
                    // - `character'image(c)` is `"'c'"`
                    SimVal::Logic(l) => format!("'{}'", l.to_char()),
                    SimVal::Bool(b) => {
                        if b {
                            "true".to_owned()
                        } else {
                            "false".to_owned()
                        }
                    }
                    SimVal::Enum(_, name) => {
                        if name.starts_with('\'') || name.starts_with('\\') {
                            name
                        } else {
                            name.to_ascii_lowercase()
                        }
                    }
                    // A CHARACTER position (e.g. `'left` of a character-indexed array).
                    SimVal::Int(n) if is_char_type => char_pos_image(n),
                    // A position of an enumeration type (e.g. `'left` of an enum-indexed array).
                    // Written without a match `if let` guard so rustc 1.94.1 accepts it.
                    SimVal::Int(n) => {
                        if let Some(vars) = prefix_sym_opt.and_then(|s| self.design.enum_type_variants.get(&s)) {
                            if let Some(v) = usize::try_from(n).ok().and_then(|i| vars.get(i)) {
                                if v.starts_with('\'') || v.starts_with('\\') {
                                    v.clone()
                                } else {
                                    v.to_ascii_lowercase()
                                }
                            } else {
                                SimVal::Int(n).to_bit_string()
                            }
                        } else {
                            SimVal::Int(n).to_bit_string()
                        }
                    }
                    SimVal::Str(s)
                        if s.chars().count() == 1
                            && s.chars().next().is_some_and(|c| (c as u32) < 32 || (127..160).contains(&(c as u32))) =>
                    {
                        char_pos_image(s.chars().next().map_or(0, |c| c as i64))
                    }
                    SimVal::Str(s) => {
                        if is_char_type {
                            if s.len() >= 2 && s.starts_with('\'') && s.ends_with('\'') {
                                s
                            } else {
                                format!("'{s}'")
                            }
                        } else if s.chars().count() == 1
                            && !(s.starts_with('\'') && s.ends_with('\''))
                        {
                            format!("'{s}'")
                        } else {
                            s
                        }
                    }
                    other => other.to_bit_string(),
                };
                return SimVal::Str(img);
            }

        // Resolve scalar integer / subtype bounds for `prefix` when applicable
        let scalar_int_bounds: Option<(i64, i64, Dir)> = if let Some(sym) = prefix_sym_opt {
            if !is_base {
                if let Some((tb_fidx, range)) = self.design.scalar_type_ranges.get(&sym).cloned() {
                    let (l, dir, r) = self.eval_range_bounds(tb_fidx, &range, locals, depth + 1);
                    Some((l.min(r), l.max(r), dir))
                } else if prefix_tname.eq_ignore_ascii_case("integer") {
                    Some((i32::MIN as i64, i32::MAX as i64, Dir::To))
                } else if prefix_tname.eq_ignore_ascii_case("natural") {
                    Some((0, i32::MAX as i64, Dir::To))
                } else if prefix_tname.eq_ignore_ascii_case("positive") {
                    Some((1, i32::MAX as i64, Dir::To))
                } else {
                    None
                }
            } else if prefix_tname.eq_ignore_ascii_case("integer")
                || prefix_tname.eq_ignore_ascii_case("natural")
                || prefix_tname.eq_ignore_ascii_case("positive")
                || self.design.scalar_type_ranges.contains_key(&sym)
            {
                Some((i32::MIN as i64, i32::MAX as i64, Dir::To))
            } else {
                None
            }
        } else {
            None
        };

        if aname == "pos"
            && let Some(ae) = arg
        {
            let v = self.eval_expr_in(file_idx, ae, locals, depth + 1);
            if self.state.stopped {
                return SimVal::Null;
            }
            let byte = match v {
                SimVal::Str(s) => s.chars().next().unwrap_or('\0') as u32 as i64,
                SimVal::Logic(l) => {
                    if prefix_tname.eq_ignore_ascii_case("std_logic")
                        || prefix_tname.eq_ignore_ascii_case("std_ulogic")
                    {
                        l as u8 as i64
                    } else if prefix_tname.eq_ignore_ascii_case("bit") {
                        i64::from(matches!(l, Logic9::One | Logic9::H))
                    } else {
                        l.to_char() as i64
                    }
                }
                SimVal::Bool(b) => i64::from(b),
                SimVal::Enum(idx, _) => idx as i64,
                SimVal::Int(n) => n,
                SimVal::TimeFs(t) => t,
                _ => 0,
            };
            return SimVal::Int(byte);
        }

        if aname == "val"
            && let Some(ae) = arg {
                let n = self
                    .eval_expr_in(file_idx, ae, locals, depth + 1)
                    .to_int()
                    .unwrap_or(0);
                if self.state.stopped {
                    return SimVal::Null;
                }
                if let Some(sym) = prefix_sym_opt {
                    let tname = prefix_tname;
                    if tname.eq_ignore_ascii_case("character") {
                        if !(0..=255).contains(&n) && self.state.strict_runtime {
                            let span = self.design.hir_files[file_idx].expr(whole).span;
                            self.state.report_runtime_error_at(character_val_range_msg(n), span);
                            return SimVal::Null;
                        }
                        return SimVal::Str((n.clamp(0, 255) as u8 as char).to_string());
                    }
                    if tname.eq_ignore_ascii_case("boolean") {
                        if !(0..=1).contains(&n) && self.state.strict_runtime {
                            self.state.report_runtime_error(format!(
                                "{tname}'val({n}) out of range 0..1"
                            ));
                            return SimVal::Null;
                        }
                        return SimVal::Bool(n != 0);
                    }
                    if tname.eq_ignore_ascii_case("bit") {
                        if !(0..=1).contains(&n) && self.state.strict_runtime {
                            self.state.report_runtime_error(format!(
                                "{tname}'val({n}) out of range 0..1"
                            ));
                            return SimVal::Null;
                        }
                        return SimVal::Logic(if n != 0 { Logic9::One } else { Logic9::Zero });
                    }
                    if tname.eq_ignore_ascii_case("std_logic")
                        || tname.eq_ignore_ascii_case("std_ulogic")
                    {
                        if !(0..=8).contains(&n) && self.state.strict_runtime {
                            self.state.report_runtime_error(format!(
                                "{tname}'val({n}) out of range 0..8"
                            ));
                            return SimVal::Null;
                        }
                        return SimVal::Logic(Logic9::from_byte(n.clamp(0, 8) as u8));
                    }
                    if let Some(variants) = self.design.enum_type_variants.get(&sym) {
                        if n < 0 || (n as usize) >= variants.len() {
                            if self.state.strict_runtime {
                                self.state.report_runtime_error(format!(
                                    "{tname}'val({n}) out of range 0..{}",
                                    variants.len().saturating_sub(1)
                                ));
                                return SimVal::Null;
                            }
                            let clamped =
                                n.clamp(0, variants.len().saturating_sub(1) as i64) as usize;
                            let raw = variants
                                .get(clamped)
                                .cloned()
                                .unwrap_or_else(|| clamped.to_string());
                            return SimVal::Enum(clamped, raw);
                        }
                        let idx = n as usize;
                        return SimVal::Enum(idx, variants[idx].clone());
                    }
                    if let Some((lo, hi, _)) = scalar_int_bounds {
                        if (n < lo || n > hi) && self.state.strict_runtime {
                            self.state.report_runtime_error(format!(
                                "{tname}'val({n}) out of range {lo}..{hi}"
                            ));
                            return SimVal::Null;
                        }
                        return SimVal::Int(n);
                    }
                }
                if !(0..=255).contains(&n) && self.state.strict_runtime {
                    self.state
                        .report_runtime_error(format!("'val({n}) out of range 0..255"));
                    return SimVal::Null;
                }
                return SimVal::Str((n.clamp(0, 255) as u8 as char).to_string());
            }
        if matches!(aname, "succ" | "pred" | "leftof" | "rightof")
            && let Some(ae) = arg {
                let v = self.eval_expr_in(file_idx, ae, locals, depth + 1);
                if self.state.stopped {
                    return SimVal::Null;
                }
                let type_dir = scalar_int_bounds.map(|(_, _, d)| d).unwrap_or(Dir::To);
                let delta: i64 = match aname {
                    "succ" => 1,
                    "pred" => -1,
                    "leftof" => {
                        if type_dir == Dir::Downto {
                            1
                        } else {
                            -1
                        }
                    }
                    "rightof" => {
                        if type_dir == Dir::Downto {
                            -1
                        } else {
                            1
                        }
                    }
                    _ => 0,
                };
                let enum_variants = prefix_sym_opt.and_then(|s| self.design.enum_type_variants.get(&s));
                let tname = if prefix_tname.is_empty() {
                    "scalar"
                } else {
                    prefix_tname
                };
                if prefix_tname.eq_ignore_ascii_case("character") {
                    let cur_byte = match &v {
                        SimVal::Str(s) => s.chars().next().unwrap_or('\0') as u32 as i64,
                        SimVal::Logic(l) => l.to_char() as i64,
                        _ => v.to_int().unwrap_or(0),
                    };
                    let next = cur_byte + delta;
                    if !(0..=255).contains(&next) && self.state.strict_runtime {
                        self.state.report_runtime_error(format!(
                            "{tname}'{aname} out of range 0..255"
                        ));
                        return SimVal::Null;
                    }
                    let ch = next.clamp(0, 255) as u8 as char;
                    return SimVal::Str(ch.to_string());
                }
                return match v {
                    SimVal::Enum(idx, _) => {
                        let next = idx as i64 + delta;
                        if let Some(vs) = enum_variants {
                            if next < 0 || (next as usize) >= vs.len() {
                                if self.state.strict_runtime {
                                    self.state.report_runtime_error(format!(
                                        "{tname}'{aname} out of range 0..{}",
                                        vs.len().saturating_sub(1)
                                    ));
                                    return SimVal::Null;
                                }
                                let clamped =
                                    next.clamp(0, vs.len().saturating_sub(1) as i64) as usize;
                                let raw = vs
                                    .get(clamped)
                                    .cloned()
                                    .unwrap_or_else(|| clamped.to_string());
                                return SimVal::Enum(clamped, raw);
                            }
                            let ui = next as usize;
                            SimVal::Enum(ui, vs[ui].clone())
                        } else {
                            if next < 0 && self.state.strict_runtime {
                                self.state.report_runtime_error(format!(
                                    "{tname}'{aname} underflow below 0"
                                ));
                                return SimVal::Null;
                            }
                            let ui = next.max(0) as usize;
                            SimVal::Enum(ui, ui.to_string())
                        }
                    }
                    SimVal::Int(n) => {
                        let (lo, hi, _) =
                            scalar_int_bounds.unwrap_or((i32::MIN as i64, i32::MAX as i64, Dir::To));
                        let Some(next) = n.checked_add(delta) else {
                            if self.state.strict_runtime {
                                self.state.report_runtime_error(format!(
                                    "{tname}'{aname}({n}) integer overflow"
                                ));
                                return SimVal::Null;
                            }
                            return SimVal::Int(n.saturating_add(delta));
                        };
                        if (next < lo || next > hi) && self.state.strict_runtime {
                            self.state.report_runtime_error(format!(
                                "{tname}'{aname}({n}) = {next} out of range {lo}..{hi}"
                            ));
                            return SimVal::Null;
                        }
                        SimVal::Int(next)
                    }
                    SimVal::Bool(b) => {
                        let next = i64::from(b) + delta;
                        if !(0..=1).contains(&next) && self.state.strict_runtime {
                            self.state.report_runtime_error(format!(
                                "{tname}'{aname}({b}) out of range false..true"
                            ));
                            return SimVal::Null;
                        }
                        SimVal::Bool(next != 0)
                    }
                    SimVal::Logic(l) => {
                        if prefix_tname.eq_ignore_ascii_case("bit") {
                            let cur = i64::from(matches!(l, Logic9::One | Logic9::H));
                            let next = cur + delta;
                            if !(0..=1).contains(&next) && self.state.strict_runtime {
                                self.state.report_runtime_error(format!(
                                    "{tname}'{aname} out of range '0'..'1'"
                                ));
                                return SimVal::Null;
                            }
                            SimVal::Logic(if next != 0 { Logic9::One } else { Logic9::Zero })
                        } else {
                            let cur = l as u8 as i64;
                            let next = cur + delta;
                            if !(0..=8).contains(&next) && self.state.strict_runtime {
                                self.state.report_runtime_error(format!(
                                    "{tname}'{aname} out of range 'U'..'-'"
                                ));
                                return SimVal::Null;
                            }
                            SimVal::Logic(Logic9::from_byte(next.clamp(0, 8) as u8))
                        }
                    }
                    SimVal::Str(s) if s.len() == 1 => {
                        let next = s.as_bytes()[0] as i64 + delta;
                        if !(0..=255).contains(&next) && self.state.strict_runtime {
                            self.state.report_runtime_error(format!(
                                "{tname}'{aname} out of range 0..255"
                            ));
                            return SimVal::Null;
                        }
                        let ch = next.clamp(0, 255) as u8 as char;
                        SimVal::Str(ch.to_string())
                    }
                    SimVal::TimeFs(t) => SimVal::TimeFs(t.saturating_add(delta)),
                    other => other,
                };
            }
        if aname == "value"
            && let Some(ae) = arg {
                let s = self
                    .eval_expr_in(file_idx, ae, locals, depth + 1)
                    .to_bit_string();
                if self.state.stopped {
                    return SimVal::Null;
                }
                let trimmed = s.trim();
                if let Some(sym) = prefix_sym_opt {
                    let tname = prefix_tname;
                    if matches!(tname, "integer" | "natural" | "positive") {
                        let clean = trimmed.replace('_', "");
                        return match clean.parse::<i64>() {
                            Ok(n) => {
                                let (lo, hi) = match tname {
                                    "natural" => (0, i32::MAX as i64),
                                    "positive" => (1, i32::MAX as i64),
                                    _ => (i32::MIN as i64, i32::MAX as i64),
                                };
                                if self.state.strict_runtime && (n < lo || n > hi) {
                                    self.value_attr_range_error_cold(n, tname, lo, hi, Some(sym));
                                    return SimVal::Null;
                                }
                                SimVal::Int(n)
                            }
                            Err(_) if tname == "integer" => {
                                value_attr_invalid_integer(&mut *self.state, trimmed)
                            }
                            Err(_) => value_attr_parse_error(&mut *self.state, tname, trimmed),
                        };
                    }
                    if tname.eq_ignore_ascii_case("real") {
                        let clean = trimmed.replace('_', "");
                        return match clean.parse::<f64>() {
                            Ok(r) => SimVal::Real(r),
                            Err(_) => value_attr_parse_error(&mut *self.state, tname, trimmed),
                        };
                    }
                    if tname.eq_ignore_ascii_case("boolean") {
                        return SimVal::Bool(trimmed.eq_ignore_ascii_case("true"));
                    }
                    if matches!(tname, "std_logic" | "std_ulogic") {
                        let ch = trimmed.trim_matches('\'').chars().next().unwrap_or('U');
                        return SimVal::Logic(Logic9::from_char(ch).unwrap_or(Logic9::U));
                    }
                    if let Some(variants) = self.design.enum_type_variants.get(&sym)
                        && let Some((idx, raw)) = variants
                            .iter()
                            .enumerate()
                            .find(|(_, v)| v.eq_ignore_ascii_case(trimmed))
                        {
                            return SimVal::Enum(idx, raw.clone());
                        }
                }
                let clean = trimmed.replace('_', "");
                if let Ok(n) = clean.parse::<i64>() {
                    if self.state.strict_runtime {
                        if let Some((lo, hi, _)) = scalar_int_bounds {
                            if n < lo || n > hi {
                                self.value_attr_range_error_cold(
                                    n, prefix_tname, lo, hi, prefix_sym_opt,
                                );
                                return SimVal::Null;
                            }
                        }
                    }
                    return SimVal::Int(n);
                }
            }
        if aname == "pos"
            && let Some(ae) = arg {
                let v = self.eval_expr_in(file_idx, ae, locals, depth + 1);
                if self.state.stopped {
                    return SimVal::Null;
                }
                let byte = match v {
                    SimVal::Str(s) => s.chars().next().unwrap_or('\0') as u32 as i64,
                    SimVal::Logic(l) => {
                        if matches!(
                            prefix_tname.to_ascii_lowercase().as_str(),
                            "std_logic" | "std_ulogic"
                        ) {
                            l as u8 as i64
                        } else if prefix_tname.eq_ignore_ascii_case("bit") {
                            i64::from(matches!(l, Logic9::One | Logic9::H))
                        } else {
                            l.to_char() as i64
                        }
                    }
                    SimVal::Bool(b) => i64::from(b),
                    SimVal::Enum(idx, _) => idx as i64,
                    SimVal::Int(n) => n,
                    SimVal::TimeFs(t) => t,
                    _ => 0,
                };
                return SimVal::Int(byte);
            }
        if let Expr::Name(sym) = self.design.hir_files[file_idx].expr(prefix).kind {
            let sname = self.design.interner.resolve(sym);
            match (sname, aname) {
                ("integer", "high" | "right")
                | ("natural", "high" | "right")
                | ("positive", "high" | "right") => {
                    return SimVal::Int(i32::MAX as i64);
                }
                ("integer", "low" | "left") => return SimVal::Int(i32::MIN as i64),
                ("natural", "low" | "left") => return SimVal::Int(0),
                ("positive", "low" | "left") => return SimVal::Int(1),
                ("integer" | "natural" | "positive" | "time" | "boolean" | "bit" | "character" | "real", "ascending") => {
                    return SimVal::Bool(true);
                }
                ("real", "left" | "low") => return SimVal::Real(-1.797_693_134_862_315_7e308),
                ("real", "right" | "high") => return SimVal::Real(1.797_693_134_862_315_7e308),
                ("boolean", "left" | "low") => return SimVal::Bool(false),
                ("boolean", "right" | "high") => return SimVal::Bool(true),
                ("bit", "left" | "low") => return SimVal::Logic(Logic9::Zero),
                ("bit", "right" | "high") => return SimVal::Logic(Logic9::One),
                ("character", "left" | "low") => return SimVal::Str("\0".to_owned()),
                ("character", "right" | "high") => {
                    return SimVal::Str((255u8 as char).to_string());
                }
                ("time" | "t_ps", "high" | "right") => return SimVal::TimeFs(i64::MAX),
                ("time" | "t_ps", "low" | "left") => return SimVal::TimeFs(i64::MIN / 2),
                ("integer" | "natural" | "positive", "succ" | "rightof") => {
                    if let Some(ae) = arg {
                        let v = self.eval_expr_in(file_idx, ae, locals, depth + 1).to_int().unwrap_or(0);
                        return SimVal::Int(v.saturating_add(1));
                    }
                }
                ("integer" | "natural" | "positive", "pred" | "leftof") => {
                    if let Some(ae) = arg {
                        let v = self.eval_expr_in(file_idx, ae, locals, depth + 1).to_int().unwrap_or(0);
                        return SimVal::Int(v.saturating_sub(1));
                    }
                }
                _ => {}
            }
            if !locals.contains_key(&sym) && self.design.resolve_signal(self.inst_id, sym).is_none()
                && let Some((tb_fidx, range)) = self
                    .design
                    .array_type_bounds
                    .get(&sym)
                    .or_else(|| self.design.scalar_type_ranges.get(&sym))
                    .cloned()
                {
                    if let RangeHir::Bounds {
                        lhs: rl_e,
                        dir: rdir,
                        rhs: rr_e,
                        ..
                    } = &range
                    {
                        let lv = self.eval_expr_in(tb_fidx, *rl_e, locals, depth + 1);
                        let rv = self.eval_expr_in(tb_fidx, *rr_e, locals, depth + 1);
                        if matches!(lv, SimVal::Real(_)) || matches!(rv, SimVal::Real(_)) {
                            let fl = simval_to_f64(&lv);
                            let fr = simval_to_f64(&rv);
                            match aname {
                                "left" => return SimVal::Real(fl),
                                "right" => return SimVal::Real(fr),
                                "high" => return SimVal::Real(fl.max(fr)),
                                "low" => return SimVal::Real(fl.min(fr)),
                                "ascending" => return SimVal::Bool(*rdir == Dir::To),
                                _ => {}
                            }
                        }
                        if let (SimVal::Enum(li, _), SimVal::Enum(ri, _)) = (&lv, &rv) {
                            match aname {
                                "left" => return lv,
                                "right" => return rv,
                                "high" => return if li >= ri { lv } else { rv },
                                "low" => return if li <= ri { lv } else { rv },
                                "ascending" => return SimVal::Bool(*rdir == Dir::To),
                                _ => {}
                            }
                        }
                    }
                    let (l, dir, r) = self.eval_range_bounds(tb_fidx, &range, locals, depth + 1);
                    let len = if dir == Dir::Downto {
                        (l - r + 1).max(0)
                    } else {
                        (r - l + 1).max(0)
                    };
                    match aname {
                        "length" => return SimVal::Int(len),
                        "left" => return SimVal::Int(l),
                        "right" => return SimVal::Int(r),
                        "high" => return SimVal::Int(l.max(r)),
                        "low" => return SimVal::Int(l.min(r)),
                        "ascending" => return SimVal::Bool(dir == Dir::To),
                        "succ" => {
                            if let Some(ae) = arg {
                                let v = self.eval_expr_in(file_idx, ae, locals, depth + 1).to_int().unwrap_or(0);
                                return SimVal::Int(v + 1);
                            }
                        }
                        "pred" => {
                            if let Some(ae) = arg {
                                let v = self.eval_expr_in(file_idx, ae, locals, depth + 1).to_int().unwrap_or(0);
                                return SimVal::Int(v - 1);
                            }
                        }
                        "leftof" => {
                            if let Some(ae) = arg {
                                let v = self.eval_expr_in(file_idx, ae, locals, depth + 1).to_int().unwrap_or(0);
                                return SimVal::Int(if dir == Dir::Downto { v + 1 } else { v - 1 });
                            }
                        }
                        "rightof" => {
                            if let Some(ae) = arg {
                                let v = self.eval_expr_in(file_idx, ae, locals, depth + 1).to_int().unwrap_or(0);
                                return SimVal::Int(if dir == Dir::Downto { v - 1 } else { v + 1 });
                            }
                        }
                        _ => {}
                    }
                }
            if !locals.contains_key(&sym)
                && self.design.resolve_signal(self.inst_id, sym).is_none()
                && let Some(variants) = self.resolve_enum_type_variants(sym)
                && !variants.is_empty()
            {
                match aname {
                    "left" | "low" => return SimVal::Enum(0, variants[0].clone()),
                    "right" | "high" => {
                        let last = variants.len() - 1;
                        return SimVal::Enum(last, variants[last].clone());
                    }
                    "ascending" => return SimVal::Bool(true),
                    _ => {}
                }
            }
            if let Some(sid) = self
                .expr_to_sig_in(file_idx, prefix, locals)
                .or_else(|| self.design.resolve_signal(self.inst_id, sym))
            {
                match aname {
                    "event" => return SimVal::Bool(self.state.has_event(sid)),
                    "active" => return SimVal::Bool(self.state.is_active(sid)),
                    "stable" | "quiet" => {
                        let t = match arg {
                            Some(ae) => self
                                .eval_expr_in(file_idx, ae, locals, depth + 1)
                                .to_int()
                                .unwrap_or(0),
                            None => 0,
                        };
                        return SimVal::Bool(self.attr_stable_quiet(sid, aname == "stable", t));
                    }
                    "last_event" => {
                        let t = self.state.last_event_fs[sid.0 as usize];
                        return SimVal::TimeFs(if t == u64::MAX {
                            i64::MAX
                        } else {
                            self.state.now_fs.saturating_sub(t) as i64
                        });
                    }
                    "last_active" => {
                        let t = self.state.last_active_fs[sid.0 as usize];
                        return SimVal::TimeFs(if t == u64::MAX {
                            i64::MAX
                        } else {
                            self.state.now_fs.saturating_sub(t) as i64
                        });
                    }
                    "last_value" => {
                        let sig = self.design.signal(sid);
                        let lv = decode_signal_with_interner(
                            sig,
                            self.state.prev_sig_bytes(self.design, sid),
                            &self.design.interner,
                        );
                        if let Some(ae) = arg {
                            let idx = self
                                .eval_expr_in(file_idx, ae, locals, depth + 1)
                                .to_int()
                                .unwrap_or(0);
                            if self.state.stopped {
                                return SimVal::Null;
                            }
                            return eval_index(lv, idx);
                        }
                        return lv;
                    }
                    "driving" => return self.eval_driving(sid),
                    "driving_value" => return self.eval_driving_value(sid),
                    _ => {}
                }
            }
        }
        if let Some(kind) = ImplicitAttrKind::from_name(aname)
            && kind != ImplicitAttrKind::Transaction
            && let Some(dst) = self.lookup_implicit_attr_dest(file_idx, prefix, kind, arg, locals, depth)
        {
            let sig = self.design.signal(dst);
            return decode_signal_with_interner(
                sig,
                self.state.sig_bytes(self.design, dst),
                &self.design.interner,
            );
        }
        if matches!(aname, "event" | "active" | "stable" | "quiet" | "last_event" | "last_active")
        {
            let whole = self.expr_to_sig_in(file_idx, prefix, locals).map(|sid| (sid, None));
            let sub = whole.or_else(|| {
                let saved = self.file_idx;
                self.file_idx = file_idx;
                let r = self
                    .resolve_sig_subtarget(prefix, &SimVal::Null, locals)
                    .map(|(sid, off, lay, _)| (sid, Some((off, lay))));
                self.file_idx = saved;
                r
            });
            if let Some((sid, field)) = sub {
            if let Some((off, layout)) = field
                && aname == "event"
            {
                let sz = layout.byte_size().max(1);
                return SimVal::Bool(self.state.has_event_slice(sid, off, sz));
            }
            match aname {
                "event" => return SimVal::Bool(self.state.has_event(sid)),
                "active" => return SimVal::Bool(self.state.is_active(sid)),
                // IEEE 1076 §16.2.4: S'STABLE(T) / S'QUIET(T), T defaults to 0 ns: no
                // event (resp. no transaction) in the current cycle and none in the last T.
                "stable" | "quiet" => {
                    let t = match arg.map(|ae| self.eval_expr_in(file_idx, ae, locals, depth + 1)) {
                        Some(SimVal::TimeFs(t)) => t.max(0) as u64,
                        _ => 0,
                    };
                    let (now_hit, last) = if aname == "stable" {
                        (self.state.has_event(sid), self.state.last_event_fs[sid.0 as usize])
                    } else {
                        (self.state.is_active(sid), self.state.last_active_fs[sid.0 as usize])
                    };
                    let quiet_for_t =
                        last == u64::MAX || self.state.now_fs.saturating_sub(last) >= t;
                    return SimVal::Bool(!now_hit && (t == 0 || quiet_for_t));
                }
                "last_event" => {
                    let t = self.state.last_event_fs[sid.0 as usize];
                    return SimVal::TimeFs(if t == u64::MAX {
                        i64::MAX
                    } else {
                        self.state.now_fs.saturating_sub(t) as i64
                    });
                }
                "last_active" => {
                    let t = self.state.last_active_fs[sid.0 as usize];
                    return SimVal::TimeFs(if t == u64::MAX {
                        i64::MAX
                    } else {
                        self.state.now_fs.saturating_sub(t) as i64
                    });
                }
                _ => {}
            }
            }
        }
        // Zero-clone fast path for `'length`/`'left`/`'right`/`'high`/`'low`/`'ascending` on local variables.
        // Skip when `A'element` was unwrapped: the attr applies to the element subtype, not A.
        if element_depth == 0
            && matches!(
            aname,
            "length" | "left" | "right" | "high" | "low" | "ascending"
        ) && let Expr::Name(sym) = self.design.hir_files[file_idx].expr(prefix).kind
            && locals.get(&sym).is_some_and(|v| {
                !matches!(
                    v,
                    SimVal::SignalRef(_)
                        | SimVal::SignalElemRef(_, _) | SimVal::SignalSubRef(..)
                        | SimVal::SubprogSigAlias(..)
                )
            })
        {
            let dim = if let Some(ae) = arg {
                self.eval_expr_in(file_idx, ae, locals, depth + 1)
                    .to_int()
                    .unwrap_or(1)
            } else {
                1
            };
            if let Some(lv) = locals.get(&sym) {
                let mut pv_ref: &SimVal = match lv {
                    SimVal::Access(id) => self.state.heap.get(*id).unwrap_or(&SimVal::Null),
                    other => other,
                };
                if dim >= 2 {
                    for _ in 1..dim {
                        if let SimVal::Array { elems, .. } = pv_ref
                            && let Some(first) = elems.first()
                        {
                            pv_ref = first;
                        } else {
                            break;
                        }
                    }
                }
                match (aname, pv_ref) {
                    ("length", SimVal::LogicVec { bits, .. }) => return SimVal::Int(bits.len() as i64),
                    ("length", SimVal::Array { elems, .. }) => return SimVal::Int(elems.len() as i64),
                    ("length", SimVal::Str(s) | SimVal::Line(s)) => return SimVal::Int(s.len() as i64),
                    ("left", SimVal::LogicVec { left, .. }) => return SimVal::Int(*left),
                    ("left", SimVal::Array { left, .. }) => return SimVal::Int(*left),
                    ("left", SimVal::Str(_) | SimVal::Line(_)) => return SimVal::Int(1),
                    ("right", SimVal::LogicVec { right, .. }) => return SimVal::Int(*right),
                    ("right", SimVal::Array { right, .. }) => return SimVal::Int(*right),
                    ("right", SimVal::Str(s) | SimVal::Line(s)) => return SimVal::Int(s.len() as i64),
                    ("high", SimVal::LogicVec { left, right, .. }) => return SimVal::Int((*left).max(*right)),
                    ("high", SimVal::Array { left, right, .. }) => return SimVal::Int((*left).max(*right)),
                    ("high", SimVal::Str(s) | SimVal::Line(s)) => return SimVal::Int(s.len() as i64),
                    ("low", SimVal::LogicVec { left, right, .. }) => return SimVal::Int((*left).min(*right)),
                    ("low", SimVal::Array { left, right, .. }) => return SimVal::Int((*left).min(*right)),
                    ("low", SimVal::Str(_) | SimVal::Line(_)) => return SimVal::Int(1),
                    ("ascending", SimVal::LogicVec { dir, .. }) => return SimVal::Bool(*dir == Dir::To),
                    ("ascending", SimVal::Array { dir, .. }) => return SimVal::Bool(*dir == Dir::To),
                    ("ascending", SimVal::Str(_) | SimVal::Line(_)) => return SimVal::Bool(true),
                    _ => {}
                }
            }
        }
        // Range attrs of `A(I)` use the element (or remaining-dimension) subtype,
        // which does not depend on I. Do not evaluate the index: NVC issue539
        // writes `v2(5)'left` on an array whose index range is 0 to 3.
        if element_depth == 0
            && matches!(
                aname,
                "length" | "left" | "right" | "high" | "low" | "ascending"
            )
            && let Expr::IndexedOrCall { prefix: arr, ref args } =
                self.design.hir_files[file_idx].expr(prefix).kind
            && args.len() == 1
            && args[0].formal.is_none()
            && let Expr::Name(sym) = self.design.hir_files[file_idx].expr(arr).kind
            && let Some(lv) = locals.get(&sym)
            && !matches!(
                lv,
                SimVal::SignalRef(_)
                    | SimVal::SignalElemRef(_, _)
                    | SimVal::SignalSubRef(..)
                    | SimVal::SubprogSigAlias(..)
            )
        {
            let pv_ref: &SimVal = match lv {
                SimVal::Access(id) => self.state.heap.get(*id).unwrap_or(&SimVal::Null),
                other => other,
            };
            let elem = match pv_ref {
                SimVal::Array { elems, .. } if !elems.is_empty() => elems.first(),
                _ => None,
            };
            if let Some(elem) = elem {
                match (aname, elem) {
                    ("length", SimVal::LogicVec { bits, .. }) => {
                        return SimVal::Int(bits.len() as i64)
                    }
                    ("length", SimVal::Array { elems, .. }) => {
                        return SimVal::Int(elems.len() as i64)
                    }
                    ("length", SimVal::Str(s) | SimVal::Line(s)) => {
                        return SimVal::Int(s.len() as i64)
                    }
                    ("left", SimVal::LogicVec { left, .. }) => return SimVal::Int(*left),
                    ("left", SimVal::Array { left, .. }) => return SimVal::Int(*left),
                    ("left", SimVal::Str(_) | SimVal::Line(_)) => return SimVal::Int(1),
                    ("right", SimVal::LogicVec { right, .. }) => return SimVal::Int(*right),
                    ("right", SimVal::Array { right, .. }) => return SimVal::Int(*right),
                    ("right", SimVal::Str(s) | SimVal::Line(s)) => {
                        return SimVal::Int(s.len() as i64)
                    }
                    ("high", SimVal::LogicVec { left, right, .. }) => {
                        return SimVal::Int((*left).max(*right))
                    }
                    ("high", SimVal::Array { left, right, .. }) => {
                        return SimVal::Int((*left).max(*right))
                    }
                    ("high", SimVal::Str(s) | SimVal::Line(s)) => {
                        return SimVal::Int(s.len() as i64)
                    }
                    ("low", SimVal::LogicVec { left, right, .. }) => {
                        return SimVal::Int((*left).min(*right))
                    }
                    ("low", SimVal::Array { left, right, .. }) => {
                        return SimVal::Int((*left).min(*right))
                    }
                    ("low", SimVal::Str(_) | SimVal::Line(_)) => return SimVal::Int(1),
                    ("ascending", SimVal::LogicVec { dir, .. }) => {
                        return SimVal::Bool(*dir == Dir::To)
                    }
                    ("ascending", SimVal::Array { dir, .. }) => {
                        return SimVal::Bool(*dir == Dir::To)
                    }
                    ("ascending", SimVal::Str(_) | SimVal::Line(_)) => return SimVal::Bool(true),
                    _ => {}
                }
            }
        }
        let raw_pv = self.eval_expr_in(file_idx, prefix, locals, depth + 1);
        let mut pv = match raw_pv {
            SimVal::Access(id) => self.state.heap.get(id).cloned().unwrap_or(SimVal::Null),
            other => other,
        };
        if let Some(ae) = arg
            && matches!(
                aname,
                "length" | "left" | "right" | "high" | "low" | "ascending"
            )
        {
            let dim = self
                .eval_expr_in(file_idx, ae, locals, depth + 1)
                .to_int()
                .unwrap_or(1);
            if dim >= 2 {
                for _ in 1..dim {
                    if let SimVal::Array { ref mut elems, .. } = pv
                        && !elems.is_empty()
                    {
                        pv = elems.swap_remove(0);
                    } else {
                        break;
                    }
                }
            }
        }
        if element_depth > 0 {
            let rank = self.array_index_rank_of_prefix(file_idx, prefix, locals);
            let peels = rank.saturating_mul(element_depth);
            pv = self.peel_array_element(pv, peels);
        }
        match (aname, pv) {
            ("length", SimVal::LogicVec { bits, .. }) => SimVal::Int(bits.len() as i64),
            ("length", SimVal::Array { elems, .. }) => SimVal::Int(elems.len() as i64),
            ("length", SimVal::Str(s) | SimVal::Line(s)) => SimVal::Int(s.len() as i64),
            ("left", SimVal::LogicVec { left, .. }) => SimVal::Int(left),
            ("left", SimVal::Array { left, .. }) => SimVal::Int(left),
            ("left", SimVal::Str(_) | SimVal::Line(_)) => SimVal::Int(1),
            ("right", SimVal::LogicVec { right, .. }) => SimVal::Int(right),
            ("right", SimVal::Array { right, .. }) => SimVal::Int(right),
            ("right", SimVal::Str(s) | SimVal::Line(s)) => SimVal::Int(s.len() as i64),
            ("high", SimVal::LogicVec { left, right, .. }) => SimVal::Int(left.max(right)),
            ("high", SimVal::Array { left, right, .. }) => SimVal::Int(left.max(right)),
            ("high", SimVal::Str(s) | SimVal::Line(s)) => SimVal::Int(s.len() as i64),
            ("low", SimVal::LogicVec { left, right, .. }) => SimVal::Int(left.min(right)),
            ("low", SimVal::Array { left, right, .. }) => SimVal::Int(left.min(right)),
            ("low", SimVal::Str(_) | SimVal::Line(_)) => SimVal::Int(1),
            ("ascending", SimVal::LogicVec { dir, .. }) => SimVal::Bool(dir == Dir::To),
            ("ascending", SimVal::Array { dir, .. }) => SimVal::Bool(dir == Dir::To),
            ("ascending", SimVal::Str(_) | SimVal::Line(_)) => SimVal::Bool(true),
            _ => {
                if let Some(psym) = prefix_sym_opt {
                    let base = self.user_attr_base_sym(file_idx, psym);
                    // IEEE 1076 entity_name_list: a specific name wins, then `others`, then `all`.
                    // No prefix symbol means no lookup — a bare attr-only fallback re-breaks issue1427.
                    let mut hit = self.design.attr_specs.get(&(base, attr)).copied();
                    if hit.is_none()
                        && let Some(oth) = self.design.interner.lookup_vhdl("others")
                    {
                        hit = self.design.attr_specs.get(&(oth, attr)).copied();
                    }
                    if hit.is_none()
                        && let Some(all) = self.design.interner.lookup_vhdl("all")
                    {
                        hit = self.design.attr_specs.get(&(all, attr)).copied();
                    }
                    if let Some((afidx, aexpr)) = hit {
                        // The value expression is written in the unit that declared the
                        // spec (`MIN_DELAY` on entity `entity_attr`), not in the caller
                        // (`work.entity_attr'DELAY` inside issue197). Same-unit specs
                        // whose prefix is not an entity keep the caller's locals.
                        if let Some(mut decl_locals) = self.entity_decl_const_locals(base) {
                            return self.eval_expr_in(afidx, aexpr, &mut decl_locals, depth + 1);
                        }
                        return self.eval_expr_in(afidx, aexpr, locals, depth + 1);
                    }
                }
                if is_predefined_attribute(aname) {
                    // Not yet evaluated for this prefix; keep the historical stub
                    // so unimplemented predefined attrs do not become legal losses.
                    SimVal::Int(0)
                } else {
                    self.state.report_runtime_error(format!(
                        "unknown attribute `{aname}`"
                    ));
                    SimVal::Null
                }
            }
        }
    }


    /// Index rank of an array prefix: 2 when the named type has a second index
    /// dimension (`array_type_dim2`), otherwise 1. Used so `A'element` on a 2-D
    /// array of vectors skips both index dimensions and lands on the element.
    fn array_index_rank_of_prefix(
        &self,
        file_idx: usize,
        prefix: ExprId,
        locals: &HashMap<Symbol, SimVal>,
    ) -> usize {
        let mut names: Vec<Symbol> = Vec::new();
        match self.design.hir_files[file_idx].expr(prefix).kind {
            Expr::Name(sym) => {
                names.push(sym);
                if let Some(sid) = self
                    .expr_to_sig_in(file_idx, prefix, locals)
                    .or_else(|| self.design.resolve_signal(self.inst_id, sym))
                    && let Some(ref tn) = self.design.signal(sid).type_name
                    && let Some(ts) = self.design.interner.lookup_vhdl(tn)
                {
                    names.push(ts);
                }
                if let Some(t) = self.type_mark_of_const(file_idx, sym) {
                    names.push(t);
                }
                names.extend(self.type_marks_of_named_object(file_idx, sym));
            }
            _ => {
                if let Some(t) = self.type_mark_of_prefix(file_idx, prefix, locals) {
                    names.push(t);
                }
            }
        }
        for &n in &names {
            if let Some(&d) = self.design.array_ndims.get(&n) {
                return d.max(1) as usize;
            }
            if self.design.array_type_dim2.contains_key(&n) {
                return 2;
            }
        }
        1
    }

    /// Type marks of every variable, signal, constant, or subprogram formal
    /// named `sym` in this file. Returns all matches so a later `array_ndims`
    /// lookup can skip a same-named formal of a different overload
    /// (NVC issue862: `print(x : in string)` vs `print(..., x : in bv_2d)`).
    #[cold]
    #[inline(never)]
    fn type_marks_of_named_object(&self, file_idx: usize, sym: Symbol) -> Vec<Symbol> {
        fn from_ind(st: &SubtypeInd) -> Option<Symbol> {
            st.type_mark.last().copied()
        }
        fn in_ifaces(ifaces: &[InterfaceDecl], sym: Symbol, out: &mut Vec<Symbol>) {
            for p in ifaces {
                if p.names.contains(&sym)
                    && let Some(t) = from_ind(&p.subtype)
                {
                    out.push(t);
                }
            }
        }
        fn in_decls(decls: &[Decl], sym: Symbol, out: &mut Vec<Symbol>) {
            for d in decls {
                match d {
                    Decl::Variable { names, subtype, .. }
                    | Decl::Constant { names, subtype, .. }
                    | Decl::Signal { names, subtype, .. }
                    | Decl::File { names, subtype, .. } => {
                        if names.contains(&sym)
                            && let Some(t) = from_ind(subtype)
                        {
                            out.push(t);
                        }
                    }
                    Decl::Subprogram {
                        generics,
                        params,
                        decls: inner,
                        ..
                    } => {
                        in_ifaces(generics, sym, out);
                        in_ifaces(params, sym, out);
                        in_decls(inner, sym, out);
                    }
                    Decl::Package(p) => {
                        in_ifaces(&p.generics, sym, out);
                        in_decls(&p.decls, sym, out);
                    }
                    _ => {}
                }
            }
        }

        let mut out = Vec::new();
        let Some(hir) = self.design.hir_files.get(file_idx) else {
            return out;
        };
        for u in &hir.units {
            match &u.unit {
                UnitKind::Entity(e) => {
                    in_ifaces(&e.generics, sym, &mut out);
                    in_ifaces(&e.ports, sym, &mut out);
                    in_decls(&e.decls, sym, &mut out);
                }
                UnitKind::Arch(a) => in_decls(&a.decls, sym, &mut out),
                UnitKind::Package(p) => {
                    in_ifaces(&p.generics, sym, &mut out);
                    in_decls(&p.decls, sym, &mut out);
                }
                UnitKind::PackageBody(p) => in_decls(&p.decls, sym, &mut out),
                _ => {}
            }
        }
        out
    }

    fn peel_array_element(&self, mut pv: SimVal, peels: usize) -> SimVal {
        for _ in 0..peels {
            pv = match pv {
                SimVal::Array { elems, .. } if !elems.is_empty() => {
                    elems.into_iter().next().unwrap()
                }
                other => return other,
            };
        }
        pv
    }

    /// IEEE 1076-2008 §16.2 `'path_name` / `'instance_name` / `'simple_name`.
    /// Never falls back to `Int(0)`.
    fn eval_hier_name_attr(&mut self, file_idx: usize, prefix: ExprId, aname: &str) -> SimVal {
        let Some(text) = self.hier_name_of_prefix(file_idx, prefix, aname) else {
            let shown = match &self.design.hir_files[file_idx].expr(prefix).kind {
                Expr::Name(s) => self.design.interner.resolve(*s).to_owned(),
                _ => "<expr>".to_owned(),
            };
            self.state.report_runtime_error(format!(
                "cannot evaluate `{shown}'{aname}`"
            ));
            return SimVal::Null;
        };
        SimVal::Str(text)
    }

    /// Follow signal/object aliases to the base name for user attribute specs.
    /// `'simple_name` / `'path_name` / `'instance_name` do not use this.
    fn user_attr_base_sym(&self, _file_idx: usize, mut sym: Symbol) -> Symbol {
        for _ in 0..16 {
            if let Some((afidx, aexpr, _, _)) = self.design.resolve_alias(self.inst_id, sym) {
                let next = match &self.design.hir_files[afidx].expr(aexpr).kind {
                    Expr::Name(s) => Some(*s),
                    Expr::Selected { field: s, .. } => Some(*s),
                    _ => None,
                };
                if let Some(next) = next
                    && next != sym
                {
                    sym = next;
                    continue;
                }
            }
            if let Some(&next) = self.design.pkg_aliases.get(&sym)
                && next != sym
            {
                sym = next;
                continue;
            }
            break;
        }
        sym
    }

    /// Constants of the elaborated entity named `entity_sym`.
    /// User-attribute values such as `attribute DELAY of entity_attr : entity is MIN_DELAY`
    /// name objects declared on that entity. The caller's locals and instance cannot see them.
    fn entity_decl_const_locals(&self, entity_sym: Symbol) -> Option<HashMap<Symbol, SimVal>> {
        let ename = self.design.interner.resolve(entity_sym);
        let inst = self.design.instances.iter().find(|inst| {
            !inst.is_generate_scope && inst.entity_name.eq_ignore_ascii_case(ename)
        })?;
        if inst.local_consts.is_empty() && inst.local_const_exprs.is_empty() {
            return None;
        }
        let mut locals = HashMap::default();
        for (&sym, cv) in &inst.local_consts {
            locals.insert(sym, const_to_simval(cv));
        }
        for (&sym, &(fidx, expr, _, _)) in &inst.local_const_exprs {
            if locals.contains_key(&sym) {
                continue;
            }
            if let Expr::IntLit(n) = self.design.hir_files[fidx].expr(expr).kind {
                locals.insert(sym, SimVal::Int(n));
            }
        }
        Some(locals)
    }

    /// Declaring instance of an object alias, walking generate parents the same way as `resolve_alias`.
    fn alias_decl_inst(&self, mut inst: InstId, sym: Symbol) -> Option<InstId> {
        loop {
            if self.design.aliases.contains_key(&(inst, sym)) {
                return Some(inst);
            }
            let cur = self.design.instance(inst);
            if !cur.is_generate_scope {
                return None;
            }
            inst = cur.parent?;
        }
    }

    fn hier_name_of_prefix(&self, file_idx: usize, prefix: ExprId, aname: &str) -> Option<String> {
        let mut prefix = prefix;
        while let Expr::Paren(inner) = &self.design.hir_files[file_idx].expr(prefix).kind {
            prefix = *inner;
        }
        let expr = &self.design.hir_files[file_idx].expr(prefix).kind;
        let sym = match expr {
            Expr::Name(s) => *s,
            Expr::Selected { field: s, .. } => *s,
            _ => return None,
        };
        // Name attributes use the alias name (issue1427); user attributes follow aliases separately.
        if let Some(decl_inst) = self.alias_decl_inst(self.inst_id, sym) {
            let simple = self.design.interner.resolve(sym).to_ascii_lowercase();
            if aname == "simple_name" {
                return Some(simple);
            }
            return Some(self.lrm_object_path(
                decl_inst,
                aname == "instance_name",
                &simple,
                false,
            ));
        }
        if self.design.pkg_aliases.contains_key(&sym) {
            return self.hier_name_of_symbol(file_idx, sym, aname);
        }
        self.hier_name_of_symbol(file_idx, sym, aname)
    }

    fn last_path_component(path: &str) -> &str {
        path.rsplit(['.', ':']).find(|s| !s.is_empty()).unwrap_or(path)
    }

    fn label_matches(component: &str, simple: &str) -> bool {
        let c = component.to_ascii_lowercase();
        let s = simple.to_ascii_lowercase();
        c == s || c.starts_with(&format!("{s}("))
    }

    fn nearest_entity_inst(&self, mut id: InstId) -> InstId {
        loop {
            let inst = &self.design.instances[id.0 as usize];
            if !inst.is_generate_scope {
                return id;
            }
            let Some(p) = inst.parent else {
                return id;
            };
            id = p;
        }
    }

    fn inst_chain_root_to_leaf(&self, inst_id: InstId) -> Vec<InstId> {
        let mut chain = Vec::new();
        let mut id = Some(inst_id);
        while let Some(cur) = id {
            chain.push(cur);
            id = self.design.instances[cur.0 as usize].parent;
        }
        chain.reverse();
        chain
    }

    /// LRM path (`instance == false`) or instance_name (`true`) of a region, with trailing `:`.
    fn lrm_region_path(&self, inst_id: InstId, instance: bool) -> String {
        let chain = self.inst_chain_root_to_leaf(inst_id);
        let mut parts: Vec<String> = Vec::new();
        for (i, iid) in chain.iter().copied().enumerate() {
            let inst = &self.design.instances[iid.0 as usize];
            let label = Self::last_path_component(&inst.path).to_ascii_lowercase();
            let ent = inst.entity_name.to_ascii_lowercase();
            let arch = inst.arch_name.as_deref().map(|a| a.to_ascii_lowercase());
            if inst.is_generate_scope {
                parts.push(label);
                continue;
            }
            if instance {
                if i == 0 {
                    if let Some(a) = arch {
                        parts.push(format!("{ent}({a})"));
                    } else {
                        parts.push(ent);
                    }
                } else if let Some(a) = arch {
                    parts.push(format!("{label}@{ent}({a})"));
                } else {
                    parts.push(format!("{label}@{ent}"));
                }
            } else if i == 0 {
                parts.push(ent);
            } else {
                parts.push(label);
            }
        }
        let mut s = String::from(":");
        for p in &parts {
            s.push_str(p);
            s.push(':');
        }
        s
    }

    fn lrm_object_path(&self, inst_id: InstId, instance: bool, simple: &str, trailing: bool) -> String {
        let mut r = self.lrm_region_path(inst_id, instance);
        r.push_str(&simple.to_ascii_lowercase());
        if trailing {
            r.push(':');
        }
        r
    }

    fn package_name_hier(&self, simple: &str) -> Option<String> {
        for fhir in &self.design.hir_files {
            for du in &fhir.units {
                if let forkline_hir::UnitKind::Package(p) = &du.unit {
                    let n = self.design.interner.resolve(p.name);
                    if n.eq_ignore_ascii_case(simple) {
                        return Some(format!(":work:{}:", simple.to_ascii_lowercase()));
                    }
                }
            }
        }
        None
    }

    fn package_signal_hier(&self, sym: Symbol) -> Option<String> {
        let simple = self.design.interner.resolve(sym).to_ascii_lowercase();
        for ((_scope, psym), map) in &self.design.inst_pkg_signals {
            if map.contains_key(&sym) {
                let pkg = self.design.interner.resolve(*psym).to_ascii_lowercase();
                return Some(format!(":work:{pkg}:{simple}"));
            }
        }
        if self.design.pkg_signals.contains_key(&sym) {
            for fhir in &self.design.hir_files {
                for du in &fhir.units {
                    if let forkline_hir::UnitKind::Package(p) = &du.unit {
                        for d in &p.decls {
                            if let forkline_hir::Decl::Signal { names, .. } = d
                                && names.contains(&sym)
                            {
                                let pkg = self.design.interner.resolve(p.name).to_ascii_lowercase();
                                return Some(format!(":work:{pkg}:{simple}"));
                            }
                        }
                    }
                }
            }
        }
        None
    }

    fn hier_name_of_symbol(&self, file_idx: usize, sym: Symbol, aname: &str) -> Option<String> {
        let simple = self.design.interner.resolve(sym).to_ascii_lowercase();
        if aname == "simple_name" {
            return Some(simple);
        }
        let instance = aname == "instance_name";
        if let Some(path) = self.hier_name_of_sub_object(sym, &simple, instance) {
            return Some(path);
        }
        if let Some(path) = self.hier_name_of_process_local(sym, &simple, instance) {
            return Some(path);
        }
        if let Some(path) = self.package_signal_hier(sym) {
            return Some(path);
        }
        if let Some(path) = self.package_name_hier(&simple) {
            return Some(path);
        }
        if let Some(path) = self.package_subprog_hier(file_idx, sym) {
            return Some(path);
        }
        // Package-body / package constants (`c'path_name` in issue321).
        if let Some(psym) = self
            .design
            .pkg_scoped_consts
            .keys()
            .find_map(|(p, n)| (*n == sym).then_some(*p))
        {
            let pkg = self.design.interner.resolve(psym).to_ascii_lowercase();
            return Some(format!(":work:{pkg}:{simple}"));
        }

        let here = self.inst_id;
        let ent_inst = self.nearest_entity_inst(here);
        let (ent_name, arch_name) = {
            let ent_obj = &self.design.instances[ent_inst.0 as usize];
            (ent_obj.entity_name.clone(), ent_obj.arch_name.clone())
        };
        if simple.eq_ignore_ascii_case(&ent_name)
            || arch_name.as_deref().is_some_and(|a| simple.eq_ignore_ascii_case(a))
        {
            return Some(self.lrm_region_path(ent_inst, instance));
        }

        // Block / generate labels on this scope or an ancestor (`b`, `gen_for(0)`).
        let mut walk = Some(here);
        while let Some(cur) = walk {
            let (hit, parent) = {
                let inst = &self.design.instances[cur.0 as usize];
                (
                    inst.is_generate_scope
                        && Self::label_matches(Self::last_path_component(&inst.path), &simple),
                    inst.parent,
                )
            };
            if hit {
                return Some(self.lrm_region_path(cur, instance));
            }
            walk = parent;
        }

        if let Some(sid) = self.design.resolve_signal(here, sym) {
            if let Some(path) = self.package_signal_hier(sym) {
                return Some(path);
            }
            let sig_inst = self.design.signals[sid.0 as usize].inst;
            return Some(self.lrm_object_path(sig_inst, instance, &simple, false));
        }

        let on_ent = {
            let ent_obj = &self.design.instances[ent_inst.0 as usize];
            ent_obj.local_consts.contains_key(&sym)
                || ent_obj.local_const_exprs.contains_key(&sym)
                || ent_obj.generics.keys().any(|k| k.eq_ignore_ascii_case(&simple))
        };
        if on_ent {
            return Some(self.lrm_object_path(ent_inst, instance, &simple, false));
        }
        if here != ent_inst {
            let on_here = {
                let h = &self.design.instances[here.0 as usize];
                h.is_generate_scope
                    && (h.local_consts.contains_key(&sym) || h.local_const_exprs.contains_key(&sym))
            };
            if on_here {
                return Some(self.lrm_object_path(here, instance, &simple, false));
            }
        }

        // Process labels. Skip elaborator auto-labels `p_<digits>`. Prefer a
        // process in this instance (a block process includes the block).
        let mut proc_inst: Option<InstId> = None;
        let mut proc_rank: u8 = 3;
        for p in &self.design.processes {
            let label = Self::last_path_component(&p.name);
            if Self::is_auto_proc_label(label) {
                continue;
            }
            if !label.eq_ignore_ascii_case(&simple) {
                continue;
            }
            let rank = if p.inst == here {
                0
            } else if p.inst == ent_inst {
                1
            } else {
                2
            };
            if rank < proc_rank {
                proc_rank = rank;
                proc_inst = Some(p.inst);
            }
        }
        if let Some(pinst) = proc_inst {
            return Some(self.lrm_object_path(pinst, instance, &simple, true));
        }

        // Direct children, then generate-ancestor children, then the entity's children.
        let mut scopes = vec![here];
        let mut id = here;
        loop {
            let parent = self.design.instances[id.0 as usize].parent;
            let Some(p) = parent else { break };
            if p == ent_inst {
                break;
            }
            if self.design.instances[p.0 as usize].is_generate_scope {
                scopes.push(p);
                id = p;
            } else {
                break;
            }
        }
        if ent_inst != here {
            scopes.push(ent_inst);
        }
        for scope in scopes {
            let children = self.design.instances[scope.0 as usize].children.clone();
            for cid in children {
                let hit = {
                    let child = &self.design.instances[cid.0 as usize];
                    Self::label_matches(Self::last_path_component(&child.path), &simple)
                        || (!child.is_generate_scope && child.entity_name.eq_ignore_ascii_case(&simple))
                };
                if hit {
                    return Some(self.lrm_region_path(cid, instance));
                }
            }
        }

        if self.instance_declares_component(&simple) {
            return Some(self.lrm_object_path(ent_inst, instance, &simple, true));
        }
        let fn_hit = {
            let ent_obj = &self.design.instances[ent_inst.0 as usize];
            ent_obj.local_funcs.contains_key(&sym)
                || ent_obj.local_funcs.keys().any(|s| {
                    self.design.interner.resolve(*s).eq_ignore_ascii_case(&simple)
                })
        };
        if fn_hit {
            return Some(self.lrm_object_path(ent_inst, instance, &simple, true));
        }
        None
    }

    fn instance_declares_component(&self, simple: &str) -> bool {
        let inst = &self.design.instances[self.inst_id.0 as usize];
        for hir in &self.design.hir_files {
            for unit in &hir.units {
                let decls: &[forkline_hir::Decl] = match &unit.unit {
                    forkline_hir::UnitKind::Arch(a) => {
                        let Some(&esym) = a.entity.last() else { continue };
                        let en = self.design.interner.resolve(esym);
                        if !en.eq_ignore_ascii_case(&inst.entity_name) {
                            continue;
                        }
                        if let Some(an) = inst.arch_name.as_deref() {
                            let want = self.design.interner.resolve(a.name);
                            if !want.eq_ignore_ascii_case(an) {
                                continue;
                            }
                        }
                        &a.decls
                    }
                    _ => continue,
                };
                if decls.iter().any(|d| matches!(d, forkline_hir::Decl::Component { name, .. } if self.design.interner.resolve(*name).eq_ignore_ascii_case(simple)))
                {
                    return true;
                }
            }
        }
        false
    }

    fn is_auto_proc_label(label: &str) -> bool {
        label.len() > 2
            && label.as_bytes()[0].eq_ignore_ascii_case(&b'p')
            && label.as_bytes()[1] == b'_'
            && label[2..].bytes().all(|b| b.is_ascii_digit())
    }

    /// Lowercase last type-mark component per formal name. Functions append ` return <ret>`.
    fn lrm_subprogram_sig(&self, params: &[InterfaceDecl], ret: Option<&[Symbol]>) -> String {
        let mut types: Vec<String> = Vec::new();
        for p in params {
            let mark = p
                .subtype
                .type_mark
                .last()
                .map(|s| self.design.interner.resolve(*s).to_ascii_lowercase())
                .unwrap_or_default();
            for _ in &p.names {
                types.push(mark.clone());
            }
        }
        let mut s = String::from("[");
        s.push_str(&types.join(", "));
        if let Some(r) = ret.and_then(|r| r.last()) {
            if !types.is_empty() {
                s.push(' ');
            }
            s.push_str("return ");
            s.push_str(&self.design.interner.resolve(*r).to_ascii_lowercase());
        }
        s.push(']');
        s
    }

    fn decl_owns_object(d: &Decl, want: Symbol) -> bool {
        let Decl::Subprogram { params, decls, .. } = d else {
            return false;
        };
        if params.iter().any(|p| p.names.contains(&want)) {
            return true;
        }
        decls.iter().any(|inner| match inner {
            Decl::Variable { names, .. }
            | Decl::Constant { names, .. }
            | Decl::File { names, .. } => names.contains(&want),
            _ => false,
        })
    }

    /// `'path_name` / `'instance_name` of a formal or subprogram-local object.
    /// The subprogram component carries the signature; the object does not get a trailing `:`.
    /// Type marks copied out of a `Decl::Subprogram` so the design borrow can end
    /// before `lrm_subprogram_sig` / `lrm_region_path` run.
    fn snapshot_sub_sig(d: &Decl) -> Option<(Vec<InterfaceDecl>, Option<Vec<Symbol>>, bool)> {
        let Decl::Subprogram { params, ret, kind, .. } = d else {
            return None;
        };
        Some((
            params.clone(),
            ret.clone(),
            matches!(kind, SubprogKind::Function),
        ))
    }

    fn hier_name_of_sub_object(&self, want: Symbol, simple: &str, instance: bool) -> Option<String> {
        let (fidx, name) = self.state.hier_sub?;
        let sub = self.design.interner.resolve(name).to_ascii_lowercase();
        let mut snap: Option<(Vec<InterfaceDecl>, Option<Vec<Symbol>>, bool)> = None;
        let mut from_pkg = false;
        if let Some(list) = self.design.pkg_subprograms.get(&name) {
            for (dfidx, d) in list {
                if *dfidx != fidx || !Self::decl_owns_object(d, want) {
                    continue;
                }
                snap = Self::snapshot_sub_sig(d);
                from_pkg = snap.is_some();
                break;
            }
        }
        if from_pkg {
            let (params, ret, is_fn) = snap?;
            let owner = self.design.pkg_subprog_owners.get(&(fidx, name)).copied()?;
            let pkg = self.design.interner.resolve(owner).to_ascii_lowercase();
            let ret_arg = is_fn.then(|| ret.as_deref()).flatten();
            let sig = self.lrm_subprogram_sig(&params, ret_arg);
            return Some(format!(":work:{pkg}:{sub}{sig}:{simple}"));
        }
        let ent_inst = self.nearest_entity_inst(self.inst_id);
        if let Some(list) = self.design.instance(ent_inst).local_funcs.get(&name) {
            for (_, d) in list {
                if !Self::decl_owns_object(d, want) {
                    continue;
                }
                snap = Self::snapshot_sub_sig(d);
                break;
            }
        }
        let (params, ret, is_fn) = snap?;
        let ret_arg = is_fn.then(|| ret.as_deref()).flatten();
        let sig = self.lrm_subprogram_sig(&params, ret_arg);
        let mut path = self.lrm_region_path(ent_inst, instance);
        path.push_str(&sub);
        path.push_str(&sig);
        path.push(':');
        path.push_str(simple);
        Some(path)
    }

    /// Process variable, constant, or file. An auto `p_<digits>` label is an empty `::` component.
    fn hier_name_of_process_local(&self, want: Symbol, simple: &str, instance: bool) -> Option<String> {
        let proc = self.design.processes.get(self.proc_id.0 as usize)?;
        let ElabProcKind::Sequential { decls, .. } = &proc.kind else {
            return None;
        };
        let owns = decls.iter().any(|d| match d {
            Decl::Variable { names, .. }
            | Decl::Constant { names, .. }
            | Decl::File { names, .. } => names.contains(&want),
            _ => false,
        });
        if !owns {
            return None;
        }
        let mut path = self.lrm_region_path(proc.inst, instance);
        let label = Self::last_path_component(&proc.name);
        if Self::is_auto_proc_label(label) {
            path.push(':');
        } else {
            path.push_str(&label.to_ascii_lowercase());
            path.push(':');
        }
        path.push_str(simple);
        Some(path)
    }

    fn package_subprog_hier(&self, file_idx: usize, sym: Symbol) -> Option<String> {
        let psym = self
            .design
            .pkg_subprog_owners
            .get(&(file_idx, sym))
            .copied()
            .or_else(|| {
                self.design
                    .pkg_subprog_owners
                    .iter()
                    .find_map(|((_f, n), p)| (*n == sym).then_some(*p))
            })?;
        let pkg = self.design.interner.resolve(psym).to_ascii_lowercase();
        let name = self.design.interner.resolve(sym).to_ascii_lowercase();
        // Work-library package subprograms use `:work:<pkg>:<name>:` (issue38).
        Some(format!(":work:{pkg}:{name}:"))
    }

    #[allow(dead_code)] // kept; region paths are built by `lrm_region_path`
    fn format_hier_name(
        parts: &[&str],
        instance: bool,
        entity_idx: Option<usize>,
        arch: Option<&str>,
    ) -> String {
        let mut s = String::from(":");
        for (i, part) in parts.iter().enumerate() {
            if instance && entity_idx == Some(i) {
                if let Some(a) = arch {
                    s.push_str(&format!("{part}({a})"));
                } else {
                    s.push_str(part);
                }
            } else {
                s.push_str(part);
            }
            s.push(':');
        }
        s
    }

    fn static_attr_delay_fs(&self, file_idx: usize, arg: Option<ExprId>) -> u64 {
        let Some(ae) = arg else {
            return 0;
        };
        match &self.design.hir_files[file_idx].expr(ae).kind {
            Expr::IntLit(n) => (*n).max(0) as u64,
            Expr::PhysicalLit {
                int_val,
                real_val,
                is_int,
                unit,
            } => {
                let unit = self.design.interner.resolve(*unit);
                let scale = match unit {
                    "fs" => 1i64,
                    "ps" => 1_000,
                    "ns" => 1_000_000,
                    "us" | "µs" => 1_000_000_000,
                    "ms" => 1_000_000_000_000,
                    "sec" | "s" => 1_000_000_000_000_000,
                    "min" => 60 * 1_000_000_000_000_000,
                    "hr" => 3600 * 1_000_000_000_000_000,
                    _ => 1,
                };
                let v = if *is_int {
                    *int_val
                } else {
                    (*real_val * scale as f64) as i64
                };
                if *is_int {
                    v.saturating_mul(scale).max(0) as u64
                } else {
                    v.max(0) as u64
                }
            }
            Expr::Name(sym) => {
                if let Some(v) = self
                    .design
                    .instance(self.inst_id)
                    .generics
                    .get(self.design.interner.resolve(*sym))
                {
                    match v {
                        forkline_sema::ConstVal::TimeFs(t) => (*t).max(0) as u64,
                        forkline_sema::ConstVal::Int(n) => (*n).max(0) as u64,
                        _ => 0,
                    }
                } else if let Some(c) = self
                    .design
                    .instance(self.inst_id)
                    .local_consts
                    .get(sym)
                {
                    match c {
                        forkline_sema::ConstVal::TimeFs(t) => (*t).max(0) as u64,
                        forkline_sema::ConstVal::Int(n) => (*n).max(0) as u64,
                        _ => 0,
                    }
                } else {
                    0
                }
            }
            Expr::Paren(inner) => self.static_attr_delay_fs(file_idx, Some(*inner)),
            _ => 0,
        }
    }

    fn lookup_implicit_attr_dest(
        &mut self,
        file_idx: usize,
        prefix: ExprId,
        kind: ImplicitAttrKind,
        arg: Option<ExprId>,
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> Option<SigId> {
        let delay = match arg {
            Some(ae) => self
                .eval_expr_in(file_idx, ae, locals, depth + 1)
                .to_int()
                .unwrap_or(0)
                .max(0) as u64,
            None => 0,
        };
        if let Some(sid) = self.expr_to_sig_in(file_idx, prefix, locals)
            && let Some(dst) = self.design.lookup_implicit_attr(sid, 0, 0, kind, delay)
        {
            return Some(dst);
        }
        let saved = self.file_idx;
        self.file_idx = file_idx;
        let sub = self.resolve_sig_subtarget(prefix, &SimVal::Null, locals);
        self.file_idx = saved;
        if let Some((sid, off, lay, _)) = sub {
            let len = lay.byte_size().max(1) as u32;
            if let Some(dst) =
                self.design
                    .lookup_implicit_attr(sid, off as u32, len, kind, delay)
            {
                return Some(dst);
            }
        }
        None
    }

    /// `x'range(N)` / `x'reverse_range(N)` with N >= 2 on an array object: the bounds of
    /// dimension N (values nest one `Array` level per dimension). `None` leaves dimension 1
    /// to the caller.
    #[cold]
    #[inline(never)]
    fn range_attr_nth_dim(
        &mut self,
        file_idx: usize,
        prefix: ExprId,
        attr: Symbol,
        arg: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> Option<(i64, Dir, i64)> {
        let dim = self.eval_expr_in(file_idx, arg, locals, depth + 1).to_int()?;
        if dim < 2 {
            return None;
        }
        let pv = match self.eval_expr_in(file_idx, prefix, locals, depth + 1) {
            SimVal::Access(id) => self.state.heap.get(id).cloned().unwrap_or(SimVal::Null),
            other => other,
        };
        let mut cur = &pv;
        for _ in 1..dim {
            match cur {
                SimVal::Array { elems, .. } if !elems.is_empty() => cur = &elems[0],
                _ => return None,
            }
        }
        let (left, dir, right) = match cur {
            SimVal::LogicVec { left, dir, right, .. } | SimVal::Array { left, dir, right, .. } => {
                (*left, *dir, *right)
            }
            SimVal::Str(s) => (1, Dir::To, s.len() as i64),
            _ => return None,
        };
        if self.design.interner.resolve(attr) == "reverse_range" {
            return Some((right, if dir == Dir::To { Dir::Downto } else { Dir::To }, left));
        }
        Some((left, dir, right))
    }

    fn eval_range_bounds(
        &mut self,
        file_idx: usize,
        range: &RangeHir,
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> (i64, Dir, i64) {
        self.eval_range_bounds_in(file_idx, range, locals, depth, None)
    }

    fn eval_range_bounds_in(
        &mut self,
        file_idx: usize,
        range: &RangeHir,
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
        index_ty: Option<Symbol>,
    ) -> (i64, Dir, i64) {
        let mut injected: Vec<(Symbol, Option<SimVal>)> = Vec::new();
        for psym in self.active_imported_pkg_insts(self.file_idx) {
            if let Some(pconsts) = self.pkg_consts_of(psym) {
                for (&k, v) in pconsts {
                    if let std::collections::hash_map::Entry::Vacant(e) = locals.entry(k) {
                        e.insert(const_to_simval(v));
                        injected.push((k, None));
                    }
                }
            }
        }
        let res = match range {
            RangeHir::Bounds { lhs, dir, rhs, .. } => {
                let lv = self.eval_expr_in(file_idx, *lhs, locals, depth + 1);
                let rv = self.eval_expr_in(file_idx, *rhs, locals, depth + 1);
                let l = self.simval_index_pos(&lv, index_ty).unwrap_or(0);
                let r = self.simval_index_pos(&rv, index_ty).unwrap_or(0);
                (l, *dir, r)
            }
            RangeHir::Attr { expr, .. } => {
                // Discrete type/subtype mark range: `for x in myint loop` / `for y in myenum loop`
                if let Expr::Name(sym) = self.design.hir_files[file_idx].expr(*expr).kind {
                    if let Some((tb_fidx, tb_range)) = self
                        .design
                        .array_type_bounds
                        .get(&sym)
                        .or_else(|| self.design.scalar_type_ranges.get(&sym))
                        .cloned()
                        && depth < 32 {
                            return self.eval_range_bounds(tb_fidx, &tb_range, locals, depth + 1);
                        }
                    if let Some(vars) = self.design.enum_type_variants.get(&sym) {
                        return (0, Dir::To, (vars.len() as i64) - 1);
                    }
                    match self.design.interner.resolve(sym) {
                        "boolean" | "bit" => return (0, Dir::To, 1),
                        _ => {}
                    }
                }
                if let Expr::Attr { prefix, attr, arg } =
                    self.design.hir_files[file_idx].expr(*expr).kind
                {
                    if let Some(ae) = arg
                        && let Some(r) = self.range_attr_nth_dim(file_idx, prefix, attr, ae, locals, depth)
                    {
                        return r;
                    }
                    // `for i in half_array'range` — prefix is a type/subtype mark, not an object.
                    // Without this, eval of the type name is Null and the loop range collapses
                    // to the empty (0 to -1), so the body never runs (NVC issue843 butterfly).
                    if let Expr::Name(sym) = self.design.hir_files[file_idx].expr(prefix).kind
                        && !locals.contains_key(&sym)
                        && self.design.resolve_signal(self.inst_id, sym).is_none()
                        && let Some((tb_fidx, tb_range)) = self
                            .design
                            .array_type_bounds
                            .get(&sym)
                            .or_else(|| self.design.scalar_type_ranges.get(&sym))
                            .cloned()
                        && depth < 32
                    {
                        let (left, dir, right) =
                            self.eval_range_bounds(tb_fidx, &tb_range, locals, depth + 1);
                        if self.design.interner.resolve(attr) == "reverse_range" {
                            return (
                                right,
                                if dir == Dir::To { Dir::Downto } else { Dir::To },
                                left,
                            );
                        }
                        return (left, dir, right);
                    }
                    let bounds = if let Expr::Name(sym) =
                        self.design.hir_files[file_idx].expr(prefix).kind
                        && let Some(lv) = locals.get(&sym)
                        && !matches!(
                            lv,
                            SimVal::SignalRef(_)
                                | SimVal::SignalElemRef(_, _) | SimVal::SignalSubRef(..)
                                | SimVal::SubprogSigAlias(..)
                        )
                    {
                        let pv_ref = match lv {
                            SimVal::Access(id) => self.state.heap.get(*id).unwrap_or(&SimVal::Null),
                            other => other,
                        };
                        match pv_ref {
                            SimVal::LogicVec {
                                left, dir, right, ..
                            }
                            | SimVal::Array {
                                left, dir, right, ..
                            } => Some((*left, *dir, *right)),
                            SimVal::Str(s) => Some((1, Dir::To, s.len() as i64)),
                            _ => None,
                        }
                    } else {
                        let raw_pv = self.eval_expr_in(file_idx, prefix, locals, depth + 1);
                        let pv = match raw_pv {
                            SimVal::Access(id) => {
                                self.state.heap.get(id).cloned().unwrap_or(SimVal::Null)
                            }
                            other => other,
                        };
                        match pv {
                            SimVal::LogicVec {
                                left, dir, right, ..
                            }
                            | SimVal::Array {
                                left, dir, right, ..
                            } => Some((left, dir, right)),
                            SimVal::Str(s) => Some((1, Dir::To, s.len() as i64)),
                            _ => None,
                        }
                    };
                    if let Some((left, dir, right)) = bounds {
                        if self.design.interner.resolve(attr) == "reverse_range" {
                            return (
                                right,
                                if dir == Dir::To { Dir::Downto } else { Dir::To },
                                left,
                            );
                        }
                        return (left, dir, right);
                    }
                }
                (0, Dir::To, -1)
            }
            RangeHir::Unconstrained { .. } => (0, Dir::To, -1),
        };
        for (k, prev) in injected.into_iter().rev() {
            if let Some(pv) = prev {
                locals.insert(k, pv);
            } else {
                locals.remove(&k);
            }
        }
        res
    }

    fn eval_indexed_or_call(
        &mut self,
        file_idx: usize,
        prefix: ExprId,
        args: &[Assoc],
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> SimVal {
        // 0. Protected object method call: `obj.method(args)`!
        if let Expr::Selected {
            prefix: obj_e,
            field: method_sym,
        } = self.design.hir_files[file_idx].expr(prefix).kind
        {
            let ov = self.eval_expr_in(file_idx, obj_e, locals, depth + 1);
            if let SimVal::Protected(oid) = ov {
                let rv = if args.len() <= 8 {
                    let mut buf: [SimVal; 8] = std::array::from_fn(|_| SimVal::Null);
                    let mut n = 0usize;
                    for a in args {
                        if let Some(ae) = a.actual {
                            buf[n] = self.eval_expr_in(file_idx, ae, locals, depth + 1);
                            n += 1;
                        }
                    }
                    self.call_protected_method(oid, method_sym, &buf[..n], locals)
                } else {
                    let mut eval_args = Vec::with_capacity(args.len());
                    for a in args {
                        if let Some(ae) = a.actual {
                            eval_args.push(self.eval_expr_in(file_idx, ae, locals, depth + 1));
                        }
                    }
                    self.call_protected_method(oid, method_sym, &eval_args, locals)
                };
                if let Some(rv) = rv {
                    return rv;
                }
            }
        }

        // 0b. Operator-symbol function call: `"+"(a, b)`, `"-"(a)`, `"and"(a, b)`
        if let Expr::StringLit(ref op_raw) = self.design.hir_files[file_idx].expr(prefix).kind {
            let op_low = op_raw.to_ascii_lowercase();
            let mut eval_args = Vec::with_capacity(args.len());
            for a in args {
                if let Some(ae) = a.actual {
                    eval_args.push(self.eval_expr_in(file_idx, ae, locals, depth + 1));
                    if self.state.stopped {
                        return SimVal::Null;
                    }
                }
            }
            let op_sym_name = format!("\"{op_low}\"");
            if let Some(op_sym) = self.design.interner.lookup_vhdl(&op_sym_name)
                && let Some(sub) = self
                    .resolve_subprogram_overload(
                        op_sym,
                        SubprogKind::Function,
                        &eval_args,
                        args,
                        locals,
                    )
                && let StepOutcome::Return(Some(v)) = self.exec_blocking_subprogram(
                    sub.file_idx,
                    &sub.params,
                    &sub.decls,
                    &sub.body,
                    &eval_args,
                    args,
                    None,
                    sub.is_nested,
                    sub.ret_ty.as_deref(),
                    locals,
                )
            {
                return v;
            }
            if eval_args.len() == 2 {
                let bin = match op_low.as_str() {
                    "+" => Some(BinaryOp::Add),
                    "-" => Some(BinaryOp::Sub),
                    "*" => Some(BinaryOp::Mul),
                    "/" => Some(BinaryOp::Div),
                    "mod" => Some(BinaryOp::Mod),
                    "rem" => Some(BinaryOp::Rem),
                    "**" => Some(BinaryOp::Pow),
                    "&" => Some(BinaryOp::Concat),
                    "=" => Some(BinaryOp::Eq),
                    "/=" => Some(BinaryOp::Neq),
                    "<" => Some(BinaryOp::Lt),
                    "<=" => Some(BinaryOp::Le),
                    ">" => Some(BinaryOp::Gt),
                    ">=" => Some(BinaryOp::Ge),
                    "?=" => Some(BinaryOp::QEq),
                    "?/=" => Some(BinaryOp::QNeq),
                    "?<" => Some(BinaryOp::QLt),
                    "?<=" => Some(BinaryOp::QLe),
                    "?>" => Some(BinaryOp::QGt),
                    "?>=" => Some(BinaryOp::QGe),
                    "and" => Some(BinaryOp::And),
                    "or" => Some(BinaryOp::Or),
                    "nand" => Some(BinaryOp::Nand),
                    "nor" => Some(BinaryOp::Nor),
                    "xor" => Some(BinaryOp::Xor),
                    "xnor" => Some(BinaryOp::Xnor),
                    "sll" => Some(BinaryOp::Sll),
                    "srl" => Some(BinaryOp::Srl),
                    "sla" => Some(BinaryOp::Sla),
                    "sra" => Some(BinaryOp::Sra),
                    "rol" => Some(BinaryOp::Rol),
                    "ror" => Some(BinaryOp::Ror),
                    _ => None,
                };
                if let Some(bop) = bin {
                    return eval_binary_logical_array(self.state, bop, eval_args[0].clone(), eval_args[1].clone());
                }
            } else if eval_args.len() == 1 {
                let un = match op_low.as_str() {
                    "+" => Some(UnaryOp::Plus),
                    "-" => Some(UnaryOp::Minus),
                    "abs" => Some(UnaryOp::Abs),
                    "not" => Some(UnaryOp::Not),
                    "and" => Some(UnaryOp::RedAnd),
                    "or" => Some(UnaryOp::RedOr),
                    "nand" => Some(UnaryOp::RedNand),
                    "nor" => Some(UnaryOp::RedNor),
                    "xor" => Some(UnaryOp::RedXor),
                    "xnor" => Some(UnaryOp::RedXnor),
                    "??" => Some(UnaryOp::Cond),
                    _ => None,
                };
                if let Some(uop) = un {
                    return eval_unary(uop, eval_args[0].clone());
                }
            }
        }

        let (prefix_sym, qual_pkg_sym) = match self.design.hir_files[file_idx].expr(prefix).kind {
            Expr::Name(s) => (Some(s), None),
            Expr::Selected {
                prefix: pkg_e,
                field,
            } => {
                let ps = match self.design.hir_files[file_idx].expr(pkg_e).kind {
                    Expr::Name(s) => Some(s),
                    Expr::Selected { field: s, .. } => Some(s),
                    _ => None,
                };
                (Some(field), ps)
            }
            _ => (None, None),
        };

        // 0b. `endfile(f)` for VHDL `file` / `std.textio`
        if let Some(sym) = prefix_sym
            && self.design.interner.resolve(sym) == "endfile" && args.len() == 1
                && let Some(ae) = args[0].actual
                    && let Expr::Name(fsym) = self.design.hir_files[file_idx].expr(ae).kind {
                        return SimVal::Bool(self.state.files.endfile(fsym));
                    }

        // 1. Check rising_edge / falling_edge directly on signal handles!
        if let Some(sym) = prefix_sym {
            let fname = self.design.interner.resolve(sym);
            if (fname == "rising_edge" || fname == "falling_edge") && args.len() == 1 {
                if let Some(ae) = args[0].actual
                    && let Some(sid) = self.expr_to_sig_in(file_idx, ae, locals) {
                        if !self.state.has_event(sid) {
                            return SimVal::Bool(false);
                        }
                        let raw_prev = self.state.prev_sig_bytes(self.design, sid)[0];
                        let raw_curr = self.state.sig_bytes(self.design, sid)[0];
                        let is_enum_01 = matches!(
                            self.design.signal(sid).layout,
                            ValueLayout::Enum { .. }
                        );
                        let matched = if is_enum_01 {
                            if fname == "rising_edge" {
                                raw_prev == 0 && raw_curr != 0
                            } else {
                                raw_prev != 0 && raw_curr == 0
                            }
                        } else {
                            let prev = Logic9::from_byte(raw_prev).to_x01();
                            let curr = Logic9::from_byte(raw_curr).to_x01();
                            if fname == "rising_edge" {
                                prev == Logic9::Zero && curr == Logic9::One
                            } else {
                                prev == Logic9::One && curr == Logic9::Zero
                            }
                        };
                        return SimVal::Bool(matched);
                    }
                return SimVal::Bool(false);
            }

            // 2. O(1) direct indexed RAM signal read (`r_Mem(idx)`) — avoids decoding whole BRAM!
            // Guard with `!locals.contains_key(&sym)` so a formal parameter or local variable
            // (e.g. `signal pins : inout std_logic_vector` bound to `idle_pins`) is never shadowed
            // by an architecture signal of the same name!
            if args.len() == 1 && !locals.contains_key(&sym)
                && let Some(sid) = self.design.resolve_signal(self.inst_id, sym) {
                    let sig = self.design.signal(sid);
                    if let ValueLayout::Array {
                        left,
                        dir,
                        right,
                        elem_bytes,
                        elem,
                        ..
                    } = &sig.layout
                        && let Some(idx_e) = args[0].actual {
                            let iv = self.eval_expr_in(file_idx, idx_e, locals, depth + 1);
                            let idx = self.index_pos_of(&iv, sym);
                            if self.state.stopped {
                                return SimVal::Null;
                            }
                            let pos = match dir {
                                Dir::To => idx - *left,
                                Dir::Downto => *left - idx,
                            };
                            // Padded state bytes are not the logical length: a null
                            // Logic9 array is stored as 1 byte, so index 0 would pass
                            // a byte-length check (NVC issue734).
                            let logical_len = match dir {
                                Dir::To => (*right - *left + 1).max(0) as usize,
                                Dir::Downto => (*left - *right + 1).max(0) as usize,
                            };
                            let raw_len = self.state.sig_bytes(self.design, sid).len();
                            let byte_off_opt = if pos >= 0 && (pos as usize) < logical_len && *elem_bytes > 0 {
                                (pos as usize)
                                    .checked_mul(*elem_bytes)
                                    .filter(|&off| off + *elem_bytes <= raw_len)
                            } else {
                                None
                            };
                            if let Some(byte_off) = byte_off_opt {
                                let raw = self.state.sig_bytes(self.design, sid);
                                let slice = &raw[byte_off..byte_off + *elem_bytes];
                                if matches!(**elem, ValueLayout::Logic9) {
                                    return SimVal::Logic(Logic9::from_byte(slice[0]));
                                }
                                if let ValueLayout::Array {
                                    left: il,
                                    dir: idir,
                                    right: ir,
                                    elem: ie,
                                    ..
                                } = elem.as_ref()
                                    && matches!(**ie, ValueLayout::Logic9) {
                                        let bits = SmallBits::from_bytes(slice);
                                        return SimVal::LogicVec {
                                            bits,
                                            left: *il,
                                            dir: *idir,
                                            right: *ir,
                                            signed: sig.is_signed,
                                        };
                                    }
                                // General element layout (records, scalars, enums, nested arrays)
                                let mut tmp_sig = sig.clone();
                                tmp_sig.layout = (**elem).clone();
                                tmp_sig.state_bytes = *elem_bytes;
                                tmp_sig.is_boolean = matches!(
                                    elem.as_ref(),
                                    ValueLayout::Enum { variants } if is_boolean_enum(variants)
                                );
                                return decode_signal_with_interner(
                                    &tmp_sig,
                                    slice,
                                    &self.design.interner,
                                );
                            } else {
                                let null = match dir {
                                    Dir::To => sig_layout_right(&sig.layout) < *left,
                                    Dir::Downto => sig_layout_right(&sig.layout) > *left,
                                };
                                if self.state.strict_runtime && (raw_len > 0 || null) {
                                    let msg = self.sig_index_error_msg(file_idx, Some(idx_e), Some(sym), sid, idx);
                                    self.state.report_runtime_error(msg);
                                }
                                return SimVal::Null;
                            }
                        }
                }

            // 2b. Check if prefix is an array/string variable, signal, or constant (1D or multi-D indexing!)
            let is_subprog_alias = matches!(locals.get(&sym), Some(SimVal::SubprogSigAlias(..)));
            let is_local_or_sig = !is_subprog_alias
                && (locals.contains_key(&sym)
                    || self.design.resolve_signal(self.inst_id, sym).is_some()
                    || self.design.resolve_const(self.inst_id, sym).is_some()
                    || self.design.resolve_const_expr(self.inst_id, sym).is_some()
                    || self.design.pkg_file_consts.contains_key(&(file_idx, sym))
                    || self.design.pkg_consts.contains_key(&sym));
            if is_local_or_sig && !args.is_empty() && args.iter().all(|a| a.formal.is_none()) {
                // Zero-clone fast path: when indexing a local array/vector/string (or access handle),
                // evaluate indices first and traverse `locals.get(&sym)` by reference instead of
                // deep-cloning the entire array on every `arr(i)` read!
                let can_borrow_local = locals.get(&sym).is_some_and(|v| {
                    !matches!(
                        v,
                        SimVal::SignalRef(_)
                            | SimVal::SignalElemRef(_, _) | SimVal::SignalSubRef(..)
                            | SimVal::SubprogSigAlias(..)
                    )
                }) && args.iter().all(|a| {
                    a.actual.is_some_and(|idx_e| {
                        !match self.design.hir_files[file_idx].expr(idx_e).kind {
                            Expr::Attr { attr, .. } => matches!(
                                self.design.interner.resolve(attr),
                                "range" | "reverse_range"
                            ),
                            Expr::Name(rsym) => {
                                self.design.array_type_bounds.contains_key(&rsym)
                                    || self.design.scalar_type_ranges.contains_key(&rsym)
                            }
                            _ => false,
                        }
                    })
                });
                if can_borrow_local {
                    // Ultra-fast zero-heap-allocation 1D indexing path (99.9% of array/string reads,
                    // e.g. `digs(i)`, `bdy(bdy'left + b)`).
                    if args.len() == 1
                        && let Some(idx_e) = args[0].actual
                    {
                        let iv = self.eval_expr_in(file_idx, idx_e, locals, depth + 1);
                        if self.state.stopped {
                            return SimVal::Null;
                        }
                        if let Some(lv) = locals.get(&sym) {
                            let cur_ref: &SimVal = match lv {
                                SimVal::Access(id) => {
                                    self.state.heap.get(*id).unwrap_or(&SimVal::Null)
                                }
                                other => other,
                            };
                            let idx = if let Some(p) = self.character_index_from_logic(&iv, sym) {
                            p
                            } else {
                            match (cur_ref, &iv) {
                                (SimVal::Str(s), SimVal::Logic(l)) if s.len() == 9 && s.is_ascii() => {
                                    (*l as i64) + 1
                                }
                                (SimVal::Str(s), SimVal::Logic(l)) if s.len() == 2 && s.is_ascii() => {
                                    if matches!(l, Logic9::One | Logic9::H) { 2 } else { 1 }
                                }
                                (SimVal::Array { elems, left, dir, .. }, SimVal::Logic(l))
                                    if elems.len() == 9 =>
                                {
                                    match dir {
                                        Dir::To => *left + (*l as i64),
                                        Dir::Downto => *left - (*l as i64),
                                    }
                                }
                                (SimVal::LogicVec { bits, left, dir, .. }, SimVal::Logic(l))
                                    if bits.len() == 9 =>
                                {
                                    match dir {
                                        Dir::To => *left + (*l as i64),
                                        Dir::Downto => *left - (*l as i64),
                                    }
                                }
                                _ => iv.to_int().unwrap_or(0),
                            }
                            };
                            match cur_ref {
                                SimVal::Array {
                                    elems, left, dir, ..
                                } => {
                                    let pos = match dir {
                                        Dir::Downto => *left - idx,
                                        Dir::To => idx - *left,
                                    };
                                    if pos >= 0 && (pos as usize) < elems.len() {
                                        return elems[pos as usize].clone();
                                    }
                                    if self.state.strict_runtime {
                                        let msg = self.index_error_msg(file_idx, Some(idx_e), Some(sym), idx, *left, *dir, elems.len());
                                        self.state.report_runtime_error(msg);
                                    }
                                    return SimVal::Null;
                                }
                                SimVal::LogicVec {
                                    bits, left, dir, ..
                                } => {
                                    let pos = match dir {
                                        Dir::Downto => *left - idx,
                                        Dir::To => idx - *left,
                                    };
                                    let b = bits.get(pos as usize).copied().unwrap_or(Logic9::U);
                                    let oob = self.state.strict_runtime
                                        && (pos < 0 || (pos as usize) >= bits.len());
                                    if oob {
                                        let msg = self.index_error_msg(file_idx, Some(idx_e), Some(sym), idx, *left, *dir, bits.len());
                                        self.state.report_runtime_error(msg);
                                    }
                                    return SimVal::Logic(b);
                                }
                                SimVal::Str(s) => {
                                    // O(1) byte indexing (VHDL `character` is 8-bit; matches `eval_index`/`eval_slice`).
                                    let ch = if idx >= 1 {
                                        s.as_bytes()
                                            .get((idx - 1) as usize)
                                            .copied()
                                            .unwrap_or(0) as char
                                    } else {
                                        '\0'
                                    };
                                    return SimVal::Str(ch.to_string());
                                }
                                _ => return SimVal::Null,
                            }
                        }
                    }
                    let mut idx_vals: Vec<SimVal> = Vec::with_capacity(args.len());
                    for a in args {
                        if let Some(idx_e) = a.actual {
                            idx_vals.push(self.eval_expr_in(file_idx, idx_e, locals, depth + 1));
                        }
                    }
                    if let Some(lv) = locals.get(&sym) {
                        let mut cur_ref: &SimVal = match lv {
                            SimVal::Access(id) => self.state.heap.get(*id).unwrap_or(&SimVal::Null),
                            other => other,
                        };
                        let mut owned_val: Option<SimVal> = None;
                        let mut oob_msg: Option<(String, Option<ExprId>)> = None;
                        for (ai, iv) in idx_vals.iter().enumerate() {
                            if let Some(ov) = owned_val.take() {
                                let idx = if let Some(p) = self.character_index_from_logic(iv, sym) {
                                    p
                                } else {
                                    match (&ov, iv) {
                                    (SimVal::Str(s), SimVal::Logic(l)) if s.chars().count() == 9 => {
                                        (*l as i64) + 1
                                    }
                                    (SimVal::Str(s), SimVal::Logic(l)) if s.chars().count() == 2 => {
                                        if matches!(l, Logic9::One | Logic9::H) { 2 } else { 1 }
                                    }
                                    (SimVal::Array { elems, left, dir, .. }, SimVal::Logic(l))
                                        if elems.len() == 9 =>
                                    {
                                        match dir {
                                            Dir::To => *left + (*l as i64),
                                            Dir::Downto => *left - (*l as i64),
                                        }
                                    }
                                    (SimVal::LogicVec { bits, left, dir, .. }, SimVal::Logic(l))
                                        if bits.len() == 9 =>
                                    {
                                        match dir {
                                            Dir::To => *left + (*l as i64),
                                            Dir::Downto => *left - (*l as i64),
                                        }
                                    }
                                    _ => iv.to_int().unwrap_or(0),
                                    }
                                };
                                owned_val = Some(eval_index(ov, idx));
                                continue;
                            }
                            let idx = if let Some(p) = self.character_index_from_logic(&iv, sym) {
                            p
                            } else {
                            match (cur_ref, iv) {
                                (SimVal::Str(s), SimVal::Logic(l)) if s.chars().count() == 9 => {
                                    (*l as i64) + 1
                                }
                                (SimVal::Str(s), SimVal::Logic(l)) if s.chars().count() == 2 => {
                                    if matches!(l, Logic9::One | Logic9::H) { 2 } else { 1 }
                                }
                                (SimVal::Array { elems, left, dir, .. }, SimVal::Logic(l))
                                    if elems.len() == 9 =>
                                {
                                    match dir {
                                        Dir::To => *left + (*l as i64),
                                        Dir::Downto => *left - (*l as i64),
                                    }
                                }
                                (SimVal::LogicVec { bits, left, dir, .. }, SimVal::Logic(l))
                                    if bits.len() == 9 =>
                                {
                                    match dir {
                                        Dir::To => *left + (*l as i64),
                                        Dir::Downto => *left - (*l as i64),
                                    }
                                }
                                _ => iv.to_int().unwrap_or(0),
                            }
                            };
                            match cur_ref {
                                SimVal::Array {
                                    elems, left, dir, ..
                                } => {
                                    let pos = match dir {
                                        Dir::Downto => *left - idx,
                                        Dir::To => idx - *left,
                                    };
                                    if pos >= 0 && (pos as usize) < elems.len() {
                                        cur_ref = &elems[pos as usize];
                                    } else {
                                        if self.state.strict_runtime {
                                            { let ie = args.get(ai).and_then(|a| a.actual); oob_msg = Some((self.index_error_msg(file_idx, ie, Some(sym), idx, *left, *dir, elems.len()), ie)); }
                                        }
                                        owned_val = Some(SimVal::Null);
                                    }
                                }
                                SimVal::LogicVec {
                                    bits, left, dir, ..
                                } => {
                                    let pos = match dir {
                                        Dir::Downto => *left - idx,
                                        Dir::To => idx - *left,
                                    };
                                    if self.state.strict_runtime
                                        && (pos < 0 || (pos as usize) >= bits.len())
                                    {
                                        { let ie = args.get(ai).and_then(|a| a.actual); oob_msg = Some((self.index_error_msg(file_idx, ie, Some(sym), idx, *left, *dir, bits.len()), ie)); }
                                    }
                                    let b = bits
                                        .get(pos as usize)
                                        .copied()
                                        .unwrap_or(Logic9::U);
                                    owned_val = Some(SimVal::Logic(b));
                                }
                                SimVal::Str(s) => {
                                    let ch = if idx >= 1 {
                                        s.as_bytes()
                                            .get((idx - 1) as usize)
                                            .copied()
                                            .unwrap_or(0) as char
                                    } else {
                                        '\0'
                                    };
                                    owned_val = Some(SimVal::Str(ch.to_string()));
                                }
                                _ => {
                                    owned_val = Some(SimVal::Null);
                                }
                            }
                        }
                        let result = owned_val.unwrap_or_else(|| cur_ref.clone());
                        if let Some((msg, ie)) = oob_msg {
                            match ie {
                                Some(ie) => {
                                    let sp = self.design.hir_files[file_idx].expr(ie).span;
                                    self.state.report_runtime_error_at(msg, sp);
                                }
                                None => self.state.report_runtime_error(msg),
                            }
                        }
                        return result;
                    }
                }
                // Zero-clone fast path for cached package constant arrays (`c_Pows(9)`, `c_InvPows(9)`).
                if !locals.contains_key(&sym)
                    && args.len() == 1
                    && let Some(idx_e) = args[0].actual
                    && self.design.resolve_signal(self.inst_id, sym).is_none()
                    && self.design.resolve_const_expr(self.inst_id, sym).is_none()
                    && let Some((cfidx, cexpr)) = self
                        .design
                        .pkg_file_consts
                        .get(&(file_idx, sym))
                        .map(|&e| (file_idx, e))
                        .or_else(|| self.design.pkg_consts.get(&sym).copied())
                {
                    let is_range_slice = match self.design.hir_files[file_idx].expr(idx_e).kind {
                        Expr::Attr { attr, .. } => matches!(
                            self.design.interner.resolve(attr),
                            "range" | "reverse_range"
                        ),
                        Expr::Name(rsym) => {
                            self.design.array_type_bounds.contains_key(&rsym)
                                || self.design.scalar_type_ranges.contains_key(&rsym)
                        }
                        _ => false,
                    };
                    if !is_range_slice {
                        if !self.state.pkg_const_cache.contains_key(&(cfidx, sym)) {
                            let _ = self.eval_cached_pkg_const(cfidx, sym, cexpr, depth + 1);
                            if self.state.stopped {
                                return SimVal::Null;
                            }
                        }
                        let iv = self.eval_expr_in(file_idx, idx_e, locals, depth + 1);
                        if self.state.stopped {
                            return SimVal::Null;
                        }
                        if let Some(cv) = self.state.pkg_const_cache.get(&(cfidx, sym)) {
                            let idx = self
                                .character_index_from_logic(&iv, sym)
                                .unwrap_or_else(|| iv.to_int().unwrap_or(0));
                            if let SimVal::Array {
                                elems, left, dir, ..
                            } = cv
                            {
                                let pos = match dir {
                                    Dir::Downto => *left - idx,
                                    Dir::To => idx - *left,
                                };
                                if pos >= 0 && (pos as usize) < elems.len() {
                                    return elems[pos as usize].clone();
                                }
                            }
                        }
                    }
                }
                let raw_base = if !locals.contains_key(&sym)
                    && self.design.resolve_signal(self.inst_id, sym).is_none()
                    && let Some((cfidx, cexpr, tsym, crange)) =
                        self.design.resolve_const_expr(self.inst_id, sym)
                    && crange.is_some()
                {
                    self.eval_const_expr_typed(
                        cfidx,
                        cexpr,
                        tsym,
                        crange.as_ref(),
                        locals,
                        depth + 1,
                    )
                } else {
                    let v = self.eval_name(sym, locals);
                    if v == SimVal::Null {
                        if let Some((cfidx, cexpr, tsym, crange)) =
                            self.design.resolve_const_expr(self.inst_id, sym)
                        {
                            self.eval_const_expr_typed(
                                cfidx,
                                cexpr,
                                tsym,
                                crange.as_ref(),
                                locals,
                                depth + 1,
                            )
                        } else if let Some(&cexpr) =
                            self.design.pkg_file_consts.get(&(file_idx, sym))
                        {
                            self.eval_cached_pkg_const(file_idx, sym, cexpr, depth + 1)
                        } else if let Some(&(cfidx, cexpr)) = self.design.pkg_consts.get(&sym) {
                            self.eval_cached_pkg_const(cfidx, sym, cexpr, depth + 1)
                        } else {
                            v
                        }
                    } else {
                        v
                    }
                };
                let mut cur = match raw_base {
                    SimVal::Access(id) => self.state.heap.get(id).cloned().unwrap_or(SimVal::Null),
                    other => other,
                };
                for a in args {
                    if let Some(idx_e) = a.actual {
                        // Discrete range slice via attribute or discrete type/subtype name:
                        // e.g. `perfect_msg(msg'range)`, `addr(real_addr_t'range)`, `vec(sub_rng)`.
                        let is_range_slice = match self.design.hir_files[file_idx].expr(idx_e).kind {
                            Expr::Attr { attr, .. } => {
                                matches!(
                                    self.design.interner.resolve(attr),
                                    "range" | "reverse_range"
                                )
                            }
                            Expr::Name(rsym) => {
                                self.design.array_type_bounds.contains_key(&rsym)
                                    || self.design.scalar_type_ranges.contains_key(&rsym)
                            }
                            _ => false,
                        };
                        if is_range_slice {
                            let (sl, sdir, sr) = self.eval_range_bounds(
                                file_idx,
                                &RangeHir::Attr {
                                    expr: idx_e,
                                    span: Span::DUMMY,
                                },
                                locals,
                                depth + 1,
                            );
                            cur = self.checked_eval_slice(file_idx, Some(sym), &cur, sl, sdir, sr);
                            continue;
                        }
                        let iv = self.eval_expr_in(file_idx, idx_e, locals, depth + 1);
                        let idx = if let Some(p) = self.character_index_from_logic(&iv, sym) {
                        p
                        } else {
                        match (&cur, &iv) {
                            (SimVal::Str(s), SimVal::Logic(l)) if s.chars().count() == 9 => {
                                (*l as i64) + 1
                            }
                            (SimVal::Str(s), SimVal::Logic(l)) if s.chars().count() == 2 => {
                                if matches!(l, Logic9::One | Logic9::H) { 2 } else { 1 }
                            }
                            (SimVal::Array { elems, left, dir, .. }, SimVal::Logic(l))
                                if elems.len() == 9 =>
                            {
                                match dir {
                                    Dir::To => *left + (*l as i64),
                                    Dir::Downto => *left - (*l as i64),
                                }
                            }
                            (SimVal::LogicVec { bits, left, dir, .. }, SimVal::Logic(l))
                                if bits.len() == 9 =>
                            {
                                match dir {
                                    Dir::To => *left + (*l as i64),
                                    Dir::Downto => *left - (*l as i64),
                                }
                            }
                            _ => iv.to_int().unwrap_or(0),
                        }
                        };
                        if self.state.strict_runtime {
                            match &cur {
                                SimVal::Array {
                                    elems, left, dir, ..
                                } => {
                                    let pos = match dir {
                                        Dir::Downto => *left - idx,
                                        Dir::To => idx - *left,
                                    };
                                    if pos < 0 || (pos as usize) >= elems.len() {
                                        let msg = self.index_error_msg(file_idx, Some(idx_e), Some(sym), idx, *left, *dir, elems.len());
                                        self.state.report_runtime_error(msg);
                                    }
                                }
                                SimVal::LogicVec {
                                    bits, left, dir, ..
                                } => {
                                    let pos = match dir {
                                        Dir::Downto => *left - idx,
                                        Dir::To => idx - *left,
                                    };
                                    if pos < 0 || (pos as usize) >= bits.len() {
                                        let msg = self.index_error_msg(file_idx, Some(idx_e), Some(sym), idx, *left, *dir, bits.len());
                                        self.state.report_runtime_error(msg);
                                    }
                                }
                                _ => {}
                            }
                        }
                        cur = eval_index(cur, idx);
                    }
                }
                return cur;
            }

            // 3. Evaluate arguments for builtin / probe / user function call
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                if let Some(ae) = a.actual {
                    vals.push(self.eval_expr_in(file_idx, ae, locals, depth + 1));
                }
            }

            // 3b. In-place buffer-mutating `tbf_shm_read_*` intrinsics (VHPIDIRECT ABI)
            if matches!(
                fname,
                "tbf_shm_read_u8" | "tbf_shm_read_i32" | "tbf_shm_read_f64"
            ) && vals.len() >= 3
            {
                let slot = vals[0].to_int().unwrap_or(0) as i32;
                let blob_id = vals[1].to_int().unwrap_or(0) as i32;
                let res = self.tbf_shm_read_into(fname, slot, blob_id, args[2].actual, locals);
                return SimVal::Int(res as i64);
            }

            // 3b2. Check explicit user-defined overloads of overloadable standard/IEEE functions
            // (e.g. `to_string`, `to_float`, `to_ufixed`, `to_sfixed`, `resize`) BEFORE builtin fallback!
            let first_is_frac_vec =
                matches!(vals.first(), Some(SimVal::LogicVec { right, .. }) if *right < 0);
            // Always prefer a visible user `to_string` (gensub5: enum `'image`
            // wrapper) over the implicit/builtin one. Other names in this
            // list still only skip the builtin first for fixed-point vectors.
            let prefer_user_overload = matches!(
                fname,
                "to_float" | "to_ufixed" | "to_sfixed" | "scalb" | "to_string"
            ) || (fname == "resize" && (vals.len() >= 3 || first_is_frac_vec))
                || (first_is_frac_vec
                    && matches!(
                        fname,
                        "to_string"
                            | "to_hstring"
                            | "to_ostring"
                            | "to_bstring"
                            | "to_real"
                            | "to_integer"
                            | "to_unsigned"
                            | "to_signed"
                            | "to_slv"
                            | "to_sulv"
                            | "sqrt"
                            | "is_x"
                            | "minimum"
                            | "maximum"
                    ));
            if matches!(fname, "minimum" | "maximum")
                && vals.len() == 1
                && array_is_empty(&vals[0])
                && let Some(res) =
                    self.eval_null_array_minmax(fname == "maximum", file_idx, args, locals)
            {
                return res;
            }
            if !prefer_user_overload
                && let Some(res) = self.eval_builtin_fn_call(fname, &vals, file_idx, args)
            {
                return res;
            }

            // 3c. Private function inside active protected body (e.g. `f_copy`, `f_img`, `f_ns_img`)
            if let Some(rv) = self.call_protected_private_subprog(
                sym,
                SubprogKind::Function,
                &vals,
                args,
                locals,
            ) {
                return rv;
            }

            // 4. User-defined or package-level VHDL function (overload-aware!)
            let effective_sym = match locals.get(&sym) {
                Some(SimVal::SubprogSigAlias(mapped, _)) => *mapped,
                _ => sym,
            };
            let user_fn = if prefer_user_overload && fname == "to_string" {
                // LRM: a user `to_string` hides the implicit one only when it is
                // a visible homograph (matching profile). Unused-package
                // declarations must not steal implicit `to_string(integer)`.
                self.resolve_subprogram_overload_ex(
                    sym,
                    SubprogKind::Function,
                    &vals,
                    args,
                    locals,
                    true,
                    qual_pkg_sym,
                    None,
                )
            } else {
                self.resolve_subprogram_overload_ex(
                    sym,
                    SubprogKind::Function,
                    &vals,
                    args,
                    locals,
                    false,
                    qual_pkg_sym,
                    None,
                )
            };
            if let Some(sub) = user_fn {
                let fn_fidx = sub.file_idx;
                let params = &sub.params;
                let decls = &sub.decls;
                let stmts = &sub.body;
                let is_nested = sub.is_nested;
                let ret_ty = &sub.ret_ty;
                let local_ov_idx = self
                    .design
                    .instance(self.inst_id)
                    .local_funcs
                    .get(&effective_sym)
                    .and_then(|list| {
                        list.iter().position(|(_, d)| match d {
                            Decl::Subprogram {
                                params: dp,
                                body: Some(_),
                                ..
                            } => {
                                dp.len() == params.len()
                                    && dp
                                        .iter()
                                        .zip(params)
                                        .all(|(a, b)| a.subtype.type_mark == b.subtype.type_mark)
                            }
                            _ => false,
                        })
                    });
                let pkg_ov_idx = self
                    .design
                    .pkg_subprograms
                    .get(&effective_sym)
                    .and_then(|list| {
                        list.iter().position(|(_, d)| match d {
                            Decl::Subprogram {
                                params: dp,
                                body: Some(_),
                                ..
                            } => {
                                dp.len() == params.len()
                                    && dp
                                        .iter()
                                        .zip(params)
                                        .all(|(a, b)| a.subtype.type_mark == b.subtype.type_mark)
                            }
                            _ => false,
                        })
                    });
                let mut saved_gconsts: Vec<(Symbol, Option<SimVal>)> = Vec::new();
                if let Some(ov_idx) = local_ov_idx {
                    if let Some(glist) = self
                        .design
                        .func_generic_consts
                        .get(&(self.inst_id, effective_sym, ov_idx))
                    {
                        for (k, v) in glist {
                            let prev = locals.insert(*k, const_to_simval(v));
                            saved_gconsts.push((*k, prev));
                        }
                    }
                    if let Some(alist) = self
                        .design
                        .func_subprog_aliases
                        .get(&(Some(self.inst_id), effective_sym, ov_idx))
                    {
                        for &(fsym_a, asym_a) in alist {
                            self.state.has_subprog_sig_alias = true;
                            let prev = locals.insert(fsym_a, SimVal::SubprogSigAlias(asym_a, None));
                            saved_gconsts.push((fsym_a, prev));
                        }
                    }
                } else if let Some(ov_idx) = pkg_ov_idx {
                    if let Some(glist) = self
                        .design
                        .pkg_func_generic_consts
                        .get(&(effective_sym, ov_idx))
                    {
                        for (k, v) in glist {
                            let prev = locals.insert(*k, const_to_simval(v));
                            saved_gconsts.push((*k, prev));
                        }
                    }
                    if let Some(alist) = self
                        .design
                        .func_subprog_aliases
                        .get(&(None, effective_sym, ov_idx))
                    {
                        for &(fsym_a, asym_a) in alist {
                            self.state.has_subprog_sig_alias = true;
                            let prev = locals.insert(fsym_a, SimVal::SubprogSigAlias(asym_a, None));
                            saved_gconsts.push((fsym_a, prev));
                        }
                    }
                }
                let eff_nested = is_nested || !saved_gconsts.is_empty();
                let eff_qpkg =
                    qual_pkg_sym.or_else(|| self.infer_active_pkg_inst(fn_fidx, effective_sym));
                let res = self.exec_blocking_subprogram_ex(
                    fn_fidx,
                    params,
                    decls,
                    stmts,
                    &vals,
                    args,
                    eff_qpkg,
                    eff_nested,
                    ret_ty.as_deref(),
                    locals,
                    Some(effective_sym),
                );
                for (k, prev) in saved_gconsts.into_iter().rev() {
                    if let Some(pv) = prev {
                        locals.insert(k, pv);
                    } else {
                        locals.remove(&k);
                    }
                }
                if let StepOutcome::Return(Some(v)) = res {
                    return v;
                }
                return SimVal::Null;
            }
            // Fallback for generic-mapped operator symbols (`cmp_fn => "="`, `op => "+"`)
            let eff_raw = self.design.interner.resolve(effective_sym);
            if eff_raw.starts_with('"') && eff_raw.ends_with('"') && eff_raw.len() >= 3 {
                let op_low = &eff_raw[1..eff_raw.len() - 1];
                if vals.len() == 2 {
                    let bin = match op_low {
                        "+" => Some(BinaryOp::Add),
                        "-" => Some(BinaryOp::Sub),
                        "*" => Some(BinaryOp::Mul),
                        "/" => Some(BinaryOp::Div),
                        "mod" => Some(BinaryOp::Mod),
                        "rem" => Some(BinaryOp::Rem),
                        "**" => Some(BinaryOp::Pow),
                        "&" => Some(BinaryOp::Concat),
                        "=" => Some(BinaryOp::Eq),
                        "/=" => Some(BinaryOp::Neq),
                        "<" => Some(BinaryOp::Lt),
                        "<=" => Some(BinaryOp::Le),
                        ">" => Some(BinaryOp::Gt),
                        ">=" => Some(BinaryOp::Ge),
                        "?=" => Some(BinaryOp::QEq),
                        "?/=" => Some(BinaryOp::QNeq),
                        "?<" => Some(BinaryOp::QLt),
                        "?<=" => Some(BinaryOp::QLe),
                        "?>" => Some(BinaryOp::QGt),
                        "?>=" => Some(BinaryOp::QGe),
                        "and" => Some(BinaryOp::And),
                        "or" => Some(BinaryOp::Or),
                        "nand" => Some(BinaryOp::Nand),
                        "nor" => Some(BinaryOp::Nor),
                        "xor" => Some(BinaryOp::Xor),
                        "xnor" => Some(BinaryOp::Xnor),
                        "sll" => Some(BinaryOp::Sll),
                        "srl" => Some(BinaryOp::Srl),
                        "sla" => Some(BinaryOp::Sla),
                        "sra" => Some(BinaryOp::Sra),
                        "rol" => Some(BinaryOp::Rol),
                        "ror" => Some(BinaryOp::Ror),
                        _ => None,
                    };
                    if let Some(bop) = bin {
                        return eval_binary_logical_array(self.state, bop, vals[0].clone(), vals[1].clone());
                    }
                } else if vals.len() == 1 {
                    let un = match op_low {
                        "+" => Some(UnaryOp::Plus),
                        "-" => Some(UnaryOp::Minus),
                        "abs" => Some(UnaryOp::Abs),
                        "not" => Some(UnaryOp::Not),
                        _ => None,
                    };
                    if let Some(uop) = un {
                        return eval_unary(uop, vals[0].clone());
                    }
                }
            }
            if prefer_user_overload
                && let Some(res) = self.eval_builtin_fn_call(fname, &vals, file_idx, args)
            {
                return res;
            }
            // Conversion to an enumeration type (`grapes(sour)`): closely related only to
            // itself, so the operand value is the result.
            if vals.len() == 1
                && matches!(vals[0], SimVal::Enum(..))
                && self.design.enum_type_variants.contains_key(&sym)
            {
                return vals[0].clone();
            }
            // Type conversion to a constrained array type (`b := bv10(a(1 to n))`): NVC
            // names the subtype, not the assignment target.
            if vals.len() == 1
                && self.state.strict_runtime
                && let Some((rfidx, range)) = self.design.array_type_bounds.get(&sym).cloned()
                && let Some(got) = Self::simval_array_len(&vals[0])
            {
                let (l, d, r) = self.eval_range_bounds(rfidx, &range, locals, depth + 1);
                let want = match d {
                    Dir::To => (r - l + 1).max(0),
                    Dir::Downto => (l - r + 1).max(0),
                };
                if got != want {
                    let tm = self.design.interner.resolve(sym).to_ascii_uppercase();
                    self.state.report_runtime_error(crate::state::fmt_length_mismatch(
                        "subtype",
                        Some(&tm),
                        got as usize,
                        want as usize,
                    ));
                    return SimVal::Null;
                }
            }
            // Local subtype type conversion (e.g. `subtype t is std_ulogic_vector(Arg'length-1 downto 0); sulv := t(Arg);`)
            if vals.len() == 1 {
                let local_sub = self.nested_decls.iter().rev().find_map(|(dfidx, ds, _)| {
                    ds.iter().find_map(|d| match d {
                        Decl::Subtype { name, ind, .. } if *name == sym => {
                            Some((*dfidx, ind.clone()))
                        }
                        _ => None,
                    })
                });
                if let Some((sfidx, ind)) = local_sub {
                    return self.materialize_typed_var(sfidx, &ind, Some(vals[0].clone()), locals);
                }
                if let Some(&is_signed) = self.design.vector_subtypes.get(&sym) {
                    let converted = match vals[0].clone() {
                        SimVal::LogicVec {
                            bits,
                            left,
                            dir,
                            right,
                            ..
                        } => SimVal::LogicVec {
                            bits,
                            left,
                            dir,
                            right,
                            signed: is_signed,
                        },
                        SimVal::Str(s) => {
                            SimVal::from_bin_str(&s, is_signed).unwrap_or(SimVal::Str(s))
                        }
                        other => other,
                    };
                    if self.report_if_outside_natural_index(sym, &converted) {
                        return SimVal::Null;
                    }
                    return converted;
                }
                if let Some((tb_fidx, range)) = self.design.scalar_type_ranges.get(&sym).cloned() {
                    if let RangeHir::Bounds { lhs, rhs, .. } = &range {
                        let lv = self.eval_expr_in(tb_fidx, *lhs, locals, depth + 1);
                        let rv = self.eval_expr_in(tb_fidx, *rhs, locals, depth + 1);
                        if matches!(lv, SimVal::Real(_)) || matches!(rv, SimVal::Real(_)) {
                            return SimVal::Real(simval_to_f64(&vals[0]));
                        }
                    }
                    let n = vals[0].to_int().unwrap_or(0);
                    if self.state.strict_runtime {
                        let (lo, dir, hi) =
                            self.eval_range_bounds(tb_fidx, &range, locals, depth + 1);
                        let (lo, hi) = if dir == Dir::To { (lo, hi) } else { (hi, lo) };
                        if n < lo || n > hi {
                            self.scalar_range_error_cold(n, sym, lo, hi);
                            return SimVal::Null;
                        }
                    }
                    return SimVal::Int(n);
                }
            }
        }

        // Fallback: index on complex prefix expression (including chained `access array`, e.g. `v_words(txn)(i)`).
        let mut cur = self.eval_expr_in(file_idx, prefix, locals, depth + 1);
        for a in args {
            let Some(idx_e) = a.actual else { continue };
            let mut derefs = 0usize;
            while let SimVal::Access(aid) = cur {
                derefs += 1;
                if derefs > 64 {
                    cur = SimVal::Null;
                    break;
                }
                cur = self.state.heap.get(aid).cloned().unwrap_or(SimVal::Null);
            }
            let idx = self
                .eval_expr_in(file_idx, idx_e, locals, depth + 1)
                .to_int()
                .unwrap_or(0);
            cur = eval_index(cur, idx);
        }
        cur
    }

    fn make_complex_rect(&self, re: f64, im: f64) -> Option<SimVal> {
        let re_s = self.design.interner.lookup_vhdl("re")?;
        let im_s = self.design.interner.lookup_vhdl("im")?;
        Some(SimVal::Record(vec![
            (re_s, SimVal::Real(re)),
            (im_s, SimVal::Real(im)),
        ]))
    }

    fn make_complex_polar(&self, mag: f64, ang: f64) -> Option<SimVal> {
        let mag_s = self.design.interner.lookup_vhdl("mag")?;
        let arg_s = self.design.interner.lookup_vhdl("arg")?;
        Some(SimVal::Record(vec![
            (mag_s, SimVal::Real(mag)),
            (arg_s, SimVal::Real(wrap_principal_value(ang))),
        ]))
    }

    fn extract_rect_fields(&self, v: &SimVal) -> Option<(f64, f64)> {
        let SimVal::Record(fields) = v else { return None };
        if fields.len() != 2 {
            return None;
        }
        let n0 = self.design.interner.resolve(fields[0].0);
        let n1 = self.design.interner.resolve(fields[1].0);
        if n0 == "re" && n1 == "im" {
            Some((simval_to_f64(&fields[0].1), simval_to_f64(&fields[1].1)))
        } else if n0 == "im" && n1 == "re" {
            Some((simval_to_f64(&fields[1].1), simval_to_f64(&fields[0].1)))
        } else {
            None
        }
    }

    fn extract_polar_fields(&self, v: &SimVal) -> Option<(f64, f64)> {
        let SimVal::Record(fields) = v else { return None };
        if fields.len() != 2 {
            return None;
        }
        let n0 = self.design.interner.resolve(fields[0].0);
        let n1 = self.design.interner.resolve(fields[1].0);
        if n0 == "mag" && n1 == "arg" {
            Some((simval_to_f64(&fields[0].1), simval_to_f64(&fields[1].1)))
        } else if n0 == "arg" && n1 == "mag" {
            Some((simval_to_f64(&fields[1].1), simval_to_f64(&fields[0].1)))
        } else {
            None
        }
    }

    /// Extract `(re, im, is_polar)` from a `complex` or `complex_polar` value.
    fn extract_complex_as_rect(&self, v: &SimVal) -> Option<(f64, f64, bool)> {
        if let Some((re, im)) = self.extract_rect_fields(v) {
            Some((re, im, false))
        } else if let Some((mag, ang)) = self.extract_polar_fields(v) {
            Some((mag * ang.cos(), mag * ang.sin(), true))
        } else {
            None
        }
    }

    fn finish_complex(&self, re: f64, im: f64, as_polar: bool) -> Option<SimVal> {
        if as_polar {
            let mag = re.hypot(im);
            let ang = if re == 0.0 && im == 0.0 {
                0.0
            } else {
                im.atan2(re)
            };
            self.make_complex_polar(mag, ang)
        } else {
            self.make_complex_rect(re, im)
        }
    }

    fn eval_complex_unary(&self, op: UnaryOp, rv: &SimVal) -> Option<SimVal> {
        match op {
            UnaryOp::Plus => {
                if self.extract_complex_as_rect(rv).is_some() {
                    Some(rv.clone())
                } else {
                    None
                }
            }
            UnaryOp::Minus => {
                if let Some((mag, ang)) = self.extract_polar_fields(rv) {
                    self.make_complex_polar(mag, wrap_principal_value(ang + std::f64::consts::PI))
                } else {
                    let (re, im) = self.extract_rect_fields(rv)?;
                    self.make_complex_rect(-re, -im)
                }
            }
            UnaryOp::Abs => {
                if let Some((mag, _)) = self.extract_polar_fields(rv) {
                    Some(SimVal::Real(mag))
                } else {
                    let (re, im) = self.extract_rect_fields(rv)?;
                    Some(SimVal::Real(re.hypot(im)))
                }
            }
            _ => None,
        }
    }

    fn eval_complex_binary(&self, op: BinaryOp, lv: &SimVal, rv: &SimVal) -> Option<SimVal> {
        if matches!(op, BinaryOp::Eq | BinaryOp::Neq) {
            if let (Some((m1, a1)), Some((m2, a2))) =
                (self.extract_polar_fields(lv), self.extract_polar_fields(rv))
            {
                let eq = (m1 == 0.0 && m2 == 0.0)
                    || (m1 == m2 && wrap_principal_value(a1) == wrap_principal_value(a2));
                return Some(SimVal::Bool(if op == BinaryOp::Eq { eq } else { !eq }));
            }
            return None;
        }
        if !matches!(op, BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div) {
            return None;
        }
        let l_c = self.extract_complex_as_rect(lv);
        let r_c = self.extract_complex_as_rect(rv);
        if l_c.is_none() && r_c.is_none() {
            return None;
        }
        let (ar, ai, lp) = match l_c {
            Some(t) => t,
            None => (simval_to_f64(lv), 0.0, false),
        };
        let (br, bi, rp) = match r_c {
            Some(t) => t,
            None => (simval_to_f64(rv), 0.0, false),
        };
        let out_polar = match (l_c.is_some(), r_c.is_some()) {
            (true, true) => lp && rp,
            (true, false) => lp,
            (false, true) => rp,
            (false, false) => false,
        };
        let (re, im) = match op {
            BinaryOp::Add => (ar + br, ai + bi),
            BinaryOp::Sub => (ar - br, ai - bi),
            BinaryOp::Mul => (ar * br - ai * bi, ar * bi + ai * br),
            BinaryOp::Div => {
                let denom = br * br + bi * bi;
                if denom == 0.0 {
                    if self.state.strict_runtime {
                        return None;
                    }
                    (0.0, 0.0)
                } else {
                    ((ar * br + ai * bi) / denom, (ai * br - ar * bi) / denom)
                }
            }
            _ => return None,
        };
        self.finish_complex(re, im, out_polar)
    }

    fn eval_complex_math_fn(&self, fname: &str, args: &[SimVal]) -> Option<SimVal> {
        let (x, y, is_polar) = self.extract_complex_as_rect(args.first()?)?;
        let (re, im) = match fname {
            "sqrt" => {
                let mag = x.hypot(y);
                let ang = if x == 0.0 && y == 0.0 {
                    0.0
                } else {
                    y.atan2(x)
                };
                let sr = mag.sqrt();
                let ha = ang * 0.5;
                (sr * ha.cos(), sr * ha.sin())
            }
            "exp" => {
                let ex = x.exp();
                (ex * y.cos(), ex * y.sin())
            }
            "log" => {
                let mag = x.hypot(y);
                let ang = y.atan2(x);
                let (lr, li) = (mag.ln(), ang);
                if let Some(base_v) = args.get(1) {
                    let lb = simval_to_f64(base_v).ln();
                    (lr / lb, li / lb)
                } else {
                    (lr, li)
                }
            }
            "log2" => {
                let lb = std::f64::consts::LN_2;
                (x.hypot(y).ln() / lb, y.atan2(x) / lb)
            }
            "log10" => {
                let lb = std::f64::consts::LN_10;
                (x.hypot(y).ln() / lb, y.atan2(x) / lb)
            }
            "sin" => (x.sin() * y.cosh(), x.cos() * y.sinh()),
            "cos" => (x.cos() * y.cosh(), -x.sin() * y.sinh()),
            "sinh" => (x.sinh() * y.cos(), x.cosh() * y.sin()),
            "cosh" => (x.cosh() * y.cos(), x.sinh() * y.sin()),
            _ => return None,
        };
        self.finish_complex(re, im, is_polar)
    }

    fn eval_builtin_fn_call(
        &mut self,
        fname: &str,
        vals: &[SimVal],
        file_idx: usize,
        args: &[Assoc],
    ) -> Option<SimVal> {
        if fname == "to_string" && vals.len() == 1 {
            let hint = args
                .first()
                .and_then(|a| a.actual)
                .and_then(|e| self.physical_base_unit_name(file_idx, e));
            return Some(SimVal::Str(format_predef_to_string_1(
                &vals[0],
                hint.as_deref(),
            )));
        }
        self.eval_builtin_fn(fname, vals)
    }

    fn physical_base_unit_name(&self, file_idx: usize, expr: ExprId) -> Option<String> {
        let hir = self.design.hir_files.get(file_idx)?;
        match &hir.expr(expr).kind {
            Expr::Paren(inner) => self.physical_base_unit_name(file_idx, *inner),
            Expr::PhysicalLit { unit, .. } | Expr::Name(unit) => self
                .design
                .physical_base_units
                .get(unit)
                .map(|s| self.design.interner.resolve(*s).to_owned()),
            Expr::Qualified { expr, .. } => self.physical_base_unit_name(file_idx, *expr),
            _ => None,
        }
    }

    fn eval_builtin_fn(&mut self, fname: &str, args: &[SimVal]) -> Option<SimVal> {
        match fname {
            "std_match" if args.len() >= 2 => Some(SimVal::Bool(simval_std_match(&args[0], &args[1]))),
            "conv_integer" if !args.is_empty() => Some(SimVal::Int(args[0].to_int().unwrap_or(0))),
            "conv_std_logic_vector" | "conv_unsigned" if args.len() >= 2 => {
                let w = args[1].to_int().unwrap_or(0).max(0) as usize;
                match &args[0] {
                    SimVal::LogicVec { .. } => Some(args[0].resize_vec(w)),
                    other => Some(SimVal::from_unsigned_int(other.to_int().unwrap_or(0) as u64, w)),
                }
            }
            "conv_signed" if args.len() >= 2 => {
                let w = args[1].to_int().unwrap_or(0).max(0) as usize;
                match &args[0] {
                    SimVal::LogicVec { .. } => Some(args[0].resize_vec(w)),
                    other => Some(SimVal::from_signed_int(other.to_int().unwrap_or(0), w)),
                }
            }
            "minimum" if args.len() == 2 => {
                if let (
                    SimVal::LogicVec { bits: lb, signed: ls, .. },
                    SimVal::LogicVec { bits: rb, signed: rs, .. },
                ) = (&args[0], &args[1])
                {
                    let is_s = *ls || *rs;
                    let is_num = is_s
                        || self.file_imports_numeric_slv(self.file_idx)
                        || self.design.file_imported_pkgs.get(self.file_idx).is_some_and(|pkgs| {
                            pkgs.iter().any(|&p| {
                                matches!(
                                    self.design.interner.resolve(p),
                                    "numeric_std" | "numeric_bit"
                                )
                            })
                        });
                    if !is_num {
                        let lt = lb.iter().map(|b| *b as u8).cmp(rb.iter().map(|b| *b as u8))
                            == std::cmp::Ordering::Less;
                        return Some(if lt { args[0].clone() } else { args[1].clone() });
                    }
                    if lb.is_empty() || rb.is_empty() {
                        return Some(SimVal::LogicVec {
                            bits: SmallBits::new(),
                            left: -1,
                            dir: Dir::Downto,
                            right: 0,
                            signed: is_s,
                        });
                    }
                    let w = lb.len().max(rb.len());
                    let lt = eval_binary(BinaryOp::Lt, args[0].clone(), args[1].clone()).to_bool();
                    let winner = if lt { &args[0] } else { &args[1] };
                    return Some(winner.resize_vec(w));
                }
                let lt = eval_binary(BinaryOp::Lt, args[0].clone(), args[1].clone()).to_bool();
                Some(if lt { args[0].clone() } else { args[1].clone() })
            }
            "maximum" if args.len() == 2 => {
                if let (
                    SimVal::LogicVec { bits: lb, signed: ls, .. },
                    SimVal::LogicVec { bits: rb, signed: rs, .. },
                ) = (&args[0], &args[1])
                {
                    let is_s = *ls || *rs;
                    let is_num = is_s
                        || self.file_imports_numeric_slv(self.file_idx)
                        || self.design.file_imported_pkgs.get(self.file_idx).is_some_and(|pkgs| {
                            pkgs.iter().any(|&p| {
                                matches!(
                                    self.design.interner.resolve(p),
                                    "numeric_std" | "numeric_bit"
                                )
                            })
                        });
                    if !is_num {
                        let gt = lb.iter().map(|b| *b as u8).cmp(rb.iter().map(|b| *b as u8))
                            == std::cmp::Ordering::Greater;
                        return Some(if gt { args[0].clone() } else { args[1].clone() });
                    }
                    if lb.is_empty() || rb.is_empty() {
                        return Some(SimVal::LogicVec {
                            bits: SmallBits::new(),
                            left: -1,
                            dir: Dir::Downto,
                            right: 0,
                            signed: is_s,
                        });
                    }
                    let w = lb.len().max(rb.len());
                    let gt = eval_binary(BinaryOp::Gt, args[0].clone(), args[1].clone()).to_bool();
                    let winner = if gt { &args[0] } else { &args[1] };
                    return Some(winner.resize_vec(w));
                }
                let gt = eval_binary(BinaryOp::Gt, args[0].clone(), args[1].clone()).to_bool();
                Some(if gt { args[0].clone() } else { args[1].clone() })
            }
            "minimum" | "maximum" if args.len() == 1 => {
                let is_max = fname == "maximum";
                match &args[0] {
                    SimVal::Array { elems, .. } if !elems.is_empty() => {
                        let mut best = elems[0].clone();
                        for el in &elems[1..] {
                            let op = if is_max { BinaryOp::Gt } else { BinaryOp::Lt };
                            if eval_binary(op, el.clone(), best.clone()).to_bool() {
                                best = el.clone();
                            }
                        }
                        Some(best)
                    }
                    SimVal::LogicVec { bits, .. } if !bits.is_empty() => {
                        let mut best = bits[0];
                        for &b in &bits[1..] {
                            if (is_max && (b as u8) > (best as u8))
                                || (!is_max && (b as u8) < (best as u8))
                            {
                                best = b;
                            }
                        }
                        Some(SimVal::Logic(best))
                    }
                    SimVal::Str(s) if !s.is_empty() => {
                        let ch = if is_max {
                            s.chars().max().unwrap_or('\0')
                        } else {
                            s.chars().min().unwrap_or('\0')
                        };
                        Some(SimVal::Str(ch.to_string()))
                    }
                    _ => None,
                }
            }
            "std_logic_vector" | "std_ulogic_vector" | "bit_vector" => {
                self.builtin_ieee_vector_conv(args, false)
            }
            "unsigned" | "unresolved_unsigned" => {
                self.builtin_ieee_vector_conv(args, false)
            }
            "signed" | "unresolved_signed" => {
                self.builtin_ieee_vector_conv(args, true)
            }
            "std_logic" | "std_ulogic" | "bit" => match args.first()? {
                SimVal::Logic(l) => Some(SimVal::Logic(*l)),
                SimVal::Str(s) => s.chars().next().and_then(Logic9::from_char).map(SimVal::Logic),
                SimVal::Int(n) => Some(SimVal::Logic(if *n != 0 {
                    Logic9::One
                } else {
                    Logic9::Zero
                })),
                SimVal::Bool(b) => Some(SimVal::Logic(if *b { Logic9::One } else { Logic9::Zero })),
                _ => None,
            },
            "character" => match args.first()? {
                SimVal::Str(s) => Some(SimVal::Str(s.chars().next().unwrap_or('\0').to_string())),
                SimVal::Logic(l) => Some(SimVal::Str(l.to_char().to_string())),
                _ => None,
            },
            "boolean" => Some(SimVal::Bool(args.first()?.to_bool())),
            "integer" | "natural" | "positive" => Some(SimVal::Int(match args.first()? {
                SimVal::Real(r) => r.round() as i64,
                other => other.to_int().unwrap_or(0),
            })),
            "real" => Some(SimVal::Real(match args.first()? {
                SimVal::Real(r) => *r,
                other => other.to_int().unwrap_or(0) as f64,
            })),
            // IEEE 1076.2 `ieee.math_complex` functions
            "cmplx" if !args.is_empty() => {
                let re = simval_to_f64(&args[0]);
                let im = args.get(1).map_or(0.0, simval_to_f64);
                self.make_complex_rect(re, im)
            }
            "get_principal_value" if !args.is_empty() => {
                Some(SimVal::Real(wrap_principal_value(simval_to_f64(&args[0]))))
            }
            "complex_to_polar" if !args.is_empty() => {
                let (re, im, _) = self.extract_complex_as_rect(&args[0])?;
                let mag = re.hypot(im);
                let ang = if re == 0.0 && im == 0.0 {
                    0.0
                } else {
                    im.atan2(re)
                };
                self.make_complex_polar(mag, ang)
            }
            "polar_to_complex" if !args.is_empty() => {
                let (re, im, _) = self.extract_complex_as_rect(&args[0])?;
                self.make_complex_rect(re, im)
            }
            "arg" if !args.is_empty() => {
                if let Some((mag, ang)) = self.extract_polar_fields(&args[0]) {
                    let _ = mag;
                    Some(SimVal::Real(ang))
                } else {
                    let (re, im) = self.extract_rect_fields(&args[0])?;
                    Some(SimVal::Real(if re == 0.0 && im == 0.0 {
                        0.0
                    } else {
                        im.atan2(re)
                    }))
                }
            }
            "conj" if !args.is_empty() => {
                if let Some((mag, ang)) = self.extract_polar_fields(&args[0]) {
                    self.make_complex_polar(mag, wrap_principal_value(-ang))
                } else {
                    let (re, im) = self.extract_rect_fields(&args[0])?;
                    self.make_complex_rect(re, -im)
                }
            }
            "sqrt" | "exp" | "log" | "log2" | "log10" | "sin" | "cos" | "sinh" | "cosh"
                if matches!(args.first(), Some(SimVal::Record(_))) =>
            {
                self.eval_complex_math_fn(fname, args)
            }
            // IEEE 1076.2 `ieee.math_real` functions
            "sqrt" => Some(SimVal::Real(simval_to_f64(args.first()?).sqrt())),
            "cbrt" => Some(SimVal::Real(simval_to_f64(args.first()?).cbrt())),
            "exp" => Some(SimVal::Real(simval_to_f64(args.first()?).exp())),
            "log" if args.len() >= 2 => {
                let x = simval_to_f64(&args[0]);
                let b = simval_to_f64(&args[1]);
                Some(SimVal::Real(x.log(b)))
            }
            "log" => Some(SimVal::Real(simval_to_f64(args.first()?).ln())),
            "log2" if matches!(args.first(), Some(SimVal::Real(_))) => {
                Some(SimVal::Real(simval_to_f64(args.first()?).log2()))
            }
            "log10" => Some(SimVal::Real(simval_to_f64(args.first()?).log10())),
            "sin" => Some(SimVal::Real(simval_to_f64(args.first()?).sin())),
            "cos" => Some(SimVal::Real(simval_to_f64(args.first()?).cos())),
            "tan" => Some(SimVal::Real(simval_to_f64(args.first()?).tan())),
            "arcsin" => Some(SimVal::Real(simval_to_f64(args.first()?).asin())),
            "arccos" => Some(SimVal::Real(simval_to_f64(args.first()?).acos())),
            "arctan" if args.len() >= 2 => {
                let y = simval_to_f64(&args[0]);
                let x = simval_to_f64(&args[1]);
                Some(SimVal::Real(y.atan2(x)))
            }
            "arctan" => Some(SimVal::Real(simval_to_f64(args.first()?).atan())),
            "sinh" => Some(SimVal::Real(simval_to_f64(args.first()?).sinh())),
            "cosh" => Some(SimVal::Real(simval_to_f64(args.first()?).cosh())),
            "tanh" => Some(SimVal::Real(simval_to_f64(args.first()?).tanh())),
            "floor" => Some(SimVal::Real(simval_to_f64(args.first()?).floor())),
            "ceil" => Some(SimVal::Real(simval_to_f64(args.first()?).ceil())),
            "round" => Some(SimVal::Real(simval_to_f64(args.first()?).round())),
            "trunc" => Some(SimVal::Real(simval_to_f64(args.first()?).trunc())),
            "sign" => {
                let x = simval_to_f64(args.first()?);
                Some(SimVal::Real(if x > 0.0 { 1.0 } else if x < 0.0 { -1.0 } else { 0.0 }))
            }
            "realmax" if args.len() >= 2 => {
                Some(SimVal::Real(simval_to_f64(&args[0]).max(simval_to_f64(&args[1]))))
            }
            "realmin" if args.len() >= 2 => {
                Some(SimVal::Real(simval_to_f64(&args[0]).min(simval_to_f64(&args[1]))))
            }
            "string" => Some(SimVal::Str(args.first()?.to_bit_string())),
            "to_unsigned" if args.len() >= 2 => {
                let val = args[0].to_int().unwrap_or(0) as u64;
                let width = match &args[1] {
                    SimVal::LogicVec { bits, .. } => bits.len(),
                    other => other.to_int().unwrap_or(0).max(0) as usize,
                };
                Some(SimVal::from_unsigned_int(val, width))
            }
            "to_signed" if args.len() >= 2 => {
                let val = args[0].to_int().unwrap_or(0);
                let width = match &args[1] {
                    SimVal::LogicVec { bits, .. } => bits.len(),
                    other => other.to_int().unwrap_or(0).max(0) as usize,
                };
                Some(SimVal::from_signed_int(val, width))
            }
            "to_integer" => {
                let first = args.first()?;
                if let SimVal::LogicVec { right, .. } = first
                    && *right < 0 {
                        return Some(SimVal::Int(fixed_or_float_to_f64(first).round() as i64));
                    }
                Some(SimVal::Int(first.to_int().unwrap_or(0)))
            }
            "to_sfixed" if args.len() >= 2 => {
                let (l, r) = if args.len() >= 3 {
                    (args[1].to_int().unwrap_or(0), args[2].to_int().unwrap_or(0))
                } else if let SimVal::LogicVec { left, right, .. } = &args[1] {
                    (*left, *right)
                } else {
                    (args[1].to_int().unwrap_or(0), 0)
                };
                if let SimVal::LogicVec { bits, right: ar, .. } = &args[0]
                    && *ar >= 0 && bits.len() == (l - r + 1).max(0) as usize {
                        return Some(SimVal::LogicVec {
                            bits: bits.clone(),
                            left: l,
                            dir: Dir::Downto,
                            right: r,
                            signed: true,
                        });
                    }
                Some(encode_fixed_f64(simval_to_f64(&args[0]), l, r, true))
            }
            "to_ufixed" if args.len() >= 2 => {
                let (l, r) = if args.len() >= 3 {
                    (args[1].to_int().unwrap_or(0), args[2].to_int().unwrap_or(0))
                } else if let SimVal::LogicVec { left, right, .. } = &args[1] {
                    (*left, *right)
                } else {
                    (args[1].to_int().unwrap_or(0), 0)
                };
                if let SimVal::LogicVec { bits, right: ar, .. } = &args[0]
                    && *ar >= 0 && bits.len() == (l - r + 1).max(0) as usize {
                        return Some(SimVal::LogicVec {
                            bits: bits.clone(),
                            left: l,
                            dir: Dir::Downto,
                            right: r,
                            signed: false,
                        });
                    }
                Some(encode_fixed_f64(simval_to_f64(&args[0]), l, r, false))
            }
            "to_float" if !args.is_empty() => {
                let (exp_w, frac_w) = if args.len() >= 3 {
                    (args[1].to_int().unwrap_or(8), args[2].to_int().unwrap_or(23))
                } else if args.len() == 2 {
                    if let SimVal::LogicVec { left, right, .. } = &args[1] {
                        (*left, -*right)
                    } else {
                        (8, 23)
                    }
                } else {
                    (8, 23)
                };
                Some(encode_ieee_float(simval_to_f64(&args[0]), exp_w, frac_w))
            }
            "to_real" if !args.is_empty() => Some(SimVal::Real(fixed_or_float_to_f64(&args[0]))),
            "to_slv"
            | "to_sulv"
            | "to_stdlogicvector"
            | "to_stdulogicvector"
            | "to_std_logic_vector"
            | "to_std_ulogic_vector"
                if !args.is_empty() =>
            {
                if args.len() >= 2 && matches!(&args[0], SimVal::Int(_)) {
                    let val = args[0].to_int().unwrap_or(0) as u64;
                    let width = match &args[1] {
                        SimVal::LogicVec { bits, .. } => bits.len(),
                        other => other.to_int().unwrap_or(0).max(0) as usize,
                    };
                    Some(SimVal::from_unsigned_int(val, width))
                } else if let SimVal::LogicVec { bits, .. } = &args[0] {
                    let w = bits.len();
                    Some(SimVal::LogicVec {
                        bits: bits.clone(),
                        left: (w as i64 - 1).max(0),
                        dir: Dir::Downto,
                        right: 0,
                        signed: false,
                    })
                } else {
                    Some(args[0].clone())
                }
            }
            "scalb" if args.len() >= 2 => {
                let shift = args[1].to_int().unwrap_or(0);
                if let SimVal::LogicVec {
                    bits,
                    left,
                    dir,
                    right,
                    signed,
                } = &args[0]
                {
                    return Some(SimVal::LogicVec {
                        bits: bits.clone(),
                        left: left + shift,
                        dir: *dir,
                        right: right + shift,
                        signed: *signed,
                    });
                }
                None
            }
            "resize" if args.len() >= 3 => {
                // `ieee.fixed_pkg.resize(arg, left_index, right_index)` / `float_pkg.resize`
                let l = args[1].to_int().unwrap_or(0);
                let r = args[2].to_int().unwrap_or(0);
                if is_ieee_float_vec(&args[0]) && r > 0 {
                    Some(encode_ieee_float(fixed_or_float_to_f64(&args[0]), l, r))
                } else {
                    let signed = matches!(&args[0], SimVal::LogicVec { signed: true, .. });
                    Some(encode_fixed_f64(fixed_or_float_to_f64(&args[0]), l, r, signed))
                }
            }
            "resize" if args.len() >= 2 => {
                if let (
                    SimVal::LogicVec {
                        right: ar, signed, ..
                    },
                    SimVal::LogicVec {
                        left: tl,
                        right: tr,
                        ..
                    },
                ) = (&args[0], &args[1])
                    && (*ar < 0 || *tr < 0) {
                        return Some(encode_fixed_f64(
                            fixed_or_float_to_f64(&args[0]),
                            *tl,
                            *tr,
                            *signed,
                        ));
                    }
                let w = match &args[1] {
                    SimVal::LogicVec { bits, .. } => bits.len(),
                    other => other.to_int().unwrap_or(0).max(0) as usize,
                };
                Some(args[0].resize_vec(w))
            }
            "shift_left" if args.len() >= 2 => {
                let n = args[1].to_int().unwrap_or(0).max(0) as usize;
                if let SimVal::LogicVec {
                    bits,
                    left,
                    dir,
                    right,
                    signed,
                } = &args[0]
                {
                    let len = bits.len();
                    let mut out = SmallBits::filled(Logic9::Zero, len);
                    for i in n..len {
                        out[i - n] = bits[i];
                    }
                    return Some(SimVal::LogicVec {
                        bits: out,
                        left: *left,
                        dir: *dir,
                        right: *right,
                        signed: *signed,
                    });
                }
                None
            }
            "shift_right" if args.len() >= 2 => {
                let n = args[1].to_int().unwrap_or(0).max(0) as usize;
                if let SimVal::LogicVec {
                    bits,
                    left,
                    dir,
                    right,
                    signed,
                } = &args[0]
                {
                    let len = bits.len();
                    let fill = if *signed {
                        bits.first().copied().unwrap_or(Logic9::Zero)
                    } else {
                        Logic9::Zero
                    };
                    let mut out = SmallBits::filled(fill, len);
                    for i in 0..len.saturating_sub(n) {
                        out[i + n] = bits[i];
                    }
                    return Some(SimVal::LogicVec {
                        bits: out,
                        left: *left,
                        dir: *dir,
                        right: *right,
                        signed: *signed,
                    });
                }
                None
            }
            "rotate_left" if args.len() >= 2 => {
                let n = args[1].to_int().unwrap_or(0).max(0) as usize;
                if let SimVal::LogicVec {
                    bits,
                    left,
                    dir,
                    right,
                    signed,
                } = &args[0]
                {
                    let len = bits.len();
                    let mut out = SmallBits::filled(Logic9::Zero, len);
                    if len > 0 {
                        let rot = n % len;
                        for i in 0..len {
                            out[i] = bits[(i + rot) % len];
                        }
                    }
                    return Some(SimVal::LogicVec {
                        bits: out,
                        left: *left,
                        dir: *dir,
                        right: *right,
                        signed: *signed,
                    });
                }
                None
            }
            "rotate_right" if args.len() >= 2 => {
                let n = args[1].to_int().unwrap_or(0).max(0) as usize;
                if let SimVal::LogicVec {
                    bits,
                    left,
                    dir,
                    right,
                    signed,
                } = &args[0]
                {
                    let len = bits.len();
                    let mut out = SmallBits::filled(Logic9::Zero, len);
                    if len > 0 {
                        let rot = n % len;
                        for i in 0..len {
                            out[(i + rot) % len] = bits[i];
                        }
                    }
                    return Some(SimVal::LogicVec {
                        bits: out,
                        left: *left,
                        dir: *dir,
                        right: *right,
                        signed: *signed,
                    });
                }
                None
            }
            "to_01" => {
                let xmap = args
                    .get(1)
                    .and_then(|v| match v {
                        SimVal::Logic(l) => Some(*l),
                        _ => None,
                    })
                    .unwrap_or(Logic9::Zero);
                match args.first()? {
                    SimVal::Logic(l) => Some(SimVal::Logic(match l {
                        Logic9::Zero | Logic9::L => Logic9::Zero,
                        Logic9::One | Logic9::H => Logic9::One,
                        _ => xmap,
                    })),
                    SimVal::LogicVec {
                        bits,
                        left,
                        dir,
                        right,
                        signed,
                    } => {
                        // IEEE 1076-2008 `std_logic_1164.to_01` & `numeric_std.to_01`:
                        // if ANY element is metalogical, the ENTIRE result is `(others => xmap)`.
                        let has_meta = bits
                            .iter()
                            .any(|b| !matches!(b, Logic9::Zero | Logic9::One | Logic9::L | Logic9::H));
                        let out = if has_meta {
                            SmallBits::filled(xmap, bits.len())
                        } else {
                            let mut buf = SmallBits::filled(Logic9::Zero, bits.len());
                            for (d, &b) in buf.iter_mut().zip(bits.iter()) {
                                *d = match b {
                                    Logic9::One | Logic9::H => Logic9::One,
                                    _ => Logic9::Zero,
                                };
                            }
                            buf
                        };
                        Some(SimVal::LogicVec {
                            bits: out,
                            left: *left,
                            dir: *dir,
                            right: *right,
                            signed: *signed,
                        })
                    }
                    other => Some(other.clone()),
                }
            }
            "to_bit" | "to_bitvector" | "to_bv" | "to_bit_vector" => {
                if args.len() >= 2 && matches!(args.first(), Some(SimVal::Int(_))) {
                    let val = args[0].to_int().unwrap_or(0) as u64;
                    let width = match &args[1] {
                        SimVal::LogicVec { bits, .. } => bits.len(),
                        other => other.to_int().unwrap_or(0).max(0) as usize,
                    };
                    return Some(SimVal::from_unsigned_int(val, width));
                }
                let xmap = args
                    .get(1)
                    .and_then(|v| match v {
                        SimVal::Logic(l) => Some(*l),
                        _ => None,
                    })
                    .unwrap_or(Logic9::Zero);
                match args.first()? {
                    SimVal::Logic(l) => Some(SimVal::Logic(match l {
                        Logic9::Zero | Logic9::L => Logic9::Zero,
                        Logic9::One | Logic9::H => Logic9::One,
                        _ => xmap,
                    })),
                    SimVal::LogicVec {
                        bits,
                        left,
                        dir,
                        right,
                        signed,
                    } => {
                        let mut out = SmallBits::filled(Logic9::Zero, bits.len());
                        for (d, &b) in out.iter_mut().zip(bits.iter()) {
                            *d = match b {
                                Logic9::Zero | Logic9::L => Logic9::Zero,
                                Logic9::One | Logic9::H => Logic9::One,
                                _ => xmap,
                            };
                        }
                        Some(SimVal::LogicVec {
                            bits: out,
                            left: *left,
                            dir: *dir,
                            right: *right,
                            signed: *signed,
                        })
                    }
                    other => Some(other.clone()),
                }
            }
            "to_x01" => match args.first()? {
                SimVal::Logic(l) => Some(SimVal::Logic(l.to_x01())),
                SimVal::LogicVec {
                    bits,
                    left,
                    dir,
                    right,
                    signed,
                } => {
                    let mut out = SmallBits::filled(Logic9::Zero, bits.len());
                    for (d, &b) in out.iter_mut().zip(bits.iter()) {
                        *d = b.to_x01();
                    }
                    Some(SimVal::LogicVec {
                        bits: out,
                        left: *left,
                        dir: *dir,
                        right: *right,
                        signed: *signed,
                    })
                }
                other => Some(other.clone()),
            },
            "to_x01z" => {
                let map_b = |b: Logic9| match b {
                    Logic9::Zero | Logic9::L => Logic9::Zero,
                    Logic9::One | Logic9::H => Logic9::One,
                    Logic9::Z => Logic9::Z,
                    _ => Logic9::X,
                };
                match args.first()? {
                    SimVal::Logic(l) => Some(SimVal::Logic(map_b(*l))),
                    SimVal::LogicVec {
                        bits,
                        left,
                        dir,
                        right,
                        signed,
                    } => {
                        let mut out = SmallBits::filled(Logic9::Zero, bits.len());
                        for (d, &b) in out.iter_mut().zip(bits.iter()) {
                            *d = map_b(b);
                        }
                        Some(SimVal::LogicVec {
                            bits: out,
                            left: *left,
                            dir: *dir,
                            right: *right,
                            signed: *signed,
                        })
                    }
                    other => Some(other.clone()),
                }
            }
            "to_ux01" => {
                let map_b = |b: Logic9| match b {
                    Logic9::U => Logic9::U,
                    Logic9::Zero | Logic9::L => Logic9::Zero,
                    Logic9::One | Logic9::H => Logic9::One,
                    _ => Logic9::X,
                };
                match args.first()? {
                    SimVal::Logic(l) => Some(SimVal::Logic(map_b(*l))),
                    SimVal::LogicVec {
                        bits,
                        left,
                        dir,
                        right,
                        signed,
                    } => {
                        let mut out = SmallBits::filled(Logic9::Zero, bits.len());
                        for (d, &b) in out.iter_mut().zip(bits.iter()) {
                            *d = map_b(b);
                        }
                        Some(SimVal::LogicVec {
                            bits: out,
                            left: *left,
                            dir: *dir,
                            right: *right,
                            signed: *signed,
                        })
                    }
                    other => Some(other.clone()),
                }
            }
            "to_stdulogic" => match args.first()? {
                SimVal::Bool(b) => Some(SimVal::Logic(if *b { Logic9::One } else { Logic9::Zero })),
                other => Some(other.clone()),
            },
            "justify" if !args.is_empty() => {
                let s = args[0].to_bit_string();
                let is_left = args.get(1).is_some_and(|v| match v {
                    SimVal::Enum(_, raw) => raw.eq_ignore_ascii_case("left"),
                    SimVal::Int(n) => *n == 1,
                    _ => false,
                });
                let field = args.get(2).and_then(SimVal::to_int).unwrap_or(0).max(0) as usize;
                let out = if field <= s.len() {
                    s
                } else {
                    let pad = " ".repeat(field - s.len());
                    if is_left {
                        format!("{s}{pad}")
                    } else {
                        format!("{pad}{s}")
                    }
                };
                Some(SimVal::Str(out))
            }
            "find_leftmost" if args.len() >= 2 => {
                if let (
                    SimVal::LogicVec {
                        bits, left, dir, ..
                    },
                    SimVal::Logic(target),
                ) = (&args[0], &args[1])
                {
                    let step = if *dir == Dir::To { 1i64 } else { -1i64 };
                    for (i, &b) in bits.iter().enumerate() {
                        if b == *target {
                            return Some(SimVal::Int(*left + (i as i64) * step));
                        }
                    }
                    return Some(SimVal::Int(-1));
                }
                Some(SimVal::Int(-1))
            }
            "find_rightmost" if args.len() >= 2 => {
                if let (
                    SimVal::LogicVec {
                        bits, left, dir, ..
                    },
                    SimVal::Logic(target),
                ) = (&args[0], &args[1])
                {
                    let step = if *dir == Dir::To { 1i64 } else { -1i64 };
                    for (i, &b) in bits.iter().enumerate().rev() {
                        if b == *target {
                            return Some(SimVal::Int(*left + (i as i64) * step));
                        }
                    }
                    return Some(SimVal::Int(-1));
                }
                Some(SimVal::Int(-1))
            }
            "is_x" => match args.first()? {
                SimVal::Logic(l) => Some(SimVal::Bool(l.is_x())),
                SimVal::LogicVec { bits, .. } => Some(SimVal::Bool(bits.iter().any(|b| b.is_x()))),
                _ => Some(SimVal::Bool(false)),
            },
            "to_string" | "to_bstring" | "to_binary_string" => {
                if fname == "to_string" && args.len() >= 2 {
                    return Some(SimVal::Str(format_predef_to_string(&args[0], &args[1])));
                }
                if fname == "to_string" {
                    return Some(SimVal::Str(format_predef_to_string_1(args.first()?, None)));
                }
                Some(SimVal::Str(args.first()?.to_bit_string()))
            }
            "to_hstring" | "to_hex_string" => {
                let bstr = args.first()?.to_bit_string();
                let rem = bstr.len() % 4;
                let pad = (4 - rem) % 4;
                let pad_ch = if rem > 0 && bstr.as_bytes()[..rem].iter().all(|&b| b == b'Z') {
                    "Z"
                } else {
                    "0"
                };
                let padded = format!("{}{bstr}", pad_ch.repeat(pad));
                let mut out = String::new();
                for chunk in padded.as_bytes().chunks(4) {
                    let mut v = 0u8;
                    let mut has_x = false;
                    let mut all_z = true;
                    for &c in chunk {
                        v <<= 1;
                        match c {
                            b'0' | b'L' => all_z = false,
                            b'1' | b'H' => {
                                v |= 1;
                                all_z = false;
                            }
                            b'Z' => has_x = true,
                            _ => {
                                has_x = true;
                                all_z = false;
                            }
                        }
                    }
                    if all_z {
                        out.push('Z');
                    } else if has_x {
                        out.push('X');
                    } else {
                        out.push(match v {
                            0..=9 => (b'0' + v) as char,
                            _ => (b'A' + (v - 10)) as char,
                        });
                    }
                }
                Some(SimVal::Str(out))
            }
            "to_ostring" | "to_octal_string" => {
                let bstr = args.first()?.to_bit_string();
                let rem = bstr.len() % 3;
                let pad = (3 - rem) % 3;
                let pad_ch = if rem > 0 && bstr.as_bytes()[..rem].iter().all(|&b| b == b'Z') {
                    "Z"
                } else {
                    "0"
                };
                let padded = format!("{}{bstr}", pad_ch.repeat(pad));
                let mut out = String::new();
                for chunk in padded.as_bytes().chunks(3) {
                    let mut v = 0u8;
                    let mut has_x = false;
                    let mut all_z = true;
                    for &c in chunk {
                        v <<= 1;
                        match c {
                            b'0' | b'L' => all_z = false,
                            b'1' | b'H' => {
                                v |= 1;
                                all_z = false;
                            }
                            b'Z' => has_x = true,
                            _ => {
                                has_x = true;
                                all_z = false;
                            }
                        }
                    }
                    if all_z {
                        out.push('Z');
                    } else if has_x {
                        out.push('X');
                    } else {
                        out.push((b'0' + v) as char);
                    }
                }
                Some(SimVal::Str(out))
            }
            // --- Native `library probe` (`probe_pkg`) functions ---
            "f_handle" | "f_require" => {
                let path = args.first()?.to_bit_string();
                if let Some(sid) = self.resolve_probe_path(&path) {
                    Some(SimVal::Int(sid.0 as i64))
                } else {
                    if fname == "f_require" {
                        self.state.errors += 1;
                        self.emit_line(format!("** Error: probe f_require: path not found: {path}"));
                    }
                    Some(SimVal::Int(-1))
                }
            }
            "f_width" => {
                let path = args.first()?.to_bit_string();
                let w = self
                    .resolve_probe_path(&path)
                    .and_then(|sid| self.design.signal(sid).width)
                    .unwrap_or(0);
                Some(SimVal::Int(w as i64))
            }
            "f_read_int" => {
                let path = args.first()?.to_bit_string();
                let val = self
                    .resolve_probe_path(&path)
                    .map(|sid| {
                        let sig = self.design.signal(sid);
                        decode_signal(sig, self.state.sig_bytes(self.design, sid))
                            .to_int()
                            .unwrap_or(0)
                    })
                    .unwrap_or(0);
                Some(SimVal::Int(val))
            }
            "f_read_str" => {
                let path = args.first()?.to_bit_string();
                let val = self
                    .resolve_probe_path(&path)
                    .map(|sid| {
                        let sig = self.design.signal(sid);
                        decode_signal(sig, self.state.sig_bytes(self.design, sid)).to_bit_string()
                    })
                    .unwrap_or_default();
                Some(SimVal::Str(val))
            }
            "f_glob_start" => {
                let scope = args.first().map(|a| a.to_bit_string()).unwrap_or_default();
                let pat = args
                    .get(1)
                    .map(|a| a.to_bit_string())
                    .unwrap_or_else(|| "*".to_owned());
                let scope_low = scope.to_ascii_lowercase();
                let pat_low = pat.to_ascii_lowercase();
                let mut results = Vec::new();
                for sig in &self.design.signals {
                    if (scope_low == "." || sig.path.starts_with(&scope_low))
                        && glob_match(&pat_low, &sig.display_name.to_ascii_lowercase())
                    {
                        results.push((sig.display_name.clone(), sig.path.clone()));
                    }
                }
                let n = results.len() as i64;
                self.state.probe.glob_results = results;
                Some(SimVal::Int(n))
            }
            "f_glob_name" => {
                let idx = args.first()?.to_int().unwrap_or(1).max(1) as usize - 1;
                let s = self
                    .state
                    .probe
                    .glob_results
                    .get(idx)
                    .map(|(n, _)| n.clone())
                    .unwrap_or_default();
                Some(SimVal::Str(s))
            }
            "f_glob_path" => {
                let idx = args.first()?.to_int().unwrap_or(1).max(1) as usize - 1;
                let s = self
                    .state
                    .probe
                    .glob_results
                    .get(idx)
                    .map(|(_, p)| p.clone())
                    .unwrap_or_default();
                Some(SimVal::Str(s))
            }
            // --- Native `tbf_abi_v1` (`caps = 0x1FF`) functions ---
            "tbf_abi_version" => Some(SimVal::Int(crate::tbf::TBF_ABI_VERSION as i64)),
            "tbf_abi_caps" => Some(SimVal::Int(crate::tbf::TBF_ABI_CAPS_ALL as i64)),
            "tbf_abi_wall_ns" => Some(SimVal::Int(crate::tbf::monotonic_wall_ns())),
            "tbf_hal_caps" => Some(SimVal::Int(
                (crate::tbf::TBF_ABI_CAPS_ALL & 0x7FFF_FFFF) as i64,
            )),
            "tbf_hal_has" => {
                let bit = args.first().and_then(SimVal::to_int).unwrap_or(64);
                let has = (0..64).contains(&bit)
                    && ((crate::tbf::TBF_ABI_CAPS_ALL >> (bit as u64)) & 1) == 1;
                Some(SimVal::Bool(has))
            }
            "tbf_ckpt_enter" => {
                let tag = args.first().map(SimVal::to_bit_string).unwrap_or_default();
                let now = self.state.now_fs;
                self.state.tbf.ckpt_tags.push((tag, now));
                Some(SimVal::Int(0))
            }
            "tbf_shm_attach" => {
                let name = args.first().map(SimVal::to_bit_string).unwrap_or_default();
                let slot = args.get(1).and_then(SimVal::to_int).unwrap_or(0) as i32;
                Some(SimVal::Int(self.state.tbf.attach(&name, slot) as i64))
            }
            "tbf_shm_write_u8" if args.len() >= 3 => {
                let slot = args[0].to_int().unwrap_or(0) as i32;
                let blob_id = args[1].to_int().unwrap_or(0) as i32;
                let bytes = simval_to_u8_bytes(&args[2]);
                Some(SimVal::Int(self.state.tbf.write_blob(slot, blob_id, bytes) as i64))
            }
            "tbf_shm_write_i32" if args.len() >= 3 => {
                let slot = args[0].to_int().unwrap_or(0) as i32;
                let blob_id = args[1].to_int().unwrap_or(0) as i32;
                let bytes = simval_to_i32_bytes(&args[2]);
                let rc = self.state.tbf.write_blob(slot, blob_id, bytes);
                Some(SimVal::Int(if rc >= 0 { (rc / 4) as i64 } else { rc as i64 }))
            }
            "tbf_shm_write_f64" if args.len() >= 3 => {
                let slot = args[0].to_int().unwrap_or(0) as i32;
                let blob_id = args[1].to_int().unwrap_or(0) as i32;
                let bytes = simval_to_f64_bytes(&args[2]);
                let rc = self.state.tbf.write_blob(slot, blob_id, bytes);
                Some(SimVal::Int(if rc >= 0 { (rc / 8) as i64 } else { rc as i64 }))
            }
            "tbf_fault_load" | "tbf_fault_load_c" => {
                let raw = args.first().map(SimVal::to_bit_string).unwrap_or_default();
                Some(SimVal::Int(self.apply_tbf_fault_load(&raw) as i64))
            }
            "tbf_cov_reset" => {
                self.state.tbf.cov_prev_hits = 0;
                if let Some(cov) = self.state.coverage.as_mut() {
                    cov.stmt_hits.fill(0);
                    cov.branch_hits.fill(0);
                    cov.toggle_bits.fill(0);
                    cov.fsm_state_hits.fill(0);
                    cov.fsm_edge_hits.fill(0);
                }
                Some(SimVal::Int(0))
            }
            "tbf_xguard_set" => {
                let armed = args
                    .first()
                    .map(|v| match v {
                        SimVal::Bool(b) => *b,
                        other => other.to_int().unwrap_or(0) != 0,
                    })
                    .unwrap_or(false);
                let glob = args.get(1).map(SimVal::to_bit_string).unwrap_or_default();
                self.state.tbf.set_xguard(armed, &glob);
                Some(SimVal::Int(0))
            }
            _ => None,
        }
    }

    fn tbf_shm_read_into(
        &mut self,
        kind: &str,
        slot: i32,
        blob_id: i32,
        target_expr: Option<ExprId>,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> i32 {
        let Some(raw) = self.state.tbf.read_blob(slot, blob_id).map(|s| s.to_vec()) else {
            return -3; // c_C_BAD_ARG -> mapped to NOBLOB by HAL
        };
        let Some(te) = target_expr else {
            return -3;
        };
        let existing = self.eval_expr(te, locals);
        match kind {
            "tbf_shm_read_f64" => {
                let cap = match &existing {
                    SimVal::Array { elems, .. } if !elems.is_empty() => elems.len(),
                    _ => usize::MAX,
                };
                let n = (raw.len() / 8).min(cap);
                let mut elems = Vec::with_capacity(n);
                for chunk in raw.as_chunks::<8>().0.iter().take(n) {
                    let f = f64::from_le_bytes(*chunk);
                    elems.push(SimVal::Real(f));
                }
                let (left, dir) = match &existing {
                    SimVal::Array { left, dir, .. } => (*left, *dir),
                    _ => (0, Dir::To),
                };
                let right = if dir == Dir::To {
                    left + elems.len() as i64 - 1
                } else {
                    left - elems.len() as i64 + 1
                };
                self.assign_var(te, SimVal::Array { elems, left, dir, right }, locals);
                n as i32
            }
            "tbf_shm_read_i32" => {
                let cap = match &existing {
                    SimVal::Array { elems, .. } if !elems.is_empty() => elems.len(),
                    _ => usize::MAX,
                };
                let n = (raw.len() / 4).min(cap);
                let mut elems = Vec::with_capacity(n);
                for chunk in raw.as_chunks::<4>().0.iter().take(n) {
                    let v = i32::from_le_bytes(*chunk) as i64;
                    elems.push(SimVal::Int(v));
                }
                let (left, dir) = match &existing {
                    SimVal::Array { left, dir, .. } => (*left, *dir),
                    _ => (0, Dir::To),
                };
                let right = if dir == Dir::To {
                    left + elems.len() as i64 - 1
                } else {
                    left - elems.len() as i64 + 1
                };
                self.assign_var(te, SimVal::Array { elems, left, dir, right }, locals);
                n as i32
            }
            _ => {
                // `tbf_shm_read_u8`: clamp to destination buffer capacity per TBF_ABI.md
                match existing {
                    SimVal::Str(existing_s) => {
                        let cap = if existing_s.is_empty() { usize::MAX } else { existing_s.len() };
                        let n = raw.len().min(cap);
                        let s: String = raw[..n].iter().map(|&b| b as char).collect();
                        self.assign_var(te, SimVal::Str(s), locals);
                        n as i32
                    }
                    SimVal::Array { elems: cur, left, dir, .. } => {
                        let cap = if cur.is_empty() { usize::MAX } else { cur.len() };
                        let n = raw.len().min(cap);
                        let elems: Vec<SimVal> = raw[..n].iter().map(|&b| SimVal::Int(b as i64)).collect();
                        let right = if dir == Dir::To {
                            left + elems.len() as i64 - 1
                        } else {
                            left - elems.len() as i64 + 1
                        };
                        self.assign_var(te, SimVal::Array { elems, left, dir, right }, locals);
                        n as i32
                    }
                    _ => {
                        let n = raw.len();
                        let s: String = raw.iter().map(|&b| b as char).collect();
                        self.assign_var(te, SimVal::Str(s), locals);
                        n as i32
                    }
                }
            }
        }
    }

    fn apply_tbf_fault_load(&mut self, raw_spec: &str) -> i32 {
        let Ok(spec) = crate::tbf::parse_tbf_fault_spec(raw_spec) else {
            return -2; // TBF_HAL_ERR_ARG
        };
        let Some(sid) = crate::tbf::resolve_tbf_signal(self.design, &spec.signal) else {
            return -2;
        };
        let cur = self.state.sig_bytes(self.design, sid).to_vec();
        match spec.kind.as_str() {
            "sa0" | "stuck0" => {
                let Some(bytes) = crate::tbf::build_stuck_at_bytes(
                    self.design,
                    sid,
                    &cur,
                    false,
                    spec.bit,
                ) else {
                    return -2;
                };
                let saved = self.state.forces[sid.0 as usize]
                    .as_ref()
                    .map(|f| f.saved_bytes.clone())
                    .unwrap_or_else(|| {
                        crate::value::SmallBytes::from_slice(
                            self.state.sig_bytes(self.design, sid),
                        )
                    });
                self.state.forces[sid.0 as usize] = Some(ForceEntry {
                    bytes: bytes.clone(),
                    saved_bytes: saved,
                    release_at_fs: None,
                    mask: None,
                });
                self.state.push_delta_assign(
                    sid,
                    bytes,
                    true,
                    crate::provenance::NO_ASSIGN,
                    crate::provenance::WriteKind::Force,
                );
                0
            }
            "sa1" | "stuck1" => {
                let Some(bytes) = crate::tbf::build_stuck_at_bytes(
                    self.design,
                    sid,
                    &cur,
                    true,
                    spec.bit,
                ) else {
                    return -2;
                };
                let saved = self.state.forces[sid.0 as usize]
                    .as_ref()
                    .map(|f| f.saved_bytes.clone())
                    .unwrap_or_else(|| {
                        crate::value::SmallBytes::from_slice(
                            self.state.sig_bytes(self.design, sid),
                        )
                    });
                self.state.forces[sid.0 as usize] = Some(ForceEntry {
                    bytes: bytes.clone(),
                    saved_bytes: saved,
                    release_at_fs: None,
                    mask: None,
                });
                self.state.push_delta_assign(
                    sid,
                    bytes,
                    true,
                    crate::provenance::NO_ASSIGN,
                    crate::provenance::WriteKind::Force,
                );
                0
            }
            "flip" | "seu" => {
                let mut bytes = crate::value::SmallBytes::from_slice(&cur);
                let len = bytes.len();
                if let Some(b) = spec.bit {
                    if b >= len {
                        return -2;
                    }
                    let idx = len - 1 - b;
                    bytes[idx] = Logic9::from_byte(bytes[idx]).not() as u8;
                } else {
                    for b in bytes.iter_mut() {
                        *b = Logic9::from_byte(*b).not() as u8;
                    }
                }
                self.state.push_delta_assign(
                    sid,
                    bytes,
                    true,
                    crate::provenance::NO_ASSIGN,
                    crate::provenance::WriteKind::Deposit,
                );
                0
            }
            "release" | "clear" => {
                self.state.release_force(sid);
                0
            }
            _ => -2,
        }
    }

    fn compute_tbf_cov_delta(&mut self) -> (u32, u32) {
        let Some(cov) = self.state.coverage.as_ref() else {
            return (0, 0);
        };
        let mut total_hits: u32 = 0;
        let mut hash: u32 = 2166136261u32;
        let mut mix = |v: u32| {
            hash ^= v;
            hash = hash.wrapping_mul(16777619);
        };
        for (i, &c) in cov.stmt_hits.iter().enumerate() {
            if c > 0 {
                total_hits += 1;
                mix(i as u32 ^ 0x1000_0000);
            }
        }
        for (i, &c) in cov.branch_hits.iter().enumerate() {
            if c > 0 {
                total_hits += 1;
                mix(i as u32 ^ 0x2000_0000);
            }
        }
        for (i, &m) in cov.toggle_bits.iter().enumerate() {
            if (m & 1) != 0 {
                total_hits += 1;
                mix(((i as u32) * 2) ^ 0x3000_0000);
            }
            if (m & 2) != 0 {
                total_hits += 1;
                mix(((i as u32) * 2 + 1) ^ 0x3000_0000);
            }
        }
        for (i, &c) in cov.fsm_edge_hits.iter().enumerate() {
            if c > 0 {
                total_hits += 1;
                mix(i as u32 ^ 0x4000_0000);
            }
        }
        let delta = total_hits.saturating_sub(self.state.tbf.cov_prev_hits);
        self.state.tbf.cov_prev_hits = total_hits;
        (delta, hash)
    }

    fn compute_tbf_cone_dump(&self, sig_path: &str, max_depth: usize) -> (String, i32) {
        let Some(sid) = crate::tbf::resolve_tbf_signal(self.design, sig_path) else {
            return ("{\"error\":\"signal not found\"}".to_owned(), -2);
        };
        let mut nodes: Vec<String> = Vec::new();
        let mut seen = std::collections::HashSet::new();
        if let Some(prov) = self.state.provenance.as_ref() {
            let last_ev = prov.last(sid).event_idx;
            if last_ev != crate::provenance::NO_ASSIGN {
                let mut stack = vec![(last_ev, 0usize)];
                let mut visited_ev = std::collections::HashSet::new();
                while let Some((ev_idx, depth)) = stack.pop() {
                    if !visited_ev.insert(ev_idx) || depth > max_depth {
                        continue;
                    }
                    if let Some(ev) = prov.event(ev_idx) {
                        let p = self.design.signal(ev.sig).path.clone();
                        if seen.insert(p.clone()) {
                            nodes.push(p);
                        }
                        if depth < max_depth {
                            for &dep in prov.deps(ev) {
                                stack.push((dep, depth + 1));
                            }
                        }
                    }
                }
            }
        }
        if nodes.is_empty() {
            // Static fanin cone fallback from elaborated `assign_sites` (works even without `--provenance`!)
            let mut frontier = vec![(sid, 0usize)];
            seen.insert(self.design.signal(sid).path.clone());
            nodes.push(self.design.signal(sid).path.clone());
            while let Some((cur, depth)) = frontier.pop() {
                if depth >= max_depth {
                    continue;
                }
                for site in &self.design.assign_sites {
                    if site.target_sig == cur {
                        for &rs in &site.read_sigs {
                            let p = self.design.signal(rs).path.clone();
                            if seen.insert(p.clone()) {
                                nodes.push(p);
                                frontier.push((rs, depth + 1));
                            }
                        }
                    }
                }
            }
        }
        let mut arr = Vec::with_capacity(nodes.len());
        for n in nodes {
            arr.push(forkline_base::Json::Str(n));
        }
        let obj = forkline_base::Json::Object(vec![
            (
                "target".to_owned(),
                forkline_base::Json::Str(self.design.signal(sid).path.clone()),
            ),
            ("cone".to_owned(), forkline_base::Json::Array(arr)),
        ]);
        (obj.to_string_compact(), 0)
    }

    fn convert_to_type(&self, type_sym: Symbol, val: SimVal) -> SimVal {
        match self.design.interner.resolve(type_sym) {
            "integer" | "natural" | "positive" => SimVal::Int(val.to_int().unwrap_or(0)),
            "string" => SimVal::Str(val.to_bit_string()),
            "std_logic" | "std_ulogic" => match val {
                SimVal::Logic(l) => SimVal::Logic(l),
                SimVal::Str(s) => SimVal::Logic(
                    s.chars()
                        .next()
                        .and_then(Logic9::from_char)
                        .unwrap_or(Logic9::U),
                ),
                other => other,
            },
            "std_logic_vector"
            | "std_ulogic_vector"
            | "bit_vector"
            | "unsigned"
            | "unresolved_unsigned"
            | "signed"
            | "unresolved_signed" => {
                let is_signed = matches!(
                    self.design.interner.resolve(type_sym),
                    "signed" | "unresolved_signed"
                );
                match val {
                    SimVal::Str(s) => SimVal::from_bin_str(&s, is_signed).unwrap_or(SimVal::Str(s)),
                    SimVal::Array {
                        elems,
                        left,
                        dir,
                        right,
                    } if elems.iter().all(|e| matches!(e, SimVal::Logic(_))) => {
                        let mut bits = SmallBits::new();
                        for e in elems {
                            if let SimVal::Logic(b) = e {
                                bits.push(b);
                            }
                        }
                        SimVal::LogicVec {
                            bits,
                            left,
                            dir,
                            right,
                            signed: is_signed,
                        }
                    }
                    SimVal::LogicVec {
                        bits,
                        left,
                        dir,
                        right,
                        ..
                    } => SimVal::LogicVec {
                        bits,
                        left,
                        dir,
                        right,
                        signed: is_signed,
                    },
                    other => other,
                }
            }
            _ => val,
        }
    }

    fn external_name_indicated_len(
        &mut self,
        file_idx: usize,
        subtype: &forkline_hir::SubtypeInd,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<i64> {
        let r = subtype.index_constraints.first()?.first()?;
        if matches!(r, RangeHir::Unconstrained { .. }) {
            return None;
        }
        let r = r.clone();
        let (left, dir, right) = self.eval_range_bounds(file_idx, &r, locals, 0);
        Some(match dir {
            Dir::To => (right - left + 1).max(0),
            Dir::Downto => (left - right + 1).max(0),
        })
    }

    #[inline]
    fn simval_array_len(val: &SimVal) -> Option<i64> {
        match val {
            SimVal::Str(s) => Some(s.len() as i64),
            SimVal::LogicVec { bits, .. } => Some(bits.len() as i64),
            SimVal::Array { elems, .. } => Some(elems.len() as i64),
            _ => None,
        }
    }

    /// Length of dimension `dim` (1-based) of an array value.
    #[inline]
    fn simval_dim_len(val: &SimVal, dim: usize) -> Option<i64> {
        if dim == 0 {
            return None;
        }
        if dim == 1 {
            return Self::simval_array_len(val);
        }
        match val {
            SimVal::Array { elems, .. } if !elems.is_empty() => {
                Self::simval_dim_len(&elems[0], dim - 1)
            }
            _ => None,
        }
    }

    /// IEEE 1076-2008 §8.7: the named object's subtype must match the
    /// external-name subtype indication (NVC ename5 / gna issue2525).
    fn check_external_name_subtype(
        &mut self,
        file_idx: usize,
        path: &str,
        subtype: &forkline_hir::SubtypeInd,
        val: &SimVal,
        locals: &mut HashMap<Symbol, SimVal>,
    ) {
        let Some(want) = self.external_name_indicated_len(file_idx, subtype, locals) else {
            return;
        };
        let Some(got) = Self::simval_array_len(val) else {
            return;
        };
        if want == got {
            return;
        }
        let name = path
            .rsplit('.')
            .next()
            .unwrap_or(path)
            .trim()
            .to_ascii_uppercase();
        self.state.report_runtime_error(format!(
            "object {name} length {got} does not match external name subtype indication length {want}"
        ));
    }

    pub fn resolve_probe_path(&self, raw: &str) -> Option<SigId> {

        self.design.resolve_external_signal(self.inst_id, raw)
    }

    pub fn expr_to_sig(&self, file_idx: usize, expr_id: ExprId) -> Option<SigId> {
        match &self.design.hir_files[file_idx].expr(expr_id).kind {
            Expr::Selected { prefix, field } => {
                if let Expr::Name(psym) = self.design.hir_files[file_idx].expr(*prefix).kind {
                    return self.design.lookup_pkg_signal(self.inst_id, psym, *field);
                }
                None
            }
            Expr::Name(sym) => {
                if let Some((afidx, aexpr, _, _)) = self.design.resolve_alias(self.inst_id, *sym) {
                    return self.expr_to_sig(afidx, aexpr);
                }
                if let Some(&tsym) = self.design.pkg_aliases.get(sym)
                    && let Some(&sid) = self.design.pkg_signals.get(&tsym)
                {
                    return Some(sid);
                }
                self.design.resolve_signal(self.inst_id, *sym)
            }
            Expr::ExternalName { path, .. } => self.resolve_probe_path(path),
            Expr::Paren(inner) => self.expr_to_sig(file_idx, *inner),
            _ => None,
        }
    }

    pub fn expr_to_sig_in(
        &self,
        file_idx: usize,
        expr_id: ExprId,
        locals: &HashMap<Symbol, SimVal>,
    ) -> Option<SigId> {
        match &self.design.hir_files[file_idx].expr(expr_id).kind {
            Expr::Selected { prefix, field } => {
                if let Expr::Name(psym) = self.design.hir_files[file_idx].expr(*prefix).kind {
                    return self.design.lookup_pkg_signal(self.inst_id, psym, *field);
                }
                None
            }
            Expr::Name(sym) => {
                if let Some(SimVal::SignalRef(sid)) = locals.get(sym) {
                    return Some(*sid);
                }
                if let Some((afidx, aexpr, _, _)) = self.design.resolve_alias(self.inst_id, *sym) {
                    return self.expr_to_sig(afidx, aexpr);
                }
                if let Some(&tsym) = self.design.pkg_aliases.get(sym)
                    && let Some(&sid) = self.design.pkg_signals.get(&tsym)
                {
                    return Some(sid);
                }
                self.design.resolve_signal(self.inst_id, *sym)
            }
            Expr::ExternalName { path, .. } => self.resolve_probe_path(path),
            Expr::Paren(inner) => self.expr_to_sig_in(file_idx, *inner, locals),
            Expr::Attr { prefix, attr, arg } => {
                let aname = self.design.interner.resolve(*attr);
                let kind = ImplicitAttrKind::from_name(aname)?;
                let sid = self.expr_to_sig_in(file_idx, *prefix, locals)?;
                let delay = self.static_attr_delay_fs(file_idx, *arg);
                self.design
                    .lookup_implicit_attr(sid, 0, 0, kind, delay)
                    .or_else(|| {
                        // Unique dest for this prefix+kind (sub-offset 0) if delay didn't match.
                        let hits: Vec<_> = self
                            .design
                            .implicit_attrs
                            .iter()
                            .filter(|a| a.prefix == sid && a.kind == kind && a.sub_off == 0 && a.sub_len == 0)
                            .map(|a| a.dst)
                            .collect();
                        if hits.len() == 1 {
                            Some(hits[0])
                        } else {
                            None
                        }
                    })
            }
            _ => None,
        }
    }

    fn expr_to_sig_elem_in(
        &mut self,
        file_idx: usize,
        expr_id: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<(SigId, i64)> {
        let kind = self.design.hir_files[file_idx].expr(expr_id).kind.clone();
        match kind {
            Expr::Name(sym) => {
                if let Some(SimVal::SignalElemRef(sid, idx)) = locals.get(&sym) {
                    return Some((*sid, *idx));
                }
                None
            }
            Expr::IndexedOrCall { prefix, args } if args.len() == 1 => {
                let sid = self.expr_to_sig_in(file_idx, prefix, locals)?;
                let idx_e = args[0].actual?;
                let idx = self.eval_expr_in(file_idx, idx_e, locals, 0).to_int()?;
                Some((sid, idx))
            }
            Expr::Paren(inner) => self.expr_to_sig_elem_in(file_idx, inner, locals),
            _ => None,
        }
    }

    fn expr_is_sig_elem_in(
        &self,
        file_idx: usize,
        expr_id: ExprId,
        locals: &HashMap<Symbol, SimVal>,
    ) -> bool {
        match &self.design.hir_files[file_idx].expr(expr_id).kind {
            Expr::Name(sym) => matches!(locals.get(sym), Some(SimVal::SignalElemRef(_, _) | SimVal::SignalSubRef(..))),
            Expr::IndexedOrCall { prefix, args } if args.len() == 1 => {
                self.expr_to_sig_in(file_idx, *prefix, locals).is_some()
            }
            Expr::Paren(inner) => self.expr_is_sig_elem_in(file_idx, *inner, locals),
            _ => false,
        }
    }

    fn decode_sig_sub(&self, sid: forkline_elab::SigId, off: usize, layout: &ValueLayout) -> SimVal {
        let sig = self.design.signal(sid);
        let bytes = self.state.sig_bytes(self.design, sid);
        let sz = layout.byte_size().max(1);
        let slice = if off + sz <= bytes.len() {
            &bytes[off..off + sz]
        } else {
            &[]
        };
        let mut tmp = sig.clone();
        tmp.layout = layout.clone();
        tmp.state_bytes = sz;
        decode_signal_with_interner(&tmp, slice, &self.design.interner)
    }

    fn bind_live_signal_actual(
        &mut self,
        ae: ExprId,
        caller_locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<SimVal> {
        if let Some(sid) = self.expr_to_sig_in(self.file_idx, ae, caller_locals) {
            return Some(SimVal::SignalRef(sid));
        }
        if let Some((sid, idx)) = self.expr_to_sig_elem_in(self.file_idx, ae, caller_locals) {
            return Some(SimVal::SignalElemRef(sid, idx));
        }
        if let Some((sid, off, layout, _)) =
            self.resolve_sig_subtarget(ae, &SimVal::Null, caller_locals)
        {
            return Some(SimVal::SignalSubRef(sid, off, Box::new(layout)));
        }
        None
    }

    /// A record aggregate compared with a record of the same type takes that type's
    /// element subtypes: a field declared with an index constraint must have that length
    /// (`x : bit_vector(1 to width)` vs `(x => "000")`). The other operand already has the
    /// declared length. Only fields with an explicit index constraint are checked, so
    /// unconstrained (VHDL-2008) elements may still differ.
    #[cold]
    #[inline(never)]
    fn record_agg_field_len_mismatch(&self, lv: &SimVal, rv: &SimVal, agg_rhs: bool) -> Option<String> {
        let (SimVal::Record(a), SimVal::Record(b)) = (lv, rv) else { return None };
        if a.len() != b.len() || a.iter().zip(b.iter()).any(|((x, _), (y, _))| x != y) {
            return None;
        }
        // Record types with exactly these field names; every candidate must constrain the field.
        let cands: Vec<_> = self
            .design
            .record_field_subtypes
            .values()
            .filter(|f| f.len() == a.len() && f.iter().zip(a.iter()).all(|((n, _, _), (m, _))| n == m))
            .collect();
        if cands.is_empty() {
            return None;
        }
        for (i, ((fname, av), (_, bv))) in a.iter().zip(b.iter()).enumerate() {
            if !cands.iter().all(|f| !f[i].2.index_constraints.is_empty()) {
                continue;
            }
            let (Some(al), Some(bl)) = (Self::simval_array_len(av), Self::simval_array_len(bv)) else {
                continue;
            };
            if al != bl {
                // Same type on both sides: the operand that is not the aggregate has the declared length.
                let (vlen, flen) = if agg_rhs { (bl, al) } else { (al, bl) };
                let f = self.design.interner.resolve(*fname).to_ascii_uppercase();
                return Some(format!("value length {vlen} does not match field {f} length {flen}"));
            }
        }
        None
    }

    /// `bit_vector'(x'range => (3 downto 0 => '0', 7 downto 4 => '1'))`: in a one-dimensional array
    /// aggregate whose element is a scalar logic type, a range choice whose value is itself an array
    /// of the aggregate's type is a slice association (VHDL-2008 9.3.3.3). The value must have the
    /// choice's length. A named unconstrained array aggregate takes the index subtype's (ascending)
    /// direction. Returns None to fall back to the general aggregate path.
    #[cold]
    #[inline(never)]
    fn qualified_range_slice_agg(
        &mut self,
        file_idx: usize,
        tm: Symbol,
        agg: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
        depth: usize,
    ) -> Option<SimVal> {
        let tname = self.design.interner.resolve(tm).to_ascii_lowercase();
        let logic_vec = matches!(
            tname.as_str(),
            "bit_vector" | "std_logic_vector" | "std_ulogic_vector" | "unsigned" | "signed"
        ) || self.array_elem_type_mark(tm).is_some_and(|el| {
            matches!(
                self.design.interner.resolve(el).to_ascii_lowercase().as_str(),
                "bit" | "std_logic" | "std_ulogic"
            )
        });
        if !logic_vec {
            return None;
        }
        let Expr::Aggregate(elems) = &self.design.hir_files[file_idx].expr(agg).kind else { return None };
        let (choice, val) = (elems[0].choices[0].clone(), elems[0].value);
        let range = match choice {
            Choice::Range(r) => r,
            Choice::Expr(ce) => match self.design.hir_files[file_idx].expr(ce).kind {
                Expr::Attr { attr, .. }
                    if matches!(self.design.interner.resolve(attr), "range" | "reverse_range") =>
                {
                    RangeHir::Attr { expr: ce, span: forkline_base::Span::DUMMY }
                }
                _ => return None,
            },
            Choice::Others => return None,
        };
        // Only an array-valued element makes this a slice association.
        let val_is_named_agg = matches!(
            &self.design.hir_files[file_idx].expr(val).kind,
            Expr::Aggregate(es) if !es.is_empty() && es.iter().all(|el| !el.choices.is_empty())
        );
        if !val_is_named_agg
            && !matches!(
                self.design.hir_files[file_idx].expr(val).kind,
                Expr::Aggregate(_) | Expr::Name(_)
            )
        {
            return None;
        }
        let v = self.eval_expr_in(file_idx, val, locals, depth + 1);
        let SimVal::LogicVec { mut bits, dir: vdir, signed, .. } = v else {
            // Scalar element: build the general aggregate from the value already evaluated.
            let (left, dir, right) = self.eval_range_bounds(file_idx, &range, locals, depth + 1);
            let len = match dir {
                Dir::To => (right - left + 1).max(0) as usize,
                Dir::Downto => (left - right + 1).max(0) as usize,
            };
            return match v {
                SimVal::Logic(l) => {
                    Some(SimVal::LogicVec { bits: SmallBits::filled(l, len), left, dir, right, signed: false })
                }
                // Not a logic value: the caller re-evaluates it through the general path
                // (side-effect free: the value is an aggregate or a name).
                _ => None,
            };
        };
        let (left, dir, right) = self.eval_range_bounds(file_idx, &range, locals, depth + 1);
        let len = match dir {
            Dir::To => (right - left + 1).max(0) as usize,
            Dir::Downto => (left - right + 1).max(0) as usize,
        };
        if bits.len() != len {
            self.state.report_runtime_error(format!(
                "choice length {} does not match expected length {len}",
                bits.len()
            ));
            return Some(SimVal::Null);
        }
        if val_is_named_agg && vdir == Dir::Downto {
            bits.reverse();
        }
        Some(SimVal::LogicVec { bits, left, dir, right, signed })
    }

    fn expr_is_aggregate(&self, file_idx: usize, mut expr_id: ExprId) -> bool {
        for _ in 0..8 {
            match &self.design.hir_files[file_idx].expr(expr_id).kind {
                Expr::Aggregate(_) => return true,
                Expr::Paren(inner) => expr_id = *inner,
                _ => return false,
            }
        }
        false
    }

    /// IEEE 1076 formal-parameter range normalization: e.g. passing `v_Crc(15 downto 8)`
    /// into `b : std_logic_vector(7 downto 0)` normalizes `b`'s index range to `7 downto 0`.
    fn normalize_param_val(
        &mut self,
        file_idx: usize,
        subtype: &SubtypeInd,
        val: SimVal,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> SimVal {
        let tm = subtype
            .type_mark
            .last()
            .map(|&s| self.design.interner.resolve(s))
            .unwrap_or("");
        // Fast path: standard unconstrained scalar/string parameters need zero design-table lookups.
        if subtype.index_constraints.is_empty()
            && subtype.range.is_none()
            && ((matches!(
                val,
                SimVal::Int(_)
                    | SimVal::Real(_)
                    | SimVal::Bool(_)
                    | SimVal::Logic(_)
                    | SimVal::TimeFs(_)
            ) && matches!(
                tm,
                "integer"
                    | "natural"
                    | "positive"
                    | "real"
                    | "boolean"
                    | "std_logic"
                    | "std_ulogic"
                    | "bit"
                    | "time"
            )) || (matches!(val, SimVal::Str(_)) && tm == "string"))
        {
            return val;
        }
        let vec_sub_signed = subtype
            .type_mark
            .last()
            .and_then(|s| self.design.vector_subtypes.get(s).copied());
        let val = match val {
            SimVal::Str(ref s)
                if vec_sub_signed.is_some()
                    || matches!(
                        tm,
                        "std_logic_vector"
                            | "std_ulogic_vector"
                            | "bit_vector"
                            | "unsigned"
                            | "unresolved_unsigned"
                            | "signed"
                            | "unresolved_signed"
                    ) =>
            {
                let is_signed =
                    vec_sub_signed.unwrap_or(matches!(tm, "signed" | "unresolved_signed"));
                SimVal::from_bin_str(s, is_signed).unwrap_or(val)
            }
            // A string signal actual decodes to CHARACTER enum elements. Cheap
            // type/bounds check only; the element scan is in the cold helper.
            // Convert to SimVal::Str only for a 1-to-n (or empty 1-to-0) ASCII
            // actual: Str reports 'left = 1 and 'length = the UTF-8 byte length,
            // so Latin-1 characters and other bounds stay as Array.
            SimVal::Array {
                ref elems,
                left: 1,
                dir: Dir::To,
                right,
            } if tm == "string" && right == elems.len() as i64 => {
                if let Some(s) = crate::value::array_to_canonical_string(elems) {
                    SimVal::Str(s)
                } else {
                    val
                }
            }
            other => other,
        };
        if let Some(&tsym) = subtype.type_mark.last()
            && self.design.record_field_subtypes.contains_key(&tsym)
            && !matches!(val, SimVal::Record(_))
        {
            return self.materialize_typed_var(file_idx, subtype, Some(val), locals);
        }
        let val = if let Some(&tsym) = subtype.type_mark.last()
            && let Some((efidx, esub)) = self.design.array_elem_subtypes.get(&tsym).cloned()
            && esub
                .type_mark
                .last()
                .is_some_and(|s| self.design.record_field_subtypes.contains_key(s))
            && let SimVal::Array {
                elems,
                left,
                dir,
                right,
            } = val
        {
            let coerced: Vec<SimVal> = elems
                .into_iter()
                .map(|el| {
                    if matches!(el, SimVal::Record(_)) {
                        el
                    } else {
                        self.materialize_typed_var(efidx, &esub, Some(el), locals)
                    }
                })
                .collect();
            SimVal::Array {
                elems: coerced,
                left,
                dir,
                right,
            }
        } else {
            val
        };
        let Some((rfidx, r)) = subtype
            .index_constraints
            .first()
            .and_then(|v| v.first())
            .map(|r| (file_idx, r.clone()))
            .or_else(|| {
                subtype
                    .type_mark
                    .last()
                    .and_then(|tsym| self.design.array_type_bounds.get(tsym).cloned())
            })
        else {
            return val;
        };
        let (left, dir, right) = self.eval_range_bounds(rfidx, &r, locals, 0);
        let len = match dir {
            Dir::To => (right - left + 1).max(0) as usize,
            Dir::Downto => (left - right + 1).max(0) as usize,
        };
        let is_signed = matches!(tm, "signed" | "unresolved_signed");
        match val {
            SimVal::LogicVec { bits, signed, .. } => SimVal::LogicVec {
                bits,
                left,
                dir,
                right,
                signed,
            },
            SimVal::OthersLogic(l) => SimVal::LogicVec {
                bits: SmallBits::filled(l, len),
                left,
                dir,
                right,
                signed: is_signed,
            },
            SimVal::Array { elems, .. } => SimVal::Array {
                elems,
                left,
                dir,
                right,
            },
            SimVal::OthersVal(inner) => SimVal::Array {
                elems: vec![*inner; len],
                left,
                dir,
                right,
            },
            other => other,
        }
    }

    /// Evaluate an expression with optional target vector bounds so `(1 => '1', others => '0')`
    /// fills the exact target length & direction (`left..right`).
    #[allow(clippy::too_many_arguments)]
    pub fn eval_expr_for_vec_target(
        &mut self,
        file_idx: usize,
        expr: ExprId,
        left: i64,
        dir: Dir,
        right: i64,
        signed: bool,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> SimVal {
        let len = match dir {
            Dir::To => (right - left + 1).max(0) as usize,
            Dir::Downto => (left - right + 1).max(0) as usize,
        };
        if let Expr::Aggregate(elems) = self.design.hir_files[file_idx].expr(expr).kind.clone() {
            let has_others = elems
                .iter()
                .any(|el| el.choices.iter().any(|c| matches!(c, Choice::Others)));
            let has_explicit = elems
                .iter()
                .any(|el| el.choices.iter().any(|c| !matches!(c, Choice::Others)));
            if (has_explicit || (has_others && elems.len() > 1)) && len > 0 && len <= 4096 {
                let mut entries: Vec<(i64, Logic9)> = Vec::new();
                let mut others_bit: Option<Logic9> = None;
                let mut pos_idx: i64 = 0;
                let mut ok = true;
                for el in &elems {
                    let v = self.eval_expr_in(file_idx, el.value, locals, 1);
                    let v = match v {
                        SimVal::Str(ref s)
                            if s.chars()
                                .all(|c| c == '_' || Logic9::from_char(c).is_some()) =>
                        {
                            SimVal::from_bin_str(s, false).unwrap_or(v)
                        }
                        other => other,
                    };
                    if el.choices.is_empty() {
                        match &v {
                            SimVal::Logic(bit) => {
                                let idx = match dir {
                                    Dir::Downto => left - pos_idx,
                                    Dir::To => left + pos_idx,
                                };
                                entries.push((idx, *bit));
                                pos_idx += 1;
                            }
                            SimVal::LogicVec { bits: sub, .. } => {
                                for &b in sub.iter() {
                                    let idx = match dir {
                                        Dir::Downto => left - pos_idx,
                                        Dir::To => left + pos_idx,
                                    };
                                    entries.push((idx, b));
                                    pos_idx += 1;
                                }
                            }
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                        continue;
                    }
                    for ch in &el.choices {
                        match ch {
                            Choice::Others => {
                                if let SimVal::Logic(bit) = v {
                                    others_bit = Some(bit);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            Choice::Range(r) => {
                                let (l, d, hi) = self.eval_range_bounds(file_idx, r, locals, 1);
                                let (lo, hi_b) = if d == Dir::To { (l, hi) } else { (hi, l) };
                                if lo <= hi_b && (hi_b - lo) <= 4096 {
                                    let rlen = (hi_b - lo + 1) as usize;
                                    match &v {
                                        SimVal::Logic(bit) => {
                                            for idx in lo..=hi_b {
                                                entries.push((idx, *bit));
                                            }
                                        }
                                        SimVal::LogicVec { bits: sub, .. } if sub.len() == rlen => {
                                            for (k, &b) in sub.iter().enumerate() {
                                                let idx = match d {
                                                    Dir::To => l + (k as i64),
                                                    Dir::Downto => l - (k as i64),
                                                };
                                                entries.push((idx, b));
                                            }
                                        }
                                        _ => {
                                            ok = false;
                                            break;
                                        }
                                    }
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            Choice::Expr(ce) => {
                                if let (SimVal::Logic(bit), Some(idx)) =
                                    (&v, self.eval_expr_in(file_idx, *ce, locals, 1).to_int())
                                {
                                    entries.push((idx, *bit));
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                    }
                    if !ok {
                        break;
                    }
                }
                if ok && (has_others || entries.len() == len) {
                    let mut bits = SmallBits::filled(others_bit.unwrap_or(Logic9::Zero), len);
                    for (idx, b) in entries {
                        let pos = match dir {
                            Dir::Downto => left - idx,
                            Dir::To => idx - left,
                        };
                        if let Ok(p) = usize::try_from(pos)
                            && p < len
                        {
                            bits[p] = b;
                        }
                    }
                    return SimVal::LogicVec {
                        bits,
                        left,
                        dir,
                        right,
                        signed,
                    };
                }
            } else if !has_others
                && !has_explicit
                && len > 0
                && elems.iter().all(|el| el.choices.is_empty())
            {
                let mut bits = SmallBits::new();
                let mut ok = true;
                for el in &elems {
                    let v = self.eval_expr_in(file_idx, el.value, locals, 1);
                    match v {
                        SimVal::Logic(b) => bits.push(b),
                        SimVal::LogicVec { bits: sub, .. } => bits.extend_from_slice(&sub),
                        SimVal::Str(ref s)
                            if s.chars()
                                .all(|c| c == '_' || Logic9::from_char(c).is_some()) =>
                        {
                            if let Some(SimVal::LogicVec { bits: sub, .. }) =
                                SimVal::from_bin_str(s, false)
                            {
                                bits.extend_from_slice(&sub);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok && bits.len() == len {
                    return SimVal::LogicVec {
                        bits,
                        left,
                        dir,
                        right,
                        signed,
                    };
                }
            }
        }
        self.eval_expr_in(file_idx, expr, locals, 0)
    }

    /// Evaluate an aggregate expression for a target array's index bounds so
    /// `(0 => x"AA", others => x"00")` expands `others` across all `len` elements,
    /// and VHDL-2008 positional slice splicing `(m(1 downto 0), b)` flattens matching sub-arrays.
    #[allow(clippy::too_many_arguments)]
    pub fn eval_expr_for_array_target(
        &mut self,
        file_idx: usize,
        expr: ExprId,
        left: i64,
        dir: Dir,
        right: i64,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> SimVal {
        let len = match dir {
            Dir::To => (right - left + 1).max(0) as usize,
            Dir::Downto => (left - right + 1).max(0) as usize,
        };
        if let Expr::Aggregate(elems) = self.design.hir_files[file_idx].expr(expr).kind.clone()
            && len > 0
            && len <= 4096
        {
            let has_others = elems
                .iter()
                .any(|el| el.choices.iter().any(|c| matches!(c, Choice::Others)));
            let has_explicit = elems
                .iter()
                .any(|el| el.choices.iter().any(|c| !matches!(c, Choice::Others)));
            if has_explicit || (has_others && elems.len() > 1) {
                let mut entries: Vec<(i64, SimVal)> = Vec::new();
                let mut others_val: Option<SimVal> = None;
                let mut pos_idx: i64 = 0;
                let mut ok = true;
                for el in &elems {
                    let v = self.eval_expr_in(file_idx, el.value, locals, 1);
                    if el.choices.is_empty() {
                        // Splice a positional string into consecutive scalar
                        // elements (`("hello", others => NUL)` on `string(1 to 20)`).
                        // Do not flatten a sub-array here: the element type may
                        // itself be an array (VESTS tc2462).
                        let spliced: Vec<SimVal> = match &v {
                            SimVal::Str(st) => st
                                .chars()
                                .map(|c| SimVal::Str(c.to_string()))
                                .collect(),
                            other => vec![other.clone()],
                        };
                        for sv in spliced {
                            let idx = match dir {
                                Dir::Downto => left - pos_idx,
                                Dir::To => left + pos_idx,
                            };
                            entries.push((idx, sv));
                            pos_idx += 1;
                        }
                        continue;
                    }
                    for ch in &el.choices {
                        match ch {
                            Choice::Others => others_val = Some(v.clone()),
                            Choice::Range(r) => {
                                let (l, d, hi) = self.eval_range_bounds(file_idx, r, locals, 1);
                                let (lo, hi) = if d == Dir::To { (l, hi) } else { (hi, l) };
                                if lo <= hi && (hi - lo) <= 4096 {
                                    for idx in lo..=hi {
                                        entries.push((idx, v.clone()));
                                    }
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            Choice::Expr(ce) => {
                                if let Some(idx) = self.eval_expr_in(file_idx, *ce, locals, 1).to_int()
                                {
                                    entries.push((idx, v.clone()));
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                    }
                    if !ok {
                        break;
                    }
                }
                if ok && (has_others || entries.len() == len) {
                    let mut out = vec![others_val.unwrap_or(SimVal::Int(0)); len];
                    for (idx, v) in entries {
                        let pos = match dir {
                            Dir::Downto => left - idx,
                            Dir::To => idx - left,
                        };
                        if let Ok(p) = usize::try_from(pos)
                            && p < len
                        {
                            out[p] = v;
                        }
                    }
                    return SimVal::Array {
                        elems: out,
                        left,
                        dir,
                        right,
                    };
                }
            } else if !has_others
                && elems.len() == len
                && elems.iter().all(|el| el.choices.is_empty())
            {
                let mut raw_vals = Vec::with_capacity(elems.len());
                for el in &elems {
                    raw_vals.push(self.eval_expr_in(file_idx, el.value, locals, 1));
                }
                return SimVal::Array {
                    elems: raw_vals,
                    left,
                    dir,
                    right,
                };
            } else if !has_others
                && elems.len() < len
                && elems.iter().all(|el| el.choices.is_empty())
            {
                let mut raw_vals = Vec::with_capacity(elems.len());
                for el in &elems {
                    raw_vals.push(self.eval_expr_in(file_idx, el.value, locals, 1));
                }
                if raw_vals.iter().any(|v| matches!(v, SimVal::Array { .. })) {
                    let mut spliced = Vec::with_capacity(len);
                    for rv in &raw_vals {
                        match rv {
                            SimVal::Array { elems: sub, .. } => spliced.extend(sub.iter().cloned()),
                            other => spliced.push(other.clone()),
                        }
                    }
                    if spliced.len() == len {
                        return SimVal::Array {
                            elems: spliced,
                            left,
                            dir,
                            right,
                        };
                    }
                    let span = self.design.hir_files[file_idx].expr(expr).span;
                    self.report_flattened_aggregate_len_error(
                        spliced.len(),
                        left,
                        right,
                        span,
                    );
                    return SimVal::Null;
                }
                let r_raw = raw_vals.len() as i64 - 1;
                return SimVal::Array {
                    elems: raw_vals,
                    left: 0,
                    dir: Dir::To,
                    right: r_raw,
                };
            }
        }
        self.eval_expr_in(file_idx, expr, locals, 0)
    }

    fn type_mark_of_var(&self, sym: Symbol) -> Option<&[Symbol]> {
        if let Some(proc) = self.design.processes.get(self.proc_id.0 as usize)
            && let ElabProcKind::Sequential { decls, .. } = &proc.kind
        {
            for d in decls {
                if let Decl::Variable { names, subtype, .. } = d
                    && names.contains(&sym)
                {
                    return Some(subtype.type_mark.as_slice());
                }
            }
        }
        None
    }

    /// Variable assignment to an aggregate target, e.g. `(i1, i0) := x(4 downto i1)` or
    /// `(i1, y) := x(...)` with `y` an array. Each element target takes as many elements of the
    /// value as its own length (1 for a scalar); the total must equal the value length.
    #[cold]
    #[inline(never)]
    fn assign_var_aggregate(&mut self, target: ExprId, val_e: ExprId, locals: &mut HashMap<Symbol, SimVal>) {
        let Expr::Aggregate(elems) = self.hir().expr(target).kind.clone() else { return };
        let fidx = self.file_idx;
        let val = self.eval_expr_in(fidx, val_e, locals, 0);
        if self.state.stopped {
            return;
        }
        if let SimVal::Record(fields) = &val {
            for (i, el) in elems.iter().enumerate() {
                let fv = match el.choices.first() {
                    Some(Choice::Expr(ce)) => match self.hir().expr(*ce).kind {
                        Expr::Name(f) => fields.iter().find(|(n, _)| *n == f).map(|(_, v)| v.clone()),
                        _ => None,
                    },
                    _ => fields.get(i).map(|(_, v)| v.clone()),
                };
                if let Some(fv) = fv {
                    self.assign_var(el.value, fv, locals);
                    if self.state.stopped {
                        return;
                    }
                }
            }
            return;
        }
        // Flatten the value into elements.
        let (items, signed): (Vec<SimVal>, bool) = match &val {
            SimVal::Array { elems: ae, .. } => (ae.clone(), false),
            SimVal::LogicVec { bits, signed, .. } => (bits.iter().map(|b| SimVal::Logic(*b)).collect(), *signed),
            SimVal::Str(s) => (s.chars().map(|c| SimVal::Str(c.to_string())).collect(), false),
            _ => return,
        };
        // Current value of each element target gives its shape. When the value's elements are
        // themselves composite (array of arrays), each target takes exactly one element.
        let elem_composite = items.first().is_some_and(simval_is_composite);
        let shapes: Vec<Option<(usize, i64, Dir, i64, bool)>> = if elem_composite {
            vec![None; elems.len()]
        } else {
            elems
            .iter()
            .map(|el| match self.eval_expr_in(fidx, el.value, locals, 0) {
                SimVal::Array { elems, left, dir, right } => Some((elems.len(), left, dir, right, false)),
                SimVal::LogicVec { bits, left, dir, right, .. } => Some((bits.len(), left, dir, right, true)),
                _ => None,
            })
            .collect()
        };
        let total: usize = shapes.iter().map(|s| s.map_or(1, |s| s.0)).sum();
        if total != items.len() {
            let span = self.hir().expr(val_e).span;
            self.state.report_runtime_error_at(
                format!("value length {} does not match target length {total}", items.len()),
                span,
            );
            return;
        }
        let mut pos = 0usize;
        for (el, shape) in elems.iter().zip(shapes) {
            let v = match shape {
                None => {
                    pos += 1;
                    items[pos - 1].clone()
                }
                Some((n, left, dir, right, is_logic)) => {
                    let chunk = &items[pos..pos + n];
                    pos += n;
                    if is_logic {
                        let bits: Vec<Logic9> =
                            chunk.iter().map(|v| if let SimVal::Logic(l) = v { *l } else { Logic9::U }).collect();
                        SimVal::LogicVec { bits: SmallBits::from_slice(&bits), left, dir, right, signed }
                    } else {
                        SimVal::Array { elems: chunk.to_vec(), left, dir, right }
                    }
                }
            };
            self.assign_var(el.value, v, locals);
            if self.state.stopped {
                return;
            }
        }
    }

    fn eval_expr_for_var_target(
        &mut self,
        target: ExprId,
        val_e: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> SimVal {
        // Parameterless overloaded functions (`us := sum`) need the target type
        // to pick the right instantiation; bare eval would keep the first match.
        let tsym_opt = match &self.hir().expr(target).kind {
            Expr::Name(s) => Some(*s),
            Expr::Aggregate(_) => {
                // `(a, b) := v`: assigned element by element here; assign_var ignores the Null.
                self.assign_var_aggregate(target, val_e, locals);
                return SimVal::Null;
            }
            _ => None,
        };
        let fsym_opt = match &self.hir().expr(val_e).kind {
            Expr::Name(s) => Some(*s),
            _ => None,
        };
        if let (Some(tsym), Some(fsym)) = (tsym_opt, fsym_opt)
            && let Some(tm) = self.type_mark_of_var(tsym).map(|t| t.to_vec())
            && let Some(sub) = self.resolve_subprogram_overload_ex(
                fsym,
                SubprogKind::Function,
                &[],
                &[],
                locals,
                false,
                None,
                Some(tm.as_slice()),
            )
        {
            let qpkg = self.infer_active_pkg_inst(sub.file_idx, fsym);
            let res = self.exec_blocking_subprogram_ex(
                sub.file_idx,
                &sub.params,
                &sub.decls,
                &sub.body,
                &[],
                &[],
                qpkg,
                sub.is_nested,
                sub.ret_ty.as_deref(),
                locals,
                Some(fsym),
            );
            if let StepOutcome::Return(Some(rv)) = res {
                return rv;
            }
        }
        // Fast path: non-aggregate/non-literal RHS never depends on the target variable's shape;
        // avoids looking up and cloning large arrays/strings before overwriting them!
        if !matches!(
            self.hir().expr(val_e).kind,
            Expr::Aggregate(_) | Expr::StringLit(_) | Expr::BitStringLit(_) | Expr::Paren(_)
        ) {
            return self.eval_expr(val_e, locals);
        }
        enum TargetShape {
            LogicVec(i64, Dir, i64, bool),
            Array(i64, Dir, i64),
            Record(Vec<(Symbol, SimVal)>),
        }
        let shape_opt = if let Expr::Name(sym) = self.hir().expr(target).kind {
            let v_ref = locals.get(&sym).or_else(|| {
                let key = self.resolve_arch_shared_var_key(sym)?;
                self.state.arch_shared_vars.get(&key)
            });
            match v_ref {
                Some(SimVal::LogicVec {
                    left,
                    dir,
                    right,
                    signed,
                    ..
                }) => Some(TargetShape::LogicVec(*left, *dir, *right, *signed)),
                Some(SimVal::Array {
                    left, dir, right, ..
                }) => Some(TargetShape::Array(*left, *dir, *right)),
                Some(SimVal::Record(fields)) => Some(TargetShape::Record(fields.clone())),
                _ => None,
            }
        } else {
            None
        };
        match shape_opt {
            Some(TargetShape::LogicVec(left, dir, right, signed)) => self.eval_expr_for_vec_target(
                self.file_idx,
                val_e,
                left,
                dir,
                right,
                signed,
                locals,
            ),
            Some(TargetShape::Array(left, dir, right)) => {
                self.eval_expr_for_array_target(self.file_idx, val_e, left, dir, right, locals)
            }
            Some(TargetShape::Record(existing)) => {
                if let Expr::Aggregate(elems) = self.hir().expr(val_e).kind.clone() {
                    let has_others = elems
                        .iter()
                        .any(|el| el.choices.iter().any(|c| matches!(c, Choice::Others)));
                    let has_named = elems.iter().any(|el| {
                        el.choices.iter().any(|c| {
                            matches!(
                                c,
                                Choice::Expr(ce)
                                    if matches!(self.hir().expr(*ce).kind, Expr::Name(_))
                            )
                        })
                    });
                    if has_others && has_named {
                        let mut named: Vec<(Symbol, SimVal)> = Vec::new();
                        let mut others_v: Option<SimVal> = None;
                        for el in &elems {
                            let v = self.eval_expr(el.value, locals);
                            for ch in &el.choices {
                                match ch {
                                    Choice::Others => others_v = Some(v.clone()),
                                    Choice::Expr(ce) => {
                                        if let Expr::Name(fs) = self.hir().expr(*ce).kind {
                                            named.push((fs, v.clone()));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        let out = existing
                            .into_iter()
                            .map(|(fnm, old_fv)| {
                                if let Some((_, nv)) = named.iter().find(|(k, _)| *k == fnm) {
                                    (fnm, nv.clone())
                                } else if let Some(ref ov) = others_v {
                                    (fnm, ov.clone())
                                } else {
                                    (fnm, old_fv)
                                }
                            })
                            .collect();
                        return SimVal::Record(out);
                    }
                }
                self.eval_expr(val_e, locals)
            }
            _ => self.eval_expr(val_e, locals),
        }
    }

    fn eval_expr_with_layout(
        &mut self,
        file_idx: usize,
        expr: ExprId,
        layout: &ValueLayout,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> SimVal {
        match layout {
            ValueLayout::Array {
                left,
                dir,
                right,
                elem,
                ..
            } if matches!(**elem, ValueLayout::Logic9)
                || matches!(elem.as_ref(), ValueLayout::Enum { variants } if crate::value::is_bit_enum(variants)) =>
            {
                self.eval_expr_for_vec_target(file_idx, expr, *left, *dir, *right, false, locals)
            }
            ValueLayout::Array {
                left, dir, right, ..
            } => self.eval_expr_for_array_target(file_idx, expr, *left, *dir, *right, locals),
            ValueLayout::Record { fields } => {
                self.eval_expr_for_record_layout(file_idx, expr, fields, locals)
            }
            _ => self.eval_expr_in(file_idx, expr, locals, 0),
        }
    }

    fn eval_expr_for_record_layout(
        &mut self,
        file_idx: usize,
        expr: ExprId,
        fields: &[(String, usize, ValueLayout)],
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> SimVal {
        let kind = self.design.hir_files[file_idx].expr(expr).kind.clone();
        let Expr::Aggregate(elems) = kind else {
            return self.eval_expr_in(file_idx, expr, locals, 0);
        };
        let mut named: Vec<(Symbol, ExprId)> = Vec::new();
        let mut positional: Vec<ExprId> = Vec::new();
        let mut others: Option<ExprId> = None;
        for el in &elems {
            if el.choices.is_empty() {
                positional.push(el.value);
                continue;
            }
            for ch in &el.choices {
                match ch {
                    Choice::Others => others = Some(el.value),
                    Choice::Expr(ce) => {
                        if let Expr::Name(s) = self.design.hir_files[file_idx].expr(*ce).kind {
                            named.push((s, el.value));
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut pos_i = 0usize;
        let mut out = Vec::with_capacity(fields.len());
        for (fname, _, fl) in fields {
            let Some(sym) = self.design.interner.lookup_vhdl(fname) else {
                continue;
            };
            let field_expr = named
                .iter()
                .find(|(s, _)| *s == sym)
                .map(|(_, e)| *e)
                .or_else(|| {
                    let e = positional.get(pos_i).copied();
                    if e.is_some() {
                        pos_i += 1;
                    }
                    e
                })
                .or(others);
            let fv = if let Some(e) = field_expr {
                self.eval_expr_with_layout(file_idx, e, fl, locals)
            } else {
                SimVal::Null
            };
            out.push((sym, fv));
        }
        SimVal::Record(out)
    }

    fn eval_expr_for_sig_target(
        &mut self,
        target: ExprId,
        val_e: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> SimVal {
        let sig_layout_opt: Option<(bool, ValueLayout)> =
            if let Some(sid) = self.expr_to_sig_in(self.file_idx, target, locals) {
                let s = self.design.signal(sid);
                Some((s.is_signed, s.layout.clone()))
            } else if matches!(
                self.hir().expr(target).kind,
                Expr::Selected { .. } | Expr::IndexedOrCall { .. } | Expr::Slice { .. }
            ) {
                self.resolve_sig_subtarget(target, &SimVal::Null, locals)
                    .map(|(sid, _, lay, _)| (self.design.signal(sid).is_signed, lay))
            } else {
                None
            };
        if let Some((is_signed, layout)) = sig_layout_opt {
            match layout {
                ValueLayout::Array {
                    left,
                    dir,
                    right,
                    elem,
                    ..
                } if matches!(*elem, ValueLayout::Logic9)
                    || matches!(elem.as_ref(), ValueLayout::Enum { variants } if crate::value::is_bit_enum(variants)) =>
                {
                    return self.eval_expr_for_vec_target(
                        self.file_idx,
                        val_e,
                        left,
                        dir,
                        right,
                        is_signed,
                        locals,
                    );
                }
                ValueLayout::Array {
                    left, dir, right, ..
                } => {
                    return self.eval_expr_for_array_target(
                        self.file_idx,
                        val_e,
                        left,
                        dir,
                        right,
                        locals,
                    );
                }
                ValueLayout::Record { ref fields } => {
                    return self.eval_expr_for_record_layout(
                        self.file_idx,
                        val_e,
                        fields,
                        locals,
                    );
                }
                _ => {}
            }
        }
        self.eval_expr(val_e, locals)
    }

    /// Declared real range `(lo, hi)` of a (sub)type indication, if it constrains a real type.
    pub fn real_range_of_subtype(
        &mut self,
        file_idx: usize,
        subtype: &SubtypeInd,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<(f64, f64)> {
        let (fidx, r) = if let Some(r) = subtype.range.clone() {
            (file_idx, r)
        } else if let Some(&tsym) = subtype.type_mark.last() {
            self.design.scalar_type_ranges.get(&tsym).cloned()?
        } else {
            return None;
        };
        if let RangeHir::Bounds { lhs, rhs, .. } = &r {
            let lv = self.eval_expr_in(fidx, *lhs, locals, 0);
            let rv = self.eval_expr_in(fidx, *rhs, locals, 0);
            if let (SimVal::Real(a), SimVal::Real(b)) = (&lv, &rv) {
                return Some((a.min(*b), a.max(*b)));
            }
        }
        None
    }

    /// Record the real range of a real-subtype variable declaration into `out`.
    pub fn note_real_ranges(
        &mut self,
        file_idx: usize,
        decl: &Decl,
        locals: &mut HashMap<Symbol, SimVal>,
        out: &mut forkline_base::FastHashMap<Symbol, (f64, f64, Symbol)>,
    ) {
        if let Decl::Variable { names, subtype, .. } = decl
            && subtype.index_constraints.is_empty()
            && let Some(&tsym) = subtype.type_mark.last()
            && (subtype.range.is_some() || self.design.scalar_type_ranges.contains_key(&tsym))
            && let Some((lo, hi)) = self.real_range_of_subtype(file_idx, subtype, locals)
        {
            for &n in names {
                out.insert(n, (lo, hi, tsym));
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn report_real_range(&mut self, v: f64, lo: f64, hi: f64, ty: Symbol, sym: Symbol) {
        let msg = crate::state::fmt_range_violation(
            &crate::state::fmt_real_nvc(v),
            self.design.interner.resolve(ty),
            &crate::state::fmt_real_nvc(lo),
            &crate::state::fmt_real_nvc(hi),
            "variable",
            self.design.interner.resolve(sym),
        );
        self.state.report_runtime_error(msg);
    }

    /// Character-literal `'0'` (and the other std_ulogic characters) are folded to
    /// `SimVal::Logic` when typeless. On a CHARACTER-indexed array that must be
    /// `'pos` (48 for `'0'`), not 0/1.
    fn character_index_from_logic(&self, iv: &SimVal, obj: Symbol) -> Option<i64> {
        let SimVal::Logic(l) = iv else {
            return None;
        };
        if decl_index_type_name(self.design, self.proc_id, obj)
            .is_some_and(|n| n.eq_ignore_ascii_case("character"))
        {
            Some(l.to_char() as i64)
        } else {
            None
        }
    }

    /// Index value of `iv` against object `obj`'s index type.
    fn index_pos_of(&self, iv: &SimVal, obj: Symbol) -> i64 {
        self.character_index_from_logic(iv, obj)
            .unwrap_or_else(|| iv.to_int().unwrap_or(0))
    }

    /// Position of `v` in array index type `index_ty`. A typeless `'0'` is
    /// `SimVal::Logic`, which `to_int()` maps to 0; on CHARACTER it must be `'pos` 48.
    fn simval_index_pos(&self, v: &SimVal, index_ty: Option<Symbol>) -> Option<i64> {
        let Some(ty) = index_ty else {
            return v.to_int();
        };
        if self.design.interner.resolve(ty).eq_ignore_ascii_case("character") {
            return match v {
                SimVal::Logic(l) => Some(l.to_char() as i64),
                SimVal::Str(s) => {
                    let mut chs = s.chars();
                    let c = chs.next()?;
                    if chs.next().is_some() {
                        None
                    } else {
                        Some(c as i64)
                    }
                }
                SimVal::Int(n) => Some(*n),
                other => other.to_int(),
            };
        }
        if let Some(vs) = self.design.enum_type_variants.get(&ty) {
            let lit = match v {
                SimVal::Logic(l) => format!("'{}'", l.to_char()),
                SimVal::Str(s) => {
                    let mut chs = s.chars();
                    let c = chs.next()?;
                    if chs.next().is_some() {
                        return v.to_int();
                    }
                    format!("'{c}'")
                }
                SimVal::Enum(idx, _) => return Some(*idx as i64),
                SimVal::Int(n) => return Some(*n),
                _ => return v.to_int(),
            };
            if let Some(i) = vs.iter().position(|x| x == &lit) {
                return Some(i as i64);
            }
        }
        v.to_int()
    }

    /// NVC wording: `index I outside of TYPE range L to R` (`TYPE` omitted when unknown).
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn index_error_msg(
        &self,
        fidx: usize,
        idx_e: Option<ExprId>,
        sym: Option<Symbol>,
        idx: i64,
        left: i64,
        dir: Dir,
        len: usize,
    ) -> String {
        let idx_ty = idx_e.and_then(|ie| match self.design.hir_files[fidx].expr(ie).kind {
            Expr::Name(s) => Some(decl_scalar_type_name(self.design, self.proc_id, s).unwrap_or_default()),
            _ => None,
        });
        index_error_text(self.design, self.proc_id, idx_ty, sym, idx, left, dir == Dir::To, len)
    }

    /// `index_error_msg` for a top-level index into array signal `sid` (`sym` = its name).
    #[cold]
    #[inline(never)]
    fn sig_index_error_msg(
        &self,
        fidx: usize,
        idx_e: Option<ExprId>,
        sym: Option<Symbol>,
        sid: SigId,
        idx: i64,
    ) -> String {
        let sig = self.design.signal(sid);
        if let ValueLayout::Array { left, dir, right, .. } = &sig.layout {
            let len = match dir {
                Dir::To => (*right - *left + 1).max(0),
                Dir::Downto => (*left - *right + 1).max(0),
            } as usize;
            return self.index_error_msg(fidx, idx_e, sym, idx, *left, *dir, len);
        }
        format!("index {idx} outside of the bounds of signal {}", crate::state::path_leaf(&sig.path).to_uppercase())
    }

    /// Initialise subprogram-local declarations; pushes a range frame only when the
    /// subprogram declares ranged locals or is nested (`own_syms` = its params + locals).
    /// Returns whether a frame was pushed (pass to `leave_sub_frame`).
    fn init_sub_decls(
        &mut self,
        file_idx: usize,
        decls: &[Decl],
        locals: &mut HashMap<Symbol, SimVal>,
        nested_own: Option<&[Symbol]>,
    ) -> bool {
        self.state.sub_depth += 1;
        let depth = self.state.sub_depth;
        let mut frame: Option<crate::state::SubRangeFrame> = None;
        let pending = std::mem::take(&mut self.state.pending_param_vecs);
        if !pending.is_empty() {
            frame.get_or_insert_with(Default::default).vecs.extend(pending);
        }
        for d in decls {
            self.init_local_decl(file_idx, d, locals);
            if self.state.strict_runtime
                && let Decl::Variable { names, subtype, .. } = d
                && subtype.index_constraints.is_empty()
                && let Some(&tsym) = subtype.type_mark.last()
            {
                let tm = self.design.interner.resolve(tsym);
                let plain = subtype.range.is_none()
                    && matches!(
                        tm,
                        "integer" | "boolean" | "std_logic" | "std_ulogic" | "bit" | "time"
                            | "real" | "character" | "string" | "bit_vector"
                            | "std_logic_vector" | "std_ulogic_vector" | "unsigned" | "signed"
                    );
                if plain {
                    continue;
                }
                if let Some((lo, hi)) = self.eval_subtype_scalar_range(file_idx, subtype, locals) {
                    let f = frame.get_or_insert_with(Default::default);
                    for &n in names {
                        f.ints.insert(n, (lo, hi, tsym));
                    }
                }
                let mut rr = forkline_base::FastHashMap::default();
                self.note_real_ranges(file_idx, d, locals, &mut rr);
                if !rr.is_empty() {
                    frame.get_or_insert_with(Default::default).reals.extend(rr);
                }
            }
        }
        if let Some(own) = nested_own
            && self.state.strict_runtime
        {
            let f = frame.get_or_insert_with(Default::default);
            f.nested = true;
            let pid = self.proc_id.0 as usize;
            let pr = &self.state.procs[pid];
            for &s in own {
                if pr.local_ranges.contains_key(&s) && !f.ints.contains_key(&s) {
                    f.ints.insert(s, (i64::MIN, i64::MAX, s));
                }
                if pr.real_ranges.contains_key(&s) && !f.reals.contains_key(&s) {
                    f.reals.insert(s, (f64::NEG_INFINITY, f64::INFINITY, s));
                }
            }
        }
        if let Some(mut f) = frame {
            f.depth = depth;
            self.state.sub_frames.push(f);
            true
        } else {
            false
        }
    }

    fn leave_sub_frame(&mut self, pushed: bool) {
        if pushed {
            self.state.sub_frames.pop();
        }
        self.state.sub_depth = self.state.sub_depth.saturating_sub(1);
    }

    /// Declared or inherited array length of variable `sym` in the current scope.
    #[inline]
    fn var_vec_len(&self, sym: Symbol) -> Option<usize> {
        if self.state.sub_depth > 0 {
            if let Some(f) = self.state.sub_frames.last().filter(|f| f.depth == self.state.sub_depth) {
                if let Some(&n) = f.vecs.get(&sym) {
                    return Some(n);
                }
                if !f.nested {
                    return None;
                }
            }
        }
        self.state.procs[self.proc_id.0 as usize].local_vec_lens.get(&sym).copied()
    }

    /// Declared integer range of variable `sym` in the current scope: the active
    /// subprogram frame first, then (process body or nested subprogram) the process.
    #[inline]
    fn var_int_range(&self, sym: Symbol) -> Option<(i64, i64, Option<Symbol>)> {
        if self.state.sub_depth > 0 {
            let f = self.state.sub_frames.last().filter(|f| f.depth == self.state.sub_depth)?;
            if let Some(&(lo, hi, ty)) = f.ints.get(&sym) {
                return Some((lo, hi, Some(ty)));
            }
            if !f.nested {
                return None;
            }
        }
        let lr = &self.state.procs[self.proc_id.0 as usize].local_ranges;
        if lr.is_empty() {
            return None;
        }
        lr.get(&sym).map(|&(lo, hi)| (lo, hi, None))
    }

    #[inline]
    fn var_real_range(&self, sym: Symbol) -> Option<(f64, f64, Symbol)> {
        if self.state.sub_depth > 0 {
            let f = self.state.sub_frames.last().filter(|f| f.depth == self.state.sub_depth)?;
            if let Some(&r) = f.reals.get(&sym) {
                return Some(r);
            }
            if !f.nested {
                return None;
            }
        }
        let rr = &self.state.procs[self.proc_id.0 as usize].real_ranges;
        if rr.is_empty() {
            return None;
        }
        rr.get(&sym).copied()
    }

    #[cold]
    #[inline(never)]
    fn report_var_range(&mut self, n: i64, lo: i64, hi: i64, ty: Option<Symbol>, sym: Symbol) {
        let ty = ty.or_else(|| self.type_mark_of_var(sym).and_then(|t| t.last().copied()));
        match ty {
            Some(t) => self.report_sub_range(n, lo, hi, t, sym),
            None => {
                let msg = crate::state::fmt_range_violation(
                    &n.to_string(),
                    "integer",
                    &lo.to_string(),
                    &hi.to_string(),
                    "variable",
                    self.design.interner.resolve(sym),
                );
                self.state.report_runtime_error(msg);
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn report_time_range(&mut self, t: i64, lo: i64, hi: i64, ty: Symbol, sym: Symbol) {
        let msg = crate::state::fmt_range_violation(
            &crate::state::fmt_time_nvc(t),
            self.design.interner.resolve(ty),
            &crate::state::fmt_time_nvc(lo),
            &crate::state::fmt_time_nvc(hi),
            "variable",
            self.design.interner.resolve(sym),
        );
        self.state.report_runtime_error(msg);
    }

    /// Range of a process-level TIME local narrower than TIME; None for plain TIME
    /// (the map holds only narrowed variables, decided once at declaration).
    #[inline]
    fn var_time_range(&self, sym: Symbol) -> Option<(i64, i64, Symbol)> {
        if self.state.sub_depth > 0 {
            return None;
        }
        let tr = &self.state.procs[self.proc_id.0 as usize].time_ranges;
        if tr.is_empty() {
            return None;
        }
        tr.get(&sym).copied()
    }

    /// Record `delay_length` / range-constrained TIME variable declarations into `out`.
    pub fn note_time_ranges(
        &mut self,
        file_idx: usize,
        decl: &Decl,
        locals: &mut HashMap<Symbol, SimVal>,
        out: &mut forkline_base::FastHashMap<Symbol, (i64, i64, Symbol)>,
    ) {
        let Decl::Variable { names, subtype, .. } = decl else { return };
        let Some(&tsym) = subtype.type_mark.last() else { return };
        if !subtype.index_constraints.is_empty() {
            return;
        }
        let tname = self.design.interner.resolve(tsym).to_ascii_lowercase();
        let (fidx, r) = if let Some(r) = subtype.range.clone() {
            (file_idx, r)
        } else if tname == "delay_length" {
            for &n in names {
                out.insert(n, (0, i64::MAX, tsym));
            }
            return;
        } else if tname == "time" {
            return;
        } else if let Some(fr) = self.design.scalar_type_ranges.get(&tsym).cloned() {
            fr
        } else {
            return;
        };
        if let RangeHir::Bounds { lhs, rhs, .. } = &r
            && let (SimVal::TimeFs(a), SimVal::TimeFs(b)) =
                (self.eval_expr_in(fidx, *lhs, locals, 0), self.eval_expr_in(fidx, *rhs, locals, 0))
        {
            for &n in names {
                out.insert(n, (a.min(b), a.max(b), tsym));
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn report_sub_range(&mut self, n: i64, lo: i64, hi: i64, ty: Symbol, sym: Symbol) {
        self.report_sub_range_at(n, lo, hi, ty, sym, None);
    }

    fn report_sub_range_at(
        &mut self,
        n: i64,
        lo: i64,
        hi: i64,
        ty: Symbol,
        sym: Symbol,
        span: Option<forkline_base::Span>,
    ) {
        let msg = crate::state::fmt_range_violation(
            &n.to_string(),
            self.design.interner.resolve(ty),
            &lo.to_string(),
            &hi.to_string(),
            "variable",
            self.design.interner.resolve(sym),
        );
        match span {
            Some(sp) if sp != forkline_base::Span::DUMMY => {
                self.state.report_runtime_error_at(msg, sp)
            }
            _ => self.state.report_runtime_error(msg),
        }
    }

    pub fn init_local_decl(
        &mut self,
        file_idx: usize,
        decl: &Decl,
        locals: &mut HashMap<Symbol, SimVal>,
    ) {
        self.init_local_decl_with_meta(file_idx, decl, locals, None, None);
    }

    pub fn init_local_decl_with_meta(
        &mut self,
        file_idx: usize,
        decl: &Decl,
        locals: &mut HashMap<Symbol, SimVal>,
        mut out_ranges: Option<&mut HashMap<Symbol, (i64, i64)>>,
        mut out_vec_lens: Option<&mut HashMap<Symbol, usize>>,
    ) {
        match decl {
            Decl::File {
                names,
                open_mode,
                open_path: Some(pe),
                ..
            } => {
                let path_str = self.eval_expr_in(file_idx, *pe, locals, 0).to_bit_string();
                if self.state.stopped {
                    return;
                }
                let mode_str = open_mode
                    .map(|me| {
                        self.eval_expr_in(file_idx, me, locals, 0)
                            .to_bit_string()
                            .to_ascii_lowercase()
                    })
                    .unwrap_or_else(|| "read_mode".to_owned());
                if self.state.stopped {
                    return;
                }
                let mode = if mode_str.contains("write") {
                    crate::heap::FileMode::Write
                } else if mode_str.contains("append") {
                    crate::heap::FileMode::Append
                } else {
                    crate::heap::FileMode::Read
                };
                for &fsym in names {
                    if let Err(reason) = self.state.files.open_checked(fsym, &path_str, mode)
                        && self.state.strict_runtime
                    {
                        self.state.report_runtime_error(format!(
                            "file declaration `{path_str}` open blocked: {reason}"
                        ));
                        return;
                    }
                }
            }
            Decl::Variable {
                names,
                subtype,
                init,
                span,
                ..
            }
            | Decl::Constant {
                names,
                subtype,
                init,
                span,
                ..
            } => {
                // Fast path for standard unconstrained scalar locals (zero design HashMap lookups).
                if out_ranges.is_none()
                    && out_vec_lens.is_none()
                    && subtype.index_constraints.is_empty()
                    && subtype.range.is_none()
                    && let Some(&tsym) = subtype.type_mark.last()
                {
                    let tm = self.design.interner.resolve(tsym);
                    let fast_default = match tm {
                        "integer" | "natural" => Some(SimVal::Int(0)),
                        "positive" => Some(SimVal::Int(1)),
                        "real" => Some(SimVal::Real(-1.797_693_134_862_315_7e308)),
                        "boolean" => Some(SimVal::Bool(false)),
                        "std_logic" | "std_ulogic" => Some(SimVal::Logic(Logic9::U)),
                        "bit" => Some(SimVal::Logic(Logic9::Zero)),
                        "time" => Some(SimVal::TimeFs(0)),
                        "character" => Some(SimVal::Str("\0".to_owned())),
                        _ => None,
                    };
                    if let Some(def_v) = fast_default {
                        for &n in names {
                            let v = if let Some(ie) = init {
                                self.eval_expr_in(file_idx, *ie, locals, 0)
                            } else {
                                def_v.clone()
                            };
                            if let SimVal::Int(iv) = &v
                                && init.is_some()
                                && self.state.strict_runtime
                                && ((tm == "natural" && *iv < 0) || (tm == "positive" && *iv < 1))
                            {
                                self.report_sub_range_at(*iv, if tm == "natural" { 0 } else { 1 }, i32::MAX as i64, tsym, n, Some(*span));
                            }
                            locals.insert(n, v);
                        }
                        return;
                    }
                }
                let range_opt = self.eval_subtype_scalar_range(file_idx, subtype, locals);
                // A range constraint's bounds must belong to the base subtype
                // (IEEE 1076). `positive range 0 to N` is illegal even when the
                // additional range itself is well-formed.
                if subtype.range.is_some() && !self.state.stopped
                    && let Some((blo, bhi)) = self.eval_type_mark_scalar_range(subtype, locals)
                    && !self.state.stopped
                    && let Some(r) = subtype.range.as_ref()
                {
                    let (left, _, right) = self.eval_range_bounds(file_idx, r, locals, 0);
                    if self.state.stopped {
                        return;
                    }
                    let bad = if left < blo || left > bhi {
                        Some(left)
                    } else if right < blo || right > bhi {
                        Some(right)
                    } else {
                        None
                    };
                    if let Some(bad) = bad
                        && let Some(&tsym) = subtype.type_mark.last()
                    {
                        for &n in names {
                            self.report_sub_range_at(bad, blo, bhi, tsym, n, Some(*span));
                            if self.state.stopped {
                                return;
                            }
                        }
                        return;
                    }
                }
                let is_var = matches!(decl, Decl::Variable { .. });
                for &n in names {
                    let init_v = init.map(|ie| {
                        let tm = subtype
                            .type_mark
                            .last()
                            .map(|&s| self.design.interner.resolve(s))
                            .unwrap_or("");
                        let vec_signed = match tm {
                            "std_logic_vector" | "std_ulogic_vector" | "bit_vector" | "unsigned" => Some(false),
                            "signed" => Some(true),
                            _ => subtype
                                .type_mark
                                .last()
                                .and_then(|tsym| self.design.vector_subtypes.get(tsym).copied()),
                        };
                        let r_opt = subtype
                            .index_constraints
                            .first()
                            .and_then(|v| v.first())
                            .map(|r| (file_idx, r.clone()))
                            .or_else(|| {
                                subtype
                                    .type_mark
                                    .last()
                                    .and_then(|tsym| self.design.array_type_bounds.get(tsym).cloned())
                            });
                        if let Some(signed) = vec_signed {
                            if let Some((rfidx, r)) = r_opt {
                                let (l, d, hi) = self.eval_range_bounds(rfidx, &r, locals, 0);
                                return self.eval_expr_for_vec_target(file_idx, ie, l, d, hi, signed, locals);
                            }
                        } else if let Some((rfidx, r)) = r_opt {
                            let (l, d, hi) = self.eval_range_bounds(rfidx, &r, locals, 0);
                            return self.eval_expr_for_array_target(file_idx, ie, l, d, hi, locals);
                        }
                        self.eval_expr_in(file_idx, ie, locals, 0)
                    });
                    if self.state.strict_runtime
                        && let (Some((lo, hi)), Some(SimVal::Int(v))) = (range_opt, &init_v)
                            && (*v < lo || *v > hi) {
                                let nm = self.design.interner.display(n);
                                self.state.report_runtime_error(format!(
                                    "range constraint violation on initializer for `{nm}`: value {v} outside {lo}..{hi}"
                                ));
                            }
                    self.state.init_name = Some((n, is_var));
                    self.state.init_positional = match init.map(|ie| &self.hir().expr(ie).kind) {
                        Some(Expr::Aggregate(els))
                            if !els.is_empty() && els.iter().all(|el| el.choices.is_empty()) =>
                        {
                            let lit = |e: ExprId| {
                                matches!(
                                    self.hir().expr(e).kind,
                                    Expr::IntLit(_) | Expr::RealLit(_) | Expr::PhysicalLit { .. }
                                        | Expr::CharLit(_) | Expr::StringLit(_) | Expr::BitStringLit(_)
                                )
                            };
                            let is_static = els.iter().all(|el| match &self.hir().expr(el.value).kind {
                                Expr::Unary { rhs, .. } => lit(*rhs),
                                _ => lit(el.value),
                            });
                            if is_static { 1 } else { 2 }
                        }
                        _ => 0,
                    };
                    let mut val = self.materialize_typed_var(file_idx, subtype, init_v.clone(), locals);
                    self.state.init_name = None;
                    self.state.init_positional = 0;
                    if self.state.stopped
                        && let Some(ie) = init
                    {
                        let sp = self.hir().expr(*ie).span;
                        self.state.attach_span_to_last_error(sp);
                    }
                    if init_v.is_none()
                        && let (Some((lo, hi)), SimVal::Int(0)) = (range_opt, &val)
                            && (0 < lo || 0 > hi) {
                                val = SimVal::Int(lo);
                            }
                    if is_var {
                        if let (Some(ranges), Some(rng)) = (out_ranges.as_deref_mut(), range_opt) {
                            ranges.insert(n, rng);
                        }
                        if let (Some(vlens), SimVal::LogicVec { bits, .. }) =
                            (out_vec_lens.as_deref_mut(), &val)
                        {
                            vlens.insert(n, bits.len());
                        }
                    }
                    locals.insert(n, val);
                }
            }
            Decl::Alias {
                name,
                subtype,
                target,
                signature,
                ..
            } => {
                if subtype.is_none() {
                    let subprog_sym_opt = match &self.design.hir_files[file_idx].expr(*target).kind
                    {
                        Expr::Name(s) => Some(*s),
                        Expr::Selected { field, .. } => Some(*field),
                        Expr::StringLit(st) => self
                            .design
                            .interner
                            .lookup_vhdl(&format!("\"{}\"", st.to_ascii_lowercase())),
                        _ => None,
                    };
                    if let Some(tsym) = subprog_sym_opt {
                        if let Some(sig) = signature
                            && let Some(ev) = self.resolve_signatured_enum_alias(tsym, sig)
                        {
                            locals.insert(*name, ev);
                            return;
                        }
                        if signature.is_some()
                            || (!locals.contains_key(&tsym)
                                && self.design.resolve_signal(self.inst_id, tsym).is_none()
                                && self.design.resolve_const(self.inst_id, tsym).is_none()
                                && !self.design.lookup_subprograms(self.inst_id, tsym).is_empty())
                        {
                            self.state.has_subprog_sig_alias = true;
                            locals.insert(
                                *name,
                                SimVal::SubprogSigAlias(tsym, signature.clone().map(Box::new)),
                            );
                            return;
                        }
                    }
                }
                // Process-local alias of a whole signal (including VHDL-2008
                // `<<signal path : type>>`) must be a live SignalRef, not a
                // snapshot of the current value. Otherwise `alias y is <<...>>;
                // y <= 20;` writes a local integer and never updates the signal
                // (NVC ename1).
                if let Some(sid) = self.expr_to_sig_in(file_idx, *target, locals) {
                    self.state.has_local_alias = true;
                    locals.insert(*name, SimVal::SignalRef(sid));
                    return;
                }
                self.state.has_local_alias = true;
                let raw = self.eval_expr_in(file_idx, *target, locals, 0);
                let val = if let Some(sub) = subtype {
                    self.materialize_typed_var(file_idx, sub, Some(raw), locals)
                } else {
                    raw
                };
                locals.insert(*name, val);
            }
            _ => {}
        }
    }

    fn bounds_of_discrete_index_type(&self, idx_ty: Symbol) -> Option<(i64, Dir, i64)> {
        if let Some(vars) = self.resolve_enum_type_variants(idx_ty)
            && !vars.is_empty()
        {
            return Some((0, Dir::To, (vars.len() as i64) - 1));
        }
        match self.design.interner.resolve(idx_ty) {
            "boolean" | "bit" => Some((0, Dir::To, 1)),
            _ => None,
        }
    }

    fn resolve_enum_type_variants(&self, mut sym: Symbol) -> Option<&Vec<String>> {
        for _ in 0..8 {
            if let Some(vars) = self.design.enum_type_variants.get(&sym) {
                return Some(vars);
            }
            if let Some(&next) = self.design.pkg_aliases.get(&sym)
                && next != sym
            {
                sym = next;
            } else {
                break;
            }
        }
        None
    }

    fn resolve_signatured_enum_alias(
        &self,
        tsym: Symbol,
        sig: &forkline_hir::AliasSignatureHir,
    ) -> Option<SimVal> {
        if !sig.params.is_empty() {
            return None;
        }
        let ret_tm = sig.ret.as_ref()?;
        let ret_sym = *ret_tm.last()?;
        let target_name = self.design.interner.resolve(tsym);
        if let Some(vars) = self.resolve_enum_type_variants(ret_sym)
            && let Some((idx, raw)) = vars
                .iter()
                .enumerate()
                .find(|(_, v)| v.eq_ignore_ascii_case(target_name))
        {
            return Some(SimVal::Enum(idx, raw.clone()));
        }
        // Builtin enum return types (boolean, bit, std_ulogic/std_logic)
        match self.design.interner.resolve(ret_sym) {
            "boolean" => match target_name {
                "false" => return Some(SimVal::Bool(false)),
                "true" => return Some(SimVal::Bool(true)),
                _ => {}
            },
            "bit" | "std_ulogic" | "std_logic" => {
                let ch = target_name.trim_matches('\'').chars().next()?;
                if let Some(l) = Logic9::from_char(ch) {
                    return Some(SimVal::Logic(l));
                }
            }
            _ => {}
        }
        None
    }

    fn eval_subtype_scalar_range(
        &mut self,
        file_idx: usize,
        subtype: &SubtypeInd,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<(i64, i64)> {
        if let Some(ref r) = subtype.range {
            if let RangeHir::Bounds { lhs, rhs, .. } = r {
                let lv = self.eval_expr_in(file_idx, *lhs, locals, 0);
                let rv = self.eval_expr_in(file_idx, *rhs, locals, 0);
                if matches!(lv, SimVal::Real(_)) || matches!(rv, SimVal::Real(_)) {
                    return None;
                }
            }
            let (l, _, r) = self.eval_range_bounds(file_idx, r, locals, 0);
            return Some((l.min(r), l.max(r)));
        }
        self.eval_type_mark_scalar_range(subtype, locals)
    }

    /// Scalar range of the type mark only. Ignores `subtype.range`.
    fn eval_type_mark_scalar_range(
        &mut self,
        subtype: &SubtypeInd,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<(i64, i64)> {
        let tm = subtype
            .type_mark
            .last()
            .map(|&s| self.design.interner.resolve(s))
            .unwrap_or("");
        if let Some(&tsym) = subtype.type_mark.last()
            && let Some((rfidx, r)) = self.design.scalar_type_ranges.get(&tsym).cloned()
        {
            if let RangeHir::Bounds { lhs, rhs, .. } = &r {
                let lv = self.eval_expr_in(rfidx, *lhs, locals, 0);
                let rv = self.eval_expr_in(rfidx, *rhs, locals, 0);
                if matches!(lv, SimVal::Real(_)) || matches!(rv, SimVal::Real(_)) {
                    return None;
                }
            }
            let (l, _, hi) = self.eval_range_bounds(rfidx, &r, locals, 0);
            return Some((l.min(hi), l.max(hi)));
        }
        match tm {
            "natural" => Some((0, i32::MAX as i64)),
            "positive" => Some((1, i32::MAX as i64)),
            "integer" => Some((i32::MIN as i64, i32::MAX as i64)),
            _ => None,
        }
    }

    fn apply_record_field_constraints(
        fsubs: Vec<(Symbol, usize, SubtypeInd)>,
        rec_cs: &[(Symbol, SubtypeInd)],
    ) -> Vec<(Symbol, usize, SubtypeInd)> {
        if rec_cs.is_empty() {
            return fsubs;
        }
        fsubs
            .into_iter()
            .map(|(fnm, ffidx, fsub)| {
                if let Some((_, fc)) = rec_cs.iter().find(|(n, _)| *n == fnm) {
                    (fnm, ffidx, apply_elem_constraint_to_subtype(&fsub, fc))
                } else {
                    (fnm, ffidx, fsub)
                }
            })
            .collect()
    }

    fn init_length_msg(&self, value_len: usize, target_len: usize) -> String {
        match self.state.init_name {
            Some((n, is_var)) => crate::state::fmt_length_mismatch(
                if is_var { "variable" } else { "constant" },
                Some(self.design.interner.display(n)),
                value_len,
                target_len,
            ),
            None => crate::state::fmt_length_mismatch("", None, value_len, target_len),
        }
    }

    /// Initial value of a constrained array whose element count differs from the
    /// target's: an index error for the first value bound outside the target range,
    /// else a length mismatch.
    #[cold]
    #[inline(never)]
    fn init_bounds_msg(
        &self,
        ity: Option<String>,
        (vl, vd, vr): (i64, Dir, i64),
        (tl, td, tr): (i64, Dir, i64),
        value_len: usize,
        target_len: usize,
    ) -> String {
        let (lo, hi) = if td == Dir::To { (tl, tr) } else { (tr, tl) };
        let _ = vd;
        // A positional aggregate takes the target's left bound and direction; NVC then names
        // the base index type (`natural range <>` -> INTEGER).
        let (vl, vr, ity) = if self.state.init_positional != 0 && value_len > 0 {
            let n = value_len as i64 - 1;
            let vr = if td == Dir::To { tl + n } else { tl - n };
            let ity = ity.map(|t| match t.to_ascii_lowercase().as_str() {
                "natural" | "positive" => "integer".to_owned(),
                _ => t,
            });
            (tl, vr, ity)
        } else {
            (vl, vr, ity)
        };
        let bad = [vl, vr].into_iter().find(|&b| b < lo || b > hi);
        match bad {
            Some(b) => {
                let is_char = ity.as_deref() == Some("character");
                let img = |n: i64| {
                    if is_char {
                        let s = char_pos_image(n);
                        if s.starts_with('\'') { s } else { s.to_uppercase() }
                    } else {
                        n.to_string()
                    }
                };
                let d = if td == Dir::To { "to" } else { "downto" };
                match ity {
                    Some(t) => format!(
                        "index {} outside of {} range {} {d} {}",
                        img(b),
                        t.to_uppercase(),
                        img(tl),
                        img(tr)
                    ),
                    None => format!("index {b} outside of range {tl} {d} {tr}"),
                }
            }
            None => self.init_length_msg(value_len, target_len),
        }
    }

    fn materialize_typed_var(
        &mut self,
        file_idx: usize,
        subtype: &SubtypeInd,
        init_v: Option<SimVal>,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> SimVal {
        // VHDL-2008 `obj'subtype`: materialize a default of the same shape as the prefix object.
        if let Some(attr) = subtype.type_attr
            && self.design.interner.resolve(attr) == "subtype"
            && let Some(&psym) = subtype.type_mark.last()
            && let Some(prefix) = locals.get(&psym).cloned()
        {
            return match init_v {
                Some(v) => v,
                None => default_val_like(&prefix),
            };
        }
        // Resolve subprogram-local `subtype t is ...` declarations before looking up global types.
        if subtype.index_constraints.is_empty()
            && let Some(&tsym) = subtype.type_mark.last()
        {
            let local_sub = self.nested_decls.iter().rev().find_map(|(dfidx, ds, _)| {
                ds.iter().find_map(|d| match d {
                    Decl::Subtype { name, ind, .. } if *name == tsym => Some((*dfidx, ind.clone())),
                    _ => None,
                })
            });
            if let Some((sfidx, ind)) = local_sub {
                return self.materialize_typed_var(sfidx, &ind, init_v, locals);
            }
        }
        let tm = subtype
            .type_mark
            .last()
            .map(|&s| self.design.interner.resolve(s))
            .unwrap_or("");
        let local_arr_type = subtype
            .type_mark
            .last()
            .and_then(|&tsym| {
                self.nested_decls.iter().rev().find_map(|(dfidx, ds, _)| {
                    ds.iter().find_map(|d| match d {
                        Decl::Type {
                            name,
                            def: Some(TypeDef::Array { indices, elem }),
                            ..
                        } if *name == tsym => Some((*dfidx, indices.clone(), elem.clone())),
                        _ => None,
                    })
                })
            });
        let first_range: Option<(usize, RangeHir)> = subtype
            .index_constraints
            .first()
            .and_then(|v| v.first())
            .map(|r| (file_idx, r.clone()))
            .or_else(|| {
                local_arr_type.as_ref().and_then(|(dfidx, indices, _)| {
                    indices
                        .first()
                        .filter(|r| !matches!(r, RangeHir::Unconstrained { .. }))
                        .map(|r| (*dfidx, r.clone()))
                })
            })
            .or_else(|| {
                subtype
                    .type_mark
                    .last()
                    .and_then(|tsym| self.design.array_type_bounds.get(tsym).cloned())
            });

        if let Some((rfidx, r)) = first_range {
            let idx_ty = subtype
                .type_mark
                .last()
                .and_then(|ts| self.design.array_index_types.get(ts).copied());
            let (left, dir, right) = self.eval_range_bounds_in(rfidx, &r, locals, 0, idx_ty);
            let len = match dir {
                Dir::To => (right - left + 1).max(0) as usize,
                Dir::Downto => (left - right + 1).max(0) as usize,
            };
            let vec_signed_opt = match tm {
                "std_logic_vector" | "std_ulogic_vector" | "bit_vector" | "unsigned" => Some(false),
                "signed" => Some(true),
                _ => subtype
                    .type_mark
                    .last()
                    .and_then(|tsym| self.design.vector_subtypes.get(tsym).copied()),
            };
            if let Some(signed) = vec_signed_opt {
                let default_bit = if tm == "bit_vector" {
                    Logic9::Zero
                } else {
                    Logic9::U
                };
                let bits = match init_v {
                    Some(SimVal::OthersLogic(l)) => SmallBits::filled(l, len),
                    Some(SimVal::Str(s)) => {
                        if let Some(SimVal::LogicVec { bits, .. }) =
                            SimVal::from_bin_str(&s, signed)
                        {
                            if self.state.strict_runtime && bits.len() != len {
                                let msg = self.init_length_msg(bits.len(), len);
                                self.state.report_runtime_error(msg);
                            }
                            let mut out = SmallBits::filled(Logic9::Zero, len);
                            let take = bits.len().min(len);
                            for i in 0..take {
                                out[len - 1 - i] = bits[bits.len() - 1 - i];
                            }
                            out
                        } else {
                            SmallBits::filled(default_bit, len)
                        }
                    }
                    Some(SimVal::LogicVec { bits, .. }) => {
                        if self.state.strict_runtime && bits.len() != len {
                            let msg = self.init_length_msg(bits.len(), len);
                            self.state.report_runtime_error(msg);
                        }
                        let mut out = SmallBits::filled(Logic9::Zero, len);
                        let take = bits.len().min(len);
                        for i in 0..take {
                            out[len - 1 - i] = bits[bits.len() - 1 - i];
                        }
                        out
                    }
                    _ => SmallBits::filled(default_bit, len),
                };
                return SimVal::LogicVec {
                    bits,
                    left,
                    dir,
                    right,
                    signed,
                };
            }
            // A string-literal initializer of a non-vector array subtype (e.g.
            // `variable v : ch2 := "ab"` with `subtype ch2 is string(1 to 2)`) is a
            // character array: keep it on the string path instead of dropping it.
            let char_elem = tm == "string" || matches!(init_v, Some(SimVal::Str(_)));
            match if char_elem { "string" } else { tm } {
                "string" => {
                    if self.state.strict_runtime && tm == "string" {
                        // A null range (`1 to 0`) is legal even if a bound is outside
                        // POSITIVE. NVC names the index type NATURAL (1 to 2147483647).
                        let is_null = match dir {
                            Dir::To => left > right,
                            Dir::Downto => left < right,
                        };
                        if !is_null {
                            let bad = if left < 1 || left > i32::MAX as i64 {
                                Some(left)
                            } else if right < 1 || right > i32::MAX as i64 {
                                Some(right)
                            } else {
                                None
                            };
                            if let Some(idx) = bad {
                                self.string_index_error_cold(idx);
                                return SimVal::Null;
                            }
                        }
                    }
                    return match init_v {
                        Some(SimVal::OthersVal(inner)) => {
                            let ch = inner.to_bit_string().chars().next().unwrap_or(' ');
                            SimVal::Str(ch.to_string().repeat(len))
                        }
                        Some(SimVal::OthersLogic(l)) => {
                            SimVal::Str(l.to_char().to_string().repeat(len))
                        }
                        Some(SimVal::Array { elems, left, dir, right }) => {
                            if let Some(t) = crate::value::string_array_text(&elems) {
                                let all_chars = elems.is_empty()
                                    || crate::value::char_array_text(&elems).is_some();
                                if !all_chars
                                    || (dir == Dir::To
                                        && left == 1
                                        && right == elems.len() as i64
                                        && t.chars().all(|c| (c as u32) < 128))
                                {
                                    SimVal::Str(t)
                                } else {
                                    SimVal::Array {
                                        elems,
                                        left,
                                        dir,
                                        right,
                                    }
                                }
                            } else {
                                SimVal::Str(elems.iter().map(|e| e.to_bit_string()).collect())
                            }
                        }
                        Some(v) => v,
                        None => SimVal::Str(" ".repeat(len)),
                    };
                }
                _ => {
                    // User constrained array type (e.g. `t_len_arr`, `t_tbf_u8`, `t_trace_arr`, `t_Bytes`, `matrix_t`, `rec_array`)
                    let dim2_opt = subtype
                        .index_constraints
                        .first()
                        .and_then(|v| v.get(1))
                        .map(|r| (file_idx, r.clone()))
                        .or_else(|| {
                            local_arr_type.as_ref().and_then(|(dfidx, indices, _)| {
                                indices
                                    .get(1)
                                    .filter(|r| !matches!(r, RangeHir::Unconstrained { .. }))
                                    .map(|r| (*dfidx, r.clone()))
                            })
                        })
                        .or_else(|| {
                            subtype
                                .type_mark
                                .last()
                                .and_then(|tsym| self.design.array_type_dim2.get(tsym).cloned())
                        });
                    let mut elem_rec_sub = subtype
                        .type_mark
                        .last()
                        .and_then(|tsym| self.design.array_elem_subtypes.get(tsym).cloned())
                        .filter(|(_, esub)| {
                            esub.type_mark
                                .last()
                                .is_some_and(|s| self.design.record_field_subtypes.contains_key(s))
                        });
                    if !subtype.record_constraints.is_empty()
                        && let Some((efidx, esub)) = elem_rec_sub.as_ref()
                    {
                        let mut esub = esub.clone();
                        esub.record_constraints = subtype.record_constraints.clone();
                        elem_rec_sub = Some((*efidx, esub));
                    }
                    if let Some(SimVal::Array { mut elems, left: al, dir: ad, right: ar }) = init_v {
                        if self.state.strict_runtime && elems.len() != len {
                            let ity = subtype
                                .type_mark
                                .last()
                                .and_then(|&t| array_index_type_name(self.design, t));
                            let msg = if self.state.init_positional == 1 {
                                let tm = subtype
                                    .type_mark
                                    .last()
                                    .map(|&t| self.design.interner.resolve(t).to_ascii_uppercase())
                                    .unwrap_or_default();
                                format!("aggregate length {} does not match subtype {tm} length {len}", elems.len())
                            } else {
                                self.init_bounds_msg(ity, (al, ad, ar), (left, dir, right), elems.len(), len)
                            };
                            self.state.report_runtime_error(msg);
                            return SimVal::Null;
                        }
                        if let Some((rf2, r2)) = dim2_opt {
                            let (l2, d2, r2_b) = self.eval_range_bounds(rf2, &r2, locals, 0);
                            for row in &mut elems {
                                if let SimVal::Array {
                                    left: rl,
                                    dir: rd,
                                    right: rr,
                                    ..
                                } = row
                                {
                                    *rl = l2;
                                    *rd = d2;
                                    *rr = r2_b;
                                }
                            }
                        } else if let Some((efidx, esub)) = elem_rec_sub {
                            elems = elems
                                .into_iter()
                                .map(|el| {
                                    if matches!(el, SimVal::Record(_)) {
                                        el
                                    } else {
                                        self.materialize_typed_var(efidx, &esub, Some(el), locals)
                                    }
                                })
                                .collect();
                        }
                        return SimVal::Array {
                            elems,
                            left,
                            dir,
                            right,
                        };
                    }
                    if let Some((rf2, r2)) = dim2_opt {
                        let mut extra_dims: Vec<(usize, RangeHir)> =
                            if let Some(first_grp) = subtype.index_constraints.first()
                                && first_grp.len() >= 2
                            {
                                first_grp[1..]
                                    .iter()
                                    .map(|r| (file_idx, r.clone()))
                                    .collect()
                            } else {
                                vec![(rf2, r2)]
                            };
                        let mut leaf_val = match init_v {
                            Some(SimVal::OthersVal(outer)) => match *outer {
                                SimVal::OthersVal(inner) => *inner,
                                other => other,
                            },
                            _ => SimVal::Int(0),
                        };
                        while let Some((df_i, dr_i)) = extra_dims.pop() {
                            let (li, di, ri) = self.eval_range_bounds(df_i, &dr_i, locals, 0);
                            let len_i = match di {
                                Dir::To => (ri - li + 1).max(0) as usize,
                                Dir::Downto => (li - ri + 1).max(0) as usize,
                            };
                            leaf_val = SimVal::Array {
                                elems: vec![leaf_val; len_i],
                                left: li,
                                dir: di,
                                right: ri,
                            };
                        }
                        return SimVal::Array {
                            elems: vec![leaf_val; len],
                            left,
                            dir,
                            right,
                        };
                    }
                    let elem_vec_opt: Option<(usize, RangeHir, bool)> = subtype
                        .index_constraints
                        .get(1)
                        .and_then(|v| v.first())
                        .filter(|r| !matches!(r, RangeHir::Unconstrained { .. }))
                        .map(|r| {
                            let is_s = subtype
                                .type_mark
                                .last()
                                .and_then(|tsym| self.design.array_elem_subtypes.get(tsym))
                                .and_then(|(_, esub)| esub.type_mark.last())
                                .is_some_and(|&s| self.design.interner.resolve(s) == "signed");
                            (file_idx, r.clone(), is_s)
                        })
                        .or_else(|| {
                            local_arr_type.as_ref().and_then(|(dfidx, _, elem)| {
                                let esym = elem.type_mark.last()?;
                                let en = self.design.interner.resolve(*esym);
                                if matches!(
                                    en,
                                    "std_logic_vector"
                                        | "std_ulogic_vector"
                                        | "bit_vector"
                                        | "unsigned"
                                        | "signed"
                                ) {
                                    let er = elem
                                        .index_constraints
                                        .first()
                                        .and_then(|v| v.first())
                                        .or(elem.range.as_ref())?;
                                    if !matches!(er, RangeHir::Unconstrained { .. }) {
                                        return Some((*dfidx, er.clone(), en == "signed"));
                                    }
                                }
                                None
                            })
                        })
                        .or_else(|| {
                            subtype
                                .type_mark
                                .last()
                                .and_then(|tsym| self.design.array_elem_vec.get(tsym).cloned())
                        });
                    let elem_def = if let Some((efidx, er, elem_signed)) = elem_vec_opt {
                        let (el, edir, eright) = self.eval_range_bounds(efidx, &er, locals, 0);
                        let elen = match edir {
                            Dir::To => (eright - el + 1).max(0) as usize,
                            Dir::Downto => (el - eright + 1).max(0) as usize,
                        };
                        match init_v {
                            Some(SimVal::OthersVal(inner)) => match *inner {
                                SimVal::OthersLogic(l) => SimVal::LogicVec {
                                    bits: SmallBits::filled(l, elen),
                                    left: el,
                                    dir: edir,
                                    right: eright,
                                    signed: elem_signed,
                                },
                                other => other,
                            },
                            Some(SimVal::OthersLogic(l)) => SimVal::LogicVec {
                                bits: SmallBits::filled(l, elen),
                                left: el,
                                dir: edir,
                                right: eright,
                                signed: elem_signed,
                            },
                            _ => SimVal::LogicVec {
                                bits: SmallBits::filled(Logic9::U, elen),
                                left: el,
                                dir: edir,
                                right: eright,
                                signed: elem_signed,
                            },
                        }
                    } else if let Some((efidx, esub)) = elem_rec_sub {
                        match init_v {
                            Some(SimVal::OthersVal(inner)) => {
                                self.materialize_typed_var(efidx, &esub, Some(*inner), locals)
                            }
                            Some(SimVal::OthersLogic(l)) => self.materialize_typed_var(
                                efidx,
                                &esub,
                                Some(SimVal::OthersLogic(l)),
                                locals,
                            ),
                            _ => self.materialize_typed_var(efidx, &esub, None, locals),
                        }
                    } else {
                        let int_left = matches!(tm, "integer" | "integer_vector");
                        let int_def = if int_left { SimVal::Int(i32::MIN as i64) } else { SimVal::Int(0) };
                        match init_v {
                            Some(SimVal::OthersVal(inner)) => *inner,
                            Some(SimVal::OthersLogic(Logic9::Zero)) => SimVal::Int(0),
                            Some(SimVal::OthersLogic(Logic9::One)) => SimVal::Int(1),
                            Some(SimVal::OthersLogic(l)) => {
                                SimVal::logic_vec(SmallBits::filled(l, 8), false)
                            }
                            _ => int_def,
                        }
                    };
                    return SimVal::Array {
                        elems: vec![elem_def; len],
                        left,
                        dir,
                        right,
                    };
                }
            }
        }

        // Materialize record variables (`variable a : r1;`, `variable b : r1 := (1, 2);`, `variable d : r1 := (others => 99);`).
        if let Some(&tsym) = subtype.type_mark.last() {
            if let Some(fsubs) = self.design.record_field_subtypes.get(&tsym).cloned() {
                let fsubs = Self::apply_record_field_constraints(fsubs, &subtype.record_constraints);
                // Element constraints such as `record_t(data(7 downto 0))` have
                // ExprIds in the object's file. `record_field_subtypes` carries
                // the type's file index, which is wrong when the type lives in
                // another file (gna issue807). Use the object file for a field
                // that received an applied constraint.
                let rec_cs = subtype.record_constraints.as_slice();
                let obj_file = file_idx;
                let field_file = |fnm: Symbol, ffidx: usize| {
                    if rec_cs.iter().any(|(n, _)| *n == fnm) {
                        obj_file
                    } else {
                        ffidx
                    }
                };
                // The object name belongs to the record, not a field. A field length
                // error is `target length`, matching NVC.
                let saved_init_name = self.state.init_name.take();
                let val = match init_v {
                    None => {
                        let mut out = Vec::with_capacity(fsubs.len());
                        for (fnm, ffidx, fsub) in fsubs {
                            let fv = self.materialize_typed_var(field_file(fnm, ffidx), &fsub, None, locals);
                            out.push((fnm, fv));
                            if self.state.stopped {
                                break;
                            }
                        }
                        SimVal::Record(out)
                    }
                    Some(SimVal::Record(named)) => {
                        let mut out = Vec::with_capacity(fsubs.len());
                        for (fnm, ffidx, fsub) in fsubs {
                            let found = named.iter().find(|(k, _)| *k == fnm).map(|(_, v)| v.clone());
                            let fv = self.materialize_typed_var(field_file(fnm, ffidx), &fsub, found, locals);
                            out.push((fnm, fv));
                            if self.state.stopped {
                                break;
                            }
                        }
                        SimVal::Record(out)
                    }
                    Some(SimVal::Array { elems, .. }) => {
                        let mut out = Vec::with_capacity(fsubs.len());
                        for (i, (fnm, ffidx, fsub)) in fsubs.into_iter().enumerate() {
                            let fv =
                                self.materialize_typed_var(field_file(fnm, ffidx), &fsub, elems.get(i).cloned(), locals);
                            out.push((fnm, fv));
                            if self.state.stopped {
                                break;
                            }
                        }
                        SimVal::Record(out)
                    }
                    Some(SimVal::LogicVec { bits, .. }) if bits.len() == fsubs.len() => {
                        let mut out = Vec::with_capacity(fsubs.len());
                        for ((fnm, ffidx, fsub), &b) in fsubs.into_iter().zip(bits.iter()) {
                            let fv = self.materialize_typed_var(
                                field_file(fnm, ffidx),
                                &fsub,
                                Some(SimVal::Logic(b)),
                                locals,
                            );
                            out.push((fnm, fv));
                            if self.state.stopped {
                                break;
                            }
                        }
                        SimVal::Record(out)
                    }
                    Some(SimVal::OthersVal(inner)) => {
                        let mut out = Vec::with_capacity(fsubs.len());
                        for (fnm, ffidx, fsub) in fsubs {
                            let fv = self.materialize_typed_var(
                                field_file(fnm, ffidx),
                                &fsub,
                                Some((*inner).clone()),
                                locals,
                            );
                            out.push((fnm, fv));
                            if self.state.stopped {
                                break;
                            }
                        }
                        SimVal::Record(out)
                    }
                    Some(SimVal::OthersLogic(l)) => {
                        let mut out = Vec::with_capacity(fsubs.len());
                        for (fnm, ffidx, fsub) in fsubs {
                            let is_int = fsub.type_mark.last().is_some_and(|&s| {
                                matches!(
                                    self.design.interner.resolve(s),
                                    "integer" | "natural" | "positive"
                                )
                            });
                            let raw_fv = if is_int {
                                SimVal::Int(if matches!(l, Logic9::One | Logic9::H) { 1 } else { 0 })
                            } else if fsub.index_constraints.is_empty()
                                && fsub.type_mark.last().is_some_and(|&s| {
                                    matches!(
                                        self.design.interner.resolve(s),
                                        "std_logic" | "std_ulogic" | "bit"
                                    )
                                })
                            {
                                SimVal::Logic(l)
                            } else {
                                SimVal::OthersLogic(l)
                            };
                            let fv = self.materialize_typed_var(field_file(fnm, ffidx), &fsub, Some(raw_fv), locals);
                            out.push((fnm, fv));
                            if self.state.stopped {
                                break;
                            }
                        }
                        SimVal::Record(out)
                    }
                    Some(other) => other,
                };
                self.state.init_name = saved_init_name;
                return val;
            }
            if let Some(rfields) = self.design.record_type_fields.get(&tsym).cloned() {
                return match init_v {
                    None => SimVal::Record(
                        rfields
                            .iter()
                            .map(|&(fnm, ftm)| (fnm, self.default_val_for_type_mark(ftm)))
                            .collect(),
                    ),
                    Some(SimVal::Record(named)) => SimVal::Record(named),
                    Some(SimVal::Array { elems, .. }) => SimVal::Record(
                        rfields
                            .iter()
                            .enumerate()
                            .map(|(i, &(fnm, ftm))| {
                                let v = elems
                                    .get(i)
                                    .cloned()
                                    .unwrap_or_else(|| self.default_val_for_type_mark(ftm));
                                (fnm, v)
                            })
                            .collect(),
                    ),
                    Some(SimVal::OthersVal(inner)) => SimVal::Record(
                        rfields
                            .iter()
                            .map(|&(fnm, _)| (fnm, (*inner).clone()))
                            .collect(),
                    ),
                    Some(SimVal::OthersLogic(l)) => SimVal::Record(
                        rfields
                            .iter()
                            .map(|&(fnm, ftm)| {
                                let is_int = ftm.is_some_and(|s| {
                                    matches!(
                                        self.design.interner.resolve(s),
                                        "integer" | "natural" | "positive"
                                    )
                                });
                                let fv = if is_int {
                                    SimVal::Int(
                                        if matches!(l, Logic9::One | Logic9::H) { 1 } else { 0 },
                                    )
                                } else {
                                    SimVal::Logic(l)
                                };
                                (fnm, fv)
                            })
                            .collect(),
                    ),
                    Some(other) => other,
                };
            }
        }

        if let Some(&tsym) = subtype.type_mark.last()
            && self.design.access_types.contains(&tsym)
        {
            return match init_v {
                Some(v) => v,
                None => SimVal::Null,
            };
        }

        // Allocate a protected object instance if `subtype` names a known protected type!
        if let Some(&tsym) = subtype.type_mark.last()
            && let Some((body_fidx, body_decls)) = self.design.protected_bodies.get(&tsym) {
                let body_fidx = *body_fidx;
                let decls_clone = body_decls.clone();
                let mut fields = HashMap::default();
                // Inherit generic package constants (`size`, `t` actuals) from the
                // enclosing protected object / package instance so nested types
                // like `array (1 to size) of t` get the right bounds.
                if !self.design.pkg_inst_const_names.is_empty() {
                    for (&k, v) in locals.iter() {
                        if self.design.pkg_inst_const_names.contains(&k)
                            || matches!(v, SimVal::SubprogSigAlias(..))
                        {
                            fields.entry(k).or_insert_with(|| v.clone());
                        }
                    }
                }
                let qpkg = if subtype.type_mark.len() >= 2 {
                    Some(subtype.type_mark[subtype.type_mark.len() - 2])
                } else {
                    None
                };
                if let Some(pkg) = qpkg {
                    self.inject_pkg_inst_bindings(pkg, &mut fields);
                    self.inject_pkg_scoped_consts(pkg, &mut fields);
                }
                for d in &decls_clone {
                    self.init_local_decl(body_fidx, d, &mut fields);
                }
                let oid = self
                    .state
                    .protected
                    .alloc_in_pkg(tsym, body_fidx, qpkg, fields);
                return SimVal::Protected(oid);
            }

        match (tm, init_v) {
            (_, Some(v)) => v,
            ("std_logic" | "std_ulogic", None) => SimVal::Logic(Logic9::U),
            ("bit", None) => SimVal::Logic(Logic9::Zero),
            ("boolean", None) => SimVal::Bool(false),
            ("integer", None) => SimVal::Int(i32::MIN as i64),
            ("positive", None) => SimVal::Int(1),
            ("natural", None) => SimVal::Int(0),
            ("time" | "delay_length", None) => SimVal::TimeFs(0),
            ("real", None) => SimVal::Real(-1.797_693_134_862_315_7e308),
            ("character", None) => SimVal::Str("\0".to_owned()),
            ("line", None) => SimVal::Line(String::new()),
            ("string", None) => SimVal::Str(String::new()),
            _ => {
                if let Some(&tsym) = subtype.type_mark.last()
                    && let Some(vars) = self.design.enum_type_variants.get(&tsym)
                    && let Some(first) = vars.first()
                {
                    return SimVal::Enum(0, first.clone());
                }
                SimVal::Int(0)
            }
        }
    }

    /// `S'stable(T)` / `S'quiet(T)`: no event (activity) on `S` for the last `T` fs, and none in
    /// the current delta cycle.
    fn attr_stable_quiet(&self, sid: SigId, stable: bool, t_fs: i64) -> bool {
        let (now_active, last) = if stable {
            (self.state.has_event(sid), self.state.last_event_fs[sid.0 as usize])
        } else {
            (self.state.is_active(sid), self.state.last_active_fs[sid.0 as usize])
        };
        if now_active {
            return false;
        }
        if last == u64::MAX {
            return true;
        }
        (self.state.now_fs.saturating_sub(last) as i64) >= t_fs
    }

    fn default_allocated_value(
        &self,
        tsym: Symbol,
        _locals: &HashMap<Symbol, SimVal>,
    ) -> SimVal {
        if let Some(fields) = self.design.record_type_fields.get(&tsym) {
            let rec = fields
                .iter()
                .map(|&(fnm, ftm)| (fnm, self.default_val_for_type_mark(ftm)))
                .collect();
            return SimVal::Record(rec);
        }
        self.default_val_for_type_mark(Some(tsym))
    }

    fn default_val_for_type_mark(&self, tm_sym: Option<Symbol>) -> SimVal {
        let Some(sym) = tm_sym else {
            return SimVal::Int(0);
        };
        match self.design.interner.resolve(sym) {
            "std_logic" | "std_ulogic" => SimVal::Logic(Logic9::U),
            "bit" => SimVal::Logic(Logic9::Zero),
            "boolean" => SimVal::Bool(false),
            "integer" => SimVal::Int(i32::MIN as i64),
            "positive" => SimVal::Int(1),
            "natural" => SimVal::Int(0),
            "time" | "delay_length" => SimVal::TimeFs(0),
            "real" => SimVal::Real(-1.797_693_134_862_315_7e308),
            "line" => SimVal::Line(String::new()),
            "string" => SimVal::Str(String::new()),
            _ => {
                if self.design.access_types.contains(&sym) {
                    return SimVal::Null;
                }
                if let Some(vars) = self.design.enum_type_variants.get(&sym)
                    && let Some(first) = vars.first()
                {
                    return SimVal::Enum(0, first.clone());
                }
                SimVal::Int(0)
            }
        }
    }

    fn emit_line(&mut self, line: String) {
        self.state.output_lines.push(line);
    }

    // -------------------------------------------------------------------------
    // Blocking Sequential Execution (sensitivity-list processes & pure functions)
    // -------------------------------------------------------------------------

    pub fn exec_seq_blocking(
        &mut self,
        stmts: &[SeqStmt],
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> StepOutcome {
        for stmt in stmts {
            if self.state.stopped {
                return StepOutcome::Stopped;
            }
            let out = self.exec_one_blocking(stmt, locals);
            if self.state.stopped {
                return StepOutcome::Stopped;
            }
            match out {
                StepOutcome::Done => {}
                other => return other,
            }
        }
        StepOutcome::Done
    }

    pub(crate) fn exec_stmt_blocking(
        &mut self,
        stmt: &SeqStmt,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> StepOutcome {
        self.exec_one_blocking(stmt, locals)
    }

    /// Access-heap GC at a *statement boundary of a process body*. Only here are there no
    /// in-flight temporaries (argument lists, function results, aggregates, borrowed
    /// in-out actuals) held in Rust frames, so the roots are exactly: this process's `locals`
    /// (taken out of `state.procs` while it runs) plus everything `collect_access_roots` sees.
    /// Inside a subprogram call (`call_depth > 0`) or a resumed call frame, skip: those hold
    /// caller state in Rust locals that is not visible as roots.
    #[cold]
    #[inline(never)]
    fn gc_access_safe_point(&mut self, locals: &HashMap<Symbol, SimVal>) {
        if self.state.call_depth != 0 || self.state.gc_nest != 0 {
            return;
        }
        match self.state.procs.get(self.proc_id.0 as usize) {
            Some(pr) if pr.stack.is_empty() => {}
            _ => return,
        }
        let mut extra = Vec::new();
        for v in locals.values() {
            v.for_each_access_id(&mut |id| extra.push(id));
        }
        self.state.gc_access_heap(&extra);
    }

    /// Same as `gc_access_safe_point` for the frame-stack stepper (`step_stack`): the process
    /// `locals` and the suspended/active `stack` frames are Rust-held, so add them as roots.
    /// Each loop iteration of `step_stack` is a statement boundary.
    #[cold]
    #[inline(never)]
    fn gc_access_step_safe_point(
        &mut self,
        locals: &HashMap<Symbol, SimVal>,
        stack: &[ExecFrame],
    ) {
        if self.state.call_depth != 0 || self.state.gc_nest != 0 {
            return;
        }
        let mut extra = Vec::new();
        for v in locals.values() {
            v.for_each_access_id(&mut |id| extra.push(id));
        }
        for fr in stack {
            if let ExecFrame::ProcCall {
                saved_locals,
                nested_shadow,
                ..
            } = fr
            {
                for v in saved_locals.values() {
                    v.for_each_access_id(&mut |id| extra.push(id));
                }
                if let Some(sh) = nested_shadow {
                    for (_, prev) in sh {
                        if let Some(v) = prev {
                            v.for_each_access_id(&mut |id| extra.push(id));
                        }
                    }
                }
            }
        }
        self.state.gc_access_heap(&extra);
    }

    fn exec_one_blocking(
        &mut self,
        stmt: &SeqStmt,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> StepOutcome {
        if self.state.stopped {
            return StepOutcome::Stopped;
        }
        if self.state.heap.should_gc() {
            self.gc_access_safe_point(locals);
        }
        match stmt {
            SeqStmt::SigAssign {
                target,
                waveforms,
                span,
            } => {
                self.hit_cov_stmt(*span);
                self.apply_sig_assign(*target, waveforms, *span, locals);
                if self.state.stopped {
                    if self.state.len_err_field.is_some() {
                        self.attach_sig_len_err_span(waveforms);
                    }
                    StepOutcome::Stopped
                } else {
                    StepOutcome::Done
                }
            }
            SeqStmt::VarAssign {
                target,
                value,
                cond_else,
                span,
            } => {
                self.hit_cov_stmt(*span);
                let mut chosen = *value;
                if !cond_else.is_empty() {
                    for (cond, alt) in cond_else {
                        let c = self.eval_expr(*cond, locals).to_bool();
                        if self.state.stopped {
                            return StepOutcome::Stopped;
                        }
                        if c {
                            break;
                        }
                        chosen = *alt;
                    }
                }
                let val = self.eval_expr_for_var_target(*target, chosen, locals);
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                self.assign_var(*target, val, locals);
                if self.state.stopped {
                    // Record field-length checks leave the span unset so gold can
                    // highlight the whole `p := (x => ...)` statement. Other
                    // assign_var errors that already attached a span are unchanged
                    // (`attach_span_to_last_error` is a no-op then).
                    let use_stmt = self.state.output_lines.last().is_some_and(|l| {
                        l.starts_with("** Error: ")
                            && l.contains("does not match target length")
                    });
                    let sp = if use_stmt {
                        *span
                    } else {
                        self.hir().expr(chosen).span
                    };
                    self.state.attach_span_to_last_error(sp);
                    StepOutcome::Stopped
                } else {
                    StepOutcome::Done
                }
            }
            SeqStmt::Force { target, value, .. } => {
                // Use locals so a procedure-local `alias s1 is <<signal path>>`
                // resolves even when the caller instance has no signal named s1
                // (NVC ename6: package body force called from the top process).
                if let Some(sid) = self.expr_to_sig_in(self.file_idx, *target, locals) {
                    let v = self.eval_expr(*value, locals);
                    if self.state.stopped {
                        return StepOutcome::Stopped;
                    }
                    self.apply_force(sid, &v, None);
                }
                StepOutcome::Done
            }
            SeqStmt::Release { target, .. } => {
                if let Some(sid) = self.expr_to_sig_in(self.file_idx, *target, locals) {
                    self.state.release_force(sid);
                }
                StepOutcome::Done
            }
            SeqStmt::If {
                cond,
                then_stmts,
                elsifs,
                else_stmts,
                span,
            } => {
                use crate::coverage::BranchKind;
                self.hit_cov_stmt(*span);
                let cond_span = self.hir().expr(*cond).span;
                let true_span = if cond_span != Span::DUMMY {
                    cond_span
                } else {
                    *span
                };
                let c = self.eval_expr(*cond, locals).to_bool();
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                if c {
                    self.hit_cov_branch(true_span, BranchKind::IfTrue);
                    return self.exec_seq_blocking(then_stmts, locals);
                }
                for (ec, eb) in elsifs {
                    let ecv = self.eval_expr(*ec, locals).to_bool();
                    if self.state.stopped {
                        return StepOutcome::Stopped;
                    }
                    if ecv {
                        let ec_span = self.hir().expr(*ec).span;
                        let bspan = if ec_span != Span::DUMMY {
                            ec_span
                        } else {
                            *span
                        };
                        self.hit_cov_branch(bspan, BranchKind::Elsif);
                        return self.exec_seq_blocking(eb, locals);
                    }
                }
                if !else_stmts.is_empty() {
                    let es = eval_seq_stmt_span(&else_stmts[0]);
                    let bspan = if es != Span::DUMMY { es } else { *span };
                    self.hit_cov_branch(bspan, BranchKind::Else);
                } else {
                    self.hit_cov_branch(true_span, BranchKind::IfFalse);
                }
                self.exec_seq_blocking(else_stmts, locals)
            }
            SeqStmt::Case {
                selector,
                alts,
                matching,
                span,
            } => {
                use crate::coverage::BranchKind;
                self.hit_cov_stmt(*span);
                let sv = self.eval_expr(*selector, locals);
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                self.check_case_expr_length(&sv, alts, *span);
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                for (choices, body) in alts {
                    let matched = self.choices_match_mode(&sv, choices, locals, *matching);
                    if self.state.stopped {
                        return StepOutcome::Stopped;
                    }
                    if matched {
                        let alt_span = body
                            .first()
                            .map(eval_seq_stmt_span)
                            .filter(|s| *s != Span::DUMMY)
                            .unwrap_or(*span);
                        self.hit_cov_branch(alt_span, BranchKind::CaseAlt);
                        return self.exec_seq_blocking(body, locals);
                    }
                }
                StepOutcome::Done
            }
            SeqStmt::Loop { kind, body, .. } => match kind {
                LoopKind::For { var, range } => {
                    let (l, dir, r) = self.eval_range_bounds(self.file_idx, range, locals, 0);
                    if self.state.stopped {
                        return StepOutcome::Stopped;
                    }
                    let step = if dir == Dir::To { 1 } else { -1 };
                    let mut cur = l;
                    let saved_var = locals.get(var).cloned();
                    let mut res = StepOutcome::Done;
                    loop {
                        if self.state.stopped {
                            res = StepOutcome::Stopped;
                            break;
                        }
                        if (step > 0 && cur > r) || (step < 0 && cur < r) {
                            break;
                        }
                        locals.insert(*var, SimVal::Int(cur));
                        match self.exec_seq_blocking(body, locals) {
                            StepOutcome::Done | StepOutcome::NextLoop => {}
                            StepOutcome::ExitLoop => break,
                            other => {
                                res = other;
                                break;
                            }
                        }
                        cur = cur.wrapping_add(step);
                    }
                    match saved_var {
                        Some(v) => {
                            locals.insert(*var, v);
                        }
                        None => {
                            locals.remove(var);
                        }
                    }
                    res
                }
                LoopKind::While(cond) => {
                    let limit = self.state.max_loop_iters.max(1);
                    let mut exited = false;
                    for _ in 0..limit {
                        if self.state.stopped {
                            return StepOutcome::Stopped;
                        }
                        let keep = self.eval_expr(*cond, locals).to_bool();
                        if self.state.stopped {
                            return StepOutcome::Stopped;
                        }
                        if !keep {
                            exited = true;
                            break;
                        }
                        match self.exec_seq_blocking(body, locals) {
                            StepOutcome::Done | StepOutcome::NextLoop => {}
                            StepOutcome::ExitLoop => {
                                exited = true;
                                break;
                            }
                            other => return other,
                        }
                    }
                    if !exited && !self.state.stopped {
                        self.state.report_runtime_error(format!(
                            "while-loop iteration limit ({limit}) exceeded"
                        ));
                        self.state.stopped = true;
                        self.state.exit_code = 1;
                        return StepOutcome::Stopped;
                    }
                    StepOutcome::Done
                }
                LoopKind::Infinite => {
                    let limit = self.state.max_loop_iters.max(1);
                    let mut exited = false;
                    for _ in 0..limit {
                        if self.state.stopped {
                            return StepOutcome::Stopped;
                        }
                        match self.exec_seq_blocking(body, locals) {
                            StepOutcome::Done | StepOutcome::NextLoop => {}
                            StepOutcome::ExitLoop => {
                                exited = true;
                                break;
                            }
                            other => return other,
                        }
                    }
                    if !exited && !self.state.stopped {
                        self.state.report_runtime_error(format!(
                            "loop iteration limit ({limit}) exceeded"
                        ));
                        self.state.stopped = true;
                        self.state.exit_code = 1;
                        return StepOutcome::Stopped;
                    }
                    StepOutcome::Done
                }
            },
            SeqStmt::Return { expr, .. } => {
                let v = expr.map(|e| self.eval_expr(e, locals));
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                StepOutcome::Return(v)
            }
            SeqStmt::Exit { when, .. } => {
                let cond = when.is_none_or(|w| self.eval_expr(w, locals).to_bool());
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                if cond {
                    StepOutcome::ExitLoop
                } else {
                    StepOutcome::Done
                }
            }
            SeqStmt::Next { when, .. } => {
                let cond = when.is_none_or(|w| self.eval_expr(w, locals).to_bool());
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                if cond {
                    StepOutcome::NextLoop
                } else {
                    StepOutcome::Done
                }
            }
            SeqStmt::Report { msg, severity, .. } => {
                let m = self.eval_expr(*msg, locals).to_bit_string();
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                let sev = match severity {
                    Some(s) => {
                        let sv = self.eval_expr(*s, locals).to_bit_string();
                        if self.state.stopped {
                            return StepOutcome::Stopped;
                        }
                        sv
                    }
                    None => "note".to_owned(),
                };
                self.handle_report(&sev, &m);
                if self.state.stopped {
                    StepOutcome::Stopped
                } else {
                    StepOutcome::Done
                }
            }
            SeqStmt::Assert {
                cond,
                report,
                severity,
                ..
            } => {
                let ok = self.eval_expr(*cond, locals).to_bool();
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                if !ok {
                    let m = match report {
                        Some(r) => {
                            let ms = self.eval_expr(*r, locals).to_bit_string();
                            if self.state.stopped {
                                return StepOutcome::Stopped;
                            }
                            ms
                        }
                        None => "Assertion violation".to_owned(),
                    };
                    let sev = match severity {
                        Some(s) => {
                            let sv = self.eval_expr(*s, locals).to_bit_string();
                            if self.state.stopped {
                                return StepOutcome::Stopped;
                            }
                            sv
                        }
                        None => "error".to_owned(),
                    };
                    self.handle_report(&sev, &m);
                }
                if self.state.stopped {
                    StepOutcome::Stopped
                } else {
                    StepOutcome::Done
                }
            }
            SeqStmt::Call { expr, .. } => self.exec_proc_call(*expr, locals, false),
            SeqStmt::Null { .. } | SeqStmt::Wait { .. } => StepOutcome::Done,
        }
    }

    // -------------------------------------------------------------------------
    // Resumable Wait-Driven Execution (for testbench processes with `wait`)
    // -------------------------------------------------------------------------

    pub fn resume_wait_process(&mut self, body: &[SeqStmt]) -> StepOutcome {
        let mut stack = std::mem::take(&mut self.state.procs[self.proc_id.0 as usize].stack);
        let mut locals = std::mem::take(&mut self.state.procs[self.proc_id.0 as usize].locals);

        if stack.is_empty() {
            stack.push(ExecFrame::Block { stmt_idx: 0 });
        }
        // Restore active `file_idx` and lexical nested subprograms if resuming inside a `ProcCall`
        self.nested_decls.clear();
        for f in &stack {
            if let ExecFrame::ProcCall {
                file_idx, decls, ..
            } = f
            {
                self.file_idx = *file_idx;
                if !decls.is_empty() {
                    let mut nflags = 0u8;
                    for d in decls {
                        if let Decl::Subprogram { name, body: Some(_), .. } = d {
                            nflags |= NESTED_HAS_SUB;
                            if self.design.interner.resolve(*name).starts_with('"') {
                                nflags |= NESTED_HAS_OP;
                            }
                        }
                    }
                    self.nested_decls
                        .push((*file_idx, Cow::Owned(decls.clone()), nflags));
                }
            }
        }

        let outcome = self.step_stack(body, &mut stack, &mut locals);

        self.state.procs[self.proc_id.0 as usize].stack = stack;
        self.state.procs[self.proc_id.0 as usize].locals = locals;
        outcome
    }

    fn step_stack(
        &mut self,
        root_body: &[SeqStmt],
        stack: &mut Vec<ExecFrame>,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> StepOutcome {
        // Check if suspended inside `p_wait_until_eq` poll loop!
        if let Some(ExecFrame::ProbeWaitEq {
            sig,
            expected,
            deadline_fs,
            poll_fs,
        }) = stack.last().cloned()
        {
            let cur = self.state.sig_bytes(self.design, sig);
            if cur == expected.as_slice() {
                stack.pop();
            } else if self.state.now_fs >= deadline_fs {
                self.state.errors += 1;
                let path = &self.design.signal(sig).path;
                self.emit_line(format!("** Error: probe p_wait_until_eq timeout on {path}"));
                stack.pop();
            } else {
                let next_t = (self.state.now_fs + poll_fs).min(deadline_fs);
                self.state.procs[self.proc_id.0 as usize].wait = WaitCond::UntilTime(next_t);
                self.state
                    .schedule_event(next_t, EventKind::ProcWake { proc: self.proc_id });
                return StepOutcome::Suspended;
            }
        }

        let mut steps_this_wake: usize = 0;
        let max_steps = self.state.max_loop_iters.max(1);
        loop {
            steps_this_wake += 1;
            if self.state.heap.should_gc() {
                self.gc_access_step_safe_point(locals, stack);
            }
            if steps_this_wake > max_steps || stack.len() > self.state.max_frame_stack {
                let pname = self
                    .design
                    .processes
                    .get(self.proc_id.0 as usize)
                    .map(|p| p.name.clone())
                    .unwrap_or_else(|| "<init>".to_owned());
                self.state.report_runtime_error(format!(
                    "runaway execution (steps={steps_this_wake}, limit={max_steps}, stack={}) in `{pname}`",
                    stack.len()
                ));
                self.state.stopped = true;
                self.state.exit_code = 1;
                return StepOutcome::Stopped;
            }
            if self.state.stopped {
                return StepOutcome::Stopped;
            }
            if stack.is_empty() {
                // Reached end of wait-driven process: VHDL wraps back to statement 0 automatically.
                stack.push(ExecFrame::Block { stmt_idx: 0 });
            }

            let Some(cur_stmts) = resolve_active_stmts(root_body, stack) else {
                stack.pop();
                continue;
            };
            let idx = frame_stmt_idx(stack.last().unwrap());
            if idx >= cur_stmts.len() {
                // Finished current block/loop/branch/procedure call
                match stack.pop().unwrap() {
                    ExecFrame::Block { .. } => {
                        if self.state.interp_one_shot && stack.is_empty() {
                            return StepOutcome::Done;
                        }
                        // IEEE 1076: a wait-driven process automatically wraps back to statement 0!
                        stack.push(ExecFrame::Block { stmt_idx: 0 });
                        continue;
                    }
                    ExecFrame::ProcCall {
                        decls,
                        saved_file_idx,
                        saved_locals,
                        nested_shadow,
                        out_writes,
                        ..
                    } => {
                        if !decls.is_empty() {
                            self.nested_decls.pop();
                        }
                        self.file_idx = saved_file_idx;
                        if let Some(shadowed) = nested_shadow {
                            let captured: Vec<(ExprId, SimVal)> = out_writes
                                .into_iter()
                                .filter_map(|(psym, ae)| {
                                    locals.get(&psym).cloned().map(|v| (ae, v))
                                })
                                .collect();
                            free_local_protected_vars(self.state, &decls, locals);
                            for (sym, prev) in shadowed {
                                if let Some(pv) = prev {
                                    locals.insert(sym, pv);
                                } else {
                                    locals.remove(&sym);
                                }
                            }
                            for (actual_expr, val) in captured {
                                self.assign_var(actual_expr, val, locals);
                            }
                        } else {
                            let proc_locals = std::mem::replace(locals, saved_locals);
                            for (psym, actual_expr) in out_writes {
                                if let Some(val) = proc_locals.get(&psym).cloned() {
                                    self.assign_var(actual_expr, val, locals);
                                }
                            }
                            free_local_protected_vars(self.state, &decls, &proc_locals);
                            self.state.locals_pool.put(proc_locals);
                        }
                        continue;
                    }
                    ExecFrame::IfBranch { .. } | ExecFrame::CaseBranch { .. } => {
                        advance_parent(stack);
                    }
                    ExecFrame::Loop {
                        var,
                        mut cur,
                        end,
                        step,
                        ..
                    } => {
                        if step == 0 {
                            let while_cond = match resolve_parent_stmt(root_body, stack) {
                                Some(SeqStmt::Loop {
                                    kind: LoopKind::While(c),
                                    ..
                                }) => Some(*c),
                                _ => None,
                            };
                            let keep = match while_cond {
                                Some(c) => self.eval_expr(c, locals).to_bool(),
                                None => true,
                            };
                            if keep {
                                stack.push(ExecFrame::Loop {
                                    var,
                                    cur,
                                    end,
                                    step,
                                    stmt_idx: 0,
                                });
                            } else {
                                advance_parent(stack);
                            }
                        } else {
                            cur += step;
                            let done = (step > 0 && cur > end) || (step < 0 && cur < end);
                            if !done {
                                if let Some(v) = var {
                                    locals.insert(v, SimVal::Int(cur));
                                }
                                stack.push(ExecFrame::Loop {
                                    var,
                                    cur,
                                    end,
                                    step,
                                    stmt_idx: 0,
                                });
                            } else {
                                advance_parent(stack);
                            }
                        }
                    }
                    ExecFrame::ProbeWaitEq { .. } => {}
                }
                continue;
            }

            // ZERO-CLONE dispatch on `cur_stmts[idx]`!
            // Borrow only cheap Copy fields (`ExprId`, lengths, `Symbol`) before mutating `stack`.
            enum Action {
                Wait {
                    has_on: bool,
                    until: Option<ExprId>,
                    for_expr: Option<ExprId>,
                },
                If {
                    cond: ExprId,
                    elsif_conds: [ExprId; 8],
                    n_elsifs: usize,
                    has_else: bool,
                    span: Span,
                },
                LoopInfinite,
                LoopWhile(ExprId),
                LoopFor {
                    var: Symbol,
                },
                Call(ExprId),
                SigAssign {
                    target: ExprId,
                },
                VarAssign {
                    target: ExprId,
                    value: ExprId,
                    has_cond_else: bool,
                    span: Span,
                },
                Exit {
                    when: Option<ExprId>,
                },
                Next {
                    when: Option<ExprId>,
                },
                Null,
                FallbackClone,
            }

            let action = match &cur_stmts[idx] {
                SeqStmt::Wait {
                    on,
                    until,
                    for_expr,
                    ..
                } => Action::Wait {
                    has_on: !on.is_empty(),
                    until: *until,
                    for_expr: *for_expr,
                },
                SeqStmt::If {
                    cond,
                    elsifs,
                    else_stmts,
                    span,
                    ..
                } if elsifs.len() <= 8 => {
                    let mut ec = [ExprId(0); 8];
                    for (i, (c, _)) in elsifs.iter().enumerate() {
                        ec[i] = *c;
                    }
                    Action::If {
                        cond: *cond,
                        elsif_conds: ec,
                        n_elsifs: elsifs.len(),
                        has_else: !else_stmts.is_empty(),
                        span: *span,
                    }
                }
                SeqStmt::Loop {
                    kind: LoopKind::Infinite,
                    ..
                } => Action::LoopInfinite,
                SeqStmt::Loop {
                    kind: LoopKind::While(c),
                    ..
                } => Action::LoopWhile(*c),
                SeqStmt::Loop {
                    kind: LoopKind::For { var, .. },
                    ..
                } => Action::LoopFor { var: *var },
                SeqStmt::Call { expr, .. } => Action::Call(*expr),
                SeqStmt::SigAssign { target, .. } => Action::SigAssign { target: *target },
                SeqStmt::VarAssign {
                    target,
                    value,
                    cond_else,
                    span,
                } => Action::VarAssign {
                    target: *target,
                    value: *value,
                    has_cond_else: !cond_else.is_empty(),
                    span: *span,
                },
                SeqStmt::Exit { when, .. } => Action::Exit { when: *when },
                SeqStmt::Next { when, .. } => Action::Next { when: *when },
                SeqStmt::Null { .. } => Action::Null,
                _ => Action::FallbackClone,
            };

            match action {
                Action::Null => {
                    advance_top(stack);
                }
                Action::VarAssign {
                    target,
                    value,
                    has_cond_else: false,
                    span,
                } => {
                    self.hit_cov_stmt(span);
                    advance_top(stack);
                    let val = self.eval_expr_for_var_target(target, value, locals);
                    if self.state.stopped {
                        return StepOutcome::Stopped;
                    }
                    self.assign_var(target, val, locals);
                    if self.state.stopped {
                        return StepOutcome::Stopped;
                    }
                }
                Action::SigAssign { target } => {
                    let (wf, span) = match &resolve_active_stmts(root_body, stack).unwrap()[idx] {
                        SeqStmt::SigAssign {
                            waveforms, span, ..
                        } => (waveforms.clone(), *span),
                        _ => unreachable!(),
                    };
                    self.hit_cov_stmt(span);
                    advance_top(stack);
                    self.apply_sig_assign(target, &wf, span, locals);
                    if self.state.stopped {
                        if self.state.len_err_field.is_some() {
                            self.attach_sig_len_err_span(&wf);
                        }
                        return StepOutcome::Stopped;
                    }
                }
                Action::Exit { when } => {
                    advance_top(stack);
                    let do_exit = when.is_none_or(|w| self.eval_expr(w, locals).to_bool());
                    if self.state.stopped {
                        return StepOutcome::Stopped;
                    }
                    if do_exit {
                        while let Some(f) = stack.pop() {
                            if matches!(f, ExecFrame::Loop { .. }) {
                                advance_top(stack);
                                break;
                            }
                        }
                    }
                }
                Action::Next { when } => {
                    advance_top(stack);
                    let do_next = when.is_none_or(|w| self.eval_expr(w, locals).to_bool());
                    if self.state.stopped {
                        return StepOutcome::Stopped;
                    }
                    if do_next {
                        while let Some(top) = stack.last_mut() {
                            if let ExecFrame::Loop { stmt_idx, .. } = top {
                                *stmt_idx = usize::MAX;
                                break;
                            }
                            stack.pop();
                        }
                    }
                }
                Action::If {
                    cond,
                    elsif_conds,
                    n_elsifs,
                    has_else,
                    span,
                } => {
                    use crate::coverage::BranchKind;
                    self.hit_cov_stmt(span);
                    let cond_span = self.hir().expr(cond).span;
                    let true_span = if cond_span != Span::DUMMY {
                        cond_span
                    } else {
                        span
                    };
                    let cond_ok = self.eval_expr(cond, locals).to_bool();
                    if self.state.stopped {
                        return StepOutcome::Stopped;
                    }
                    if cond_ok {
                        self.hit_cov_branch(true_span, BranchKind::IfTrue);
                        stack.push(ExecFrame::IfBranch {
                            branch: 0,
                            stmt_idx: 0,
                        });
                    } else {
                        let mut matched = None;
                        for (bi, &ec_expr) in elsif_conds.iter().enumerate().take(n_elsifs) {
                            let ec_ok = self.eval_expr(ec_expr, locals).to_bool();
                            if self.state.stopped {
                                return StepOutcome::Stopped;
                            }
                            if ec_ok {
                                let ec_span = self.hir().expr(ec_expr).span;
                                let bspan = if ec_span != Span::DUMMY {
                                    ec_span
                                } else {
                                    span
                                };
                                self.hit_cov_branch(bspan, BranchKind::Elsif);
                                matched = Some(bi + 1);
                                break;
                            }
                        }
                        if let Some(b) = matched {
                            stack.push(ExecFrame::IfBranch {
                                branch: b,
                                stmt_idx: 0,
                            });
                        } else if has_else {
                            let bspan = match &resolve_active_stmts(root_body, stack).unwrap()[idx]
                            {
                                SeqStmt::If { else_stmts, .. } if !else_stmts.is_empty() => {
                                    let es = eval_seq_stmt_span(&else_stmts[0]);
                                    if es != Span::DUMMY { es } else { span }
                                }
                                _ => span,
                            };
                            self.hit_cov_branch(bspan, BranchKind::Else);
                            stack.push(ExecFrame::IfBranch {
                                branch: n_elsifs + 1,
                                stmt_idx: 0,
                            });
                        } else {
                            self.hit_cov_branch(true_span, BranchKind::IfFalse);
                            advance_top(stack);
                        }
                    }
                }
                Action::LoopInfinite => {
                    stack.push(ExecFrame::Loop {
                        var: None,
                        cur: 0,
                        end: 0,
                        step: 0,
                        stmt_idx: 0,
                    });
                }
                Action::LoopWhile(c) => {
                    if self.eval_expr(c, locals).to_bool() {
                        stack.push(ExecFrame::Loop {
                            var: None,
                            cur: 0,
                            end: 0,
                            step: 0,
                            stmt_idx: 0,
                        });
                    } else {
                        advance_top(stack);
                    }
                }
                Action::LoopFor { var } => {
                    let (range, fast_body) = match &resolve_active_stmts(root_body, stack).unwrap()[idx] {
                        SeqStmt::Loop {
                            kind: LoopKind::For { range, .. },
                            body,
                            ..
                        } => {
                            let fb = if self.cov_plan.is_none()
                                && stmt_slice_is_wait_and_call_free(body)
                            {
                                Some(body.clone())
                            } else {
                                None
                            };
                            (range.clone(), fb)
                        }
                        _ => unreachable!(),
                    };
                    let (l, dir, r) = self.eval_range_bounds(self.file_idx, &range, locals, 0);
                    let step = if dir == Dir::To { 1 } else { -1 };
                    let empty = (step > 0 && l > r) || (step < 0 && l < r);
                    if !empty {
                        if let Some(body) = fast_body {
                            // Fast path: wait/call-free `for` loop executes directly without
                            // per-iteration `ExecFrame::Loop` push/pop or stack traversal!
                            let saved_var = locals.get(&var).cloned();
                            let mut cur = l;
                            let mut iters = 0usize;
                            let iter_limit = self.state.max_loop_iters.max(1);
                            loop {
                                iters += 1;
                                if iters > iter_limit {
                                    self.state.report_runtime_error(format!(
                                        "for-loop exceeded max_loop_iters ({iter_limit})"
                                    ));
                                    return StepOutcome::Stopped;
                                }
                                locals.insert(var, SimVal::Int(cur));
                                match self.exec_seq_blocking(&body, locals) {
                                    StepOutcome::Stopped => return StepOutcome::Stopped,
                                    StepOutcome::ExitLoop => break,
                                    StepOutcome::NextLoop | StepOutcome::Done => {}
                                    StepOutcome::Return(v) => return StepOutcome::Return(v),
                                    StepOutcome::Suspended => return StepOutcome::Suspended,
                                }
                                cur += step;
                                if (step > 0 && cur > r) || (step < 0 && cur < r) {
                                    break;
                                }
                            }
                            if let Some(prev) = saved_var {
                                locals.insert(var, prev);
                            } else {
                                locals.remove(&var);
                            }
                            advance_top(stack);
                        } else {
                            locals.insert(var, SimVal::Int(l));
                            stack.push(ExecFrame::Loop {
                                var: Some(var),
                                cur: l,
                                end: r,
                                step,
                                stmt_idx: 0,
                            });
                        }
                    } else {
                        advance_top(stack);
                    }
                }
                Action::Wait {
                    has_on,
                    until,
                    for_expr,
                } => {
                    let on = if has_on {
                        match &resolve_active_stmts(root_body, stack).unwrap()[idx] {
                            SeqStmt::Wait { on, .. } => on.clone(),
                            _ => Vec::new(),
                        }
                    } else {
                        Vec::new()
                    };
                    advance_top(stack);
                    if on.is_empty() && until.is_none() && for_expr.is_none() {
                        self.state.procs[self.proc_id.0 as usize].wait = WaitCond::Forever;
                        return StepOutcome::Suspended;
                    }
                    if let Some(fe) = for_expr {
                        let dur_fs = match self.eval_expr(fe, locals) {
                            SimVal::TimeFs(t) => t.max(0) as u64,
                            SimVal::Int(n) => n.max(0) as u64,
                            _ => 0,
                        };
                        let wake = self.state.now_fs.saturating_add(dur_fs);
                        if until.is_none() && on.is_empty() {
                            self.state.procs[self.proc_id.0 as usize].wait =
                                WaitCond::UntilTime(wake);
                            if dur_fs == 0 {
                                self.state.next_delta_procs.push(self.proc_id);
                            } else {
                                self.state
                                    .schedule_event(wake, EventKind::ProcWake { proc: self.proc_id });
                            }
                            return StepOutcome::Suspended;
                        }
                    }
                    let timeout_fs = for_expr.map(|fe| {
                        let dur = match self.eval_expr(fe, locals) {
                            SimVal::TimeFs(t) => t.max(0) as u64,
                            _ => 0,
                        };
                        let w = self.state.now_fs.saturating_add(dur);
                        self.state
                            .schedule_event(w, EventKind::ProcWake { proc: self.proc_id });
                        w
                    });
                    // Fast-path `wait until rising_edge(clk)` / `falling_edge(clk)`!
                    if on.is_empty()
                        && let Some(ue) = until
                            && let Expr::IndexedOrCall { prefix, args } =
                                &self.hir().expr(ue).kind
                                && args.len() == 1
                                    && let Expr::Name(fn_sym) = self.hir().expr(*prefix).kind {
                                        let fname = self.design.interner.resolve(fn_sym);
                                        if (fname == "rising_edge" || fname == "falling_edge")
                                            && let Some(ae) = args[0].actual
                                            && let Some(sig) =
                                                self.expr_to_sig_in(self.file_idx, ae, locals)
                                        {
                                            self.state.procs[self.proc_id.0 as usize]
                                                .wait = WaitCond::OnEdge {
                                                sig,
                                                rising: fname == "rising_edge",
                                                timeout_fs,
                                            };
                                            return StepOutcome::Suspended;
                                        }
                                    }
                    let mut sigs = Vec::new();
                    for &e in &on {
                        if let Some(w) = self.wait_sense_of(e, locals) {
                            sigs.push(w);
                        }
                    }
                    if sigs.is_empty()
                        && let Some(ue) = until {
                            let mut whole = Vec::new();
                            self.collect_sig_refs_in(self.file_idx, ue, locals, &mut whole);
                            for s in whole {
                                sigs.push(WaitSense { sig: s, slice: None });
                            }
                        }
                    self.state.procs[self.proc_id.0 as usize].wait = WaitCond::OnSignals {
                        file_idx: self.file_idx,
                        sigs,
                        until_expr: until,
                        timeout_fs,
                    };
                    return StepOutcome::Suspended;
                }
                Action::Call(expr) => {
                    advance_top(stack);
                    if let Some((sym, qual_pkg_sym, args)) = self.extract_call_sym_args(expr, locals)
                    {
                        let mut vals = Vec::with_capacity(args.len());
                        for a in &args {
                            if let Some(ae) = a.actual {
                                vals.push(self.eval_expr(ae, locals));
                                if self.state.stopped {
                                    return StepOutcome::Stopped;
                                }
                            }
                        }
                        if (!is_builtin_proc_name(self.design.interner.resolve(sym))
                            || self.has_directly_visible_subprogram(sym))
                            && let Some(sub) = self
                                .resolve_subprogram_overload(
                                    sym,
                                    SubprogKind::Procedure,
                                    &vals,
                                    &args,
                                    locals,
                                )
                        {
                            // Fast path: wait-free procedures run directly via `exec_blocking_subprogram`
                            // with zero `ExecFrame::ProcCall` push/pop or `nested_subs` cloning!
                            if !sub.may_wait {
                                let effective_sym = match locals.get(&sym) {
                                    Some(SimVal::SubprogSigAlias(mapped, _)) => *mapped,
                                    _ => sym,
                                };
                                let eff_qpkg = qual_pkg_sym
                                    .or_else(|| self.infer_active_pkg_inst(sub.file_idx, effective_sym));
                                let out = self.exec_blocking_subprogram_ex(
                                    sub.file_idx,
                                    &sub.params,
                                    &sub.decls,
                                    &sub.body,
                                    &vals,
                                    &args,
                                    eff_qpkg,
                                    sub.is_nested,
                                    None,
                                    locals,
                                    Some(effective_sym),
                                );
                                if matches!(out, StepOutcome::Stopped) || self.state.stopped {
                                    return StepOutcome::Stopped;
                                }
                                continue;
                            }
                            let proc_fidx = sub.file_idx;
                            let params = &sub.params;
                            let decls = &sub.decls;
                            let body = Arc::clone(&sub.body);
                            let is_nested = sub.is_nested;
                            let effective_sym = match locals.get(&sym) {
                                Some(SimVal::SubprogSigAlias(mapped, _)) => *mapped,
                                _ => sym,
                            };
                            let mut saved_pre: Vec<(Symbol, Option<SimVal>)> = Vec::new();
                            if let Some(psym) = qual_pkg_sym
                                .or_else(|| self.infer_active_pkg_inst(proc_fidx, effective_sym))
                            {
                                let mut pkg_tmp = HashMap::default();
                                self.inject_pkg_inst_bindings(psym, &mut pkg_tmp);
                                for (k, v) in pkg_tmp {
                                    saved_pre.push((k, locals.insert(k, v)));
                                }
                            }
                            let (mut proc_locals, out_writes) = self.bind_subprogram_params(
                                proc_fidx, params, &vals, &args, locals,
                            );
                            if self.state.stopped {
                                return StepOutcome::Stopped;
                            }
                            for (k, prev) in saved_pre.into_iter().rev() {
                                if let Some(pv) = prev {
                                    locals.insert(k, pv);
                                } else {
                                    locals.remove(&k);
                                }
                            }
                            if let Some(psym) = qual_pkg_sym
                                .or_else(|| self.infer_active_pkg_inst(proc_fidx, effective_sym))
                            {
                                self.inject_pkg_inst_bindings(psym, &mut proc_locals);
                            }
                            for (&k, v) in locals.iter() {
                                if !proc_locals.contains_key(&k)
                                    && matches!(v, SimVal::SubprogSigAlias(..))
                                {
                                    proc_locals.insert(k, v.clone());
                                }
                            }
                            let local_ov_idx = self
                                .design
                                .instance(self.inst_id)
                                .local_funcs
                                .get(&effective_sym)
                                .and_then(|list| {
                                    list.iter().position(|(_, d)| match d {
                                        Decl::Subprogram {
                                            params: dp,
                                            body: Some(_),
                                            ..
                                        } => {
                                            dp.len() == params.len()
                                                && dp.iter().zip(params).all(|(a, b)| {
                                                    a.subtype.type_mark == b.subtype.type_mark
                                                })
                                        }
                                        _ => false,
                                    })
                                });
                            if let Some(ov_idx) = local_ov_idx {
                                if let Some(glist) = self
                                    .design
                                    .func_generic_consts
                                    .get(&(self.inst_id, effective_sym, ov_idx))
                                {
                                    for (k, v) in glist {
                                        proc_locals.insert(*k, const_to_simval(v));
                                    }
                                }
                                if let Some(alist) = self
                                    .design
                                    .func_subprog_aliases
                                    .get(&(Some(self.inst_id), effective_sym, ov_idx))
                                {
                                    for &(fsym_a, asym_a) in alist {
                                        self.state.has_subprog_sig_alias = true;
                                        proc_locals.insert(
                                            fsym_a,
                                            SimVal::SubprogSigAlias(asym_a, None),
                                        );
                                    }
                                }
                            }
                                let nested_subs: Vec<Decl> = decls
                                    .iter()
                                    .filter(|d| {
                                        matches!(
                                            d,
                                            Decl::Subprogram { body: Some(_), .. }
                                                | Decl::Type { .. }
                                                | Decl::Subtype { .. }
                                                | Decl::Alias { .. }
                                                | Decl::Variable { .. }
                                        )
                                    })
                                    .cloned()
                                    .collect();
                                let saved_file_idx = self.file_idx;
                                self.file_idx = proc_fidx;
                                if !nested_subs.is_empty() {
                                    let mut nflags = 0u8;
                                    for d in &nested_subs {
                                        if let Decl::Subprogram { name, body: Some(_), .. } = d {
                                            nflags |= NESTED_HAS_SUB;
                                            if self.design.interner.resolve(*name).starts_with('"') {
                                                nflags |= NESTED_HAS_OP;
                                            }
                                        }
                                    }
                                    self.nested_decls.push((
                                        proc_fidx,
                                        Cow::Owned(nested_subs.clone()),
                                        nflags,
                                    ));
                                }
                                if is_nested {
                                    // Lexically nested procedure: overlay own params & locals onto
                                    // enclosing `locals` so enclosing params/vars stay live & mutable!
                                    let mut own_syms: Vec<Symbol> =
                                        proc_locals.keys().copied().collect();
                                    for d in decls {
                                        match d {
                                            Decl::Variable { names, .. }
                                            | Decl::Constant { names, .. } => {
                                                own_syms.extend_from_slice(names);
                                            }
                                            Decl::Alias { name, .. } => {
                                                own_syms.push(*name);
                                            }
                                            _ => {}
                                        }
                                    }
                                    let mut shadowed: Vec<(Symbol, Option<SimVal>)> =
                                        Vec::with_capacity(own_syms.len());
                                    for s in &own_syms {
                                        if !shadowed.iter().any(|(k, _)| k == s) {
                                            shadowed.push((*s, locals.get(s).cloned()));
                                        }
                                    }
                                    for (k, v) in proc_locals {
                                        locals.insert(k, v);
                                    }
                                    for d in decls {
                                        self.init_local_decl(proc_fidx, d, locals);
                                    }
                                    stack.push(ExecFrame::ProcCall {
                                        file_idx: proc_fidx,
                                        decls: nested_subs,
                                        body,
                                        saved_file_idx,
                                        saved_locals: HashMap::default(),
                                        nested_shadow: Some(shadowed),
                                        out_writes,
                                        stmt_idx: 0,
                                    });
                                } else {
                                    for d in decls {
                                        self.init_local_decl(proc_fidx, d, &mut proc_locals);
                                    }
                                    let saved_locals = std::mem::replace(locals, proc_locals);
                                    stack.push(ExecFrame::ProcCall {
                                        file_idx: proc_fidx,
                                        decls: nested_subs,
                                        body,
                                        saved_file_idx,
                                        saved_locals,
                                        nested_shadow: None,
                                        out_writes,
                                        stmt_idx: 0,
                                    });
                                }
                                continue;
                            }
                    }
                    match self.exec_proc_call(expr, locals, true) {
                        StepOutcome::Suspended => {
                            let extra = std::mem::take(
                                &mut self.state.procs[self.proc_id.0 as usize].stack,
                            );
                            stack.extend(extra);
                            return StepOutcome::Suspended;
                        }
                        StepOutcome::Stopped => return StepOutcome::Stopped,
                        _ => {}
                    }
                }
                Action::VarAssign { .. } | Action::FallbackClone => {
                    let stmt = resolve_active_stmts(root_body, stack).unwrap()[idx].clone();
                    match stmt {
                        SeqStmt::Case {
                            selector,
                            alts,
                            matching,
                            span,
                        } => {
                            use crate::coverage::BranchKind;
                            self.hit_cov_stmt(span);
                            let sv = self.eval_expr(selector, locals);
                            if self.state.stopped {
                                return StepOutcome::Stopped;
                            }
                            self.check_case_expr_length(&sv, &alts, span);
                            if self.state.stopped {
                                return StepOutcome::Stopped;
                            }
                            let mut found = None;
                            for (ai, (choices, body)) in alts.iter().enumerate() {
                                let m = self.choices_match_mode(&sv, choices, locals, matching);
                                if self.state.stopped {
                                    return StepOutcome::Stopped;
                                }
                                if m {
                                    let alt_span = body
                                        .first()
                                        .map(eval_seq_stmt_span)
                                        .filter(|s| *s != Span::DUMMY)
                                        .unwrap_or(span);
                                    self.hit_cov_branch(alt_span, BranchKind::CaseAlt);
                                    found = Some(ai);
                                    break;
                                }
                            }
                            if let Some(ai) = found {
                                stack.push(ExecFrame::CaseBranch {
                                    alt_idx: ai,
                                    stmt_idx: 0,
                                });
                            } else {
                                advance_top(stack);
                            }
                        }
                        SeqStmt::Return { .. } => {
                            while let Some(f) = stack.pop() {
                                if let ExecFrame::ProcCall {
                                    decls,
                                    saved_file_idx,
                                    saved_locals,
                                    nested_shadow,
                                    out_writes,
                                    ..
                                } = f
                                {
                                    if !decls.is_empty() {
                                        self.nested_decls.pop();
                                    }
                                    self.file_idx = saved_file_idx;
                                    if let Some(shadowed) = nested_shadow {
                                        let captured: Vec<(ExprId, SimVal)> = out_writes
                                            .into_iter()
                                            .filter_map(|(psym, ae)| {
                                                locals.get(&psym).cloned().map(|v| (ae, v))
                                            })
                                            .collect();
                                        free_local_protected_vars(self.state, &decls, locals);
                                        for (sym, prev) in shadowed {
                                            if let Some(pv) = prev {
                                                locals.insert(sym, pv);
                                            } else {
                                                locals.remove(&sym);
                                            }
                                        }
                                        for (actual_expr, val) in captured {
                                            self.assign_var(actual_expr, val, locals);
                                        }
                                    } else {
                                        let proc_locals = std::mem::replace(locals, saved_locals);
                                        for (psym, actual_expr) in out_writes {
                                            if let Some(val) = proc_locals.get(&psym).cloned() {
                                                self.assign_var(actual_expr, val, locals);
                                            }
                                        }
                                        free_local_protected_vars(self.state, &decls, &proc_locals);
                                        self.state.locals_pool.put(proc_locals);
                                    }
                                    break;
                                }
                            }
                        }
                        other => {
                            advance_top(stack);
                            match self.exec_one_blocking(&other, locals) {
                                StepOutcome::Stopped => return StepOutcome::Stopped,
                                StepOutcome::ExitLoop => {
                                    while let Some(f) = stack.pop() {
                                        if matches!(f, ExecFrame::Loop { .. }) {
                                            advance_top(stack);
                                            break;
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
    }

    /// Resolve a package name used in the current instance to `(declaring scope, package name)`:
    /// a package generic formal maps to its actual; an architecture/block/generate-local package
    /// instance maps to its own instance scope; otherwise it is library/package level (`None`).
    fn resolve_pkg_scope(&self, psym: Symbol) -> (Option<InstId>, Symbol) {
        if self.design.inst_pkg_consts.is_empty() && self.design.inst_pkg_formals.is_empty() {
            return (None, psym);
        }
        let mut cur = Some(self.inst_id);
        while let Some(iid) = cur {
            if let Some(&(sc, asym)) = self.design.inst_pkg_formals.get(&(iid, psym)) {
                return (sc, asym);
            }
            if self.design.inst_pkg_consts.contains_key(&(iid, psym)) {
                return (Some(iid), psym);
            }
            if !self.design.instance(iid).is_generate_scope {
                break;
            }
            cur = self.design.instance(iid).parent;
        }
        (None, psym)
    }

    /// Constants/generics of package instance `psym` as seen from the current instance
    /// (instance-scoped first, then the library-level table).
    fn pkg_consts_of(&self, psym: Symbol) -> Option<&HashMap<Symbol, ConstVal>> {
        let (scope, name) = self.resolve_pkg_scope(psym);
        if let Some(iid) = scope
            && let Some(m) = self.design.inst_pkg_consts.get(&(iid, name))
        {
            return Some(m);
        }
        self.design.pkg_inst_consts.get(&name)
    }

    fn active_imported_pkg_insts(&self, file_idx: usize) -> Vec<Symbol> {
        if self.design.pkg_inst_map.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        let mut cur_inst = Some(self.inst_id);
        while let Some(iid) = cur_inst {
            if let Some(list) = self.design.inst_imported_pkgs.get(&iid) {
                for &ps in list.iter().rev() {
                    if self.design.pkg_inst_map.contains_key(&ps) && !out.contains(&ps) {
                        out.push(ps);
                    }
                }
            }
            cur_inst = self.design.instance(iid).parent;
        }
        if let Some(list) = self.design.file_imported_pkgs.get(file_idx) {
            for &ps in list.iter().rev() {
                if self.design.pkg_inst_map.contains_key(&ps) && !out.contains(&ps) {
                    out.push(ps);
                }
            }
        }
        out
    }

    fn infer_active_pkg_inst(&self, sub_fidx: usize, sub_sym: Symbol) -> Option<Symbol> {
        let owner = *self.design.pkg_subprog_owners.get(&(sub_fidx, sub_sym))?;
        for psym in self.active_imported_pkg_insts(self.file_idx) {
            if self.design.pkg_inst_map.get(&psym) == Some(&owner) {
                return Some(psym);
            }
        }
        let mut uniq: Option<Symbol> = None;
        for (&inst_pkg, &uninst_pkg) in &self.design.pkg_inst_map {
            if uninst_pkg == owner {
                if uniq.is_some() {
                    return None;
                }
                uniq = Some(inst_pkg);
            }
        }
        uniq
    }

    fn lookup_pkg_shared_var(&self, psym: Symbol, vsym: Symbol) -> Option<u32> {
        let (scope, name) = self.resolve_pkg_scope(psym);
        self.state
            .protected
            .inst_shared_vars
            .get(&(scope, name, vsym))
            .copied()
            .or_else(|| self.state.protected.shared_vars.get(&vsym).copied())
    }

    pub(crate) fn inject_pkg_scoped_consts(&mut self, psym: Symbol, dst_locals: &mut HashMap<Symbol, SimVal>) {
        let owner = self
            .design
            .pkg_inst_map
            .get(&psym)
            .copied()
            .unwrap_or(psym);
        // Collect keys first: `pkg_scoped_consts` is keyed by (package, name).
        let keys: Vec<(Symbol, usize, ExprId)> = self
            .design
            .pkg_scoped_consts
            .iter()
            .filter_map(|(&(p, n), &(fidx, e))| {
                ((p == psym || p == owner) && !dst_locals.contains_key(&n)).then_some((n, fidx, e))
            })
            .collect();
        for (n, fidx, e) in keys {
            let v = self.eval_expr_in(fidx, e, dst_locals, 0);
            dst_locals.entry(n).or_insert(v);
        }
    }

    pub(crate) fn inject_pkg_inst_bindings(&self, psym: Symbol, dst_locals: &mut HashMap<Symbol, SimVal>) {
        let mut work_pkgs = vec![psym];
        let mut idx = 0;
        while idx < work_pkgs.len() && idx < 8 {
            let cur_pkg = work_pkgs[idx];
            idx += 1;
            if let Some(pconsts) = self.pkg_consts_of(cur_pkg) {
                for (&k, v) in pconsts {
                    dst_locals.entry(k).or_insert_with(|| const_to_simval(v));
                }
            }
            if let Some(psubs) = self.design.pkg_inst_subprog_args.get(&cur_pkg) {
                for (&fsym, &asym) in psubs {
                    dst_locals
                        .entry(fsym)
                        .or_insert(SimVal::SubprogSigAlias(asym, None));
                }
            }
            if let Some(nested_pkgs) = self.design.pkg_inst_pkg_args.get(&cur_pkg) {
                for &act_pkg in nested_pkgs.values() {
                    if !work_pkgs.contains(&act_pkg) {
                        work_pkgs.push(act_pkg);
                    }
                }
            }
        }
    }

    fn extract_call_sym_args(
        &self,
        expr_id: ExprId,
        locals: &HashMap<Symbol, SimVal>,
    ) -> Option<(Symbol, Option<Symbol>, Vec<Assoc>)> {
        let is_prot = |psym: Symbol| {
            self.state.protected.shared_vars.contains_key(&psym)
                || matches!(locals.get(&psym), Some(SimVal::Protected(_)))
        };
        let pkg_sym_of = |e: ExprId| match self.hir().expr(e).kind {
            Expr::Name(s) => Some(s),
            Expr::Selected { field: s, .. } => Some(s),
            _ => None,
        };
        match self.hir().expr(expr_id).kind.clone() {
            Expr::Name(s) => Some((s, None, Vec::new())),
            Expr::Selected { prefix, field } => {
                // Skip protected object method calls (`obj.method`) — handled by `exec_proc_call`
                if let Expr::Name(psym) = self.hir().expr(prefix).kind
                    && is_prot(psym)
                {
                    return None;
                }
                Some((field, pkg_sym_of(prefix), Vec::new()))
            }
            Expr::IndexedOrCall { prefix, args } => match self.hir().expr(prefix).kind {
                Expr::Name(s) => Some((s, None, args)),
                Expr::Selected { prefix: obj_e, field } => {
                    if let Expr::Name(psym) = self.hir().expr(obj_e).kind
                        && is_prot(psym)
                    {
                        return None;
                    }
                    Some((field, pkg_sym_of(obj_e), args))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn user_subprogram_visible(&self, fidx: usize, name: Symbol, decl: &Decl) -> bool {
        let inst = self.design.instance(self.inst_id);
        if inst
            .local_funcs
            .get(&name)
            .is_some_and(|list| list.iter().any(|(lf, d)| *lf == fidx && std::ptr::eq(d, decl)))
        {
            return true;
        }
        // Per-decl owner (parallel to `pkg_subprograms`); `(file, name)` is not
        // unique when two packages in one file both declare `to_string`.
        let Some(owner) = self
            .design
            .pkg_subprograms
            .get(&name)
            .zip(self.design.pkg_subprog_pkgs.get(&name))
            .and_then(|(list, owners)| {
                list.iter().zip(owners.iter()).find_map(|((lf, d), p)| {
                    (*lf == fidx && std::ptr::eq(d, decl)).then_some(*p)
                })
            })
            .or_else(|| self.design.pkg_subprog_owners.get(&(fidx, name)).copied())
        else {
            // Not a recorded package body subprogram: instance-local already handled.
            return false;
        };
        if self
            .design
            .file_imported_pkgs
            .get(self.file_idx)
            .is_some_and(|pkgs| pkgs.contains(&owner))
        {
            return true;
        }
        if self
            .design
            .inst_imported_pkgs
            .get(&self.inst_id)
            .is_some_and(|pkgs| pkgs.contains(&owner))
        {
            return true;
        }
        false
    }

    fn resolve_subprogram_overload(
        &mut self,
        sym: Symbol,
        want_kind: SubprogKind,
        actuals: &[SimVal],
        arg_exprs: &[Assoc],
        locals: &HashMap<Symbol, SimVal>,
    ) -> Option<Arc<ResolvedSubprog>> {
        self.resolve_subprogram_overload_ex(sym, want_kind, actuals, arg_exprs, locals, false, None, None)
    }

    fn subprog_owner(&self, fidx: usize, name: Symbol, decl: &Decl) -> Option<Symbol> {
        self.design
            .pkg_subprograms
            .get(&name)
            .zip(self.design.pkg_subprog_pkgs.get(&name))
            .and_then(|(list, owners)| {
                list.iter().zip(owners.iter()).find_map(|((lf, d), p)| {
                    (*lf == fidx && std::ptr::eq(d, decl)).then_some(*p)
                })
            })
            .or_else(|| self.design.pkg_subprog_owners.get(&(fidx, name)).copied())
    }

    fn subprog_matches_qual_pkg(&self, owner: Symbol, qual_pkg: Symbol) -> bool {
        if owner == qual_pkg {
            return true;
        }
        if self.design.pkg_inst_map.get(&qual_pkg) == Some(&owner) {
            return true;
        }
        // Actual of a package formal, or a same-named instance in this scope.
        let (scope, name) = self.resolve_pkg_scope(qual_pkg);
        if name != qual_pkg && (owner == name || self.design.pkg_inst_map.get(&name) == Some(&owner))
        {
            return true;
        }
        let _ = scope;
        false
    }

    fn resolve_subprogram_overload_ex(
        &mut self,
        sym: Symbol,
        want_kind: SubprogKind,
        actuals: &[SimVal],
        arg_exprs: &[Assoc],
        locals: &HashMap<Symbol, SimVal>,
        visible_only: bool,
        qual_pkg: Option<Symbol>,
        expected_ret: Option<&[Symbol]>,
    ) -> Option<Arc<ResolvedSubprog>> {
        let local_alias = locals.get(&sym);
        let has_nested_subprogs = self
            .nested_decls
            .iter()
            .any(|(_, _, f)| (*f & NESTED_HAS_SUB) != 0);
        let shadowed_by_nested = has_nested_subprogs
            && self.nested_decls.iter().any(|(_, ds, f)| {
                (*f & NESTED_HAS_SUB) != 0
                    && ds.iter().any(|d| {
                        matches!(d, Decl::Subprogram { name, body: Some(_), .. } if *name == sym)
                    })
            });
        let cacheable = !shadowed_by_nested
            && !matches!(local_alias, Some(SimVal::SubprogSigAlias(..)));
        let cache_key = if cacheable {
            let mut h = FxHasher::default();
            h.write_u32(self.inst_id.0);
            h.write_u32(self.proc_id.0);
            h.write_usize(self.file_idx);
            h.write_u32(sym.0);
            h.write_u32(qual_pkg.map(|s| s.0).unwrap_or(u32::MAX));
            h.write_u8(match want_kind {
                SubprogKind::Function => 1,
                SubprogKind::Procedure => 2,
            });
            h.write_usize(actuals.len());
            for v in actuals {
                match v {
                    SimVal::Null => h.write_u8(0),
                    SimVal::Int(_) => h.write_u8(1),
                    SimVal::Real(_) => h.write_u8(2),
                    SimVal::Bool(_) => h.write_u8(3),
                    SimVal::Logic(_) => h.write_u8(4),
                    SimVal::LogicVec { dir, right, signed, .. } => {
                        h.write_u8(5);
                        h.write_u8(u8::from(*signed));
                        h.write_u8(u8::from(*dir == Dir::Downto));
                        h.write_u8(u8::from(*right < 0));
                    }
                    SimVal::TimeFs(_) => h.write_u8(6),
                    SimVal::Str(_) => h.write_u8(7),
                    SimVal::Line(_) => h.write_u8(8),
                    SimVal::Enum(_, raw) => {
                        h.write_u8(9);
                        h.write(raw.as_bytes());
                    }
                    SimVal::Array { .. } => h.write_u8(10),
                    SimVal::Record(fields) => {
                        h.write_u8(11);
                        h.write_usize(fields.len());
                        if let Some((f0, _)) = fields.first() {
                            h.write_u32(f0.0);
                        }
                    }
                    SimVal::Access(_) => h.write_u8(12),
                    SimVal::Protected(_) => h.write_u8(13),
                    SimVal::SignalRef(_) => h.write_u8(14),
                    SimVal::SignalElemRef(_, _) => h.write_u8(15),
                    SimVal::SignalSubRef(..) => h.write_u8(16),
                    SimVal::OthersLogic(_) => h.write_u8(16),
                    SimVal::OthersVal(_) => h.write_u8(17),
                    SimVal::SubprogSigAlias(_, _) => h.write_u8(18),
                }
            }
            h.write_usize(arg_exprs.len());
            for a in arg_exprs {
                h.write_u32(a.formal.map_or(u32::MAX, |e| e.0));
                h.write_u32(a.actual.map_or(u32::MAX, |e| e.0));
            }
            // Only fold the expected return type in when it is present. The
            // common `None` path keeps the same key bytes as before this field
            // existed, so hot interpreter lookups are unchanged.
            if let Some(tm) = expected_ret {
                h.write_u8(1);
                h.write_usize(tm.len());
                for &sy in tm {
                    h.write_u32(sy.0);
                }
            }
            let k = h.finish();
            if let Some(cached) = self.state.overload_cache.get(&k) {
                return cached.clone();
            }
            Some(k)
        } else {
            None
        };

        let (eff_sym, local_sig_filter) = match local_alias {
            Some(SimVal::SubprogSigAlias(mapped, sig_opt)) => (*mapped, sig_opt.as_deref()),
            _ => (sym, None),
        };
        let mut candidates: Vec<(usize, &Decl, bool, i32)> = Vec::new();
        // 0. Lexically nested subprograms declared inside active enclosing subprograms (innermost first!)
        if has_nested_subprogs {
            for (nfidx, ndecls, f) in self.nested_decls.iter().rev() {
                if (*f & NESTED_HAS_SUB) == 0 {
                    continue;
                }
                for d in ndecls.iter() {
                    if let Decl::Subprogram {
                        kind,
                        name,
                        generics,
                        body: Some(_),
                        ..
                    } = d
                        && *kind == want_kind
                        && *name == eff_sym
                        && generics.is_empty()
                        && forkline_elab::decl_matches_alias_sig(d, local_sig_filter)
                    {
                        candidates.push((*nfidx, d, true, 5));
                    }
                }
            }
        }
        // 1. Process-local subprograms (lexically nested inside the enclosing process; mutate process vars)
        if let Some(proc) = self.design.processes.get(self.proc_id.0 as usize)
            && let ElabProcKind::Sequential { decls, .. } = &proc.kind
        {
            for d in decls {
                if let Decl::Subprogram {
                    kind,
                    name,
                    generics,
                    body: Some(_),
                    ..
                } = d
                    && *kind == want_kind
                    && *name == eff_sym
                    && generics.is_empty()
                    && forkline_elab::decl_matches_alias_sig(d, local_sig_filter)
                {
                    candidates.push((proc.file_idx, d, true, 4));
                }
            }
        }
        // 2. Instance-local + package-level subprograms (with alias resolution)
        for (fidx, d) in self.design.lookup_subprograms(self.inst_id, eff_sym) {
            if let Decl::Subprogram {
                kind,
                generics,
                body: Some(_),
                ..
            } = d
                && *kind == want_kind
                && generics.is_empty()
                && forkline_elab::decl_matches_alias_sig(d, local_sig_filter)
                && (!visible_only || self.user_subprogram_visible(fidx, eff_sym, d))
                && qual_pkg.is_none_or(|qp| {
                    self.subprog_owner(fidx, eff_sym, d)
                        .is_some_and(|ow| self.subprog_matches_qual_pkg(ow, qp))
                })
            {
                candidates.push((fidx, d, false, 0));
            }
        }
        if candidates.is_empty() {
            if let Some(k) = cache_key {
                self.state.overload_cache.insert(k, None);
            }
            return None;
        }
        let is_op = self.design.interner.resolve(eff_sym).starts_with('"');
        // Score by profile (and scope) only. The expected return type is a
        // tie-breaker for an otherwise ambiguous call (LRM context); it must
        // not override a uniquely better profile.
        let mut scored: Vec<(i32, usize, &Decl, bool)> = Vec::new();
        let mut best_score = i32::MIN;
        for (fidx, d, is_nested, scope_bonus) in candidates {
            if let Decl::Subprogram { params, .. } = d {
                let mut score =
                    self.score_subprogram_overload_ex(params, actuals, arg_exprs, locals, is_op);
                if score >= 0 {
                    score += scope_bonus;
                    if score > best_score {
                        best_score = score;
                    }
                    scored.push((score, fidx, d, is_nested));
                }
            }
        }
        if scored.is_empty() {
            if let Some(k) = cache_key {
                self.state.overload_cache.insert(k, None);
            }
            return None;
        }
        let mut tied: Vec<(i32, usize, &Decl, bool)> = scored
            .into_iter()
            .filter(|(s, _, _, _)| *s == best_score)
            .collect();
        if tied.len() > 1
            && let Some(exp) = expected_ret
        {
            let matching: Vec<(i32, usize, &Decl, bool)> = tied
                .iter()
                .copied()
                .filter(|(_, _, d, _)| {
                    matches!(
                        d,
                        Decl::Subprogram {
                            ret: Some(rt),
                            ..
                        } if type_marks_agree(rt, exp)
                    )
                })
                .collect();
            if !matching.is_empty() {
                tied = matching;
            }
        }
        let best = tied.into_iter().next();
        let mut frame_label: Option<Arc<str>> = None;
        let resolved = best.and_then(|(_, fidx, decl, is_nested)| {
            frame_label = Some(crate::state::subprogram_decl_frame_label(self.design, decl).into());
            if let Decl::Subprogram {
                params,
                ret,
                decls,
                body: Some(body),
                ..
            } = decl
            {
                let may_wait = want_kind == SubprogKind::Procedure
                    && subprogram_may_wait(self.design, fidx, decls, body, 0);
                Some(Arc::new(ResolvedSubprog {
                    file_idx: fidx,
                    params: params.clone(),
                    decls: decls.clone(),
                    body: Arc::new(body.clone()),
                    is_nested,
                    ret_ty: ret.clone(),
                    may_wait,
                }))
            } else {
                None
            }
        });
        if let (Some(r), Some(label)) = (&resolved, frame_label)
            && !r.body.is_empty()
        {
            self.state.frame_labels.insert(r.body.as_ptr() as usize, (r.body.clone(), label));
        }
        if let Some(k) = cache_key {
            self.state.overload_cache.insert(k, resolved.clone());
        }
        resolved
    }

    /// IEEE 1076-1993 §14.3: WRITE of BOOLEAN is "TRUE"/"FALSE".
    /// IEEE 1076-2008 §16.4: lowercase "true"/"false".
    #[cold]
    #[inline(never)]
    fn textio_write_boolean(&self, b: bool) -> String {
        if self.design.vhdl_std <= 2002 {
            if b { "TRUE" } else { "FALSE" }
        } else if b {
            "true"
        } else {
            "false"
        }
        .to_owned()
    }

    /// Formal `v` or `v.a` in a named association. Field is `Some` for element
    /// association of a composite formal (IEEE 1076 §4.3.2.2 / §6.4.3.3).
    #[cold]
    #[inline(never)]
    fn formal_parent_and_field(&self, fe: ExprId) -> Option<(Symbol, Option<Symbol>)> {
        match self.hir().expr(fe).kind {
            Expr::Name(s) => Some((s, None)),
            Expr::Selected { prefix, field } => match self.hir().expr(prefix).kind {
                Expr::Name(p) => Some((p, Some(field))),
                _ => None,
            },
            _ => None,
        }
    }

    /// Collapse `check(v.a => a, v.w => w)` into one record actual for formal `v`.
    /// Cold: must not be called from the positional-call scoring hot path.
    #[cold]
    #[inline(never)]
    fn fold_record_field_actuals(
        &self,
        actuals: &[SimVal],
        arg_exprs: &[Assoc],
    ) -> Option<(Vec<SimVal>, Vec<Assoc>)> {
        if !arg_exprs
            .iter()
            .any(|a| a.formal.is_some_and(|fe| matches!(self.hir().expr(fe).kind, Expr::Selected { .. })))
        {
            return None;
        }
        let mut out_vals: Vec<SimVal> = Vec::new();
        let mut out_args: Vec<Assoc> = Vec::new();
        let mut parent_slot: HashMap<Symbol, usize> = HashMap::default();
        for (i, val) in actuals.iter().enumerate() {
            let assoc = arg_exprs.get(i).cloned().unwrap_or(Assoc {
                formal: None,
                actual: None,
                span: Span::DUMMY,
                delayed: false,
            });
            match assoc
                .formal
                .and_then(|fe| self.formal_parent_and_field(fe))
            {
                Some((parent, Some(field))) => {
                    if let Some(&idx) = parent_slot.get(&parent) {
                        if let SimVal::Record(ref mut fields) = out_vals[idx] {
                            fields.push((field, val.clone()));
                        }
                    } else {
                        parent_slot.insert(parent, out_vals.len());
                        out_vals.push(SimVal::Record(vec![(field, val.clone())]));
                        out_args.push(assoc);
                    }
                }
                _ => {
                    out_vals.push(val.clone());
                    out_args.push(assoc);
                }
            }
        }
        Some((out_vals, out_args))
    }

    fn score_subprogram_overload(
        &self,
        params: &[InterfaceDecl],
        actuals: &[SimVal],
        arg_exprs: &[Assoc],
        locals: &HashMap<Symbol, SimVal>,
    ) -> i32 {
        self.score_subprogram_overload_ex(params, actuals, arg_exprs, locals, false)
    }

    fn score_subprogram_overload_ex(
        &self,
        params: &[InterfaceDecl],
        actuals: &[SimVal],
        arg_exprs: &[Assoc],
        locals: &HashMap<Symbol, SimVal>,
        is_operator: bool,
    ) -> i32 {
        let mut flat_params: Vec<(Symbol, ObjectClass, &SubtypeInd, bool)> = Vec::new();
        for p in params {
            for &pn in &p.names {
                flat_params.push((pn, p.class, &p.subtype, p.default.is_some()));
            }
        }
        let total = flat_params.len();
        // Keep the positional hot path free of a call. Selected formals (`v.a`)
        // are rare; fold them in a cold helper only when present.
        let folded_pair = if arg_exprs.iter().any(|a| {
            a.formal
                .is_some_and(|fe| matches!(self.hir().expr(fe).kind, Expr::Selected { .. }))
        }) {
            self.fold_record_field_actuals(actuals, arg_exprs)
        } else {
            None
        };
        let (actuals, arg_exprs) = match folded_pair.as_ref() {
            Some((a, e)) => (a.as_slice(), e.as_slice()),
            None => (actuals, arg_exprs),
        };
        if actuals.len() > total {
            return -1;
        }
        let required = flat_params.iter().filter(|x| !x.3).count();
        if actuals.len() < required {
            return -1;
        }
        let mut score: i32 = 100 - ((total - actuals.len()) as i32);
        for (i, val) in actuals.iter().enumerate() {
            let assoc = arg_exprs.get(i);
            let formal_idx = assoc
                .and_then(|a| a.formal)
                .and_then(|fe| match self.hir().expr(fe).kind {
                    Expr::Name(fs) => flat_params.iter().position(|x| x.0 == fs),
                    Expr::Selected { prefix, .. } => match self.hir().expr(prefix).kind {
                        Expr::Name(p) => flat_params.iter().position(|x| x.0 == p),
                        _ => None,
                    },
                    _ => None,
                })
                .unwrap_or(i);
            let Some((_, class, subtype, _)) = flat_params.get(formal_idx) else {
                return -1;
            };
            let tm = subtype
                .type_mark
                .last()
                .map(|&s| self.design.interner.resolve(s))
                .unwrap_or("");
            if *class == ObjectClass::Signal {
                let is_sig = assoc.and_then(|a| a.actual).is_some_and(|ae| {
                    self.expr_to_sig_in(self.file_idx, ae, locals).is_some()
                        || self.expr_is_sig_elem_in(self.file_idx, ae, locals)
                });
                if is_sig {
                    score += 10;
                }
            }
            // Check type-mark compatibility with actual runtime value
            let type_score = match (tm, val) {
                ("std_logic" | "std_ulogic", SimVal::Logic(_)) => 20,
                ("bit", SimVal::Logic(_)) => 20,
                ("std_logic_vector" | "std_ulogic_vector" | "bit_vector", SimVal::LogicVec { signed: false, right, .. }) => {
                    if *right < 0 { 6 } else { 20 }
                }
                ("unsigned" | "unresolved_unsigned", SimVal::LogicVec { signed: false, right, .. }) => {
                    if *right < 0 { 5 } else { 19 }
                }
                ("signed" | "unresolved_signed", SimVal::LogicVec { signed: true, .. }) => 22,
                ("integer" | "natural" | "positive", SimVal::Int(_)) => 20,
                ("boolean", SimVal::Bool(_)) => 20,
                ("string", SimVal::Str(_)) => 20,
                // A string signal decodes to an array of CHARACTER values (any
                // bounds, including empty / Latin-1). One cheap type check only:
                // the full element scan lives in the cold convert helper.
                ("string", SimVal::Array { elems, .. }) => {
                    if elems.is_empty()
                        || elems
                            .first()
                            .is_some_and(|e| matches!(e, SimVal::Enum(..) | SimVal::Str(_)))
                    {
                        18
                    } else {
                        return -1;
                    }
                }
                ("time" | "t_ps", SimVal::TimeFs(_)) => 20,
                ("real", SimVal::Real(_)) => 20,
                ("integer_vector", SimVal::Array { elems, .. }) => {
                    if elems.first().is_some_and(|e| matches!(e, SimVal::Int(_))) {
                        22
                    } else if elems.is_empty() {
                        12
                    } else {
                        return -1;
                    }
                }
                ("std_logic_vector" | "std_ulogic_vector" | "unsigned" | "signed", SimVal::Str(s))
                    if s.chars()
                        .all(|c| c == '_' || Logic9::from_char(c).is_some()) =>
                {
                    12
                }
                (_, SimVal::LogicVec { .. }) if matches!(tm, "std_logic_vector" | "unsigned" | "signed") => 10,
                (_, SimVal::Record(_)) => {
                    let is_rec = subtype
                        .type_mark
                        .last()
                        .is_some_and(|s| self.design.record_types.contains(s));
                    if is_rec {
                        25
                    } else {
                        return -1;
                    }
                }
                (_, SimVal::Null) => 1,
                _ => {
                    // Reject clearly mismatched scalar/vector/array types so `check_eq`, `tbf_alive`, & `tbf_uart_send` pick the right overload!
                    if matches!(
                        (tm, val),
                        ("integer" | "natural" | "positive", SimVal::Logic(_) | SimVal::LogicVec { .. } | SimVal::Bool(_) | SimVal::Str(_) | SimVal::TimeFs(_) | SimVal::Real(_) | SimVal::Record(_) | SimVal::Array { .. })
                        | ("std_logic" | "std_ulogic", SimVal::Int(_) | SimVal::LogicVec { .. } | SimVal::Bool(_) | SimVal::Str(_) | SimVal::TimeFs(_) | SimVal::Real(_) | SimVal::Record(_) | SimVal::Array { .. })
                        | ("boolean", SimVal::Int(_) | SimVal::Logic(_) | SimVal::LogicVec { .. } | SimVal::Str(_) | SimVal::TimeFs(_) | SimVal::Real(_) | SimVal::Record(_) | SimVal::Array { .. })
                        | ("string", SimVal::Int(_) | SimVal::Logic(_) | SimVal::LogicVec { .. } | SimVal::Bool(_) | SimVal::TimeFs(_) | SimVal::Real(_) | SimVal::Record(_) | SimVal::Array { .. })
                        | ("time" | "t_ps", SimVal::Int(_) | SimVal::Logic(_) | SimVal::LogicVec { .. } | SimVal::Bool(_) | SimVal::Str(_) | SimVal::Real(_) | SimVal::Record(_) | SimVal::Array { .. })
                        | ("real", SimVal::Int(_) | SimVal::Logic(_) | SimVal::LogicVec { .. } | SimVal::Bool(_) | SimVal::Str(_) | SimVal::TimeFs(_) | SimVal::Record(_) | SimVal::Array { .. })
                        | ("std_logic_vector" | "std_ulogic_vector" | "unsigned" | "signed", SimVal::Int(_) | SimVal::Logic(_) | SimVal::Bool(_) | SimVal::Str(_) | SimVal::TimeFs(_) | SimVal::Real(_) | SimVal::Record(_) | SimVal::Array { .. })
                        | ("integer_vector", SimVal::Int(_) | SimVal::Logic(_) | SimVal::LogicVec { .. } | SimVal::Bool(_) | SimVal::Str(_) | SimVal::TimeFs(_) | SimVal::Real(_) | SimVal::Record(_))
                    ) {
                        return -1;
                    }
                    if let Some(&tsym) = subtype.type_mark.last() {
                        if self.design.record_types.contains(&tsym) {
                            let ok_pos = match val {
                                SimVal::Array { elems, .. } => self
                                    .design
                                    .record_type_fields
                                    .get(&tsym)
                                    .is_some_and(|rf| rf.len() == elems.len()),
                                SimVal::LogicVec { bits, .. } => self
                                    .design
                                    .record_type_fields
                                    .get(&tsym)
                                    .is_some_and(|rf| rf.len() == bits.len()),
                                SimVal::OthersVal(_) | SimVal::OthersLogic(_) => true,
                                _ => false,
                            };
                            if ok_pos {
                                score += 18;
                                continue;
                            }
                            return -1;
                        }
                        if let Some(variants) = self.resolve_enum_type_variants(tsym) {
                            match val {
                                SimVal::Enum(_, raw)
                                    if variants.iter().any(|v| v.eq_ignore_ascii_case(raw)) =>
                                {
                                    score += 25;
                                    continue;
                                }
                                SimVal::Logic(l)
                                    if crate::value::enum_index_from_literal(
                                        variants,
                                        &l.to_char().to_string(),
                                    )
                                    .is_some() =>
                                {
                                    score += 20;
                                    continue;
                                }
                                SimVal::Str(s)
                                    if crate::value::enum_index_from_literal(variants, s).is_some() =>
                                {
                                    score += 20;
                                    continue;
                                }
                                _ => return -1,
                            }
                        }
                        if let Some(&sub_signed) = self.design.vector_subtypes.get(&tsym) {
                            match val {
                                SimVal::LogicVec {
                                    signed, right, dir, ..
                                } => {
                                    if *signed != sub_signed {
                                        return -1;
                                    }
                                    let dir_bonus = self
                                        .design
                                        .array_index_types
                                        .get(&tsym)
                                        .and_then(|its| self.design.scalar_type_ranges.get(its))
                                        .and_then(|(_, r)| match r {
                                            RangeHir::Bounds { dir: idir, .. } => {
                                                Some(if *idir == *dir { 4 } else { 0 })
                                            }
                                            _ => None,
                                        })
                                        .unwrap_or(0);
                                    score += (if *right < 0 { 26 } else { 20 }) + dir_bonus;
                                    continue;
                                }
                                SimVal::Str(s)
                                    if s.chars()
                                        .all(|c| c == '_' || Logic9::from_char(c).is_some()) =>
                                {
                                    score += 18;
                                    continue;
                                }
                                _ => return -1,
                            }
                        }
                        if self.design.scalar_type_ranges.contains_key(&tsym) {
                            match val {
                                SimVal::Int(_) | SimVal::Real(_) | SimVal::TimeFs(_) => {
                                    score += 20;
                                    continue;
                                }
                                _ => return -1,
                            }
                        }
                        if self.design.array_type_bounds.contains_key(&tsym) {
                            match val {
                                SimVal::Array { .. } | SimVal::LogicVec { .. } | SimVal::Str(_) => {
                                    score += 18;
                                    continue;
                                }
                                _ => return -1,
                            }
                        }
                    }
                    if is_operator && matches!(val, SimVal::Bool(_) | SimVal::Enum(_, _)) {
                        return -1;
                    }
                    if matches!(val, SimVal::Array { .. }) {
                        15
                    } else {
                        2
                    }
                }
            };
            score += type_score;
            // Bonus if actual expression is explicitly qualified (`unsigned'(x)`) or type-converted (`std_logic_vector(x)`)
            if let Some(ae) = assoc.and_then(|a| a.actual) {
                let explicit_tm = match &self.hir().expr(ae).kind {
                    Expr::Qualified { type_mark, .. } => {
                        type_mark.last().map(|&s| self.design.interner.resolve(s))
                    }
                    Expr::IndexedOrCall { prefix, args } if args.len() == 1 => {
                        if let Expr::Name(csym) = self.hir().expr(*prefix).kind {
                            let cname = self.design.interner.resolve(csym);
                            if matches!(
                                cname,
                                "std_logic_vector"
                                    | "std_ulogic_vector"
                                    | "unsigned"
                                    | "signed"
                                    | "integer"
                                    | "natural"
                                    | "string"
                                    | "real"
                            ) {
                                Some(cname)
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if explicit_tm == Some(tm) {
                    score += 25;
                } else if self.expr_is_numeric_unsigned(self.file_idx, ae)
                    && matches!(tm, "unsigned" | "unresolved_unsigned" | "u_unsigned")
                {
                    score += 22;
                }
            }
        }
        score
    }

    /// `natural` / `positive` scalar parameter bound to a value below its range (bounds15):
    /// NVC `value V outside of NATURAL range 0 to 2147483647 for parameter N`, at the actual.
    /// Kept out of line so `bind_subprogram_params` stays small: inlining this into the
    /// bind loop pulled `HashMap::get` for the VM bridge out of line (~9 M Ir on vec).
    #[inline(never)]
    fn check_constrained_param_lengths(
        &mut self,
        file_idx: usize,
        subtype: &SubtypeInd,
        pn: Symbol,
        val: &SimVal,
        locals: &mut HashMap<Symbol, SimVal>,
    ) {
        if !self.state.strict_runtime {
            return;
        }
        let Some(ranges) = subtype.index_constraints.first() else {
            return;
        };
        let n_dims = ranges.len();
        if n_dims == 0 {
            return;
        }
        let hir = &self.design.hir_files[file_idx];
        for (i, range) in ranges.iter().enumerate() {
            let want = if let Some(n) = static_index_range_len(hir, range) {
                n
            } else {
                let (l, d, r) = self.eval_range_bounds(file_idx, range, locals, 0);
                match d {
                    Dir::To => (r - l + 1).max(0),
                    Dir::Downto => (l - r + 1).max(0),
                }
            };
            let Some(got) = Self::simval_dim_len(val, i + 1) else {
                continue;
            };
            if got != want {
                self.actual_param_len_error_cold(pn, i + 1, n_dims, got, want);
                return;
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn actual_param_len_error_cold(
        &mut self,
        pn: Symbol,
        dim: usize,
        n_dims: usize,
        got: i64,
        want: i64,
    ) {
        let name = self.design.interner.resolve(pn).to_ascii_uppercase();
        let msg = if n_dims > 1 {
            format!(
                "actual length {got} for dimension {dim} does not match parameter {name} length {want}"
            )
        } else {
            format!("actual length {got} does not match parameter {name} length {want}")
        };
        self.state.report_runtime_error(msg);
    }

    fn check_natural_param_cold(&mut self, p: &InterfaceDecl, pn: Symbol, v: i64, actual: Option<ExprId>) {
        if !self.state.strict_runtime || !p.subtype.index_constraints.is_empty() || p.subtype.range.is_some() {
            return;
        }
        let tm = p.subtype.type_mark.last().map(|&s| self.design.interner.resolve(s)).unwrap_or("");
        let lo = match tm {
            "natural" => 0,
            "positive" => 1,
            _ => return,
        };
        if v >= lo {
            return;
        }
        let msg = format!(
            "value {v} outside of {} range {lo} to 2147483647 for parameter {}",
            tm.to_ascii_uppercase(),
            self.design.interner.resolve(pn).to_ascii_uppercase()
        );
        match actual {
            Some(ae) => {
                let sp = self.design.hir_files[self.file_idx].expr(ae).span;
                self.state.report_runtime_error_at(msg, sp);
            }
            None => self.state.report_runtime_error(msg),
        }
    }

    fn bind_subprogram_params(
        &mut self,
        sub_fidx: usize,
        params: &[InterfaceDecl],
        actuals: &[SimVal],
        arg_exprs: &[Assoc],
        caller_locals: &mut HashMap<Symbol, SimVal>,
    ) -> (HashMap<Symbol, SimVal>, Vec<(Symbol, ExprId)>) {
        let mut sub_locals = self.state.locals_pool.take();
        if self.needs_pkg_inst_inherit() {
            self.inherit_pkg_inst_bindings(caller_locals, &mut sub_locals, false);
        }
        let mut out_writes = Vec::new();
        // Fast zero-allocation path when all associations are positional (99.9% of calls).
        if arg_exprs.iter().all(|a| a.formal.is_none()) {
            let mut val_idx = 0usize;
            for p in params {
                for &pn in &p.names {
                    if val_idx < actuals.len() {
                        let val = &actuals[val_idx];
                        let actual_expr = arg_exprs.get(val_idx).and_then(|a| a.actual);
                        val_idx += 1;
                        if p.class == ObjectClass::Signal
                            && let Some(ae) = actual_expr
                            && let Some(live) = self.bind_live_signal_actual(ae, caller_locals)
                        {
                            sub_locals.insert(pn, live);
                            continue;
                        }
                        let raw_val = if *val == SimVal::Null && matches!(p.mode, Some(PortMode::Out))
                        {
                            self.materialize_typed_var(sub_fidx, &p.subtype, None, &mut sub_locals)
                        } else {
                            val.clone()
                        };
                        let norm =
                            self.normalize_param_val(sub_fidx, &p.subtype, raw_val, &mut sub_locals);
                        if !p.subtype.index_constraints.is_empty() {
                            self.check_constrained_param_lengths(
                                sub_fidx,
                                &p.subtype,
                                pn,
                                &norm,
                                &mut sub_locals,
                            );
                        }
                        if let SimVal::Int(v) = norm
                            && v < 1
                        {
                            self.check_natural_param_cold(p, pn, v, actual_expr);
                        }
                        sub_locals.insert(pn, norm);
                        if matches!(p.mode, Some(PortMode::Out | PortMode::InOut))
                            && let Some(ae) = actual_expr
                        {
                            out_writes.push((pn, ae));
                        }
                    } else {
                        let def_val = p
                            .default
                            .map(|de| self.eval_expr_in(sub_fidx, de, &mut sub_locals, 0))
                            .unwrap_or_else(|| {
                                self.materialize_typed_var(
                                    sub_fidx,
                                    &p.subtype,
                                    None,
                                    &mut sub_locals,
                                )
                            });
                        let norm =
                            self.normalize_param_val(sub_fidx, &p.subtype, def_val, &mut sub_locals);
                        sub_locals.insert(pn, norm);
                    }
                }
            }
            self.note_pending_param_vecs(&sub_locals, params);
            return (sub_locals, out_writes);
        }
        #[allow(clippy::type_complexity)]
        let mut flat: Vec<(Symbol, ObjectClass, Option<PortMode>, &SubtypeInd, Option<ExprId>)> =
            Vec::new();
        for p in params {
            for &pn in &p.names {
                flat.push((pn, p.class, p.mode, &p.subtype, p.default));
            }
        }
        let mut bound = vec![false; flat.len()];
        let mut field_groups: Option<HashMap<Symbol, Vec<(Symbol, SimVal)>>> = None;
        for (i, val) in actuals.iter().enumerate() {
            let assoc = arg_exprs.get(i);
            let formal_idx = assoc
                .and_then(|a| a.formal)
                .and_then(|fe| match self.hir().expr(fe).kind {
                    Expr::Name(fs) => flat.iter().position(|x| x.0 == fs),
                    Expr::Selected { prefix, .. } => match self.hir().expr(prefix).kind {
                        Expr::Name(p) => flat.iter().position(|x| x.0 == p),
                        _ => None,
                    },
                    _ => None,
                })
                .unwrap_or(i);
            let Some(&(pn, class, mode, subtype, _)) = flat.get(formal_idx) else {
                continue;
            };
            bound[formal_idx] = true;
            if let Some(field) = assoc.and_then(|a| a.formal).and_then(|fe| match self.hir().expr(fe).kind {
                Expr::Selected { field, .. } => Some(field),
                _ => None,
            }) {
                field_groups
                    .get_or_insert_with(HashMap::default)
                    .entry(pn)
                    .or_default()
                    .push((field, val.clone()));
                continue;
            }
            let actual_expr = assoc.and_then(|a| a.actual);
            if class == ObjectClass::Signal
                && let Some(ae) = actual_expr
                && let Some(live) = self.bind_live_signal_actual(ae, caller_locals)
            {
                sub_locals.insert(pn, live);
                continue;
            }
            let raw_val = if *val == SimVal::Null && matches!(mode, Some(PortMode::Out)) {
                self.materialize_typed_var(sub_fidx, subtype, None, &mut sub_locals)
            } else {
                val.clone()
            };
            let norm = self.normalize_param_val(sub_fidx, subtype, raw_val, &mut sub_locals);
            if !subtype.index_constraints.is_empty() {
                self.check_constrained_param_lengths(
                    sub_fidx,
                    subtype,
                    pn,
                    &norm,
                    &mut sub_locals,
                );
            }
            sub_locals.insert(pn, norm);
            if matches!(mode, Some(PortMode::Out | PortMode::InOut))
                && let Some(ae) = actual_expr {
                    out_writes.push((pn, ae));
                }
        }
        if let Some(field_groups) = field_groups {
            for (pn, fields) in field_groups {
                if let Some(&(_, _, _, subtype, _)) = flat.iter().find(|x| x.0 == pn) {
                    let norm = self.normalize_param_val(
                        sub_fidx,
                        subtype,
                        SimVal::Record(fields),
                        &mut sub_locals,
                    );
                    sub_locals.insert(pn, norm);
                }
            }
        }
        // Apply default expressions for omitted trailing parameters
        for (idx, &(pn, _, _, subtype, default_expr)) in flat.iter().enumerate() {
            if !bound[idx] {
                let def_val = default_expr
                    .map(|de| self.eval_expr_in(sub_fidx, de, &mut sub_locals, 0))
                    .unwrap_or_else(|| self.materialize_typed_var(sub_fidx, subtype, None, &mut sub_locals));
                let norm = self.normalize_param_val(sub_fidx, subtype, def_val, &mut sub_locals);
                sub_locals.insert(pn, norm);
            }
        }
        self.note_pending_param_vecs(&sub_locals, params);
        (sub_locals, out_writes)
    }

    /// True when a call must inherit package-instance generic constants or
    /// subprogram aliases from the caller. `pkg_inst_const_names` also holds
    /// ordinary package constant names, so it is not a safe hot-path trigger.
    fn needs_pkg_inst_inherit(&self) -> bool {
        self.state.has_subprog_sig_alias || !self.design.pkg_inst_map.is_empty()
    }

    #[cold]
    #[inline(never)]
    fn inherit_pkg_inst_bindings(
        &self,
        from: &HashMap<Symbol, SimVal>,
        into: &mut HashMap<Symbol, SimVal>,
        skip_existing: bool,
    ) {
        let check_names = !self.design.pkg_inst_const_names.is_empty();
        for (&k, v) in from.iter() {
            if skip_existing && into.contains_key(&k) {
                continue;
            }
            if matches!(v, SimVal::SubprogSigAlias(..))
                || (check_names && self.design.pkg_inst_const_names.contains(&k))
            {
                into.insert(k, v.clone());
            }
        }
    }

    fn params_maybe_vec(&self, params: &[InterfaceDecl]) -> bool {
        for p in params {
            if !p.subtype.index_constraints.is_empty() {
                return true;
            }
            match p.subtype.type_mark.last() {
                None => return true,
                Some(&tm) => match self.design.interner.resolve(tm) {
                    "integer" | "boolean" | "real" | "time" | "bit" | "std_logic"
                    | "std_ulogic" | "natural" | "positive" | "character"
                    | "severity_level" => {}
                    _ => return true,
                },
            }
        }
        false
    }

    fn note_pending_param_vecs(&mut self, sub_locals: &HashMap<Symbol, SimVal>, params: &[InterfaceDecl]) {
        if !self.params_maybe_vec(params) {
            self.state.pending_param_vecs.clear();
            return;
        }
        self.state.pending_param_vecs.clear();
        for p in params {
            for &pn in &p.names {
                if let Some(n) = sub_locals.get(&pn).and_then(Self::simval_array_len) {
                    self.state.pending_param_vecs.insert(pn, n as usize);
                }
            }
        }
    }

    fn exec_blocking_subprogram(
        &mut self,
        sub_fidx: usize,
        params: &[InterfaceDecl],
        decls: &[Decl],
        body: &[SeqStmt],
        vals: &[SimVal],
        args: &[Assoc],
        qual_pkg_sym: Option<Symbol>,
        is_nested: bool,
        ret_ty: Option<&[Symbol]>,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> StepOutcome {
        self.exec_blocking_subprogram_ex(
            sub_fidx,
            params,
            decls,
            body,
            vals,
            args,
            qual_pkg_sym,
            is_nested,
            ret_ty,
            locals,
            None,
        )
    }

    /// Inject generic-map constants and interface-subprogram aliases for an
    /// instantiated subprogram (`get_int` / `proc_one` in gensub6).
    fn inject_instantiated_subprog_bindings(
        &mut self,
        effective_sym: Symbol,
        params: &[InterfaceDecl],
        ret_ty: Option<&[Symbol]>,
        dst: &mut HashMap<Symbol, SimVal>,
    ) {
        let matches_inst = |d: &Decl| match d {
            Decl::Subprogram {
                params: dp,
                ret,
                body: Some(_),
                ..
            } => {
                dp.len() == params.len()
                    && dp
                        .iter()
                        .zip(params)
                        .all(|(a, b)| a.subtype.type_mark == b.subtype.type_mark)
                    && ret_ty.is_none_or(|exp| {
                        ret.as_ref().is_some_and(|rt| type_marks_agree(rt, exp))
                    })
            }
            _ => false,
        };
        let local_ov_idx = self
            .design
            .instance(self.inst_id)
            .local_funcs
            .get(&effective_sym)
            .and_then(|list| list.iter().position(|(_, d)| matches_inst(d)));
        if let Some(ov_idx) = local_ov_idx {
            if let Some(glist) = self
                .design
                .func_generic_consts
                .get(&(self.inst_id, effective_sym, ov_idx))
            {
                for (k, v) in glist {
                    dst.insert(*k, const_to_simval(v));
                }
            }
            if let Some(alist) = self
                .design
                .func_subprog_aliases
                .get(&(Some(self.inst_id), effective_sym, ov_idx))
            {
                for &(fsym_a, asym_a) in alist {
                    self.state.has_subprog_sig_alias = true;
                    dst.insert(fsym_a, SimVal::SubprogSigAlias(asym_a, None));
                }
            }
        } else if let Some(ov_idx) = self
            .design
            .pkg_subprograms
            .get(&effective_sym)
            .and_then(|list| list.iter().position(|(_, d)| matches_inst(d)))
        {
            if let Some(glist) = self
                .design
                .pkg_func_generic_consts
                .get(&(effective_sym, ov_idx))
            {
                for (k, v) in glist {
                    dst.insert(*k, const_to_simval(v));
                }
            }
            if let Some(alist) = self
                .design
                .func_subprog_aliases
                .get(&(None, effective_sym, ov_idx))
            {
                for &(fsym_a, asym_a) in alist {
                    self.state.has_subprog_sig_alias = true;
                    dst.insert(fsym_a, SimVal::SubprogSigAlias(asym_a, None));
                }
            }
        }
    }

    fn exec_blocking_subprogram_ex(
        &mut self,
        sub_fidx: usize,
        params: &[InterfaceDecl],
        decls: &[Decl],
        body: &[SeqStmt],
        vals: &[SimVal],
        args: &[Assoc],
        qual_pkg_sym: Option<Symbol>,
        is_nested: bool,
        ret_ty: Option<&[Symbol]>,
        locals: &mut HashMap<Symbol, SimVal>,
        sub_sym: Option<Symbol>,
    ) -> StepOutcome {
        let max_call_depth = self.state.max_call_depth;
        if self.state.call_depth >= max_call_depth {
            self.state.report_runtime_error(format!(
                "subprogram recursion depth limit ({max_call_depth}) exceeded"
            ));
            return StepOutcome::Return(None);
        }
        self.state.call_depth += 1;
        let saved_hier = self.state.hier_sub;
        if let Some(ss) = sub_sym {
            self.state.hier_sub = Some((sub_fidx, ss));
        }
        let mut saved_pkg_pre: Vec<(Symbol, Option<SimVal>)> = Vec::new();
        if let Some(psym) = qual_pkg_sym {
            let mut pkg_tmp = HashMap::default();
            self.inject_pkg_inst_bindings(psym, &mut pkg_tmp);
            for (k, v) in pkg_tmp {
                saved_pkg_pre.push((k, locals.insert(k, v)));
            }
        }
        let (mut sub_locals, out_writes) =
            self.bind_subprogram_params(sub_fidx, params, vals, args, locals);
        for (k, prev) in saved_pkg_pre.into_iter().rev() {
            if let Some(pv) = prev {
                locals.insert(k, pv);
            } else {
                locals.remove(&k);
            }
        }
        if let Some(psym) = qual_pkg_sym {
            self.inject_pkg_inst_bindings(psym, &mut sub_locals);
            self.inject_pkg_scoped_consts(psym, &mut sub_locals);
        }
        // Propagate inherited generic package constants & subprogram aliases from caller scope
        // if this subprogram resides inside an instantiated generic package body!
        if self.needs_pkg_inst_inherit() {
            self.inherit_pkg_inst_bindings(locals, &mut sub_locals, true);
        }
        if let Some(ssym) = sub_sym {
            // Wait-free procedure fast path used to skip this (gensub6: `n` was null).
            self.inject_instantiated_subprog_bindings(ssym, params, ret_ty, &mut sub_locals);
        }
        if self.state.stopped {
            self.state.call_depth = self.state.call_depth.saturating_sub(1);
            if sub_sym.is_some() {
                self.state.hier_sub = saved_hier;
            }
            self.state.locals_pool.put(sub_locals);
            return StepOutcome::Stopped;
        }
        let mut nested_flags = 0u8;
        let mut needs_nested = false;
        for d in decls {
            match d {
                Decl::Subprogram { name, body: Some(_), .. } => {
                    nested_flags |= NESTED_HAS_SUB;
                    if self.design.interner.resolve(*name).starts_with('"') {
                        nested_flags |= NESTED_HAS_OP;
                    }
                    needs_nested = true;
                }
                Decl::Type { .. } | Decl::Subtype { .. } | Decl::Alias { .. } => {
                    needs_nested = true;
                }
                Decl::Variable { subtype, .. } => {
                    if let Some(&ts) = subtype.type_mark.last()
                        && matches!(
                            self.design.interner.resolve(ts),
                            "unsigned" | "u_unsigned" | "unresolved_unsigned"
                        )
                    {
                        needs_nested = true;
                    }
                }
                _ => {}
            }
        }
        if needs_nested {
            let nested_subs: Vec<Decl> = decls
                .iter()
                .filter(|d| match d {
                    Decl::Subprogram { body: Some(_), .. }
                    | Decl::Type { .. }
                    | Decl::Subtype { .. }
                    | Decl::Alias { .. } => true,
                    Decl::Variable { subtype, .. } => subtype.type_mark.last().is_some_and(|&ts| {
                        matches!(
                            self.design.interner.resolve(ts),
                            "unsigned" | "u_unsigned" | "unresolved_unsigned"
                        )
                    }),
                    _ => false,
                })
                .cloned()
                .collect();
            self.nested_decls
                .push((sub_fidx, Cow::Owned(nested_subs), nested_flags));
        }
        let bridged = if !is_nested && qual_pkg_sym.is_none() {
            self.try_vm_bridge(body, args, &mut sub_locals)
        } else {
            None
        };
        let saved_file = self.file_idx;
        self.file_idx = sub_fidx;
        let mut res = if is_nested {
            let mut own_syms: Vec<Symbol> = sub_locals.keys().copied().collect();
            for d in decls {
                match d {
                    Decl::Variable { names, .. } | Decl::Constant { names, .. } => {
                        own_syms.extend_from_slice(names);
                    }
                    Decl::Alias { name, .. } => {
                        own_syms.push(*name);
                    }
                    _ => {}
                }
            }
            let mut shadowed: Vec<(Symbol, Option<SimVal>)> = Vec::with_capacity(own_syms.len());
            for s in &own_syms {
                if !shadowed.iter().any(|(k, _)| k == s) {
                    shadowed.push((*s, locals.get(s).cloned()));
                }
            }
            for (k, v) in sub_locals.drain() {
                locals.insert(k, v);
            }
            let saved_sr = self.init_sub_decls(sub_fidx, decls, locals, Some(&own_syms));
            let r = self.exec_seq_blocking(body, locals);
            self.leave_sub_frame(saved_sr);
            let captured: Vec<(ExprId, SimVal)> = out_writes
                .into_iter()
                .filter_map(|(psym, ae)| locals.get(&psym).cloned().map(|v| (ae, v)))
                .collect();
            free_local_protected_vars(self.state, decls, locals);
            for (sym, prev) in shadowed {
                if let Some(pv) = prev {
                    locals.insert(sym, pv);
                } else {
                    locals.remove(&sym);
                }
            }
            self.file_idx = saved_file;
            for (actual_expr, val) in captured {
                self.assign_var(actual_expr, val, locals);
            }
            r
        } else {
            let r = if let Some(r) = bridged {
                r
            } else {
                let saved_sr = self.init_sub_decls(sub_fidx, decls, &mut sub_locals, None);
                let r = self.exec_seq_blocking(body, &mut sub_locals);
                self.leave_sub_frame(saved_sr);
                r
            };
            self.file_idx = saved_file;
            for (psym, actual_expr) in out_writes {
                if let Some(val) = sub_locals.get(&psym).cloned() {
                    self.assign_var(actual_expr, val, locals);
                }
            }
            free_local_protected_vars(self.state, decls, &sub_locals);
            r
        };
        self.state.locals_pool.put(sub_locals);
        if let (StepOutcome::Return(Some(v)), Some(rpath)) = (&mut res, ret_ty) {
            self.normalize_subprogram_return(sub_fidx, rpath, v, locals);
        }
        if needs_nested {
            self.nested_decls.pop();
        }
        self.state.call_depth = self.state.call_depth.saturating_sub(1);
        if sub_sym.is_some() {
            self.state.hier_sub = saved_hier;
        }
        if self.state.stopped {
            self.push_call_frame(body);
        }
        res
    }

    /// Unwinding from a runtime error: record this subprogram's frame for the NVC trace
    /// (label of the resolved subprogram that owns `body`).
    #[cold]
    #[inline(never)]
    fn push_call_frame(&mut self, body: &[SeqStmt]) {
        let Some((_, label)) = self.state.frame_labels.get(&(body.as_ptr() as usize)) else { return };
        let label = label.clone();
        self.state.push_trace_frame(&label);
    }

    /// Interpreter-to-VM bridge: runs a compiled package subprogram body instead of
    /// interpreting it. Returns `None` (nothing has run) when the body is not compiled or
    /// an argument cannot be represented in a VM slot, so the caller interprets as usual.
    /// File formals are bridged only when the actual is a plain name equal to the formal
    /// (the file table is keyed by the executing scope's name).
    fn try_vm_bridge(
        &mut self,
        body: &[SeqStmt],
        args: &[Assoc],
        sub_locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<StepOutcome> {
        use crate::bytecode::VmVal;
        let plan = self.state.vm_plan.clone()?;
        if self.cov_plan.is_some() {
            return None;
        }
        let key = crate::bytecode::body_bridge_key(body)?;
        let bs = plan.bytecode.sub_by_body.get(&key)?;
        if bs.is_method || args.iter().any(|a| a.formal.is_some()) {
            return None;
        }
        let mut vals: Vec<VmVal> = Vec::with_capacity(bs.params.len());
        let ext_mark = self.state.vm_ext.len();
        for (i, p) in bs.params.iter().enumerate() {
            if p.family == 4 {
                let actual = args.get(i)?.actual?;
                let hir = &self.design.hir_files[self.file_idx];
                let Expr::Name(s) = hir.expr(actual).kind else {
                    return None;
                };
                if s != p.name {
                    return None;
                }
                vals.push(VmVal::Null);
                continue;
            }
            let v = match (p.family, sub_locals.get(&p.name)?) {
                (0 | 3, SimVal::Int(n)) => VmVal::Int(*n),
                (3, SimVal::Str(st)) => {
                    let mut it = st.chars();
                    let c = it.next()?;
                    if it.next().is_some() {
                        return None;
                    }
                    VmVal::Int(c as i64)
                }
                (1, SimVal::Bool(b)) => VmVal::Bool(*b),
                (2, SimVal::Logic(l)) => VmVal::Logic(*l),
                (6, SimVal::Real(r)) => VmVal::Real(r.to_bits()),
                (7, sv) => {
                    self.state.vm_ext.push(sv.clone());
                    VmVal::Ext((self.state.vm_ext.len() - 1) as u32)
                }
                _ => {
                    self.state.vm_ext.truncate(ext_mark);
                    return None;
                }
            };
            vals.push(v);
        }
        let (ret, outs) = crate::bytecode::run_compiled_sub(
            &plan.bytecode,
            bs.fn_idx,
            &vals,
            self.proc_id,
            self.design,
            self.state,
            self.quiet,
        );
        self.state.vm_ext.truncate(ext_mark);
        self.state.vm_bridge_calls += 1;
        let conv = |fam: u8, v: VmVal, prev: Option<&SimVal>| -> Option<SimVal> {
            Some(match (fam, v) {
                (0, VmVal::Int(n)) => SimVal::Int(n),
                (1, VmVal::Bool(b)) => SimVal::Bool(b),
                (2, VmVal::Logic(l)) => SimVal::Logic(l),
                (6, VmVal::Real(b)) => SimVal::Real(f64::from_bits(b)),
                (3, VmVal::Int(n)) => {
                    if matches!(prev, Some(SimVal::Int(_))) {
                        SimVal::Int(n)
                    } else {
                        SimVal::Str(char::from_u32(n as u32)?.to_string())
                    }
                }
                _ => return None,
            })
        };
        for (i, p) in bs.params.iter().enumerate() {
            if !p.mode_out || p.family == 4 {
                continue;
            }
            if let Some(&v) = outs.get(i)
                && let Some(sv) = conv(p.family, v, sub_locals.get(&p.name))
            {
                sub_locals.insert(p.name, sv);
            }
        }
        if self.state.stopped {
            return Some(StepOutcome::Stopped);
        }
        if bs.is_proc {
            return Some(StepOutcome::Done);
        }
        Some(StepOutcome::Return(
            ret.and_then(|v| conv(bs.ret_family, v, None)),
        ))
    }

    /// Interpreter-to-VM bridge for a compiled protected method called with positional,
    /// scalar `in` arguments. `None` = not bridged (nothing has run).
    fn try_vm_method_bridge(
        &mut self,
        oid: u32,
        body: &[SeqStmt],
        args: &[SimVal],
        arg_exprs: &[Assoc],
    ) -> Option<Option<SimVal>> {
        use crate::bytecode::VmVal;
        if self.cov_plan.is_some() || arg_exprs.iter().any(|a| a.formal.is_some()) {
            return None;
        }
        let plan = self.state.vm_plan.clone()?;
        let key = crate::bytecode::body_bridge_key(body)?;
        let bs = plan.bytecode.sub_by_body.get(&key)?;
        if !bs.is_method
            || bs.params.len() != args.len()
            || (!bs.is_proc && !matches!(bs.ret_family, 0 | 1 | 2 | 6))
        {
            return None;
        }
        let mut vals: Vec<VmVal> = Vec::with_capacity(args.len());
        for (p, a) in bs.params.iter().zip(args) {
            if p.mode_out {
                return None;
            }
            vals.push(match (p.family, a) {
                (0, SimVal::Int(n)) => VmVal::Int(*n),
                (1, SimVal::Bool(b)) => VmVal::Bool(*b),
                (2, SimVal::Logic(l)) => VmVal::Logic(*l),
                (6, SimVal::Real(r)) => VmVal::Real(r.to_bits()),
                _ => return None,
            });
        }
        self.state.vm_obj_stack.push(oid);
        let (ret, _) = crate::bytecode::run_compiled_sub(
            &plan.bytecode,
            bs.fn_idx,
            &vals,
            self.proc_id,
            self.design,
            self.state,
            self.quiet,
        );
        self.state.vm_obj_stack.pop();
        self.state.vm_bridge_calls += 1;
        if bs.is_proc {
            return Some(Some(SimVal::Null));
        }
        let rv = match (bs.ret_family, ret) {
            (0, Some(VmVal::Int(n))) => SimVal::Int(n),
            (1, Some(VmVal::Bool(b))) => SimVal::Bool(b),
            (2, Some(VmVal::Logic(l))) => SimVal::Logic(l),
            (6, Some(VmVal::Real(b))) => SimVal::Real(f64::from_bits(b)),
            _ => SimVal::Null,
        };
        Some(Some(rv))
    }

    #[inline(never)]
    fn normalize_subprogram_return(
        &mut self,
        sub_fidx: usize,
        rpath: &[Symbol],
        v: &mut SimVal,
        locals: &mut HashMap<Symbol, SimVal>,
    ) {
        let Some(&rtsym) = rpath.last() else {
            return;
        };
        let rt_name = self.design.interner.resolve(rtsym);
        if rt_name == "string" {
            if let SimVal::Array { elems, left, dir, right } = v {
                // to_bit_string on a CHARACTER enum is the quoted name (`'q'`),
                // which used to turn "qr" into the six-character string `'q''r'`.
                // Use the character text; keep the Array (and its bounds) unless
                // this is a canonical 1-to-n ASCII string, which Str already
                // represents. SimVal::Str uses UTF-8 bytes for 'length, so
                // Latin-1 (CHARACTER 0-255) must not be forced into Str.
                if let Some(t) = crate::value::string_array_text(elems) {
                    let all_chars = elems.is_empty()
                        || crate::value::char_array_text(elems).is_some();
                    if !all_chars
                        || (*dir == Dir::To
                            && *left == 1
                            && *right == elems.len() as i64
                            && t.chars().all(|c| (c as u32) < 128))
                    {
                        // Mixed string aggregates (`('[', image(n), ']')`) must
                        // flatten to text so they compare equal to "[77]".
                        // Canonical 1-to-n ASCII character arrays become Str.
                        // Latin-1 and other bounds stay as Array.
                        *v = SimVal::Str(t);
                    }
                }
            }
        } else if self.design.record_field_subtypes.contains_key(&rtsym)
            && !matches!(v, SimVal::Record(_))
        {
            let taken = std::mem::replace(v, SimVal::Null);
            let sub = SubtypeInd {
                resolution: None,
                type_mark: rpath.to_vec(),
                type_attr: None,
                range: None,
                index_constraints: Vec::new(),
                record_constraints: Vec::new(),
                span: Span::DUMMY,
            };
            *v = self.materialize_typed_var(sub_fidx, &sub, Some(taken), locals);
        } else if matches!(
            rt_name,
            "bit_vector" | "std_logic_vector" | "std_ulogic_vector" | "unsigned" | "signed"
        ) || self.design.vector_subtypes.contains_key(&rtsym)
        {
            let is_s =
                rt_name == "signed" || self.design.vector_subtypes.get(&rtsym) == Some(&true);
            if let SimVal::Str(s) = v
                && let Some(SimVal::LogicVec { bits, .. }) = SimVal::from_bin_str(s, is_s)
            {
                let (il, id) = self
                    .design
                    .array_index_types
                    .get(&rtsym)
                    .and_then(|its| self.design.scalar_type_ranges.get(its).cloned())
                    .map(|(rf, rr)| {
                        let (l, d, _) = self.eval_range_bounds(rf, &rr, locals, 0);
                        (l, d)
                    })
                    .unwrap_or((0, Dir::To));
                let ir = match id {
                    Dir::To => il + (bits.len() as i64) - 1,
                    Dir::Downto => il - (bits.len() as i64) + 1,
                };
                *v = SimVal::LogicVec {
                    bits,
                    left: il,
                    dir: id,
                    right: ir,
                    signed: is_s,
                };
            }
        } else if !self.design.array_type_bounds.contains_key(&rtsym)
            && let Some(&itsym) = self.design.array_index_types.get(&rtsym)
            && let SimVal::Array {
                elems,
                left,
                dir,
                right,
            } = v
            && *left == 0
            && *dir == Dir::To
        {
            let (il, id) = if let Some((rf, rr)) =
                self.design.scalar_type_ranges.get(&itsym).cloned()
            {
                let (l, d, _) = self.eval_range_bounds(rf, &rr, locals, 0);
                (l, d)
            } else {
                match self.design.interner.resolve(itsym) {
                    "integer" => (i32::MIN as i64, Dir::To),
                    "positive" => (1, Dir::To),
                    _ => (0, Dir::To),
                }
            };
            if (il, id) != (0, Dir::To) {
                *left = il;
                *dir = id;
                *right = match id {
                    Dir::To => il + (elems.len() as i64) - 1,
                    Dir::Downto => il - (elems.len() as i64) + 1,
                };
            }
        }
    }

    fn call_protected_method(
        &mut self,
        oid: u32,
        method_sym: Symbol,
        args: &[SimVal],
        _caller_locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<SimVal> {
        self.call_protected_method_with_out(oid, method_sym, args, &[], _caller_locals)
    }

    fn call_protected_method_with_out(
        &mut self,
        oid: u32,
        method_sym: Symbol,
        args: &[SimVal],
        arg_exprs: &[Assoc],
        caller_locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<SimVal> {
        let (type_name, body_fidx) = {
            let obj = self.state.protected.get(oid)?;
            (obj.type_name, obj.file_idx)
        };
        let (_, body_decls) = self.design.protected_bodies.get(&type_name)?;
        // O(1) cached protected method dispatch (zero AST clones, skips overload scan on hit).
        let cache_key = {
            let mut h = FxHasher::default();
            h.write_u32(type_name.0);
            h.write_u32(method_sym.0);
            h.write_u8(0); // public method
            h.write_usize(self.file_idx);
            h.write_usize(args.len());
            for v in args {
                match v {
                    SimVal::Null => h.write_u8(0),
                    SimVal::Int(_) => h.write_u8(1),
                    SimVal::Real(_) => h.write_u8(2),
                    SimVal::Bool(_) => h.write_u8(3),
                    SimVal::Logic(_) => h.write_u8(4),
                    SimVal::LogicVec { signed, .. } => {
                        h.write_u8(5);
                        h.write_u8(u8::from(*signed));
                    }
                    SimVal::TimeFs(_) => h.write_u8(6),
                    SimVal::Str(_) => h.write_u8(7),
                    SimVal::Line(_) => h.write_u8(8),
                    SimVal::Enum(_, _) => h.write_u8(9),
                    SimVal::Array { .. } => h.write_u8(10),
                    SimVal::Record(_) => h.write_u8(11),
                    SimVal::Access(_) => h.write_u8(12),
                    SimVal::Protected(_) => h.write_u8(13),
                    SimVal::SignalRef(_) => h.write_u8(14),
                    SimVal::SignalElemRef(_, _) => h.write_u8(15),
                    SimVal::SignalSubRef(..) => h.write_u8(16),
                    SimVal::OthersLogic(_) => h.write_u8(16),
                    SimVal::OthersVal(_) => h.write_u8(17),
                    SimVal::SubprogSigAlias(_, _) => h.write_u8(18),
                }
            }
            h.write_usize(arg_exprs.len());
            for a in arg_exprs {
                h.write_u32(a.formal.map_or(u32::MAX, |e| e.0));
                h.write_u32(a.actual.map_or(u32::MAX, |e| e.0));
            }
            h.finish()
        };
        let decl_idx = if let Some(&cached) = self.state.prot_method_cache.get(&cache_key) {
            cached?
        } else {
            let mut chosen: Option<(i32, usize)> = None;
            for (idx, d) in body_decls.iter().enumerate() {
                if let Decl::Subprogram {
                    name,
                    params,
                    body: Some(_),
                    ..
                } = d
                    && *name == method_sym
                {
                    let score =
                        self.score_subprogram_overload(params, args, arg_exprs, caller_locals);
                    if score >= 0 {
                        if chosen.is_none_or(|(bs, _)| score > bs) {
                            chosen = Some((score, idx));
                        }
                    } else if chosen.is_none() {
                        chosen = Some((-1, idx));
                    }
                }
            }
            let res_idx = chosen.map(|(_, i)| i);
            self.state.prot_method_cache.insert(cache_key, res_idx);
            res_idx?
        };
        let Decl::Subprogram {
            params,
            decls: ldecls,
            body: Some(body),
            ..
        } = &body_decls[decl_idx]
        else {
            return None;
        };

        if let Some(r) = self.try_vm_method_bridge(oid, body, args, arg_exprs) {
            return r;
        }
        // Swap protected object's private fields into execution scope!
        let mut method_locals = {
            let obj = self.state.protected.get_mut(oid)?;
            crate::bytecode::flush_prot_vm_fields(obj);
            std::mem::take(&mut obj.fields)
        };
        if let Some(pkg) = self.state.protected.get(oid).and_then(|o| o.pkg_inst) {
            self.inject_pkg_inst_bindings(pkg, &mut method_locals);
            self.inject_pkg_scoped_consts(pkg, &mut method_locals);
        }
        let mut out_params: Vec<(Symbol, ExprId)> = Vec::new();
        let mut val_idx = 0usize;
        for p in params {
            for &pn in &p.names {
                let actual_expr = arg_exprs.get(val_idx).and_then(|a| a.actual);
                let mut val = if val_idx < args.len() {
                    args[val_idx].clone()
                } else {
                    p.default
                        .map(|de| self.eval_expr_in(body_fidx, de, &mut method_locals, 0))
                        .unwrap_or(SimVal::Null)
                };
                val_idx += 1;
                if val == SimVal::Null && matches!(p.mode, Some(PortMode::Out | PortMode::InOut)) {
                    val = self.materialize_typed_var(body_fidx, &p.subtype, None, &mut method_locals);
                }
                let norm = self.normalize_param_val(body_fidx, &p.subtype, val, &mut method_locals);
                method_locals.insert(pn, norm);
                if matches!(p.mode, Some(PortMode::Out | PortMode::InOut))
                    && let Some(ae) = actual_expr {
                        out_params.push((pn, ae));
                    }
            }
        }
        let mut pushed_nested = false;
        for d in ldecls {
            if matches!(
                d,
                Decl::Subprogram { body: Some(_), .. }
                    | Decl::Type { .. }
                    | Decl::Subtype { .. }
                    | Decl::Alias { .. }
            ) {
                pushed_nested = true;
            }
            self.init_local_decl(body_fidx, d, &mut method_locals);
        }
        if pushed_nested {
            let mut nflags = 0u8;
            for d in ldecls {
                if let Decl::Subprogram { name, body: Some(_), .. } = d {
                    nflags |= NESTED_HAS_SUB;
                    if self.design.interner.resolve(*name).starts_with('"') {
                        nflags |= NESTED_HAS_OP;
                    }
                }
            }
            self.nested_decls
                .push((body_fidx, Cow::Borrowed(ldecls.as_slice()), nflags));
        }

        let saved_fidx = self.file_idx;
        let saved_prot = self.active_prot_type;
        self.file_idx = body_fidx;
        self.active_prot_type = Some(type_name);
        self.state.gc_nest += 1;
        let outcome = self.exec_seq_blocking(body, &mut method_locals);
        self.state.gc_nest -= 1;
        self.active_prot_type = saved_prot;
        self.file_idx = saved_fidx;
        if pushed_nested {
            self.nested_decls.pop();
        }

        // Write back any `out` / `inout` parameters into caller locals
        for (psym, ae) in out_params {
            if let Some(val) = method_locals.get(&psym).cloned() {
                self.assign_var(ae, val, caller_locals);
            }
        }
        for p in params {
            for &pn in &p.names {
                method_locals.remove(&pn);
            }
        }
        for d in ldecls {
            if let Decl::Variable { names, .. } | Decl::Constant { names, .. } = d {
                for &lsym in names {
                    method_locals.remove(&lsym);
                }
            }
        }

        // Restore mutated private fields back into ProtectedObj
        if let Some(obj) = self.state.protected.get_mut(oid) {
            obj.fields = method_locals;
        }
        match outcome {
            StepOutcome::Return(Some(rv)) => Some(rv),
            _ => Some(SimVal::Null),
        }
    }

    /// Execute a private helper function/procedure declared inside the currently executing
    /// VHDL-2008 `protected body` (e.g., `f_copy`, `p_free`, `p_grow_rows`, `p_json_str`).
    fn call_protected_private_subprog(
        &mut self,
        sym: Symbol,
        want_kind: SubprogKind,
        args: &[SimVal],
        arg_exprs: &[Assoc],
        fields: &mut HashMap<Symbol, SimVal>,
    ) -> Option<SimVal> {
        let type_name = self.active_prot_type?;
        let (body_fidx, body_decls) = self.design.protected_bodies.get(&type_name)?;
        let body_fidx = *body_fidx;
        let cache_key = {
            let mut h = FxHasher::default();
            h.write_u32(type_name.0);
            h.write_u32(sym.0);
            h.write_u8(match want_kind {
                SubprogKind::Function => 1,
                SubprogKind::Procedure => 2,
            });
            h.write_usize(self.file_idx);
            h.write_usize(args.len());
            for v in args {
                match v {
                    SimVal::Null => h.write_u8(0),
                    SimVal::Int(_) => h.write_u8(1),
                    SimVal::Real(_) => h.write_u8(2),
                    SimVal::Bool(_) => h.write_u8(3),
                    SimVal::Logic(_) => h.write_u8(4),
                    SimVal::LogicVec { signed, .. } => {
                        h.write_u8(5);
                        h.write_u8(u8::from(*signed));
                    }
                    SimVal::TimeFs(_) => h.write_u8(6),
                    SimVal::Str(_) => h.write_u8(7),
                    SimVal::Line(_) => h.write_u8(8),
                    SimVal::Enum(_, _) => h.write_u8(9),
                    SimVal::Array { .. } => h.write_u8(10),
                    SimVal::Record(_) => h.write_u8(11),
                    SimVal::Access(_) => h.write_u8(12),
                    SimVal::Protected(_) => h.write_u8(13),
                    SimVal::SignalRef(_) => h.write_u8(14),
                    SimVal::SignalElemRef(_, _) => h.write_u8(15),
                    SimVal::SignalSubRef(..) => h.write_u8(16),
                    SimVal::OthersLogic(_) => h.write_u8(16),
                    SimVal::OthersVal(_) => h.write_u8(17),
                    SimVal::SubprogSigAlias(_, _) => h.write_u8(18),
                }
            }
            h.write_usize(arg_exprs.len());
            for a in arg_exprs {
                h.write_u32(a.formal.map_or(u32::MAX, |e| e.0));
                h.write_u32(a.actual.map_or(u32::MAX, |e| e.0));
            }
            h.finish()
        };
        let decl_idx = if let Some(&cached) = self.state.prot_method_cache.get(&cache_key) {
            cached?
        } else {
            let mut chosen: Option<(i32, usize)> = None;
            for (idx, d) in body_decls.iter().enumerate() {
                if let Decl::Subprogram {
                    kind,
                    name,
                    params,
                    body: Some(_),
                    ..
                } = d
                    && *kind == want_kind
                    && *name == sym
                {
                    let score = self.score_subprogram_overload(params, args, arg_exprs, fields);
                    if score >= 0 {
                        if chosen.is_none_or(|(bs, _)| score > bs) {
                            chosen = Some((score, idx));
                        }
                    } else if chosen.is_none() {
                        chosen = Some((-1, idx));
                    }
                }
            }
            let res_idx = chosen.map(|(_, i)| i);
            self.state.prot_method_cache.insert(cache_key, res_idx);
            res_idx?
        };
        let Decl::Subprogram {
            params,
            decls: ldecls,
            body: Some(body),
            ..
        } = &body_decls[decl_idx]
        else {
            return None;
        };

        // Only allocate `shadowed` when an actual field/outer-local collision occurs!
        let mut shadowed: Vec<(Symbol, SimVal)> = Vec::new();
        let mut out_writes: Vec<(Symbol, ExprId)> = Vec::new();
        let mut val_idx = 0usize;
        for p in params {
            for &pn in &p.names {
                let actual_expr = arg_exprs.get(val_idx).and_then(|a| a.actual);
                let mut val = if val_idx < args.len() {
                    args[val_idx].clone()
                } else {
                    p.default
                        .map(|de| self.eval_expr_in(body_fidx, de, fields, 0))
                        .unwrap_or(SimVal::Null)
                };
                val_idx += 1;
                if val == SimVal::Null && matches!(p.mode, Some(PortMode::Out | PortMode::InOut)) {
                    val = self.materialize_typed_var(body_fidx, &p.subtype, None, fields);
                }
                let norm = self.normalize_param_val(body_fidx, &p.subtype, val, fields);
                if let Some(prev) = fields.insert(pn, norm) {
                    shadowed.push((pn, prev));
                }
                if matches!(p.mode, Some(PortMode::Out | PortMode::InOut))
                    && let Some(ae) = actual_expr
                {
                    out_writes.push((pn, ae));
                }
            }
        }
        let mut pushed_nested = false;
        for d in ldecls {
            if let Decl::Variable { names, .. } | Decl::Constant { names, .. } = d {
                for &ln in names {
                    if let Some(prev) = fields.get(&ln).cloned() {
                        shadowed.push((ln, prev));
                    }
                }
            } else if matches!(
                d,
                Decl::Subprogram { body: Some(_), .. }
                    | Decl::Type { .. }
                    | Decl::Subtype { .. }
                    | Decl::Alias { .. }
            ) {
                pushed_nested = true;
            }
            self.init_local_decl(body_fidx, d, fields);
        }
        if pushed_nested {
            let mut nflags = 0u8;
            for d in ldecls {
                if let Decl::Subprogram { name, body: Some(_), .. } = d {
                    nflags |= NESTED_HAS_SUB;
                    if self.design.interner.resolve(*name).starts_with('"') {
                        nflags |= NESTED_HAS_OP;
                    }
                }
            }
            self.nested_decls
                .push((body_fidx, Cow::Borrowed(ldecls.as_slice()), nflags));
        }

        let saved_fidx = self.file_idx;
        self.file_idx = body_fidx;
        self.state.gc_nest += 1;
        let outcome = self.exec_seq_blocking(body, fields);
        self.state.gc_nest -= 1;
        self.file_idx = saved_fidx;
        if pushed_nested {
            self.nested_decls.pop();
        }

        // Capture `out`/`inout` values before removing/restoring local names
        let mut captured_outs: Vec<(ExprId, SimVal)> = Vec::new();
        for (psym, ae) in out_writes {
            if let Some(v) = fields.get(&psym).cloned() {
                captured_outs.push((ae, v));
            }
        }
        // Remove all local params & vars, then restore any shadowed outer entries
        for p in params {
            for &pn in &p.names {
                fields.remove(&pn);
            }
        }
        for d in ldecls {
            if let Decl::Variable { names, .. } | Decl::Constant { names, .. } = d {
                for &ln in names {
                    fields.remove(&ln);
                }
            }
        }
        for (sym, prev) in shadowed.into_iter().rev() {
            fields.insert(sym, prev);
        }
        // Apply `out`/`inout` writes back to caller variables/fields
        for (ae, v) in captured_outs {
            self.assign_var(ae, v, fields);
        }

        match outcome {
            StepOutcome::Return(Some(rv)) => Some(rv),
            _ => Some(SimVal::Null),
        }
    }

    /// Directly visible (nested, process, or instance-local) subprogram of `sym`.
    /// Use-visible package bodies such as `std.textio` are not included.
    fn has_directly_visible_subprogram(&self, sym: Symbol) -> bool {
        if self.nested_decls.iter().any(|(_, ds, f)| {
            (*f & NESTED_HAS_SUB) != 0
                && ds.iter().any(|d| {
                    matches!(d, Decl::Subprogram { name, body: Some(_), .. } if *name == sym)
                })
        }) {
            return true;
        }
        if let Some(proc) = self.design.processes.get(self.proc_id.0 as usize)
            && let ElabProcKind::Sequential { decls, .. } = &proc.kind
            && decls.iter().any(|d| {
                matches!(d, Decl::Subprogram { name, body: Some(_), .. } if *name == sym)
            })
        {
            return true;
        }
        let mut inst = self.inst_id;
        loop {
            let cur = self.design.instance(inst);
            if cur.local_funcs.contains_key(&sym) {
                return true;
            }
            if !cur.is_generate_scope {
                break;
            }
            match cur.parent {
                Some(p) => inst = p,
                None => break,
            }
        }
        false
    }

    /// `true` when a builtin `std.textio`/`file` `read` first actual is a line or file object.
    fn textio_read_first_arg_is_line_or_file(
        &self,
        args: &[Assoc],
        locals: &HashMap<Symbol, SimVal>,
    ) -> bool {
        let Some(ae) = args.first().and_then(|a| a.actual) else {
            return false;
        };
        let Expr::Name(src_sym) = self.hir().expr(ae).kind else {
            return false;
        };
        self.state.files.files.contains_key(&src_sym)
            || matches!(
                locals.get(&src_sym),
                Some(SimVal::Line(_) | SimVal::Str(_) | SimVal::Access(_))
            )
    }

    /// The implicit `S'TRANSACTION` signal for prefix `S` (whole, element or slice).
    fn transaction_sig_of(
        &mut self,
        file_idx: usize,
        prefix: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<SigId> {
        if let Some(sid) = self.expr_to_sig_in(file_idx, prefix, locals) {
            return self.design.transaction_signal(sid, None);
        }
        let saved = self.file_idx;
        self.file_idx = file_idx;
        let r = self
            .resolve_sig_subtarget(prefix, &SimVal::Null, locals)
            .map(|(sid, off, lay, _)| (sid, off as u32, lay.byte_size().max(1) as u32));
        self.file_idx = saved;
        let (sid, off, len) = r?;
        self.design.transaction_signal(sid, Some((off, len)))
    }

    /// Resolve a `wait on` expression to a whole-signal or slice sensitivity.
    fn wait_sense_of(
        &mut self,
        expr: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<WaitSense> {
        if !self.design.transaction_signals.is_empty()
            && let Expr::Attr { prefix, attr, .. } = self.hir().expr(expr).kind
            && self.design.interner.resolve(attr).eq_ignore_ascii_case("transaction")
            && let Some(tsig) = self.transaction_sig_of(self.file_idx, prefix, locals)
        {
            return Some(WaitSense { sig: tsig, slice: None });
        }
        if let forkline_hir::Expr::Attr { prefix, attr, arg } =
            self.design.hir_files[self.file_idx].expr(expr).kind
            && let Some(kind) = ImplicitAttrKind::from_name(self.design.interner.resolve(attr))
            && kind != ImplicitAttrKind::Transaction
            && let Some(dst) =
                self.lookup_implicit_attr_dest(self.file_idx, prefix, kind, arg, locals, 0)
        {
            return Some(WaitSense { sig: dst, slice: None });
        }
        if let Some(sid) = self.expr_to_sig_in(self.file_idx, expr, locals) {
            return Some(WaitSense { sig: sid, slice: None });
        }
        if let Some((sid, off, layout, _)) =
            self.resolve_sig_subtarget(expr, &SimVal::Null, locals)
        {
            return Some(WaitSense {
                sig: sid,
                slice: Some((off as u32, layout.byte_size().max(1) as u32)),
            });
        }
        if let Some((sid, idx)) = self.expr_to_sig_elem_in(self.file_idx, expr, locals) {
            let off = if idx < 0 { 0 } else { idx as u32 };
            return Some(WaitSense {
                sig: sid,
                slice: Some((off, 1)),
            });
        }
        None
    }

    #[inline]
    fn may_have_subprog(&self, sym: Symbol, locals: &HashMap<Symbol, SimVal>) -> bool {
        if self.nested_decls.iter().any(|(_, _, f)| (*f & NESTED_HAS_SUB) != 0)
            || matches!(locals.get(&sym), Some(SimVal::SubprogSigAlias(..)))
            || self.design.pkg_subprograms.contains_key(&sym)
            || self.design.pkg_aliases.contains_key(&sym)
            || self.design.instance(self.inst_id).local_funcs.contains_key(&sym)
        {
            return true;
        }
        if let Some(proc) = self.design.processes.get(self.proc_id.0 as usize)
            && let ElabProcKind::Sequential { decls, .. } = &proc.kind
        {
            return decls
                .iter()
                .any(|d| matches!(d, Decl::Subprogram { name, .. } if *name == sym));
        }
        false
    }

    pub(crate) fn exec_proc_call(
        &mut self,
        expr_id: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
        allow_suspend: bool,
    ) -> StepOutcome {
        // 0. Check VHDL-2008 protected procedure call: `obj.method(...)` or `obj.method`!
        let prot_target: Option<(ExprId, Symbol, &'a [Assoc])> =
            match &self.hir().expr(expr_id).kind {
                Expr::Selected { prefix, field } => Some((*prefix, *field, &[])),
                Expr::IndexedOrCall { prefix, args } => {
                    if let Expr::Selected {
                        prefix: obj_e,
                        field,
                    } = self.hir().expr(*prefix).kind
                    {
                        Some((obj_e, field, args.as_slice()))
                    } else {
                        None
                    }
                }
                _ => None,
            };
        if let Some((obj_e, method_sym, pargs)) = prot_target {
            let ov = self.eval_expr(obj_e, locals);
            if let SimVal::Protected(oid) = ov {
                if pargs.len() <= 8 {
                    let mut buf: [SimVal; 8] = std::array::from_fn(|_| SimVal::Null);
                    let mut n = 0usize;
                    for a in pargs {
                        if let Some(ae) = a.actual {
                            buf[n] = self.eval_expr(ae, locals);
                            n += 1;
                        }
                    }
                    self.call_protected_method_with_out(oid, method_sym, &buf[..n], pargs, locals);
                } else {
                    let mut eval_args = Vec::with_capacity(pargs.len());
                    for a in pargs {
                        if let Some(ae) = a.actual {
                            eval_args.push(self.eval_expr(ae, locals));
                        }
                    }
                    self.call_protected_method_with_out(oid, method_sym, &eval_args, pargs, locals);
                }
                return if self.state.stopped {
                    StepOutcome::Stopped
                } else {
                    StepOutcome::Done
                };
            }
        }

        let pkg_sym_of = |e: ExprId| match self.hir().expr(e).kind {
            Expr::Name(s) => Some(s),
            Expr::Selected { field: s, .. } => Some(s),
            _ => None,
        };
        let (sym, qual_pkg_sym, args): (Symbol, Option<Symbol>, &'a [Assoc]) =
            match &self.hir().expr(expr_id).kind {
                Expr::Name(s) => (*s, None, &[]),
                Expr::Selected { prefix, field } => (*field, pkg_sym_of(*prefix), &[]),
                Expr::IndexedOrCall { prefix, args } => {
                    let (s, qp) = match self.hir().expr(*prefix).kind {
                        Expr::Name(s) => (s, None),
                        Expr::Selected {
                            prefix: p_e,
                            field,
                        } => (field, pkg_sym_of(p_e)),
                        _ => return StepOutcome::Done,
                    };
                    (s, qp, args.as_slice())
                }
                _ => return StepOutcome::Done,
            };

        let pname: &'a str = self.design.interner.resolve(sym);

        // Special handling for `deallocate(ptr)` (VHDL access heap)
        if pname == "deallocate" && args.len() == 1 {
            if let Some(ae) = args[0].actual {
                if let SimVal::Access(id) = self.eval_expr(ae, locals) {
                    self.state.heap.deallocate(id);
                }
                self.assign_var(ae, SimVal::Access(0), locals);
            }
            return StepOutcome::Done;
        }

        // Special handling for VHDL `file_open` / `file_close` / `readline` / `read` / `hread` / `bread`
        if pname == "file_open" && args.len() >= 2 {
            // Forms: `file_open(f, path[, mode])` OR `file_open(status, f, path[, mode])`, positional or named!
            let find_named = |fname: &str| -> Option<ExprId> {
                args.iter().find_map(|a| {
                    if let Some(f) = a.formal
                        && let Expr::Name(fs) = self.hir().expr(f).kind
                        && self.design.interner.resolve(fs) == fname
                    {
                        return a.actual;
                    }
                    None
                })
            };
            let any_named = args.iter().any(|a| a.formal.is_some());
            let (status_e, file_e, path_e, mode_e) = if any_named {
                let st_n = find_named("status");
                let f_n = find_named("f");
                let p_n = find_named("external_name");
                let m_n = find_named("open_kind");
                let mut pos_un = args.iter().filter(|a| a.formal.is_none()).filter_map(|a| a.actual);
                let has_st = st_n.is_some();
                if has_st {
                    (
                        st_n,
                        f_n.or_else(|| pos_un.next()),
                        p_n.or_else(|| pos_un.next()),
                        m_n.or_else(|| pos_un.next()),
                    )
                } else {
                    (
                        None,
                        f_n.or_else(|| pos_un.next()),
                        p_n.or_else(|| pos_un.next()),
                        m_n.or_else(|| pos_un.next()),
                    )
                }
            } else {
                let has_status = args.len() >= 4
                    || (args.len() == 3
                        && matches!(
                            args[1].actual.map(|e| &self.hir().expr(e).kind),
                            Some(Expr::Name(_))
                        )
                        && matches!(
                            args[2].actual.map(|e| self.eval_expr(e, locals)),
                            Some(SimVal::Str(_))
                        ));
                if has_status {
                    (
                        args[0].actual,
                        args.get(1).and_then(|a| a.actual),
                        args.get(2).and_then(|a| a.actual),
                        args.get(3).and_then(|a| a.actual),
                    )
                } else {
                    (
                        None,
                        args[0].actual,
                        args.get(1).and_then(|a| a.actual),
                        args.get(2).and_then(|a| a.actual),
                    )
                }
            };
            if let (Some(fe), Some(pe)) = (file_e, path_e)
                && let Expr::Name(fsym) = self.hir().expr(fe).kind {
                    let path_str = self.eval_expr(pe, locals).to_bit_string();
                    if self.state.stopped {
                        return StepOutcome::Stopped;
                    }
                    let mode_str = mode_e
                        .map(|me| self.eval_expr(me, locals).to_bit_string().to_ascii_lowercase())
                        .unwrap_or_else(|| "read_mode".to_owned());
                    if self.state.stopped {
                        return StepOutcome::Stopped;
                    }
                    let mode = if mode_str.contains("write") {
                        crate::heap::FileMode::Write
                    } else if mode_str.contains("append") {
                        crate::heap::FileMode::Append
                    } else {
                        crate::heap::FileMode::Read
                    };
                    match self.state.files.open_checked(fsym, &path_str, mode) {
                        Ok(st) => {
                            if let Some(se) = status_e {
                                let lbl = match st {
                                    0 => "open_ok",
                                    1 => "status_error",
                                    _ => "name_error",
                                };
                                self.assign_var(
                                    se,
                                    SimVal::Enum(st as usize, lbl.to_owned()),
                                    locals,
                                );
                            }
                        }
                        Err(reason) => {
                            if let Some(se) = status_e {
                                self.assign_var(
                                    se,
                                    SimVal::Enum(2, "name_error".to_owned()),
                                    locals,
                                );
                            } else if self.state.strict_runtime {
                                self.state.report_runtime_error(format!(
                                    "file_open `{path_str}` blocked: {reason}"
                                ));
                                return StepOutcome::Stopped;
                            }
                        }
                    }
                }
            return StepOutcome::Done;
        }
        if pname == "file_close" && !args.is_empty() {
            if let Some(fe) = args[0].actual
                && let Expr::Name(fsym) = self.hir().expr(fe).kind {
                    self.state.files.close(fsym);
                }
            return StepOutcome::Done;
        }
        if pname == "flush" && !args.is_empty() {
            if let Some(fe) = args[0].actual
                && let Expr::Name(fsym) = self.hir().expr(fe).kind
            {
                self.state.files.flush(fsym);
            }
            return StepOutcome::Done;
        }
        if matches!(pname, "sread" | "string_read") && args.len() >= 3 {
            if let (Some(src_e), Some(dst_e), Some(len_e)) =
                (args[0].actual, args[1].actual, args[2].actual)
                && let Expr::Name(src_sym) = self.hir().expr(src_e).kind
            {
                let (heap_id, cur) = match locals.get(&src_sym) {
                    Some(SimVal::Line(s)) | Some(SimVal::Str(s)) => (None, s.clone()),
                    Some(SimVal::Access(id)) => {
                        let s = match self.state.heap.get(*id) {
                            Some(SimVal::Str(s) | SimVal::Line(s)) => s.clone(),
                            _ => String::new(),
                        };
                        (Some(*id), s)
                    }
                    _ => (None, String::new()),
                };
                let existing = match self.hir().expr(dst_e).kind {
                    Expr::Name(dsym) => match locals.get(&dsym) {
                        Some(SimVal::Str(s)) => s.clone(),
                        _ => String::new(),
                    },
                    _ => String::new(),
                };
                let max_chars = existing.chars().count();
                let trimmed = cur.trim_start_matches([' ', '\t', '\u{a0}']);
                let mut token = String::new();
                let mut consumed = 0usize;
                for (bidx, ch) in trimmed.char_indices() {
                    if token.chars().count() >= max_chars
                        || matches!(ch, ' ' | '\t' | '\u{a0}')
                    {
                        break;
                    }
                    token.push(ch);
                    consumed = bidx + ch.len_utf8();
                }
                let read_len = token.chars().count();
                let mut out_str = token;
                for ch in existing.chars().skip(read_len) {
                    out_str.push(ch);
                }
                let rest_str = trimmed[consumed..].to_owned();
                if let Some(id) = heap_id {
                    if let Some(slot) = self.state.heap.get_mut(id) {
                        *slot = SimVal::Str(rest_str);
                    }
                } else {
                    locals.insert(src_sym, SimVal::Line(rest_str));
                }
                self.assign_var(dst_e, SimVal::Str(out_str), locals);
                self.assign_var(len_e, SimVal::Int(read_len as i64), locals);
            }
            return StepOutcome::Done;
        }
        if pname == "readline" && args.len() >= 2 {
            if let (Some(fe), Some(le)) = (args[0].actual, args[1].actual)
                && let Expr::Name(fsym) = self.hir().expr(fe).kind {
                    let line = self.state.files.readline(fsym).unwrap_or_default();
                    self.assign_var(le, SimVal::Line(line), locals);
                }
            return StepOutcome::Done;
        }
        if matches!(pname, "read" | "hread" | "bread" | "oread") && args.len() >= 2
            && self.textio_read_first_arg_is_line_or_file(args, locals)
        {
            if let (Some(src_e), Some(dst_e)) = (args[0].actual, args[1].actual)
                && let Expr::Name(src_sym) = self.hir().expr(src_e).kind {
                    // Check VHDL typed/binary `read(file_handle, var[, length])` first
                    if self.state.files.files.contains_key(&src_sym) {
                        if let Some(tv) = self.state.files.read_typed(src_sym) {
                            if let Some(len_e) = args.get(2).and_then(|a| a.actual) {
                                let tlen = match &tv {
                                    SimVal::Array { elems, .. } => elems.len(),
                                    SimVal::LogicVec { bits, .. } => bits.len(),
                                    SimVal::Str(s) => s.chars().count(),
                                    _ => 1,
                                };
                                self.assign_var(len_e, SimVal::Int(tlen as i64), locals);
                            }
                            self.assign_var(dst_e, tv, locals);
                            return StepOutcome::Done;
                        }
                        let dst_existing = match self.hir().expr(dst_e).kind {
                            Expr::Name(dsym) => locals.get(&dsym).cloned(),
                            _ => None,
                        };
                        if let Some(SimVal::Str(existing)) = &dst_existing
                            && (args.len() >= 3 || existing.chars().count() > 1)
                        {
                            let want = existing.chars().count();
                            let mut out = String::with_capacity(want);
                            let mut rcnt = 0usize;
                            while rcnt < want {
                                let Some(b) = self.state.files.read_byte(src_sym) else {
                                    break;
                                };
                                out.push(b as char);
                                rcnt += 1;
                            }
                            for ch in existing.chars().skip(rcnt) {
                                out.push(ch);
                            }
                            self.assign_var(dst_e, SimVal::Str(out), locals);
                            if let Some(len_e) = args.get(2).and_then(|a| a.actual) {
                                self.assign_var(len_e, SimVal::Int(rcnt as i64), locals);
                            }
                            return StepOutcome::Done;
                        }
                        if let Some(b) = self.state.files.read_byte(src_sym) {
                            let val = if matches!(dst_existing, Some(SimVal::Int(_))) {
                                SimVal::Int(b as i64)
                            } else {
                                SimVal::Str((b as char).to_string())
                            };
                            self.assign_var(dst_e, val, locals);
                        }
                        return StepOutcome::Done;
                    }
                    // Otherwise textio `read(line, var[, good])`
                    let (heap_id, cur) = match locals.get(&src_sym) {
                        Some(SimVal::Line(s)) | Some(SimVal::Str(s)) => (None, s.clone()),
                        Some(SimVal::Access(id)) => {
                            let s = match self.state.heap.get(*id) {
                                Some(SimVal::Str(s) | SimVal::Line(s)) => s.clone(),
                                _ => String::new(),
                            };
                            (Some(*id), s)
                        }
                        _ => (None, String::new()),
                    };
                    let (target_vec_len, target_vec_signed): (Option<usize>, bool) =
                        match self.hir().expr(dst_e).kind {
                            Expr::Name(dsym) => match locals.get(&dsym) {
                                Some(SimVal::LogicVec { bits, signed, .. }) => {
                                    (Some(bits.len()), *signed)
                                }
                                _ => (None, false),
                            },
                            _ => (None, false),
                        };
                    let is_vec_bin_read = pname == "bread"
                        || (pname == "read" && target_vec_len.is_some());
                    let mut ok = true;
                    let (parsed_val, rest_str): (SimVal, String) = if is_vec_bin_read
                        || pname == "hread"
                        || pname == "oread"
                    {
                        let bpd: usize = match pname {
                            "hread" => 4,
                            "oread" => 3,
                            _ => 1,
                        };
                        let trimmed = cur.trim_start();
                        let want_bits = target_vec_len.unwrap_or_else(|| {
                            let end = trimmed.find(char::is_whitespace).unwrap_or(trimmed.len());
                            trimmed[..end].chars().filter(|&c| c != '_').count() * bpd
                        });
                        if want_bits == 0 {
                            (SimVal::logic_vec(SmallBits::new(), false), cur.clone())
                        } else {
                            let need_digits = want_bits.div_ceil(bpd);
                            let mut raw_bits = SmallBits::new();
                            let mut digits_read = 0usize;
                            let mut prev_us = true; // disallow leading '_'
                            let mut consumed = 0usize;
                            for (byte_idx, ch) in trimmed.char_indices() {
                                if digits_read == need_digits {
                                    break;
                                }
                                if ch == '_' {
                                    if prev_us {
                                        ok = false;
                                        break;
                                    }
                                    prev_us = true;
                                    consumed = byte_idx + ch.len_utf8();
                                    continue;
                                }
                                prev_us = false;
                                let push_ok = match bpd {
                                    1 => {
                                        if let Some(l) = Logic9::from_char(ch) {
                                            raw_bits.push(l);
                                            true
                                        } else {
                                            false
                                        }
                                    }
                                    3 => {
                                        if let Some(d) = ch.to_digit(8) {
                                            for sh in (0..3).rev() {
                                                raw_bits.push(if ((d >> sh) & 1) != 0 {
                                                    Logic9::One
                                                } else {
                                                    Logic9::Zero
                                                });
                                            }
                                            true
                                        } else if matches!(ch, 'Z' | 'z' | 'X' | 'x' | 'U' | 'u' | 'W' | 'w' | '-') {
                                            let fill = match ch.to_ascii_uppercase() {
                                                'Z' => Logic9::Z,
                                                'U' => Logic9::U,
                                                'W' => Logic9::W,
                                                '-' => Logic9::Dash,
                                                _ => Logic9::X,
                                            };
                                            for _ in 0..3 {
                                                raw_bits.push(fill);
                                            }
                                            true
                                        } else {
                                            false
                                        }
                                    }
                                    _ => {
                                        if let Some(d) = ch.to_digit(16) {
                                            for sh in (0..4).rev() {
                                                raw_bits.push(if ((d >> sh) & 1) != 0 {
                                                    Logic9::One
                                                } else {
                                                    Logic9::Zero
                                                });
                                            }
                                            true
                                        } else if matches!(ch, 'Z' | 'z' | 'X' | 'x' | 'U' | 'u' | 'W' | 'w' | '-') {
                                            let fill = match ch.to_ascii_uppercase() {
                                                'Z' => Logic9::Z,
                                                'U' => Logic9::U,
                                                'W' => Logic9::W,
                                                '-' => Logic9::Dash,
                                                _ => Logic9::X,
                                            };
                                            for _ in 0..4 {
                                                raw_bits.push(fill);
                                            }
                                            true
                                        } else {
                                            false
                                        }
                                    }
                                };
                                if !push_ok {
                                    ok = false;
                                    break;
                                }
                                digits_read += 1;
                                consumed = byte_idx + ch.len_utf8();
                            }
                            if ok && digits_read < need_digits {
                                ok = false;
                            }
                            if ok && raw_bits.len() > want_bits {
                                let drop_n = raw_bits.len() - want_bits;
                                let lead = raw_bits[0];
                                // IEEE 1076-2008 §16.4 / 1076.3:
                                // - For signed targets, dropped leading bits must match the result's sign bit `raw_bits[drop_n]` (or all same meta).
                                // - For unsigned/slv targets, dropped leading bits must be '0' (or all same meta).
                                let valid_pad = if target_vec_signed {
                                    let sign_b = raw_bits[drop_n];
                                    raw_bits[..drop_n].iter().all(|&b| b == sign_b)
                                } else {
                                    raw_bits[..drop_n]
                                        .iter()
                                        .all(|&b| b == Logic9::Zero || (b == lead && b.is_x()))
                                };
                                if !valid_pad {
                                    ok = false;
                                }
                                if ok {
                                    let mut sliced = SmallBits::new();
                                    for &b in &raw_bits[drop_n..] {
                                        sliced.push(b);
                                    }
                                    raw_bits = sliced;
                                }
                            }
                            let rem = if ok {
                                trimmed[consumed..].to_owned()
                            } else {
                                cur.clone()
                            };
                            (SimVal::logic_vec(raw_bits, false), rem)
                        }
                    } else {
                        let trimmed = cur.trim_start();
                        let split = trimmed
                            .find(char::is_whitespace)
                            .unwrap_or(trimmed.len());
                        let (tok, rest) = trimmed.split_at(split);
                        ok = !tok.is_empty();
                        let v = if let Ok(n) = tok.parse::<i64>() {
                            SimVal::Int(n)
                        } else if tok.eq_ignore_ascii_case("true") {
                            SimVal::Bool(true)
                        } else if tok.eq_ignore_ascii_case("false") {
                            SimVal::Bool(false)
                        } else {
                            SimVal::Str(tok.to_owned())
                        };
                        (v, rest.trim_start().to_owned())
                    };
                    if let Some(id) = heap_id {
                        if let Some(slot) = self.state.heap.get_mut(id) {
                            *slot = SimVal::Str(rest_str);
                        }
                    } else {
                        locals.insert(src_sym, SimVal::Line(rest_str));
                    }
                    if ok {
                        self.assign_var(dst_e, parsed_val, locals);
                    } else if let Some(n) = target_vec_len {
                        let fill = if self.file_imports_numeric_bit(self.file_idx) {
                            Logic9::Zero
                        } else {
                            Logic9::U
                        };
                        self.assign_var(
                            dst_e,
                            SimVal::logic_vec(SmallBits::filled(fill, n), target_vec_signed),
                            locals,
                        );
                    }
                    if let Some(ge) = args.get(2).and_then(|a| a.actual) {
                        self.assign_var(ge, SimVal::Bool(ok), locals);
                    }
                }
            return StepOutcome::Done;
        }

        // Special handling for `std.textio.write` / `hwrite` / `owrite` / `bwrite` / `swrite` & `writeline`
        if matches!(
            pname,
            "write" | "hwrite" | "owrite" | "bwrite" | "swrite"
        ) && args.len() >= 2
        {
            let resolve_arg = |pos: usize, formal_name: &str| -> Option<ExprId> {
                for a in args {
                    if let Some(f) = a.formal
                        && let Expr::Name(fs) = self.hir().expr(f).kind
                            && self
                                .design
                                .interner
                                .resolve(fs)
                                .eq_ignore_ascii_case(formal_name)
                            {
                                return a.actual;
                            }
                }
                args.get(pos)
                    .filter(|a| a.formal.is_none())
                    .and_then(|a| a.actual)
            };
            let dst_opt = resolve_arg(0, "l");
            let val_opt = resolve_arg(1, "value");
            let just_opt = resolve_arg(2, "justified");
            let field_opt = resolve_arg(3, "field");
            let digits_opt = resolve_arg(4, "digits");
            let unit_opt = resolve_arg(4, "unit");

            if let (Some(dst_e), Some(val_e)) = (dst_opt, val_opt) {
                let raw_val = self.eval_expr(val_e, locals);
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                let just_val = just_opt.map(|e| self.eval_expr(e, locals));
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                let field_val = field_opt.map(|e| self.eval_expr(e, locals));
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                let digits_val = if matches!(raw_val, SimVal::Real(_)) {
                    digits_opt.map(|e| self.eval_expr(e, locals))
                } else {
                    None
                };
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
                let unit_val = if matches!(raw_val, SimVal::TimeFs(_)) {
                    unit_opt.map(|e| self.eval_expr(e, locals))
                } else {
                    None
                };
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }

                let format_grouped_bits = |bits: &[Logic9], group_w: usize| -> String {
                    if bits.is_empty() {
                        return String::new();
                    }
                    let rem = bits.len() % group_w;
                    let pad = if rem == 0 { 0 } else { group_w - rem };
                    let total = pad + bits.len();
                    let mut padded = Vec::with_capacity(total);
                    padded.resize(pad, Logic9::Zero);
                    padded.extend_from_slice(bits);
                    let mut out = String::with_capacity(total / group_w);
                    for chunk in padded.chunks_exact(group_w) {
                        if chunk.iter().all(|&b| b == Logic9::Z) {
                            out.push('Z');
                        } else if chunk.iter().any(|&b| {
                            !matches!(b, Logic9::Zero | Logic9::One | Logic9::L | Logic9::H)
                        }) {
                            out.push('X');
                        } else {
                            let mut nib = 0u8;
                            for &b in chunk {
                                nib = (nib << 1)
                                    | u8::from(matches!(b, Logic9::One | Logic9::H));
                            }
                            out.push(b"0123456789ABCDEF"[nib as usize] as char);
                        }
                    }
                    out
                };

                let mut val_str = match pname {
                    "hwrite" | "owrite" => {
                        let group_w = if pname == "hwrite" { 4 } else { 3 };
                        match &raw_val {
                            SimVal::LogicVec { bits, .. } => format_grouped_bits(bits, group_w),
                            SimVal::Logic(l) => format_grouped_bits(&[*l], group_w),
                            SimVal::Str(s) => {
                                if let Some(bits) =
                                    s.chars().map(Logic9::from_char).collect::<Option<Vec<_>>>()
                                {
                                    format_grouped_bits(&bits, group_w)
                                } else if pname == "hwrite" {
                                    format!("{:X}", raw_val.to_int().unwrap_or(0))
                                } else {
                                    format!("{:o}", raw_val.to_int().unwrap_or(0))
                                }
                            }
                            other => {
                                let n = other.to_int().unwrap_or(0) as u64;
                                if pname == "hwrite" {
                                    format!("{n:X}")
                                } else {
                                    format!("{n:o}")
                                }
                            }
                        }
                    }
                    "write" => match &raw_val {
                        SimVal::Bool(b) => self.textio_write_boolean(*b),
                        SimVal::Real(r) => {
                            let prec = digits_val.and_then(|v| v.to_int()).unwrap_or(0);
                            if prec > 0 {
                                format!("{r:.prec$}", prec = prec as usize)
                            } else {
                                raw_val.to_bit_string()
                            }
                        }
                        SimVal::TimeFs(fs) => {
                            let unit_fs = match unit_val {
                                Some(SimVal::TimeFs(u)) if u > 0 => u,
                                _ => 1_000_000, // IEEE 1076-2008 §16.4 default: UNIT : in TIME := ns
                            };
                            format_time_in_unit(*fs, unit_fs)
                        }
                        _ => raw_val.to_bit_string(),
                    },
                    _ => raw_val.to_bit_string(),
                };

                let align_left = match just_val {
                    Some(SimVal::Enum(idx, ref name)) => {
                        idx == 1 || name.eq_ignore_ascii_case("left")
                    }
                    Some(SimVal::Str(ref s)) => s.eq_ignore_ascii_case("left"),
                    Some(SimVal::Int(n)) => n == 1,
                    _ => false,
                };
                let field_w = field_val.and_then(|v| v.to_int()).unwrap_or(0);
                if field_w > 0 {
                    let fw = field_w as usize;
                    let clen = val_str.chars().count();
                    if fw > clen {
                        let pad = " ".repeat(fw - clen);
                        val_str = if align_left {
                            format!("{val_str}{pad}")
                        } else {
                            format!("{pad}{val_str}")
                        };
                    }
                }

                if let Expr::Name(dst_sym) = self.hir().expr(dst_e).kind {
                    if self.design.interner.resolve(dst_sym) == "output" {
                        for part in val_str.split('\n') {
                            if !part.is_empty() {
                                self.emit_line(part.to_owned());
                            }
                        }
                        return StepOutcome::Done;
                    }
                    if self.state.files.files.contains_key(&dst_sym) {
                        match &raw_val {
                            SimVal::Str(s) => {
                                let raw_b: Vec<u8> = s.chars().map(|c| c as u8).collect();
                                self.state.files.write_bytes(dst_sym, &raw_b);
                            }
                            SimVal::Logic(l) => {
                                self.state.files.write_bytes(dst_sym, &[l.to_char() as u8]);
                            }
                            _ => {
                                self.state.files.write_typed(dst_sym, raw_val);
                            }
                        }
                        return StepOutcome::Done;
                    }
                    if let Some(SimVal::Line(s)) = locals.get_mut(&dst_sym) {
                        s.push_str(&val_str);
                    } else if let Some(SimVal::Str(s)) = locals.get_mut(&dst_sym) {
                        let mut owned = std::mem::take(s);
                        owned.push_str(&val_str);
                        locals.insert(dst_sym, SimVal::Line(owned));
                    } else {
                        locals.insert(dst_sym, SimVal::Line(val_str));
                    }
                }
            }
            return StepOutcome::Done;
        }
        if matches!(pname, "writeline" | "tee") && args.len() >= 2 {
            if let (Some(file_e), Some(line_e)) = (args[0].actual, args[1].actual)
                && let Expr::Name(lsym) = self.hir().expr(line_e).kind {
                    let s = match locals.get(&lsym) {
                        Some(SimVal::Line(s)) | Some(SimVal::Str(s)) => s.clone(),
                        _ => String::new(),
                    };
                    if let Expr::Name(fsym) = self.hir().expr(file_e).kind {
                        if self.state.files.files.contains_key(&fsym) {
                            self.state.files.writeline(fsym, &s);
                            if pname == "tee" {
                                self.emit_line(s);
                            }
                        } else {
                            self.emit_line(s);
                        }
                    } else {
                        self.emit_line(s);
                    }
                    locals.insert(lsym, SimVal::Line(String::new()));
                }
            return StepOutcome::Done;
        }

        // Zero-copy fast path for non-builtin user/package procedures with large `Str`/`Array`
        // positional arguments (e.g. `p_put_img(buf.all, pos, v)` and `p_span_int(bdy, a, b, ...)`):
        // moves the large buffer out of `locals`/`heap` into the callee's `sub_locals` and moves it
        // directly back on return, eliminating O(N²) multi-GB copies in tight loops!
        let is_builtin_proc = matches!(
            pname,
            "stop"
                | "finish"
                | "p_require"
                | "p_wait_eq"
                | "p_expect_push"
                | "p_expect_next"
                | "p_expect_done"
                | "p_dump_tree"
                | "uniform"
        ) || pname.starts_with("tbf_");
        if !is_builtin_proc
            && !args.is_empty()
            && self.active_prot_type.is_none()
            && args.iter().all(|a| a.formal.is_none() && a.actual.is_some())
            && !self.nested_decls.iter().any(|(_, ds, f)| {
                (*f & NESTED_HAS_SUB) != 0
                    && ds.iter().any(|d| {
                        matches!(d, Decl::Subprogram { name, body: Some(_), .. } if *name == sym)
                    })
            })
        {
            enum BorrowSrc {
                Local(Symbol, Option<(i64, Dir, i64)>),
                Heap(u32, Option<(i64, Dir, i64)>),
            }
            // Check if any arg is a borrowable large `Str`/`Array` and verify root-symbol uniqueness.
            let mut root_syms: [Option<Symbol>; 8] = [None; 8];
            let can_track = args.len() <= 8;
            let mut has_large_candidate = false;
            if can_track {
                for (i, a) in args.iter().enumerate() {
                    if let Some(ae) = a.actual {
                        let rsym = match self.hir().expr(ae).kind {
                            Expr::Name(s) => {
                                if locals.get(&s).is_some_and(|v| match v {
                                    SimVal::Str(st) => st.len() > 64,
                                    SimVal::Array { elems, .. } => elems.len() > 8,
                                    _ => false,
                                }) {
                                    has_large_candidate = true;
                                }
                                Some(s)
                            }
                            Expr::Selected { prefix, field } => {
                                if let Expr::Name(s) = self.hir().expr(prefix).kind {
                                    if self.design.interner.resolve(field).eq_ignore_ascii_case("all")
                                        && let Some(&SimVal::Access(aid)) = locals.get(&s)
                                        && self.state.heap.get(aid).is_some_and(|v| match v {
                                            SimVal::Str(st) => st.len() > 64,
                                            SimVal::Array { elems, .. } => elems.len() > 8,
                                            _ => false,
                                        })
                                    {
                                        has_large_candidate = true;
                                    }
                                    Some(s)
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        root_syms[i] = rsym;
                    }
                }
            }
            if has_large_candidate {
                let mut vals = Vec::with_capacity(args.len());
                let mut borrows: Vec<(usize, BorrowSrc)> = Vec::new();
                let mut eval_failed = false;
                for (i, a) in args.iter().enumerate() {
                    let ae = a.actual.unwrap();
                    let unique = root_syms[i].is_some_and(|rs| {
                        root_syms[..args.len()]
                            .iter()
                            .filter(|&&o| o == Some(rs))
                            .count()
                            == 1
                    });
                    let mut borrowed = false;
                    if unique {
                        match self.hir().expr(ae).kind {
                            Expr::Name(s) => {
                                if let Some(slot) = locals.get_mut(&s) {
                                    let big = match slot {
                                        SimVal::Str(st) => st.len() > 64,
                                        SimVal::Array { elems, .. } => elems.len() > 8,
                                        _ => false,
                                    };
                                    if big {
                                        let ob = match slot {
                                            SimVal::Array { left, dir, right, .. } => {
                                                Some((*left, *dir, *right))
                                            }
                                            _ => None,
                                        };
                                        let moved = std::mem::replace(slot, SimVal::Null);
                                        vals.push(moved);
                                        borrows.push((i, BorrowSrc::Local(s, ob)));
                                        borrowed = true;
                                    }
                                }
                            }
                            Expr::Selected { prefix, field }
                                if self.design.interner.resolve(field).eq_ignore_ascii_case("all") =>
                            {
                                if let Expr::Name(s) = self.hir().expr(prefix).kind
                                    && let Some(&SimVal::Access(aid)) = locals.get(&s)
                                    && let Some(cell) = self.state.heap.get_mut(aid)
                                {
                                    let big = match cell {
                                        SimVal::Str(st) => st.len() > 64,
                                        SimVal::Array { elems, .. } => elems.len() > 8,
                                        _ => false,
                                    };
                                    if big {
                                        let ob = match cell {
                                            SimVal::Array { left, dir, right, .. } => {
                                                Some((*left, *dir, *right))
                                            }
                                            _ => None,
                                        };
                                        let moved = std::mem::replace(cell, SimVal::Null);
                                        vals.push(moved);
                                        borrows.push((i, BorrowSrc::Heap(aid, ob)));
                                        borrowed = true;
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    if !borrowed {
                        vals.push(self.eval_expr(ae, locals));
                        if self.state.stopped {
                            eval_failed = true;
                            break;
                        }
                    }
                }
                let restore_from_vals = |borrows: &[(usize, BorrowSrc)],
                                         vals: &mut [SimVal],
                                         locals: &mut HashMap<Symbol, SimVal>,
                                         heap: &mut crate::heap::AccessHeap| {
                    for (idx, src) in borrows {
                        let v = std::mem::replace(&mut vals[*idx], SimVal::Null);
                        match *src {
                            BorrowSrc::Local(s, _) => {
                                locals.insert(s, v);
                            }
                            BorrowSrc::Heap(aid, _) => {
                                if let Some(cell) = heap.get_mut(aid) {
                                    *cell = v;
                                }
                            }
                        }
                    }
                };
                if eval_failed {
                    restore_from_vals(&borrows, &mut vals, locals, &mut self.state.heap);
                    return StepOutcome::Stopped;
                }
                if let Some(sub) = self.resolve_subprogram_overload(
                    sym,
                    SubprogKind::Procedure,
                    &vals,
                    args,
                    locals,
                ) {
                    let simple_decls = !sub.decls.iter().any(|d| {
                        matches!(
                            d,
                            Decl::Subprogram { body: Some(_), .. }
                                | Decl::Type { .. }
                                | Decl::Subtype { .. }
                                | Decl::Alias { .. }
                        )
                    }) && !self.state.has_subprog_sig_alias
                        && self.design.pkg_inst_map.is_empty();
                    if !sub.is_nested && simple_decls {
                        let max_call_depth = self.state.max_call_depth;
                        if self.state.call_depth >= max_call_depth {
                            restore_from_vals(&borrows, &mut vals, locals, &mut self.state.heap);
                            self.state.report_runtime_error(format!(
                                "subprogram recursion depth limit ({max_call_depth}) exceeded"
                            ));
                            return StepOutcome::Done;
                        }
                        self.state.call_depth += 1;
                        let eff_qpkg =
                            qual_pkg_sym.or_else(|| self.infer_active_pkg_inst(sub.file_idx, sym));
                        let mut sub_locals = self.state.locals_pool.take();
                        let mut out_writes: Vec<(Symbol, ExprId, Option<usize>)> = Vec::new();
                        let mut borrow_bound: [Option<(Symbol, bool)>; 8] = [None; 8];
                        let mut val_idx = 0usize;
                        for p in &sub.params {
                            for &pn in &p.names {
                                if val_idx < vals.len() {
                                    let cur_i = val_idx;
                                    let actual_expr = args.get(cur_i).and_then(|a| a.actual);
                                    val_idx += 1;
                                    if p.class == ObjectClass::Signal
                                        && let Some(ae) = actual_expr
                                        && let Some(live) = self.bind_live_signal_actual(ae, locals)
                                    {
                                        sub_locals.insert(pn, live);
                                        continue;
                                    }
                                    let taken = std::mem::replace(&mut vals[cur_i], SimVal::Null);
                                    let raw_val = if taken == SimVal::Null
                                        && matches!(p.mode, Some(PortMode::Out))
                                    {
                                        self.materialize_typed_var(
                                            sub.file_idx,
                                            &p.subtype,
                                            None,
                                            &mut sub_locals,
                                        )
                                    } else {
                                        taken
                                    };
                                    let norm = self.normalize_param_val(
                                        sub.file_idx,
                                        &p.subtype,
                                        raw_val,
                                        &mut sub_locals,
                                    );
                                    sub_locals.insert(pn, norm);
                                    let is_out = matches!(p.mode, Some(PortMode::Out | PortMode::InOut));
                                    let borrow_pos = borrows.iter().position(|(bi, _)| *bi == cur_i);
                                    if let Some(bp) = borrow_pos {
                                        borrow_bound[bp] = Some((pn, is_out));
                                    }
                                    if is_out && let Some(ae) = actual_expr {
                                        out_writes.push((pn, ae, borrow_pos));
                                    }
                                } else {
                                    let def_val = p
                                        .default
                                        .map(|de| {
                                            self.eval_expr_in(sub.file_idx, de, &mut sub_locals, 0)
                                        })
                                        .unwrap_or_else(|| {
                                            self.materialize_typed_var(
                                                sub.file_idx,
                                                &p.subtype,
                                                None,
                                                &mut sub_locals,
                                            )
                                        });
                                    let norm = self.normalize_param_val(
                                        sub.file_idx,
                                        &p.subtype,
                                        def_val,
                                        &mut sub_locals,
                                    );
                                    sub_locals.insert(pn, norm);
                                }
                            }
                        }
                        if let Some(psym) = eff_qpkg {
                            self.inject_pkg_inst_bindings(psym, &mut sub_locals);
                        }
                        let saved_file = self.file_idx;
                        self.file_idx = sub.file_idx;
                        let saved_sr = self.init_sub_decls(sub.file_idx, &sub.decls, &mut sub_locals, None);
                        let res = self.exec_seq_blocking(&sub.body, &mut sub_locals);
                        self.leave_sub_frame(saved_sr);
                        self.file_idx = saved_file;
                        // Move all borrowed parameters (`in`, `inout`, `out`) back with zero copying!
                        for (bp, (orig_idx, src)) in borrows.iter().enumerate() {
                            let val_back = if let Some((pn, is_out)) = borrow_bound[bp] {
                                let mut v = sub_locals.remove(&pn).unwrap_or(SimVal::Null);
                                if !is_out
                                    && let Some((ol, od, or)) = match *src {
                                        BorrowSrc::Local(_, ob) | BorrowSrc::Heap(_, ob) => ob,
                                    }
                                    && let SimVal::Array {
                                        ref mut left,
                                        ref mut dir,
                                        ref mut right,
                                        ..
                                    } = v
                                {
                                    *left = ol;
                                    *dir = od;
                                    *right = or;
                                }
                                v
                            } else {
                                std::mem::replace(&mut vals[*orig_idx], SimVal::Null)
                            };
                            match *src {
                                BorrowSrc::Local(s, _) => {
                                    locals.insert(s, val_back);
                                }
                                BorrowSrc::Heap(aid, _) => {
                                    if let Some(cell) = self.state.heap.get_mut(aid) {
                                        *cell = val_back;
                                    }
                                }
                            }
                        }
                        // Write back non-borrowed `out`/`inout` parameters.
                        for (psym, actual_expr, borrow_pos) in out_writes {
                            if borrow_pos.is_none()
                                && let Some(val) = sub_locals.remove(&psym)
                            {
                                self.assign_var(actual_expr, val, locals);
                            }
                        }
                        self.state.locals_pool.put(sub_locals);
                        self.state.call_depth = self.state.call_depth.saturating_sub(1);
                        if self.state.stopped {
                            self.push_call_frame(&sub.body);
                        }
                        return match res {
                            StepOutcome::Return(_) => StepOutcome::Done,
                            other => other,
                        };
                    }
                }
                // Fallback if nested or unresolved: restore borrowed slots and fall through normally!
                restore_from_vals(&borrows, &mut vals, locals, &mut self.state.heap);
            }
        }

        // Evaluate arguments
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            if let Some(ae) = a.actual {
                vals.push(self.eval_expr(ae, locals));
                if self.state.stopped {
                    return StepOutcome::Stopped;
                }
            }
        }

        match pname {
            "stop" | "finish" => {
                let code = vals.first().and_then(|v| v.to_int()).unwrap_or(0) as i32;
                self.state.stopped = true;
                self.state.exit_code = code;
                self.state.stop_reason = if code == 0 && self.state.errors == 0 {
                    crate::state::StopReason::Finished
                } else {
                    crate::state::StopReason::Fatal
                };
                StepOutcome::Stopped
            }
            // --- Native `library probe` (`probe_pkg`) procedures ---
            "p_require" => {
                if let Some(p) = vals.first().map(|v| v.to_bit_string())
                    && self.resolve_probe_path(&p).is_none() {
                        self.state.errors += 1;
                        self.emit_line(format!("** Error: probe p_require: path not found: {p}"));
                    }
                StepOutcome::Done
            }
            "p_force" if vals.len() >= 2 => {
                let path = vals[0].to_bit_string();
                if let Some(sid) = self.resolve_probe_path(&path) {
                    self.apply_force(sid, &vals[1], None);
                } else {
                    self.state.errors += 1;
                    self.emit_line(format!("** Error: probe p_force: path not found: {path}"));
                }
                StepOutcome::Done
            }
            "p_force_for" if vals.len() >= 3 => {
                let path = vals[0].to_bit_string();
                let dur = match vals[2] {
                    SimVal::TimeFs(t) => t.max(0) as u64,
                    _ => 0,
                };
                if let Some(sid) = self.resolve_probe_path(&path) {
                    let rel_at = self.state.now_fs.saturating_add(dur);
                    self.apply_force(sid, &vals[1], Some(rel_at));
                    self.state
                        .schedule_event(rel_at, EventKind::ForceRelease { sig: sid });
                }
                StepOutcome::Done
            }
            "p_deposit" if vals.len() >= 2 => {
                let path = vals[0].to_bit_string();
                if let Some(sid) = self.resolve_probe_path(&path) {
                    let sig = self.design.signal(sid);
                    let bytes = encode_signal(sig, &vals[1]);
                    self.state.push_delta(sid, bytes, true);
                } else {
                    self.state.errors += 1;
                    self.emit_line(format!("** Error: probe p_deposit: path not found: {path}"));
                }
                StepOutcome::Done
            }
            "p_release" => {
                if let Some(path) = vals.first().map(|v| v.to_bit_string())
                    && let Some(sid) = self.resolve_probe_path(&path) {
                        self.state.release_force(sid);
                    }
                StepOutcome::Done
            }
            "p_release_all" => {
                self.state.release_all_forces();
                StepOutcome::Done
            }
            "p_set_release_on_fail" => {
                if let Some(v) = vals.first() {
                    self.state.probe.release_on_fail = v.to_bool();
                }
                StepOutcome::Done
            }
            "p_sync" => {
                if allow_suspend {
                    let wake = self.state.now_fs.saturating_add(1_000_000); // 1 ns
                    self.state.procs[self.proc_id.0 as usize].wait = WaitCond::UntilTime(wake);
                    self.state
                        .schedule_event(wake, EventKind::ProcWake { proc: self.proc_id });
                    return StepOutcome::Suspended;
                }
                StepOutcome::Done
            }
            "p_expect_eq" if vals.len() >= 2 => {
                self.state.probe.checks += 1;
                let path = vals[0].to_bit_string();
                let msg = vals.get(2).map(|v| v.to_bit_string()).unwrap_or_default();
                if let Some(sid) = self.resolve_probe_path(&path) {
                    let sig = self.design.signal(sid);
                    let exp_bytes = encode_signal(sig, &vals[1]);
                    let cur_bytes = self.state.sig_bytes(self.design, sid);
                    if cur_bytes != exp_bytes.as_slice() {
                        let actual_s = decode_signal(sig, cur_bytes).to_bit_string();
                        let exp_s = decode_signal(sig, &exp_bytes).to_bit_string();
                        self.state.errors += 1;
                        self.emit_line(format!(
                            "** Error: probe p_expect_eq `{path}` ({msg}): actual={actual_s} expected={exp_s} at {} ns",
                            self.state.now_fs / 1_000_000
                        ));
                        if self.state.probe.release_on_fail {
                            self.state.release_all_forces();
                        }
                    }
                } else {
                    self.state.errors += 1;
                    self.emit_line(format!("** Error: probe p_expect_eq: path not found: {path}"));
                }
                StepOutcome::Done
            }
            "p_wait_until_eq" if vals.len() >= 3 => {
                let path = vals[0].to_bit_string();
                let timeout_fs = match vals[2] {
                    SimVal::TimeFs(t) => t.max(0) as u64,
                    _ => 1_000_000_000,
                };
                let poll_fs = vals
                    .get(3)
                    .and_then(|v| match *v {
                        SimVal::TimeFs(t) => Some(t.max(1) as u64),
                        _ => None,
                    })
                    .unwrap_or(1_000_000);
                if let Some(sid) = self.resolve_probe_path(&path) {
                    let sig = self.design.signal(sid);
                    let exp_bytes = encode_signal(sig, &vals[1]);
                    if self.state.sig_bytes(self.design, sid) == exp_bytes.as_slice() {
                        return StepOutcome::Done;
                    }
                    if allow_suspend {
                        let deadline_fs = self.state.now_fs.saturating_add(timeout_fs);
                        let next_t = self.state.now_fs.saturating_add(poll_fs).min(deadline_fs);
                        self.state.procs[self.proc_id.0 as usize].wait =
                            WaitCond::UntilTime(next_t);
                        self.state
                            .schedule_event(next_t, EventKind::ProcWake { proc: self.proc_id });
                        self.state.procs[self.proc_id.0 as usize]
                            .stack
                            .push(ExecFrame::ProbeWaitEq {
                                sig: sid,
                                expected: exp_bytes,
                                deadline_fs,
                                poll_fs,
                            });
                        return StepOutcome::Suspended;
                    }
                }
                StepOutcome::Done
            }
            "p_expect_push" => {
                if let Some(v) = vals.first() {
                    self.state.probe.expect_fifo.push_back(v.to_bit_string());
                }
                StepOutcome::Done
            }
            "p_expect_next" => {
                self.state.probe.checks += 1;
                let actual = vals.first().map(|v| v.to_bit_string()).unwrap_or_default();
                let msg = vals.get(1).map(|v| v.to_bit_string()).unwrap_or_default();
                match self.state.probe.expect_fifo.pop_front() {
                    Some(exp) if exp == actual => {}
                    Some(exp) => {
                        self.state.errors += 1;
                        self.emit_line(format!(
                            "** Error: probe p_expect_next ({msg}): actual={actual} expected={exp}"
                        ));
                    }
                    None => {
                        self.state.errors += 1;
                        self.emit_line(format!("** Error: probe p_expect_next ({msg}): empty FIFO"));
                    }
                }
                StepOutcome::Done
            }
            "p_expect_done" => {
                if !self.state.probe.expect_fifo.is_empty() {
                    self.state.errors += 1;
                    self.emit_line(format!(
                        "** Error: probe p_expect_done: {} leftover items",
                        self.state.probe.expect_fifo.len()
                    ));
                }
                StepOutcome::Done
            }
            "p_dump_tree" => {
                for sig in &self.design.signals {
                    self.emit_line(sig.path.clone());
                }
                StepOutcome::Done
            }
            // --- Native `tbf_abi_v1` & `tbf_hal_pkg` procedures ---
            "tbf_cov_delta" => {
                let (new_hits, hash) = self.compute_tbf_cov_delta();
                if let Some(ae) = args.first().and_then(|a| a.actual) {
                    self.assign_var(ae, SimVal::Int(new_hits as i64), locals);
                }
                if let Some(ae) = args.get(1).and_then(|a| a.actual) {
                    self.assign_var(ae, SimVal::Int(hash as i64), locals);
                }
                if let Some(ae) = args.get(2).and_then(|a| a.actual) {
                    self.assign_var(ae, SimVal::Int(0), locals);
                }
                StepOutcome::Done
            }
            "tbf_cone_dump" => {
                let sig_path = vals.first().map(SimVal::to_bit_string).unwrap_or_default();
                let max_depth = vals.get(1).and_then(SimVal::to_int).unwrap_or(4).max(1) as usize;
                let (json_out, status) = self.compute_tbf_cone_dump(&sig_path, max_depth);
                if let Some(ae) = args.get(2).and_then(|a| a.actual) {
                    self.assign_var(ae, SimVal::Str(json_out), locals);
                }
                if let Some(ae) = args.get(3).and_then(|a| a.actual) {
                    self.assign_var(ae, SimVal::Int(status as i64), locals);
                }
                StepOutcome::Done
            }
            "tbf_net_write_frame" => {
                if let Some(v) = vals.first() {
                    let frame = simval_to_u8_bytes(v);
                    let now_ns = self.state.now_fs / 1_000_000;
                    self.state.tbf.net_frames.push((now_ns, frame));
                }
                StepOutcome::Done
            }
            "tbf_net_flush_pcap" => {
                let path = vals.first().map(SimVal::to_bit_string).unwrap_or_default();
                let status = if path.is_empty() {
                    -2
                } else {
                    match self.state.check_path_confine(&path, false) {
                        Ok(pb) => match self.state.tbf.write_pcapng(&pb) {
                            Ok(()) => 0,
                            Err(_) => -3,
                        },
                        Err(_) => -3,
                    }
                };
                if let Some(ae) = args.get(1).and_then(|a| a.actual) {
                    self.assign_var(ae, SimVal::Int(status), locals);
                }
                StepOutcome::Done
            }
            "tbf_hal_caps" if args.len() >= 2 => {
                let lo = (crate::tbf::TBF_ABI_CAPS_ALL & 0xFFFF_FFFF) as u32 as i32 as i64;
                let hi = ((crate::tbf::TBF_ABI_CAPS_ALL >> 32) & 0xFFFF_FFFF) as u32 as i32 as i64;
                if let Some(ae) = args[0].actual {
                    self.assign_var(ae, SimVal::Int(lo), locals);
                }
                if let Some(ae) = args[1].actual {
                    self.assign_var(ae, SimVal::Int(hi), locals);
                }
                StepOutcome::Done
            }
            "tbf_hal_wall_ns" if args.len() >= 2 => {
                let ns = crate::tbf::monotonic_wall_ns() as u64;
                let lo = (ns & 0xFFFF_FFFF) as u32 as i32 as i64;
                let hi = ((ns >> 32) & 0xFFFF_FFFF) as u32 as i32 as i64;
                if let Some(ae) = args[0].actual {
                    self.assign_var(ae, SimVal::Int(lo), locals);
                }
                if let Some(ae) = args[1].actual {
                    self.assign_var(ae, SimVal::Int(hi), locals);
                }
                StepOutcome::Done
            }
            "tbf_hal_attach" if args.len() >= 3 => {
                let name = vals[0].to_bit_string();
                let slot = vals[1].to_int().unwrap_or(0) as i32;
                let rc = self.state.tbf.attach(&name, slot);
                let st = if rc >= 0 { 0 } else { -2 };
                if let Some(ae) = args[2].actual {
                    self.assign_var(ae, SimVal::Int(st), locals);
                }
                StepOutcome::Done
            }
            "tbf_hal_write_u8" | "tbf_hal_write_i32" | "tbf_hal_write_f64" if args.len() >= 4 => {
                let slot = vals[0].to_int().unwrap_or(0) as i32;
                let blob_id = vals[1].to_int().unwrap_or(0) as i32;
                let bytes = match pname {
                    "tbf_hal_write_f64" => simval_to_f64_bytes(&vals[2]),
                    "tbf_hal_write_i32" => simval_to_i32_bytes(&vals[2]),
                    _ => simval_to_u8_bytes(&vals[2]),
                };
                let rc = self.state.tbf.write_blob(slot, blob_id, bytes);
                let st = if rc >= 0 { 0 } else { -2 };
                if let Some(ae) = args[3].actual {
                    self.assign_var(ae, SimVal::Int(st), locals);
                }
                StepOutcome::Done
            }
            "tbf_hal_read_u8" | "tbf_hal_read_i32" | "tbf_hal_read_f64" if args.len() >= 5 => {
                let slot = vals[0].to_int().unwrap_or(0) as i32;
                let blob_id = vals[1].to_int().unwrap_or(0) as i32;
                let kind = match pname {
                    "tbf_hal_read_f64" => "tbf_shm_read_f64",
                    "tbf_hal_read_i32" => "tbf_shm_read_i32",
                    _ => "tbf_shm_read_u8",
                };
                let rc = self.tbf_shm_read_into(kind, slot, blob_id, args[2].actual, locals);
                let (n, st) = if rc >= 0 { (rc as i64, 0) } else { (0, -5) };
                if let Some(ae) = args[3].actual {
                    self.assign_var(ae, SimVal::Int(n), locals);
                }
                if let Some(ae) = args[4].actual {
                    self.assign_var(ae, SimVal::Int(st), locals);
                }
                StepOutcome::Done
            }
            "tbf_hal_save_u8" if args.len() >= 3 => {
                let path = vals[0].to_bit_string();
                let bytes = simval_to_u8_bytes(&vals[1]);
                let st = match self.state.check_path_confine(&path, false) {
                    Ok(pb) => {
                        if let Some(parent) = pb.parent()
                            && !parent.as_os_str().is_empty() {
                                let _ = std::fs::create_dir_all(parent);
                            }
                        if std::fs::write(&pb, &bytes).is_ok() {
                            0
                        } else {
                            -3
                        }
                    }
                    Err(_) => -3,
                };
                if let Some(ae) = args[2].actual {
                    self.assign_var(ae, SimVal::Int(st), locals);
                }
                StepOutcome::Done
            }
            "tbf_hal_load_u8" if args.len() >= 4 => {
                let path = vals[0].to_bit_string();
                let (n, st) = match self
                    .state
                    .check_path_confine(&path, true)
                    .and_then(|pb| std::fs::read(&pb).map_err(|e| e.to_string()))
                {
                    Ok(raw) => {
                        let existing = args[1]
                            .actual
                            .map(|te| self.eval_expr(te, locals))
                            .unwrap_or(SimVal::Null);
                        let (cap, left, dir) = match &existing {
                            SimVal::Array { elems, left, dir, .. } => {
                                (if elems.is_empty() { usize::MAX } else { elems.len() }, *left, *dir)
                            }
                            _ => (usize::MAX, 0, Dir::To),
                        };
                        let take = raw.len().min(cap);
                        let elems: Vec<SimVal> = raw[..take].iter().map(|&b| SimVal::Int(b as i64)).collect();
                        let right = if dir == Dir::To {
                            left + elems.len() as i64 - 1
                        } else {
                            left - elems.len() as i64 + 1
                        };
                        if let Some(ae) = args[1].actual {
                            self.assign_var(ae, SimVal::Array { elems, left, dir, right }, locals);
                        }
                        (take as i64, 0)
                    }
                    Err(_) => (0, -3),
                };
                if let Some(ae) = args[2].actual {
                    self.assign_var(ae, SimVal::Int(n), locals);
                }
                if let Some(ae) = args[3].actual {
                    self.assign_var(ae, SimVal::Int(st), locals);
                }
                StepOutcome::Done
            }
            "tbf_hal_free" | "tbf_hal_clear" => {
                // Per `tbf_abi_v1` F1 contract (`tbf_hal_nvc_body.vhd:421`), SHM blobs persist across
                // `tbf_hal_free`/`tbf_hal_clear` (which only clear the portable fallback arena).
                StepOutcome::Done
            }
            "tbf_hal_checkpoint" | "tbf_checkpoint" => {
                let tag = vals.first().map(SimVal::to_bit_string).unwrap_or_default();
                let now = self.state.now_fs;
                self.state.tbf.ckpt_tags.push((tag, now));
                if let Some(ae) = args.get(1).and_then(|a| a.actual) {
                    self.assign_var(ae, SimVal::Int(0), locals);
                }
                StepOutcome::Done
            }
            "uniform" if args.len() >= 3 => {
                // IEEE 1076.2 `ieee.math_real.uniform(inout seed1, inout seed2, out x)` (L'Ecuyer PRNG)
                let mut s1 = vals[0].to_int().unwrap_or(1);
                let mut s2 = vals[1].to_int().unwrap_or(1);
                let k1 = s1 / 53668;
                s1 = 40014 * (s1 - k1 * 53668) - k1 * 12211;
                if s1 < 0 {
                    s1 += 2147483563;
                }
                let k2 = s2 / 52774;
                s2 = 40692 * (s2 - k2 * 52774) - k2 * 3791;
                if s2 < 0 {
                    s2 += 2147483399;
                }
                let mut z = s1 - s2;
                if z < 1 {
                    z += 2147483562;
                }
                let x = (z as f64) * 4.656613e-10;
                if let Some(ae) = args[0].actual {
                    self.assign_var(ae, SimVal::Int(s1), locals);
                }
                if let Some(ae) = args[1].actual {
                    self.assign_var(ae, SimVal::Int(s2), locals);
                }
                if let Some(ae) = args[2].actual {
                    self.assign_var(ae, SimVal::Real(x), locals);
                }
                StepOutcome::Done
            }
            _ => {
                // Private procedure inside active protected body (e.g. `p_free`, `p_grow_rows`, `p_say`)
                if self
                    .call_protected_private_subprog(
                        sym,
                        SubprogKind::Procedure,
                        &vals,
                        args,
                        locals,
                    )
                    .is_some()
                {
                    return if self.state.stopped {
                        StepOutcome::Stopped
                    } else {
                        StepOutcome::Done
                    };
                }
                // Non-waiting user or package procedure called from blocking context
                if let Some(sub) = self
                    .resolve_subprogram_overload(
                        sym,
                        SubprogKind::Procedure,
                        &vals,
                        args,
                        locals,
                    )
                {
                    let effective_sym = match locals.get(&sym) {
                        Some(SimVal::SubprogSigAlias(mapped, _)) => *mapped,
                        _ => sym,
                    };
                    let eff_qpkg = qual_pkg_sym
                        .or_else(|| self.infer_active_pkg_inst(sub.file_idx, effective_sym));
                    let res = self.exec_blocking_subprogram_ex(
                        sub.file_idx,
                        &sub.params,
                        &sub.decls,
                        &sub.body,
                        &vals,
                        args,
                        eff_qpkg,
                        sub.is_nested,
                        None,
                        locals,
                        Some(effective_sym),
                    );
                    return match res {
                        StepOutcome::Return(_) => StepOutcome::Done,
                        other => other,
                    };
                }
                if self.state.strict_runtime {
                    self.state.report_runtime_error(format!(
                        "unresolved procedure call `{pname}`"
                    ));
                }
                StepOutcome::Done
            }
        }
    }

    /// Recursively resolve an arbitrarily nested composite signal LHS expression
    /// (`r.lanes(0).hdr.valid`, `r.rf(2)(3)`, `r.lanes(0).data(11 downto 10)`, `arr2d(i, j).f`)
    /// into `(root_sig, byte_offset, sub_layout, is_logic_slice)`.
    fn resolve_sig_subtarget(

        &mut self,
        expr: ExprId,
        val: &SimVal,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<(SigId, usize, ValueLayout, bool)> {
        match self.hir().expr(expr).kind.clone() {
            Expr::Selected { prefix, field } => {
                if let Expr::Name(psym) = self.hir().expr(prefix).kind
                    && let Some(sid) = self.design.lookup_pkg_signal(self.inst_id, psym, field)
                {
                    return Some((sid, 0, self.design.signal(sid).layout.clone(), false));
                }
                let (sid, base_off, layout, _) = self.resolve_sig_subtarget_base(prefix, locals)?;
                let fname = self.design.interner.resolve(field).to_owned();
                if let ValueLayout::Record { fields } = layout
                    && let Some((_, foff, fl)) =
                        fields.into_iter().find(|(n, _, _)| n.eq_ignore_ascii_case(&fname))
                {
                    return Some((sid, base_off + foff, fl, false));
                }
                None
            }
            Expr::IndexedOrCall { prefix, args } => {
                let (sid, mut off, mut layout, _) = self.resolve_sig_subtarget_base(prefix, locals)?;
                let sig_bytes = self.design.signal(sid).state_bytes;
                for arg in &args {
                    let idx_e = arg.actual?;
                    let idx = self.eval_expr(idx_e, locals).to_int().unwrap_or(0);
                    if self.state.stopped {
                        return None;
                    }
                    let ValueLayout::Array {
                        left,
                        dir,
                        right,
                        elem_bytes,
                        elem,
                        ..
                    } = layout
                    else {
                        return None;
                    };
                    let pos = match dir {
                        Dir::To => idx - left,
                        Dir::Downto => left - idx,
                    };
                    // Use the declared range, not padded `sig_bytes` (null Logic9
                    // signals occupy 1 byte; issue734).
                    let logical_len = match dir {
                        Dir::To => (right - left + 1).max(0) as usize,
                        Dir::Downto => (left - right + 1).max(0) as usize,
                    };
                    let step_off = if pos >= 0 && (pos as usize) < logical_len && elem_bytes > 0 {
                        (pos as usize)
                            .checked_mul(elem_bytes)
                            .and_then(|d| off.checked_add(d))
                            .filter(|&tot| tot + elem_bytes <= sig_bytes)
                    } else {
                        None
                    };
                    match step_off {
                        Some(tot) => {
                            off = tot;
                            layout = *elem;
                        }
                        None => {
                            let null = match dir {
                                Dir::To => right < left,
                                Dir::Downto => right > left,
                            };
                            if self.state.strict_runtime && (sig_bytes > 0 || null) {
                                let top_sym = match self.hir().expr(prefix).kind {
                                    Expr::Name(s) if off == 0 => Some(s),
                                    _ => None,
                                };
                                let msg = self.index_error_msg(self.file_idx, Some(idx_e), top_sym, idx, left, dir, logical_len);
                                self.state.report_runtime_error(msg);
                            }
                            return None;
                        }
                    }
                }
                Some((sid, off, layout, false))
            }
            Expr::Slice { prefix, range } => {
                let (sid, base_off, layout, _) = self.resolve_sig_subtarget_base(prefix, locals)?;
                let sig_bytes = self.design.signal(sid).state_bytes;
                let ValueLayout::Array {
                    left,
                    dir,
                    elem_bytes,
                    elem,
                    ..
                } = layout
                else {
                    return None;
                };
                let (sl, sdir, sr) = self.eval_range_bounds(self.file_idx, &range, locals, 0);
                let n = match sdir {
                    Dir::To => (sr - sl + 1).max(0) as usize,
                    Dir::Downto => (sl - sr + 1).max(0) as usize,
                };
                let start_pos = match dir {
                    Dir::To => sl - left,
                    Dir::Downto => left - sl,
                };
                let slice_bytes = n.saturating_mul(elem_bytes);
                let sub_offset = base_off + (start_pos.max(0) as usize).saturating_mul(elem_bytes);
                if self.state.strict_runtime {
                    if n > 0 && (start_pos < 0 || sub_offset + slice_bytes > sig_bytes) {
                        let oob = if start_pos < 0 { sl } else { sr };
                        let idx_e = match &range {
                            forkline_hir::RangeHir::Bounds { lhs, rhs, .. } => {
                                Some(if start_pos < 0 { *lhs } else { *rhs })
                            }
                            _ => None,
                        };
                        self.state.report_runtime_error(self.sig_index_error_msg(
                            self.file_idx,
                            idx_e,
                            None,
                            sid,
                            oob,
                        ));
                        return None;
                    }
                    if matches!(*elem, ValueLayout::Logic9) {
                        let rhs_len = match val {
                            SimVal::LogicVec { bits, .. } => Some(bits.len()),
                            SimVal::Str(s) => Some(s.len()),
                            _ => None,
                        };
                        if let Some(rl) = rhs_len
                            && rl != n
                        {
                            let spath = self.design.signal(sid).path.clone();
                            self.state.report_runtime_error(crate::state::fmt_length_mismatch(
                                "signal",
                                Some(crate::state::path_leaf(&spath)),
                                rl,
                                n,
                            ));
                            return None;
                        }
                    }
                }
                if slice_bytes > 0 && start_pos >= 0 && sub_offset + slice_bytes <= sig_bytes {
                    return Some((
                        sid,
                        sub_offset,
                        ValueLayout::Array {
                            left: sl,
                            right: sr,
                            dir: sdir,
                            elem_bytes,
                            elem,
                        },
                        true,
                    ));
                }
                None
            }
            _ => None,
        }
    }

    fn resolve_sig_subtarget_base(
        &mut self,
        expr: ExprId,
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> Option<(SigId, usize, ValueLayout, bool)> {
        if let Some(sid) = self.expr_to_sig_in(self.file_idx, expr, locals) {
            return Some((sid, 0, self.design.signal(sid).layout.clone(), false));
        }
        self.resolve_sig_subtarget(expr, &SimVal::Null, locals)
    }

    pub fn apply_sig_assign(
        &mut self,
        target: ExprId,
        waveforms: &[CondWaveform],
        span: forkline_base::Span,
        locals: &mut HashMap<Symbol, SimVal>,
    ) {
        let mut chosen: Option<&CondWaveform> = None;
        for wf in waveforms {
            match wf.cond {
                None => {
                    chosen = Some(wf);
                    break;
                }
                Some(c) => {
                    let ok = self.eval_expr(c, locals).to_bool();
                    if self.state.stopped {
                        return;
                    }
                    if ok {
                        chosen = Some(wf);
                        break;
                    }
                }
            }
        }
        let Some(wf) = chosen else { return };
        let Some(val_e) = wf.value else { return };
        if matches!(self.hir().expr(val_e).kind, Expr::Null)
            || wf
                .extra_elems
                .iter()
                .any(|&(e, _)| matches!(self.hir().expr(e).kind, Expr::Null))
        {
            self.apply_null_transaction(target, wf, locals);
            return;
        }
        let val = self.eval_expr_for_sig_target(target, val_e, locals);
        if self.state.stopped {
            return;
        }
        self.apply_sig_assign_with_val(target, val, wf, span, locals);
    }

    /// Sub-offset signal write, honouring a simple inertial `after` delay (W6-7).
    #[allow(clippy::too_many_arguments)]
    fn apply_resolved_sub_assign(
        &mut self,
        sid: SigId,
        sub_offset: usize,
        sub_layout: ValueLayout,
        is_slice: bool,
        val: &SimVal,
        wf: &CondWaveform,
        locals: &mut HashMap<Symbol, SimVal>,
        span: Span,
    ) {
        let sig = self.design.signal(sid);
        let fsz = sub_layout.byte_size().max(1);
        if sub_offset + fsz > sig.state_bytes {
            return;
        }
        let mut tmp_sig = sig.clone();
        tmp_sig.layout = sub_layout;
        tmp_sig.state_bytes = fsz;
        tmp_sig.scalar_range = None;
        if !is_slice {
            check_simval_for_sig(self.state, &tmp_sig, val);
            if self.state.stopped {
                return;
            }
        }
        let bytes = encode_signal_with_interner(&tmp_sig, val, &self.design.interner);
        let assign = if self.state.provenance.is_none() {
            crate::provenance::NO_ASSIGN
        } else {
            self.design
                .assign_sites
                .iter()
                .find(|s| s.proc == self.proc_id && s.target_sig == sid && s.span == span)
                .or_else(|| {
                    self.design
                        .assign_sites
                        .iter()
                        .find(|s| s.proc == self.proc_id && s.target_sig == sid)
                })
                .map(|s| s.id.0)
                .unwrap_or(crate::provenance::NO_ASSIGN)
        };
        let driver = self.proc_id.0;
        let has_timing = wf.after.is_some()
            || !wf.extra_elems.is_empty()
            || !matches!(wf.delay_mode, DelayMode::Inertial);
        if has_timing {
            let dur = match wf.after {
                Some(ae) => match self.eval_expr(ae, locals) {
                    SimVal::TimeFs(t) => t.max(0) as u64,
                    _ => 0,
                },
                None => 0,
            };
            let at = self.state.now_fs.saturating_add(dur);
            self.state
                .schedule_sub_waveform(sid, driver, sub_offset as u32, at, bytes, assign);
            // Later waveform elements (`x(i) <= '0', '1' after 10 ns`), in time order;
            // each keeps the transactions scheduled before it.
            for &(ve, ae) in &wf.extra_elems {
                let ev = self.eval_expr(ve, locals);
                if self.state.stopped {
                    return;
                }
                let t = match ae.map(|a| self.eval_expr(a, locals)) {
                    Some(SimVal::TimeFs(t)) => t.max(0) as u64,
                    _ => 0,
                };
                let eb = encode_signal_with_interner(&tmp_sig, &ev, &self.design.interner);
                let eat = self.state.now_fs.saturating_add(t);
                self.state
                    .schedule_sub_waveform(sid, driver, sub_offset as u32, eat, eb, assign);
            }
            return;
        }
        self.state
            .cancel_overlapping_sub_waveforms(sid, driver, sub_offset as u32, fsz as u32);
        self.state.push_delta_at_drv(
            sid,
            sub_offset,
            bytes,
            false,
            assign,
            crate::provenance::WriteKind::Normal,
            driver,
        );
    }

    /// Point a signal length error at the failing value: the named record element's value
    /// inside an aggregate (`s <= (x => v(1 to n))`), else the whole waveform value.
    #[cold]
    #[inline(never)]
    pub(crate) fn attach_sig_len_err_span(&mut self, waveforms: &[CondWaveform]) {
        let Some(field) = self.state.len_err_field.take() else { return };
        let Some(val_e) = waveforms.first().and_then(|w| w.value) else { return };
        let mut span = self.hir().expr(val_e).span;
        if !field.is_empty()
            && let Expr::Aggregate(elems) = &self.hir().expr(val_e).kind
        {
            for el in elems {
                if let Some(Choice::Expr(ce)) = el.choices.first()
                    && let Expr::Name(s) = self.hir().expr(*ce).kind
                    && self.design.interner.resolve(s).eq_ignore_ascii_case(&field)
                {
                    span = self.hir().expr(el.value).span;
                }
            }
        }
        self.state.attach_span_to_last_error(span);
    }

    #[cold]
    #[inline(never)]
    fn sig_agg_target_len_error(
        &mut self,
        value_len: usize,
        target_len: usize,
        wf: &CondWaveform,
        span: forkline_base::Span,
    ) {
        let vspan = wf.value.map_or(span, |v| self.hir().expr(v).span);
        self.state.report_runtime_error_at(
            format!("value length {value_len} does not match target length {target_len}"),
            vspan,
        );
    }


    fn apply_sig_assign_with_val(
        &mut self,
        target: ExprId,
        val: SimVal,
        wf: &CondWaveform,
        span: forkline_base::Span,
        locals: &mut HashMap<Symbol, SimVal>,
    ) {
        if let Expr::Aggregate(elems) = self.hir().expr(target).kind.clone() {
            match val {
                SimVal::Record(rfields) => {
                    for (idx, el) in elems.iter().enumerate() {
                        let fval = if let Some(Choice::Expr(ce)) = el.choices.first()
                            && let Expr::Name(csym) = self.hir().expr(*ce).kind
                            && let Some((_, v)) = rfields.iter().find(|(fs, _)| *fs == csym)
                        {
                            Some(v.clone())
                        } else {
                            rfields.get(idx).map(|(_, v)| v.clone())
                        };
                        if let Some(fv) = fval {
                            self.apply_sig_assign_with_val(el.value, fv, wf, span, locals);
                            if self.state.stopped {
                                return;
                            }
                        }
                    }
                }
                SimVal::Array { elems: aelems, .. }
                    if !elems.iter().all(|el| matches!(self.hir().expr(el.value).kind, Expr::Name(_)))
                        || aelems.first().is_some_and(simval_is_composite)
                        || aelems.len() == elems.len() =>
                {
                    if self.state.strict_runtime && aelems.len() != elems.len() {
                        self.state.report_runtime_error(format!(
                            "aggregate target length mismatch: {} targets, {} elements",
                            elems.len(),
                            aelems.len()
                        ));
                        return;
                    }
                    for (el, fv) in elems.iter().zip(aelems) {
                        self.apply_sig_assign_with_val(el.value, fv, wf, span, locals);
                        if self.state.stopped {
                            return;
                        }
                    }
                }
                SimVal::Array { elems: aelems, .. } => {
                    // Named element targets take their own length (1 for a scalar signal).
                    let shapes: Vec<Option<(usize, i64, Dir, i64)>> = elems
                        .iter()
                        .map(|el| {
                            self.expr_to_sig_in(self.file_idx, el.value, locals).and_then(|sid| {
                                match &self.design.signal(sid).layout {
                                    ValueLayout::Array { left, dir, right, .. } => {
                                        let n = match dir {
                                            Dir::To => (right - left + 1).max(0) as usize,
                                            Dir::Downto => (left - right + 1).max(0) as usize,
                                        };
                                        Some((n, *left, *dir, *right))
                                    }
                                    _ => None,
                                }
                            })
                        })
                        .collect();
                    let total: usize = shapes.iter().map(|s| s.map_or(1, |s| s.0)).sum();
                    if total != aelems.len() {
                        self.sig_agg_target_len_error(aelems.len(), total, wf, span);
                        return;
                    }
                    let mut pos = 0usize;
                    for (el, shape) in elems.iter().zip(shapes) {
                        let fv = match shape {
                            None => aelems[pos].clone(),
                            Some((n, left, dir, right)) => SimVal::Array {
                                elems: aelems[pos..pos + n].to_vec(),
                                left,
                                dir,
                                right,
                            },
                        };
                        pos += shape.map_or(1, |s| s.0);
                        self.apply_sig_assign_with_val(el.value, fv, wf, span, locals);
                        if self.state.stopped {
                            return;
                        }
                    }
                }
                SimVal::LogicVec { bits, signed, .. } => {
                    let mut pos = 0usize;
                    for el in &elems {
                        let chunk_w = if let Some(sid) =
                            self.expr_to_sig_in(self.file_idx, el.value, locals)
                        {
                            match &self.design.signal(sid).layout {
                                ValueLayout::Array { left, dir, right, .. } => match dir {
                                    Dir::To => (right - left + 1).max(0) as usize,
                                    Dir::Downto => (left - right + 1).max(0) as usize,
                                },
                                _ => 1,
                            }
                        } else {
                            1
                        };
                        if chunk_w == 1
                            && self
                                .expr_to_sig_in(self.file_idx, el.value, locals)
                                .is_some_and(|sid| {
                                    !matches!(
                                        self.design.signal(sid).layout,
                                        ValueLayout::Array { .. }
                                    )
                                })
                        {
                            let b = bits.get(pos).copied().unwrap_or(Logic9::U);
                            pos += 1;
                            self.apply_sig_assign_with_val(
                                el.value,
                                SimVal::Logic(b),
                                wf,
                                span,
                                locals,
                            );
                        } else {
                            let end = (pos + chunk_w).min(bits.len());
                            let slice = SmallBits::from_slice(&bits[pos.min(end)..end]);
                            pos += chunk_w;
                            self.apply_sig_assign_with_val(
                                el.value,
                                SimVal::logic_vec(slice, signed),
                                wf,
                                span,
                                locals,
                            );
                        }
                        if self.state.stopped {
                            return;
                        }
                    }
                    if self.state.strict_runtime && pos != bits.len() {
                        self.state.report_runtime_error(format!(
                            "aggregate vector target width mismatch: target width {pos}, value width {}",
                            bits.len()
                        ));
                    }
                }
                SimVal::Str(text) => {
                    // String value to an aggregate of character targets: element-wise.
                    let chars: Vec<char> = text.chars().collect();
                    if self.state.strict_runtime && chars.len() != elems.len() {
                        self.state.report_runtime_error(format!(
                            "aggregate target length mismatch: {} targets, {} elements",
                            elems.len(),
                            chars.len()
                        ));
                        return;
                    }
                    for (el, c) in elems.iter().zip(chars) {
                        self.apply_sig_assign_with_val(el.value, SimVal::Str(c.to_string()), wf, span, locals);
                        if self.state.stopped {
                            return;
                        }
                    }
                }
                _ => {}
            }
            return;
        }
        let resolve_assign = |sid: SigId, state: &SimState, design: &ElaboratedDesign, proc_id: ProcId| -> u32 {
            if state.provenance.is_none() {
                return crate::provenance::NO_ASSIGN;
            }
            design
                .assign_sites
                .iter()
                .find(|s| s.proc == proc_id && s.target_sig == sid && s.span == span)
                .or_else(|| {
                    design
                        .assign_sites
                        .iter()
                        .find(|s| s.proc == proc_id && s.target_sig == sid)
                })
                .map(|s| s.id.0)
                .unwrap_or(crate::provenance::NO_ASSIGN)
        };

        // Unwrap signal slice/element/field aliases (`alias x_top is x(7); x_top <= '1';`,
        // `alias a1 : bit_vector(3 downto 0) is s(7 downto 4); a1 <= "1111";`)!
        if let Expr::Name(sym) = self.hir().expr(target).kind
            && !locals.contains_key(&sym)
            && let Some((afidx, aexpr, _, None)) = self.design.resolve_alias(self.inst_id, sym)
            && matches!(
                self.design.hir_files[afidx].expr(aexpr).kind,
                Expr::Selected { .. } | Expr::IndexedOrCall { .. } | Expr::Slice { .. }
            )
        {
            let saved_fidx = self.file_idx;
            self.file_idx = afidx;
            let sub_res = self.resolve_sig_subtarget(aexpr, &val, locals);
            self.file_idx = saved_fidx;
            if let Some((sid, sub_offset, sub_layout, is_slice)) = sub_res {
                self.apply_resolved_sub_assign(
                    sid, sub_offset, sub_layout, is_slice, &val, wf, locals, span,
                );
            }
            return;
        }

        // Handle arbitrarily nested composite signal writes (`r.lanes(0).hdr.valid <= '1';`,
        // `r.rf(2)(3) <= '1';`, `r.lanes(0).data(11 downto 10) <= "10";`, `sig(idx) <= x;`)
        // in O(depth) sub-offset write without touching sibling fields or elements!
        if matches!(
            self.hir().expr(target).kind,
            Expr::Selected { .. } | Expr::IndexedOrCall { .. } | Expr::Slice { .. }
        ) {
            if let Some((sid, sub_offset, sub_layout, is_slice)) =
                self.resolve_sig_subtarget(target, &val, locals)
            {
                self.apply_resolved_sub_assign(
                    sid, sub_offset, sub_layout, is_slice, &val, wf, locals, span,
                );
            }
            return;
        }

        // Handle formal `out`/`inout` indexed signal element parameter (`SignalElemRef(sid, idx)`).
        if let Expr::Name(sym) = self.hir().expr(target).kind
            && let Some(&SimVal::SignalElemRef(sid, idx)) = locals.get(&sym) {
                let sig = self.design.signal(sid);
                if let ValueLayout::Array {
                    left,
                    dir,
                    elem_bytes,
                    elem,
                    ..
                } = &sig.layout
                {
                    let pos = match dir {
                        Dir::To => idx - *left,
                        Dir::Downto => *left - idx,
                    };
                    let sub_off_opt = if pos >= 0 && *elem_bytes > 0 {
                        (pos as usize)
                            .checked_mul(*elem_bytes)
                            .filter(|&off| off + *elem_bytes <= sig.state_bytes)
                    } else {
                        None
                    };
                    if let Some(sub_offset) = sub_off_opt {
                        let sub_layout = (**elem).clone();
                        self.apply_resolved_sub_assign(
                            sid, sub_offset, sub_layout, false, &val, wf, locals, span,
                        );
                    } else if self.state.strict_runtime
                        && (sig.state_bytes > 0
                            || match dir {
                                Dir::To => sig_layout_right(&sig.layout) < *left,
                                Dir::Downto => sig_layout_right(&sig.layout) > *left,
                            })
                    {
                        let leaf = self.design.interner.lookup_vhdl(crate::state::path_leaf(&sig.path));
                        let msg = self.sig_index_error_msg(self.file_idx, None, leaf, sid, idx);
                        self.state.report_runtime_error(msg);
                    }
                    return;
                }
            }

        // Formal `out`/`inout` selected field / nested subelement (`SignalSubRef`).
        if let Expr::Name(sym) = self.hir().expr(target).kind
            && let Some(SimVal::SignalSubRef(sid, off, layout)) = locals.get(&sym).cloned()
        {
            let sig = self.design.signal(sid);
            let fsz = layout.byte_size().max(1);
            if off + fsz <= sig.state_bytes {
                let sub_layout = layout.as_ref().clone();
                self.apply_resolved_sub_assign(
                    sid, off, sub_layout, false, &val, wf, locals, span,
                );
            }
            return;
        }

        let Some(sid) = self.expr_to_sig_in(self.file_idx, target, locals) else {
            return;
        };
        let sig = self.design.signal(sid);
        check_simval_for_sig(self.state, sig, &val);
        if self.state.stopped {
            // Length errors already record `len_err_field` so
            // `attach_sig_len_err_span` can point at a record association
            // (`v(1 to n)` in bounds32). Only fill a missing span for
            // scalar range checks (bounds11: the value expression).
            if self.state.len_err_field.is_none() {
                if let Some(ve) = wf.value {
                    self.state.attach_span_to_last_error(self.hir().expr(ve).span);
                }
            }
            return;
        }
        let bytes = encode_signal_with_interner(sig, &val, &self.design.interner);
        let assign = resolve_assign(sid, self.state, self.design, self.proc_id);
        let driver = self.proc_id.0;
        let has_waveform_timing = wf.after.is_some()
            || !wf.extra_elems.is_empty()
            || !matches!(wf.delay_mode, DelayMode::Inertial);
        if has_waveform_timing {
            let eval_dur = |ctx: &mut Self, after_opt: Option<ExprId>, locs: &mut HashMap<Symbol, SimVal>| -> u64 {
                match after_opt {
                    Some(ae) => match ctx.eval_expr(ae, locs) {
                        SimVal::TimeFs(t) => t.max(0) as u64,
                        _ => 0,
                    },
                    None => 0,
                }
            };
            let dur0 = eval_dur(self, wf.after, locals);
            let now = self.state.now_fs;
            let mut elems = Vec::with_capacity(1 + wf.extra_elems.len());
            elems.push((now.saturating_add(dur0), bytes, assign));
            for &(ev_e, ea_opt) in &wf.extra_elems {
                let ev_val = self.eval_expr(ev_e, locals);
                let ev_bytes =
                    encode_signal_with_interner(self.design.signal(sid), &ev_val, &self.design.interner);
                let d = eval_dur(self, ea_opt, locals);
                elems.push((now.saturating_add(d), ev_bytes, assign));
            }
            let (reject_limit_fs, is_transport) = match wf.delay_mode {
                DelayMode::Transport => (None, true),
                DelayMode::Inertial => (Some(dur0), false),
                DelayMode::RejectInertial(r_expr) => {
                    let r_fs = match self.eval_expr(r_expr, locals) {
                        SimVal::TimeFs(t) => t.max(0) as u64,
                        _ => 0,
                    };
                    (Some(r_fs), false)
                }
            };
            self.state
                .schedule_waveform(sid, driver, &elems, reject_limit_fs, is_transport);
            return;
        }
        self.state.cancel_driver_waveform(sid, driver);
        self.state.push_delta_drv(
            sid,
            bytes,
            false,
            assign,
            crate::provenance::WriteKind::Normal,
            driver,
        );
    }

    /// IEEE 1076 §10.5.2.2: a waveform with `null` elements; each schedules a null transaction that
    /// disconnects this process's driver of guarded signal `s` (empty bytes in the
    /// driver queue). On a non-guarded target (the implicit `else` of a guarded
    /// concurrent assignment) it does nothing.
    fn apply_null_transaction(
        &mut self,
        target: ExprId,
        wf: &CondWaveform,
        locals: &mut HashMap<Symbol, SimVal>,
    ) {
        let Some(sid) = self.expr_to_sig_in(self.file_idx, target, locals) else {
            return;
        };
        let guarded = self.design.signal(sid).guarded_kind.is_some();
        let driver = self.proc_id.0;
        let now = self.state.now_fs;
        let mut elems = Vec::with_capacity(1 + wf.extra_elems.len());
        let first = wf.value.map(|v| (v, wf.after));
        for (ve, ae) in first.into_iter().chain(wf.extra_elems.iter().copied()) {
            let dur = match ae.map(|a| self.eval_expr(a, locals)) {
                Some(SimVal::TimeFs(t)) => t.max(0) as u64,
                _ => 0,
            };
            let bytes = if matches!(self.hir().expr(ve).kind, Expr::Null) {
                if !guarded {
                    // Null on an unguarded signal (implicit `else` of a guarded
                    // assignment): no transaction.
                    continue;
                }
                crate::value::SmallBytes::zeroed(0)
            } else {
                let v = self.eval_expr_for_sig_target(target, ve, locals);
                encode_signal_with_interner(self.design.signal(sid), &v, &self.design.interner)
            };
            if self.state.stopped {
                return;
            }
            elems.push((now.saturating_add(dur), bytes, crate::provenance::NO_ASSIGN));
        }
        if elems.is_empty() {
            return;
        }
        if elems.len() == 1 && elems[0].0 == now && matches!(wf.delay_mode, DelayMode::Inertial) {
            let (_, bytes, assign) = elems.pop().expect("one");
            self.state.cancel_driver_waveform(sid, driver);
            self.state.push_delta_drv(
                sid,
                bytes,
                false,
                assign,
                crate::provenance::WriteKind::Normal,
                driver,
            );
            return;
        }
        let transport = matches!(wf.delay_mode, DelayMode::Transport);
        let first_dur = elems[0].0.saturating_sub(now);
        let reject = match wf.delay_mode {
            DelayMode::Transport => None,
            DelayMode::Inertial => Some(first_dur),
            DelayMode::RejectInertial(r) => match self.eval_expr(r, locals) {
                SimVal::TimeFs(t) => Some(t.max(0) as u64),
                _ => Some(0),
            },
        };
        self.state.schedule_waveform(sid, driver, &elems, reject, transport);
    }

    pub fn apply_force(&mut self, sid: SigId, val: &SimVal, release_at_fs: Option<u64>) {
        let sig = self.design.signal(sid);
        let bytes = encode_signal(sig, val);
        let saved = self.state.forces[sid.0 as usize]
            .as_ref()
            .map(|f| f.saved_bytes.clone())
            .unwrap_or_else(|| {
                crate::value::SmallBytes::from_slice(self.state.sig_bytes(self.design, sid))
            });
        self.state.forces[sid.0 as usize] = Some(ForceEntry {
            bytes: bytes.clone(),
            saved_bytes: saved,
            release_at_fs,
            mask: None,
        });
        self.state.push_delta(sid, bytes, true);
    }

    fn assign_var(&mut self, target: ExprId, val: SimVal, locals: &mut HashMap<Symbol, SimVal>) {
        if self.state.stopped {
            return;
        }
        // Support VHDL-93 non-protected architecture `shared variable`s (e.g. FPGA BRAM arrays):
        // temporarily borrow into `locals` for mutation, then store back into `arch_shared_vars`.
        if !self.state.arch_shared_vars.is_empty() {
            let mut root_e = target;
            let root_sym_opt = loop {
                match self.hir().expr(root_e).kind {
                    Expr::Name(s) => break Some(s),
                    Expr::Selected { prefix, .. }
                    | Expr::IndexedOrCall { prefix, .. }
                    | Expr::Slice { prefix, .. }
                    | Expr::Paren(prefix) => root_e = prefix,
                    _ => break None,
                }
            };
            if let Some(rsym) = root_sym_opt
                && !locals.contains_key(&rsym)
                && let Some(key) = self.resolve_arch_shared_var_key(rsym)
                && let Some(sv) = self.state.arch_shared_vars.remove(&key)
            {
                locals.insert(rsym, sv);
                self.assign_var(target, val, locals);
                if let Some(updated) = locals.remove(&rsym) {
                    self.state.arch_shared_vars.insert(key, updated);
                }
                return;
            }
        }
        // Ultra-fast scalar variable assignment path (zero `Expr::clone()`, single `locals` lookup!).
        if !self.state.has_local_alias
            && let Expr::Name(sym) = self.hir().expr(target).kind
            && matches!(
                val,
                SimVal::Int(_)
                    | SimVal::Real(_)
                    | SimVal::Bool(_)
                    | SimVal::Logic(_)
                    | SimVal::TimeFs(_)
                    | SimVal::Access(_)
            )
            && let Some(slot) = locals.get_mut(&sym)
            && matches!(
                slot,
                SimVal::Int(_)
                    | SimVal::Real(_)
                    | SimVal::Bool(_)
                    | SimVal::Logic(_)
                    | SimVal::TimeFs(_)
                    | SimVal::Access(_)
                    | SimVal::Null
            )
        {
            if self.state.strict_runtime {
                if let SimVal::Real(rv) = val
                    && let Some((lo, hi, ty)) = self.var_real_range(sym)
                    && (rv < lo || rv > hi)
                {
                    self.report_real_range(rv, lo, hi, ty, sym);
                } else if let SimVal::Int(n) = val
                    && let Some((lo, hi, ty)) = self.var_int_range(sym)
                    && (n < lo || n > hi)
                {
                    self.report_var_range(n, lo, hi, ty, sym);
                } else if let SimVal::TimeFs(t) = val
                    && let Some((lo, hi, ty)) = self.var_time_range(sym)
                    && (t < lo || t > hi)
                {
                    self.report_time_range(t, lo, hi, ty, sym);
                    return;
                }
            }
            *slot = val;
            return;
        }
        // Ultra-fast 1D indexed variable / heap-string assignment path (zero `Expr::clone()`!):
        // covers `digs(i) := cur / 2`, `s(sp) := ch`, `p(k) := v`, and `buf.all(pos) := ch`.
        if !self.state.has_local_alias
            && let Expr::IndexedOrCall { prefix, args } = &self.hir().expr(target).kind
            && args.len() == 1
            && let Some(idx_e) = args[0].actual
        {
            let fast_target = match self.hir().expr(*prefix).kind {
                Expr::Name(sym) => Some((sym, false)),
                Expr::Selected {
                    prefix: inner_p,
                    field,
                } if self.design.interner.resolve(field).eq_ignore_ascii_case("all") => {
                    if let Expr::Name(sym) = self.hir().expr(inner_p).kind {
                        Some((sym, true))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some((sym, is_explicit_all)) = fast_target
                && let Some(lv_tag) = locals.get(&sym).map(|v| match v {
                    SimVal::Array { .. } if !is_explicit_all => 1u8,
                    SimVal::Str(_) if !is_explicit_all => 2u8,
                    SimVal::Access(aid) => {
                        if matches!(
                            self.state.heap.get(*aid),
                            Some(SimVal::Array { .. } | SimVal::Str(_))
                        ) {
                            3u8
                        } else {
                            0u8
                        }
                    }
                    _ => 0u8,
                })
                && lv_tag != 0
            {
                let idx_val = self.eval_expr(idx_e, locals);
                if self.state.stopped {
                    return;
                }
                let idx = idx_val.to_int().unwrap_or(0);
                let target_slot: Option<&mut SimVal> = if lv_tag == 3 {
                    if let Some(&SimVal::Access(aid)) = locals.get(&sym) {
                        self.state.heap.get_mut(aid)
                    } else {
                        None
                    }
                } else {
                    locals.get_mut(&sym)
                };
                if let Some(slot) = target_slot {
                    match slot {
                        SimVal::Array {
                            elems, left, dir, ..
                        } => {
                            let pos = match dir {
                                Dir::Downto => *left - idx,
                                Dir::To => idx - *left,
                            };
                            if pos >= 0 && (pos as usize) < elems.len() {
                                let p = pos as usize;
                                if matches!(
                                    val,
                                    SimVal::Int(_)
                                        | SimVal::Real(_)
                                        | SimVal::Bool(_)
                                        | SimVal::Logic(_)
                                ) && matches!(
                                    elems[p],
                                    SimVal::Int(_)
                                        | SimVal::Real(_)
                                        | SimVal::Bool(_)
                                        | SimVal::Logic(_)
                                        | SimVal::Null
                                ) {
                                    elems[p] = val;
                                    return;
                                }
                                elems[p] = slide_to_existing(&elems[p], val);
                                return;
                            }
                            if self.state.strict_runtime
                                && !(*left == 0 && *dir == Dir::To && elems.len() == 1)
                            {
                                let (l, d, n) = (*left, *dir, elems.len());
                                let msg = self.index_error_msg(self.file_idx, Some(idx_e), Some(sym), idx, l, d, n);
                                self.state.report_runtime_error(msg);
                            }
                            return;
                        }
                        SimVal::Str(s) => {
                            set_vhdl_str_char(s, idx, &val);
                            return;
                        }
                        _ => {}
                    }
                }
            }
        }
        let kind = self.hir().expr(target).kind.clone();
        match kind {
            Expr::Name(sym) => {
                // Preserve existing array/vector/string shape when assigning `(others => ...)`!
                if let (Some(existing), SimVal::OthersVal(inner)) = (locals.get_mut(&sym), &val) {
                    match existing {
                        SimVal::Array { elems, .. } => {
                            let fill = match (elems.first(), inner.as_ref()) {
                                (
                                    Some(SimVal::LogicVec {
                                        bits,
                                        left,
                                        dir,
                                        right,
                                        signed,
                                    }),
                                    SimVal::OthersLogic(l),
                                ) => SimVal::LogicVec {
                                    bits: SmallBits::filled(*l, bits.len()),
                                    left: *left,
                                    dir: *dir,
                                    right: *right,
                                    signed: *signed,
                                },
                                _ => (**inner).clone(),
                            };
                            elems.fill(fill);
                            return;
                        }
                        SimVal::Str(dst) => {
                            let ch = inner.to_bit_string().chars().next().unwrap_or(' ');
                            *dst = ch.to_string().repeat(dst.len());
                            return;
                        }
                        _ => {}
                    }
                }
                if let (Some(existing), SimVal::OthersLogic(l)) = (locals.get_mut(&sym), &val) {
                    match existing {
                        SimVal::LogicVec { bits, .. } => {
                            bits.fill(*l);
                            return;
                        }
                        SimVal::Array { elems, .. } => {
                            let fill = match elems.first() {
                                Some(SimVal::Logic(_)) => SimVal::Logic(*l),
                                Some(SimVal::LogicVec { bits, signed, .. }) => {
                                    SimVal::logic_vec(SmallBits::filled(*l, bits.len()), *signed)
                                }
                                _ => SimVal::Int(if matches!(l, Logic9::One | Logic9::H) {
                                    1
                                } else {
                                    0
                                }),
                            };
                            elems.fill(fill);
                            return;
                        }
                        _ => {}
                    }
                }
                if self.state.strict_runtime {
                    if let SimVal::Int(n) = &val
                        && let Some((lo, hi, ty)) = self.var_int_range(sym)
                        && (*n < lo || *n > hi)
                    {
                        self.report_var_range(*n, lo, hi, ty, sym);
                    }
                    if let Some(expected_len) = self.var_vec_len(sym) {
                        let actual_len = match &val {
                            SimVal::LogicVec { bits, .. } => Some(bits.len()),
                            SimVal::Str(s) => Some(s.len()),
                            SimVal::Array { elems, .. } => Some(elems.len()),
                            _ => None,
                        };
                        if let Some(al) = actual_len
                            && al != expected_len
                        {
                            let nm = self.design.interner.display(sym);
                            let msg = crate::state::fmt_length_mismatch(
                                "variable", Some(nm), al, expected_len,
                            );
                            self.state.report_runtime_error_at(msg, self.hir().expr(target).span);
                        }
                    }
                }
                if self.state.strict_runtime
                    && let (Some(SimVal::Record(existing)), SimVal::Record(newf)) =
                        (locals.get(&sym), &val)
                    && self.record_assign_field_len_mismatch(existing, newf)
                {
                    return;
                }
                // Preserve target variable's declared VHDL index bounds (e.g. `15 downto 4`)!
                let val = match (locals.get(&sym), val) {
                    (
                        Some(SimVal::LogicVec {
                            left,
                            dir,
                            right,
                            signed,
                            ..
                        }),
                        SimVal::LogicVec { bits, .. },
                    ) => SimVal::LogicVec {
                        bits,
                        left: *left,
                        dir: *dir,
                        right: *right,
                        signed: *signed,
                    },
                    (
                        Some(SimVal::LogicVec {
                            left,
                            dir,
                            right,
                            signed,
                            ..
                        }),
                        SimVal::Str(s),
                    ) if s
                        .chars()
                        .all(|c| c == '_' || Logic9::from_char(c).is_some()) =>
                    {
                        let mut bits = SmallBits::new();
                        for ch in s.chars() {
                            if let Some(l) = Logic9::from_char(ch) {
                                bits.push(l);
                            }
                        }
                        SimVal::LogicVec {
                            bits,
                            left: *left,
                            dir: *dir,
                            right: *right,
                            signed: *signed,
                        }
                    }
                    (
                        Some(SimVal::LogicVec {
                            bits: existing,
                            left,
                            dir,
                            right,
                            signed,
                        }),
                        SimVal::OthersLogic(l),
                    ) => SimVal::LogicVec {
                        bits: SmallBits::filled(l, existing.len()),
                        left: *left,
                        dir: *dir,
                        right: *right,
                        signed: *signed,
                    },
                    (
                        Some(ex @ SimVal::Array { .. }),
                        v @ SimVal::Array { .. },
                    ) => slide_to_existing(ex, v),
                    (Some(SimVal::Record(existing)), SimVal::Array { elems, .. }) => SimVal::Record(
                        existing
                            .iter()
                            .enumerate()
                            .map(|(i, (fnm, fv))| (*fnm, elems.get(i).cloned().unwrap_or_else(|| fv.clone())))
                            .collect(),
                    ),
                    (Some(SimVal::Record(existing)), SimVal::LogicVec { bits, .. })
                        if existing.len() == bits.len() =>
                    {
                        SimVal::Record(
                            existing
                                .iter()
                                .zip(bits.iter())
                                .map(|((fnm, _), &b)| (*fnm, SimVal::Logic(b)))
                                .collect(),
                        )
                    }
                    (Some(SimVal::Record(existing)), SimVal::OthersVal(inner)) => SimVal::Record(
                        existing
                            .iter()
                            .map(|(fnm, _)| (*fnm, (*inner).clone()))
                            .collect(),
                    ),
                    (Some(SimVal::Record(existing)), SimVal::OthersLogic(l)) => SimVal::Record(
                        existing
                            .iter()
                            .map(|(fnm, fv)| {
                                let nv = match fv {
                                    SimVal::LogicVec {
                                        bits,
                                        left,
                                        dir,
                                        right,
                                        signed,
                                    } => SimVal::LogicVec {
                                        bits: SmallBits::filled(l, bits.len()),
                                        left: *left,
                                        dir: *dir,
                                        right: *right,
                                        signed: *signed,
                                    },
                                    SimVal::Int(_) => SimVal::Int(
                                        if matches!(l, Logic9::One | Logic9::H) { 1 } else { 0 },
                                    ),
                                    _ => SimVal::Logic(l),
                                };
                                (*fnm, nv)
                            })
                            .collect(),
                    ),
                    (_, v) => v,
                };
                if !self.state.has_local_alias {
                    locals.insert(sym, val);
                    return;
                }
                locals.insert(sym, val.clone());
                // Write-through for local object aliases (`alias aa : int_array(1 to a'length) is a; aa := ...;`)!
                let alias_target_sym = self
                    .nested_decls
                    .iter()
                    .rev()
                    .find_map(|(dfidx, ds, _)| {
                        ds.iter().find_map(|d| match d {
                            Decl::Alias { name, target, .. } if *name == sym => {
                                match self.design.hir_files[*dfidx].expr(*target).kind {
                                    Expr::Name(ts) if ts != sym => Some(ts),
                                    _ => None,
                                }
                            }
                            _ => None,
                        })
                    })
                    .or_else(|| {
                        let proc = self.design.processes.get(self.proc_id.0 as usize)?;
                        let ElabProcKind::Sequential { decls, .. } = &proc.kind else {
                            return None;
                        };
                        decls.iter().find_map(|d| match d {
                            Decl::Alias { name, target, .. } if *name == sym => {
                                match self.design.hir_files[proc.file_idx].expr(*target).kind {
                                    Expr::Name(ts) if ts != sym => Some(ts),
                                    _ => None,
                                }
                            }
                            _ => None,
                        })
                    });
                if let Some(tsym) = alias_target_sym
                    && locals.contains_key(&tsym)
                {
                    let aliased_val = match (locals.get(&tsym), val) {
                        (
                            Some(ex @ SimVal::Array { .. }),
                            v @ SimVal::Array { .. },
                        ) => slide_to_existing(ex, v),
                        (
                            Some(SimVal::LogicVec {
                                left,
                                dir,
                                right,
                                signed,
                                ..
                            }),
                            SimVal::LogicVec { bits, .. },
                        ) => SimVal::LogicVec {
                            bits,
                            left: *left,
                            dir: *dir,
                            right: *right,
                            signed: *signed,
                        },
                        (_, other) => other,
                    };
                    locals.insert(tsym, aliased_val);
                }
            }
            Expr::IndexedOrCall { prefix, args } => {
                let Some(idx_e) = args.first().and_then(|a| a.actual) else {
                    return;
                };
                let idx = self.eval_expr(idx_e, locals).to_int().unwrap_or(0);
                let write_elem = |container: &mut SimVal, idx: i64, val: SimVal| {
                    // Materialize `(others => default)`, `Null`, or default-`Int(0)` (local array
                    // types not in `array_type_bounds`) into a growable 0-based `Array`.
                    if matches!(
                        container,
                        SimVal::OthersVal(_)
                            | SimVal::OthersLogic(_)
                            | SimVal::Null
                            | SimVal::Int(0)
                    ) {
                        let fill = match container {
                            SimVal::OthersVal(inner) => (**inner).clone(),
                            SimVal::OthersLogic(l) => match &val {
                                SimVal::Int(_) => SimVal::Int(
                                    if matches!(l, Logic9::One | Logic9::H) {
                                        1
                                    } else {
                                        0
                                    },
                                ),
                                SimVal::Logic(_) => SimVal::Logic(*l),
                                _ => SimVal::OthersLogic(*l),
                            },
                            _ => match &val {
                                SimVal::TimeFs(_) => SimVal::TimeFs(0),
                                SimVal::Int(_) => SimVal::Int(0),
                                SimVal::Bool(_) => SimVal::Bool(false),
                                SimVal::Logic(_) => SimVal::Logic(Logic9::U),
                                _ => SimVal::Null,
                            },
                        };
                        let need = (idx.max(0) as usize) + 1;
                        *container = SimVal::Array {
                            elems: vec![fill; need],
                            left: 0,
                            dir: Dir::To,
                            right: (need as i64) - 1,
                        };
                    }
                    match container {
                        SimVal::LogicVec {
                            bits, left, dir, ..
                        } => {
                            let pos = match dir {
                                Dir::Downto => *left - idx,
                                Dir::To => idx - *left,
                            };
                            if let (Ok(p), SimVal::Logic(l)) = (usize::try_from(pos), val)
                                && p < bits.len() {
                                    bits[p] = l;
                                }
                        }
                        SimVal::Array {
                            elems,
                            left,
                            dir,
                            right,
                        } => {
                            let pos = match dir {
                                Dir::Downto => *left - idx,
                                Dir::To => idx - *left,
                            };
                            if let Ok(p) = usize::try_from(pos) {
                                if p >= elems.len() && *dir == Dir::To && *left == 0 {
                                    let fill = elems.first().cloned().unwrap_or(SimVal::Null);
                                    elems.resize(p + 1, fill);
                                    *right = (elems.len() as i64) - 1;
                                }
                                if p < elems.len() {
                                    elems[p] = slide_to_existing(&elems[p], val);
                                }
                            }
                        }
                        SimVal::Str(s) => {
                            set_vhdl_str_char(s, idx, &val);
                        }
                        _ => {}
                    }
                };
                match self.hir().expr(prefix).kind.clone() {
                    Expr::Name(sym) => {
                        if args.len() >= 3 {
                            self.assign_var_nested(target, val, locals);
                            return;
                        }
                        if args.len() == 2
                            && let Some(idx2_e) = args[1].actual {
                                let idx2 = self.eval_expr(idx2_e, locals).to_int().unwrap_or(0);
                                if let Some(existing) = locals.get_mut(&sym) {
                                    if let SimVal::OthersVal(inner) = existing {
                                        let fill = (**inner).clone();
                                        let need = (idx.max(0) as usize) + 1;
                                        *existing = SimVal::Array {
                                            elems: vec![fill; need],
                                            left: 0,
                                            dir: Dir::To,
                                            right: (need as i64) - 1,
                                        };
                                    } else if matches!(existing, SimVal::Null | SimVal::Int(0)) {
                                        let need = (idx.max(0) as usize) + 1;
                                        *existing = SimVal::Array {
                                            elems: vec![SimVal::Null; need],
                                            left: 0,
                                            dir: Dir::To,
                                            right: (need as i64) - 1,
                                        };
                                    }
                                    if let SimVal::Array {
                                        elems,
                                        left,
                                        dir,
                                        right,
                                    } = existing
                                    {
                                        let pos = match dir {
                                            Dir::Downto => *left - idx,
                                            Dir::To => idx - *left,
                                        };
                                        if let Ok(p) = usize::try_from(pos) {
                                            if p >= elems.len() && *dir == Dir::To && *left == 0 {
                                                let fill = elems.first().cloned().unwrap_or(SimVal::Null);
                                                elems.resize(p + 1, fill);
                                                *right = (elems.len() as i64) - 1;
                                            }
                                            if p < elems.len() {
                                                write_elem(&mut elems[p], idx2, val);
                                            }
                                        }
                                    }
                                }
                                return;
                            }
                        // Support implicit `.all` dereference for `access array` (`nptr(i) := ...`)
                        if let Some(&SimVal::Access(aid)) = locals.get(&sym) {
                            if let Some(cell) = self.state.heap.get_mut(aid) {
                                write_elem(cell, idx, val);
                            }
                            return;
                        }
                        if let Some(existing) = locals.get_mut(&sym) {
                            if self.state.strict_runtime {
                                match existing {
                                    SimVal::Array {
                                        elems, left, dir, ..
                                    } if !(*left == 0 && *dir == Dir::To && elems.len() == 1) =>
                                    {
                                        let pos = match dir {
                                            Dir::Downto => *left - idx,
                                            Dir::To => idx - *left,
                                        };
                                        if pos < 0 || (pos as usize) >= elems.len() {
                                            let (l, d, n) = (*left, *dir, elems.len());
                                            let msg = self.index_error_msg(self.file_idx, Some(idx_e), Some(sym), idx, l, d, n);
                                            self.state.report_runtime_error(msg);
                                            return;
                                        }
                                    }
                                    SimVal::LogicVec {
                                        bits, left, dir, ..
                                    } => {
                                        let pos = match dir {
                                            Dir::Downto => *left - idx,
                                            Dir::To => idx - *left,
                                        };
                                        if pos < 0 || (pos as usize) >= bits.len() {
                                            let (l, d, n) = (*left, *dir, bits.len());
                                            let msg = self.index_error_msg(self.file_idx, Some(idx_e), Some(sym), idx, l, d, n);
                                            self.state.report_runtime_error(msg);
                                            return;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            write_elem(existing, idx, val);
                        }
                    }
                    Expr::Selected {
                        prefix: obj_e,
                        field,
                    } => {
                        // Explicit `.all` dereference indexed write: `buf.all(i) := c;`
                        if self.design.interner.resolve(field).eq_ignore_ascii_case("all") {
                            self.assign_var_nested(target, val, locals);
                            return;
                        }
                        // Record field array element write: `frm.data(i) := v;` or `s(i).mem(w) := frm;`
                        match self.hir().expr(obj_e).kind.clone() {
                            Expr::Name(rec_sym) => {
                                if let Some(&SimVal::Access(aid)) = locals.get(&rec_sym) {
                                    if let Some(SimVal::Record(fields)) =
                                        self.state.heap.get_mut(aid)
                                    {
                                        if let Some((_, fv)) =
                                            fields.iter_mut().find(|(k, _)| *k == field)
                                        {
                                            write_elem(fv, idx, val);
                                        } else {
                                            let mut fresh = SimVal::Null;
                                            write_elem(&mut fresh, idx, val);
                                            fields.push((field, fresh));
                                        }
                                    }
                                    return;
                                }
                                let entry = locals
                                    .entry(rec_sym)
                                    .or_insert_with(|| SimVal::Record(Vec::new()));
                                if !matches!(entry, SimVal::Record(_)) {
                                    *entry = SimVal::Record(Vec::new());
                                }
                                if let SimVal::Record(fields) = entry {
                                    if let Some((_, fv)) =
                                        fields.iter_mut().find(|(k, _)| *k == field)
                                    {
                                        write_elem(fv, idx, val);
                                    } else {
                                        let mut fresh = SimVal::Null;
                                        write_elem(&mut fresh, idx, val);
                                        fields.push((field, fresh));
                                    }
                                }
                            }
                            Expr::IndexedOrCall {
                                prefix: arr_e,
                                args: arr_args,
                            } => {
                                if let (&Expr::Name(arr_sym), Some(outer_idx_e)) = (
                                    &self.hir().expr(arr_e).kind,
                                    arr_args.first().and_then(|a| a.actual),
                                ) {
                                    let outer_idx =
                                        self.eval_expr(outer_idx_e, locals).to_int().unwrap_or(0);
                                    if let Some(SimVal::Array {
                                        elems, left, dir, ..
                                    }) = locals.get_mut(&arr_sym)
                                    {
                                        let pos = match dir {
                                            Dir::Downto => *left - outer_idx,
                                            Dir::To => outer_idx - *left,
                                        };
                                        if let Ok(p) = usize::try_from(pos)
                                            && let Some(SimVal::Record(fields)) = elems.get_mut(p) {
                                                if let Some((_, fv)) =
                                                    fields.iter_mut().find(|(k, _)| *k == field)
                                                {
                                                    write_elem(fv, idx, val);
                                                } else {
                                                    let mut fresh = SimVal::Null;
                                                    write_elem(&mut fresh, idx, val);
                                                    fields.push((field, fresh));
                                                }
                                            }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    _ => {
                        self.assign_var_nested(target, val, locals);
                    }
                }
            }
            Expr::Slice { prefix, range } => {
                if !matches!(self.hir().expr(prefix).kind, Expr::Name(_)) {
                    self.assign_var_nested(target, val, locals);
                    return;
                }
                if let Expr::Name(sym) = self.hir().expr(prefix).kind {
                    if matches!(locals.get(&sym), Some(SimVal::Access(_))) {
                        self.assign_var_nested(target, val, locals);
                        return;
                    }
                    let (sl, sdir, sr) = self.eval_range_bounds(self.file_idx, &range, locals, 0);
                    // Materialize `(others => ' ')` into a concrete `SimVal::Str` before slicing!
                    if let Some(SimVal::OthersVal(inner)) = locals.get(&sym).cloned() {
                        let ch = inner.to_bit_string().chars().next().unwrap_or(' ');
                        let needed = sl.max(sr).max(0) as usize;
                        locals.insert(sym, SimVal::Str(ch.to_string().repeat(needed)));
                    }
                    if let Some(SimVal::Str(dst)) = locals.get_mut(&sym) {
                        let src_s = val.to_bit_string();
                        let src_bytes = src_s.as_bytes();
                        let mut dst_bytes = dst.as_bytes().to_vec();
                        let step = if sdir == Dir::To { 1 } else { -1 };
                        let mut cur = sl;
                        let mut si = 0usize;
                        loop {
                            if (step > 0 && cur > sr) || (step < 0 && cur < sr) {
                                break;
                            }
                            let pos = (cur - 1).max(0) as usize;
                            if pos >= dst_bytes.len() {
                                dst_bytes.resize(pos + 1, b' ');
                            }
                            if let Some(&b) = src_bytes.get(si) {
                                dst_bytes[pos] = b;
                            }
                            si += 1;
                            cur += step;
                        }
                        *dst = String::from_utf8_lossy(&dst_bytes).into_owned();
                        return;
                    }
                    if let Some(SimVal::Array {
                        elems, left, dir, ..
                    }) = locals.get_mut(&sym)
                        && let SimVal::Array {
                            elems: src_elems, ..
                        } = val
                        {
                            let step = if sdir == Dir::To { 1 } else { -1 };
                            let mut cur = sl;
                            for item in src_elems {
                                let pos = match dir {
                                    Dir::Downto => *left - cur,
                                    Dir::To => cur - *left,
                                };
                                if let Ok(p) = usize::try_from(pos)
                                    && p < elems.len() {
                                        elems[p] = slide_to_existing(&elems[p], item);
                                    }
                                cur += step;
                            }
                            return;
                        }
                    let src_bits: SmallBits = match val {
                        SimVal::LogicVec { bits, .. } => bits,
                        SimVal::Str(s) => {
                            let mut b = SmallBits::new();
                            for c in s.chars() {
                                if let Some(l) = Logic9::from_char(c) {
                                    b.push(l);
                                }
                            }
                            b
                        }
                        SimVal::OthersLogic(l) => {
                            let n = match sdir {
                                Dir::To => (sr - sl + 1).max(0) as usize,
                                Dir::Downto => (sl - sr + 1).max(0) as usize,
                            };
                            SmallBits::filled(l, n)
                        }
                        _ => return,
                    };
                    if let Some(SimVal::LogicVec {
                        bits, left, dir, ..
                    }) = locals.get_mut(&sym)
                    {
                        let step = if sdir == Dir::To { 1 } else { -1 };
                        let mut cur = sl;
                        for &b in src_bits.iter() {
                            let pos = match dir {
                                Dir::Downto => *left - cur,
                                Dir::To => cur - *left,
                            };
                            if let Ok(p) = usize::try_from(pos)
                                && p < bits.len() {
                                    bits[p] = b;
                                }
                            cur += step;
                        }
                    }
                }
            }
            Expr::Selected { prefix, field } => {
                if self.design.interner.resolve(field) == "all" {
                    if let SimVal::Access(id) = self.eval_expr(prefix, locals)
                        && let Some(cell) = self.state.heap.get_mut(id) {
                            *cell = val;
                        }
                    return;
                }
                match self.hir().expr(prefix).kind.clone() {
                    Expr::Name(sym) => {
                        // Implicit `.all` dereference for `access record` (`n.val := ...`, `v_tail.nxt := n`)!
                        if let Some(&SimVal::Access(aid)) = locals.get(&sym) {
                            if let Some(cell) = self.state.heap.get_mut(aid) {
                                if !matches!(cell, SimVal::Record(_)) {
                                    *cell = SimVal::Record(Vec::new());
                                }
                                if let SimVal::Record(fields) = cell {
                                    if let Some((_, existing)) =
                                        fields.iter_mut().find(|(k, _)| *k == field)
                                    {
                                        *existing = val;
                                    } else {
                                        fields.push((field, val));
                                    }
                                }
                            }
                            return;
                        }
                        let entry = locals
                            .entry(sym)
                            .or_insert_with(|| SimVal::Record(Vec::new()));
                        if !matches!(entry, SimVal::Record(_)) {
                            *entry = SimVal::Record(Vec::new());
                        }
                        if let SimVal::Record(fields) = entry {
                            if let Some((_, existing)) = fields.iter_mut().find(|(k, _)| *k == field)
                            {
                                *existing = val;
                            } else {
                                fields.push((field, val));
                            }
                        }
                    }
                    Expr::IndexedOrCall {
                        prefix: arr_prefix,
                        args: arr_args,
                    } => {
                        if let (Expr::Name(arr_sym), Some(idx_e)) = (
                            &self.hir().expr(arr_prefix).kind,
                            arr_args.first().and_then(|a| a.actual),
                        ) {
                            let arr_sym = *arr_sym;
                            let idx = self.eval_expr(idx_e, locals).to_int().unwrap_or(0);
                            let set_field = |slot: &mut SimVal, field: Symbol, val: SimVal| {
                                if !matches!(slot, SimVal::Record(_)) {
                                    *slot = SimVal::Record(Vec::new());
                                }
                                if let SimVal::Record(fields) = slot {
                                    if let Some((_, ex)) =
                                        fields.iter_mut().find(|(k, _)| *k == field)
                                    {
                                        *ex = val;
                                    } else {
                                        fields.push((field, val));
                                    }
                                }
                            };
                            if let Some(&SimVal::Access(aid)) = locals.get(&arr_sym) {
                                let elem_acc: Option<u32> =
                                    if let Some(SimVal::Array {
                                        elems, left, dir, ..
                                    }) = self.state.heap.get_mut(aid)
                                    {
                                        let pos = match dir {
                                            Dir::Downto => *left - idx,
                                            Dir::To => idx - *left,
                                        };
                                        if let Ok(p) = usize::try_from(pos) {
                                            if p < elems.len() {
                                                if let SimVal::Access(ea) = elems[p] {
                                                    Some(ea)
                                                } else {
                                                    set_field(&mut elems[p], field, val.clone());
                                                    None
                                                }
                                            } else {
                                                None
                                            }
                                        } else {
                                            None
                                        }
                                    } else {
                                        None
                                    };
                                if let Some(ea) = elem_acc
                                    && let Some(cell) = self.state.heap.get_mut(ea) {
                                        set_field(cell, field, val);
                                    }
                            } else if let Some(SimVal::Array {
                                elems, left, dir, ..
                            }) = locals.get_mut(&arr_sym)
                            {
                                let pos = match dir {
                                    Dir::Downto => *left - idx,
                                    Dir::To => idx - *left,
                                };
                                if let Ok(p) = usize::try_from(pos)
                                    && p < elems.len() {
                                        if let SimVal::Access(ea) = elems[p] {
                                            if let Some(cell) = self.state.heap.get_mut(ea) {
                                                set_field(cell, field, val);
                                            }
                                        } else {
                                            set_field(&mut elems[p], field, val);
                                        }
                                    }
                            }
                        } else {
                            self.assign_var_nested(target, val, locals);
                        }
                    }
                    Expr::Selected { .. } => {
                        // Nested pointer dereference: e.g. `k.tail.nxt := e;`
                        if let SimVal::Access(aid) = self.eval_expr(prefix, locals)
                            && let Some(cell) = self.state.heap.get_mut(aid)
                        {
                            if !matches!(cell, SimVal::Record(_)) {
                                *cell = SimVal::Record(Vec::new());
                            }
                            if let SimVal::Record(fields) = cell {
                                if let Some((_, existing)) =
                                    fields.iter_mut().find(|(k, _)| *k == field)
                                {
                                    *existing = val;
                                } else {
                                    fields.push((field, val));
                                }
                            }
                        } else {
                            self.assign_var_nested(target, val, locals);
                        }
                    }
                    _ => {
                        self.assign_var_nested(target, val, locals);
                    }
                }
            }
            _ => {}
        }
    }

    /// Arbitrarily nested composite variable assignment (`v.lanes(0).hdr.valid := '1';`,
    /// `v.rf(2)(3) := '1';`, `v.lanes(0).data(11 downto 10) := "10";`).
    fn assign_var_nested(
        &mut self,
        target: ExprId,
        val: SimVal,
        locals: &mut HashMap<Symbol, SimVal>,
    ) {
        enum VarStep {
            Field(Symbol),
            Index(i64),
            Slice(i64, Dir, i64),
        }
        let mut steps: Vec<VarStep> = Vec::new();
        let mut cur = target;
        let root_sym = loop {
            match self.hir().expr(cur).kind.clone() {
                Expr::Name(sym) => break sym,
                Expr::Selected { prefix, field } => {
                    steps.push(VarStep::Field(field));
                    cur = prefix;
                }
                Expr::IndexedOrCall { prefix, args } => {
                    for arg in args.iter().rev() {
                        let Some(idx_e) = arg.actual else { return };
                        let idx = self.eval_expr(idx_e, locals).to_int().unwrap_or(0);
                        if self.state.stopped {
                            return;
                        }
                        steps.push(VarStep::Index(idx));
                    }
                    cur = prefix;
                }
                Expr::Slice { prefix, range } => {
                    let (sl, sdir, sr) = self.eval_range_bounds(self.file_idx, &range, locals, 0);
                    if self.state.stopped {
                        return;
                    }
                    steps.push(VarStep::Slice(sl, sdir, sr));
                    cur = prefix;
                }
                _ => return,
            }
        };
        steps.reverse();
        if steps.is_empty() {
            return;
        }
        enum SlotRoot {
            Local(Symbol),
            Heap(u32),
        }
        let mut root = SlotRoot::Local(root_sym);
        let mut step_idx = 0usize;
        let mut derefs = 0usize;
        let last_idx = steps.len() - 1;

        'walk: loop {
            let mut slot: &mut SimVal = match root {
                SlotRoot::Local(sym) => match locals.get_mut(&sym) {
                    Some(v) => v,
                    None => return,
                },
                SlotRoot::Heap(aid) => match self.state.heap.get_mut(aid) {
                    Some(v) => v,
                    None => return,
                },
            };

            while step_idx < last_idx {
                if let SimVal::Access(aid) = *slot {
                    derefs += 1;
                    if derefs > 64 {
                        return;
                    }
                    if let VarStep::Field(f) = &steps[step_idx]
                        && self.design.interner.resolve(*f).eq_ignore_ascii_case("all")
                    {
                        step_idx += 1;
                    }
                    root = SlotRoot::Heap(aid);
                    continue 'walk;
                }
                match &steps[step_idx] {
                    VarStep::Field(f) => {
                        if let SimVal::Record(fields) = slot {
                            if let Some((_, fv)) = fields.iter_mut().find(|(k, _)| *k == *f) {
                                slot = fv;
                                step_idx += 1;
                            } else {
                                return;
                            }
                        } else {
                            return;
                        }
                    }
                    VarStep::Index(idx) => {
                        if let SimVal::Array {
                            elems, left, dir, ..
                        } = slot
                        {
                            let pos = match dir {
                                Dir::Downto => *left - *idx,
                                Dir::To => *idx - *left,
                            };
                            if let Ok(p) = usize::try_from(pos)
                                && let Some(el) = elems.get_mut(p)
                            {
                                slot = el;
                                step_idx += 1;
                            } else {
                                return;
                            }
                        } else {
                            return;
                        }
                    }
                    VarStep::Slice(..) => return,
                }
            }

            if let SimVal::Access(aid) = *slot {
                derefs += 1;
                if derefs > 64 {
                    return;
                }
                let is_all = matches!(
                    &steps[last_idx],
                    VarStep::Field(f) if self.design.interner.resolve(*f).eq_ignore_ascii_case("all")
                );
                if is_all {
                    if let Some(cell) = self.state.heap.get_mut(aid) {
                        *cell = slide_to_existing(cell, val);
                    }
                    return;
                }
                root = SlotRoot::Heap(aid);
                continue 'walk;
            }

            match &steps[last_idx] {
                VarStep::Field(f) => {
                    if !matches!(slot, SimVal::Record(_)) {
                        *slot = SimVal::Record(Vec::new());
                    }
                    if let SimVal::Record(fields) = slot {
                        if let Some((_, existing)) = fields.iter_mut().find(|(k, _)| *k == *f) {
                            let new_v = match (&*existing, val) {
                                (
                                    SimVal::LogicVec {
                                        left,
                                        dir,
                                        right,
                                        signed,
                                        ..
                                    },
                                    SimVal::LogicVec { bits, .. },
                                ) => SimVal::LogicVec {
                                    bits,
                                    left: *left,
                                    dir: *dir,
                                    right: *right,
                                    signed: *signed,
                                },
                                (ex @ SimVal::Array { .. }, v @ SimVal::Array { .. }) => {
                                    slide_to_existing(ex, v)
                                }
                                (SimVal::Record(ex_fields), SimVal::Array { elems, .. }) => {
                                    SimVal::Record(
                                        ex_fields
                                            .iter()
                                            .enumerate()
                                            .map(|(i, (fnm, fv))| {
                                                (
                                                    *fnm,
                                                    elems.get(i).cloned().unwrap_or_else(|| fv.clone()),
                                                )
                                            })
                                            .collect(),
                                    )
                                }
                                (SimVal::Record(ex_fields), SimVal::OthersVal(inner)) => {
                                    SimVal::Record(
                                        ex_fields
                                            .iter()
                                            .map(|(fnm, _)| (*fnm, (*inner).clone()))
                                            .collect(),
                                    )
                                }
                                (_, v) => v,
                            };
                            *existing = new_v;
                        } else {
                            fields.push((*f, val));
                        }
                    }
                }
                VarStep::Index(idx) => match slot {
                    SimVal::LogicVec {
                        bits, left, dir, ..
                    } => {
                        let pos = match dir {
                            Dir::Downto => *left - *idx,
                            Dir::To => *idx - *left,
                        };
                        if let (Ok(p), SimVal::Logic(l)) = (usize::try_from(pos), val)
                            && p < bits.len()
                        {
                            bits[p] = l;
                        }
                    }
                    SimVal::Array {
                        elems, left, dir, ..
                    } => {
                        let pos = match dir {
                            Dir::Downto => *left - *idx,
                            Dir::To => *idx - *left,
                        };
                        if let Ok(p) = usize::try_from(pos)
                            && p < elems.len()
                        {
                            elems[p] = slide_to_existing(&elems[p], val);
                        }
                    }
                    SimVal::Str(s) => {
                        set_vhdl_str_char(s, *idx, &val);
                    }
                    _ => {}
                },
                VarStep::Slice(sl, sdir, sr) => {
                    if let SimVal::Str(dst) = slot {
                        let src_s = val.to_bit_string();
                        let src_bytes = src_s.as_bytes();
                        let mut dst_bytes = std::mem::take(dst).into_bytes();
                        let step = if *sdir == Dir::To { 1 } else { -1 };
                        let mut cur = *sl;
                        let mut si = 0usize;
                        loop {
                            if (step > 0 && cur > *sr) || (step < 0 && cur < *sr) {
                                break;
                            }
                            let pos = (cur - 1).max(0) as usize;
                            if pos >= dst_bytes.len() {
                                dst_bytes.resize(pos + 1, b' ');
                            }
                            if let Some(&b) = src_bytes.get(si) {
                                dst_bytes[pos] = b;
                            }
                            si += 1;
                            cur += step;
                        }
                        *dst = String::from_utf8_lossy(&dst_bytes).into_owned();
                    } else if let SimVal::LogicVec {
                        bits, left, dir, ..
                    } = slot
                    {
                        let src_bits: SmallBits = match val {
                            SimVal::LogicVec { bits: b, .. } => b,
                            SimVal::Str(s) => {
                                let mut b = SmallBits::new();
                                for c in s.chars() {
                                    if let Some(l) = Logic9::from_char(c) {
                                        b.push(l);
                                    }
                                }
                                b
                            }
                            _ => return,
                        };
                        let step = if *sdir == Dir::To { 1 } else { -1 };
                        let mut cur_i = *sl;
                        for &b in src_bits.iter() {
                            let pos = match dir {
                                Dir::Downto => *left - cur_i,
                                Dir::To => cur_i - *left,
                            };
                            if let Ok(p) = usize::try_from(pos)
                                && p < bits.len()
                            {
                                bits[p] = b;
                            }
                            cur_i += step;
                        }
                    } else if let SimVal::Array {
                        elems, left, dir, ..
                    } = slot
                    {
                        if let SimVal::Array {
                            elems: src_elems, ..
                        } = val
                        {
                            let step = if *sdir == Dir::To { 1 } else { -1 };
                            let mut cur_i = *sl;
                            for item in src_elems {
                                let pos = match *dir {
                                    Dir::Downto => *left - cur_i,
                                    Dir::To => cur_i - *left,
                                };
                                if let Ok(p) = usize::try_from(pos)
                                    && p < elems.len()
                                {
                                    elems[p] = slide_to_existing(&elems[p], item);
                                }
                                cur_i += step;
                            }
                        }
                    }
                }
            }
            break;
        }
    }

    pub(crate) fn handle_report(&mut self, severity: &str, msg: &str) {
        let sev_low = severity.to_ascii_lowercase();
        let label = match sev_low.as_str() {
            "warning" => "Warning",
            "error" => {
                self.state.errors += 1;
                "Error"
            }
            "failure" => {
                self.state.errors += 1;
                self.state.stopped = true;
                self.state.exit_code = 1;
                "Failure"
            }
            _ => "Note",
        };
        let init = if self.state.in_init { "(init): " } else { "" };
        self.emit_line(format!(
            "** {label}: {init}{msg} (@ {} ns)",
            self.state.now_fs / 1_000_000
        ));
    }

    pub fn choices_match(
        &mut self,
        sel: &SimVal,
        choices: &[Choice],
        locals: &mut HashMap<Symbol, SimVal>,
    ) -> bool {
        self.choices_match_mode(sel, choices, locals, false)
    }

    pub fn choices_match_mode(
        &mut self,
        sel: &SimVal,
        choices: &[Choice],
        locals: &mut HashMap<Symbol, SimVal>,
        matching: bool,
    ) -> bool {
        for ch in choices {
            match ch {
                Choice::Others => return true,
                Choice::Expr(e) => {
                    let v = self.eval_expr(*e, locals);
                    if matching {
                        if simval_std_match(sel, &v) {
                            return true;
                        }
                    } else if values_equal(sel, &v) {
                        return true;
                    }
                }
                Choice::Range(r) => {
                    // Handle character ranges in `case c is when '0' to '9' => ...`
                    if let RangeHir::Bounds { lhs, rhs, .. } = r {
                        let sel_ch = match sel {
                            SimVal::Str(s) if s.len() == 1 => Some(s.as_bytes()[0]),
                            SimVal::Logic(l) => Some(l.to_char() as u8),
                            _ => None,
                        };
                        if let Some(sc) = sel_ch {
                            let lv = self.eval_expr(*lhs, locals);
                            let rv = self.eval_expr(*rhs, locals);
                            let lch = match lv {
                                SimVal::Str(s) if s.len() == 1 => Some(s.as_bytes()[0]),
                                SimVal::Logic(l) => Some(l.to_char() as u8),
                                _ => None,
                            };
                            let rch = match rv {
                                SimVal::Str(s) if s.len() == 1 => Some(s.as_bytes()[0]),
                                SimVal::Logic(l) => Some(l.to_char() as u8),
                                _ => None,
                            };
                            if let (Some(a), Some(b)) = (lch, rch) {
                                if sc >= a.min(b) && sc <= a.max(b) {
                                    return true;
                                }
                                continue;
                            }
                        }
                    }
                    let (l, _, hi) = self.eval_range_bounds(self.file_idx, r, locals, 0);
                    let lo = l.min(hi);
                    let hi = l.max(hi);
                    if let Some(n) = sel.to_int()
                        && n >= lo && n <= hi {
                            return true;
                        }
                }
            }
        }
        false
    }

    pub fn collect_sig_refs(&self, file_idx: usize, expr_id: ExprId, out: &mut Vec<SigId>) {
        self.collect_sig_refs_in(file_idx, expr_id, &HashMap::default(), out);
    }

    pub fn collect_sig_refs_in(
        &self,
        file_idx: usize,
        expr_id: ExprId,
        locals: &HashMap<Symbol, SimVal>,
        out: &mut Vec<SigId>,
    ) {
        match &self.design.hir_files[file_idx].expr(expr_id).kind {
            Expr::Name(s) => {
                if let Some(SimVal::SignalRef(sid) | SimVal::SignalElemRef(sid, _) | SimVal::SignalSubRef(sid, ..)) = locals.get(s) {
                    if !out.contains(sid) {
                        out.push(*sid);
                    }
                    return;
                }
                if let Some(sid) = self.design.resolve_signal(self.inst_id, *s)
                    && !out.contains(&sid) {
                        out.push(sid);
                    }
            }
            Expr::Selected { prefix, .. }
            | Expr::Slice { prefix, .. }
            | Expr::Attr { prefix, .. } => self.collect_sig_refs_in(file_idx, *prefix, locals, out),
            Expr::IndexedOrCall { prefix, args } => {
                self.collect_sig_refs_in(file_idx, *prefix, locals, out);
                for a in args {
                    if let Some(ae) = a.actual {
                        self.collect_sig_refs_in(file_idx, ae, locals, out);
                    }
                }
            }
            Expr::Unary { rhs, .. } => self.collect_sig_refs_in(file_idx, *rhs, locals, out),
            Expr::Binary { lhs, rhs, .. } => {
                self.collect_sig_refs_in(file_idx, *lhs, locals, out);
                self.collect_sig_refs_in(file_idx, *rhs, locals, out);
            }
            Expr::Paren(e) | Expr::Qualified { expr: e, .. } => {
                self.collect_sig_refs(file_idx, *e, out)
            }
            Expr::Aggregate(elems) => {
                for el in elems {
                    self.collect_sig_refs(file_idx, el.value, out);
                }
            }
            Expr::ExternalName { path, .. } => {
                if let Some(sid) = self.design.resolve_external_signal(self.inst_id, path)
                    && !out.contains(&sid)
                {
                    out.push(sid);
                }
            }
            _ => {}
        }
    }

    /// Convert a named constant/generic, coercing a typeless string actual to the
    /// formal bit/logic-vector range when the object is a vector generic.
    fn const_to_simval_named(&self, sym: Symbol, cv: &ConstVal) -> SimVal {
        let v = const_to_simval(cv);
        let SimVal::Str(ref s) = v else {
            return v;
        };
        let Some((left, dir, right, signed)) = self.generic_vector_bounds(sym) else {
            return v;
        };
        match SimVal::from_bin_str(s, signed) {
            Some(SimVal::LogicVec { bits, signed: sig, .. }) => SimVal::LogicVec {
                bits,
                left,
                dir,
                right,
                signed: sig || signed,
            },
            Some(other) => other,
            None => v,
        }
    }

    /// Static index range of a vector generic on the current instance, if any.
    /// Cheap reject when the instance has no generics or `sym` is not one of them.
    fn generic_vector_bounds(&self, sym: Symbol) -> Option<(i64, Dir, i64, bool)> {
        let inst = self.design.instance(self.inst_id);
        if inst.generics.is_empty() {
            return None;
        }
        let gname = self.design.interner.resolve(sym);
        if !inst.generics.contains_key(gname)
            && !inst
                .generics
                .keys()
                .any(|k| k.eq_ignore_ascii_case(gname))
        {
            return None;
        }
        let ename = inst.entity_name.as_str();
        for hir in &self.design.hir_files {
            for unit in &hir.units {
                let UnitKind::Entity(e) = &unit.unit else {
                    continue;
                };
                if !self
                    .design
                    .interner
                    .resolve(e.name)
                    .eq_ignore_ascii_case(ename)
                {
                    continue;
                }
                for g in &e.generics {
                    if !g.names.contains(&sym)
                        && !g.names.iter().any(|&n| {
                            self.design
                                .interner
                                .resolve(n)
                                .eq_ignore_ascii_case(gname)
                        })
                    {
                        continue;
                    }
                    let tm = g.subtype.type_mark.last()?;
                    let tname = self.design.interner.resolve(*tm);
                    let signed = matches!(tname, "signed" | "unresolved_signed")
                        || self.design.vector_subtypes.get(tm) == Some(&true);
                    let is_vec = signed
                        || matches!(
                            tname,
                            "bit_vector"
                                | "std_logic_vector"
                                | "std_ulogic_vector"
                                | "unsigned"
                                | "unresolved_unsigned"
                                | "u_signed"
                                | "u_unsigned"
                        )
                        || self.design.vector_subtypes.contains_key(tm);
                    if !is_vec {
                        return None;
                    }
                    if let Some(range) = g
                        .subtype
                        .index_constraints
                        .first()
                        .and_then(|v| v.first())
                    {
                        if let Some((left, dir, right)) = static_index_range_bounds(hir, range) {
                            return Some((left, dir, right, signed));
                        }
                    }
                    // Unconstrained vector formal: use the typeless actual as (L-1 downto 0).
                    let n = inst
                        .generics
                        .get(gname)
                        .or_else(|| {
                            inst.generics
                                .iter()
                                .find(|(k, _)| k.eq_ignore_ascii_case(gname))
                                .map(|(_, v)| v)
                        })
                        .and_then(|cv| match cv {
                            ConstVal::Str(s) | ConstVal::Bits(s) => Some(s.len() as i64),
                            ConstVal::Array { elems, .. } => Some(elems.len() as i64),
                            _ => None,
                        })
                        .unwrap_or(0);
                    return Some(((n - 1).max(0), Dir::Downto, 0, signed));
                }
            }
        }
        None
    }

    #[cold]
    #[inline(never)]
    fn string_index_error_cold(&mut self, idx: i64) {
        self.state.report_runtime_error(format!(
            "index {idx} outside of NATURAL range 1 to 2147483647"
        ));
    }

    fn checked_eval_slice(
        &mut self,
        file_idx: usize,
        prefix_sym: Option<Symbol>,
        base: &SimVal,
        s_left: i64,
        s_dir: Dir,
        s_right: i64,
    ) -> SimVal {
        if self.state.strict_runtime
            && let Some(msg) = self.slice_bounds_error(file_idx, prefix_sym, base, s_left, s_dir, s_right)
        {
            self.state.report_runtime_error(msg);
            return SimVal::Null;
        }
        eval_slice(base, s_left, s_dir, s_right)
    }

    /// Direction and (for a non-null slice) bounds of `s_left`/`s_right` against the prefix.
    /// The compare is a handful of integer tests; formatting is cold.
    #[inline]
    fn slice_bounds_error(
        &self,
        _file_idx: usize,
        prefix_sym: Option<Symbol>,
        base: &SimVal,
        s_left: i64,
        s_dir: Dir,
        s_right: i64,
    ) -> Option<String> {
        let is_null = match s_dir {
            Dir::To => s_left > s_right,
            Dir::Downto => s_left < s_right,
        };
        // IEEE 1076: a null slice is legal even if the direction differs or a
        // bound lies outside the prefix range. Only non-null slices are checked.
        if is_null {
            return None;
        }
        let (pleft, pdir, pright, plen) = match base {
            SimVal::LogicVec {
                bits, left, dir, right, ..
            } => (*left, *dir, *right, bits.len()),
            SimVal::Array {
                elems, left, dir, right, ..
            } => (*left, *dir, *right, elems.len()),
            SimVal::Str(s) => (1, Dir::To, s.len() as i64, s.len()),
            _ => return None,
        };
        if s_dir != pdir {
            return Some(slice_dir_error_cold(s_dir, pdir));
        }
        let in_range = |i: i64| match pdir {
            Dir::To => i >= pleft && i <= pright,
            Dir::Downto => i <= pleft && i >= pright,
        };
        let bad = if !in_range(s_left) {
            s_left
        } else if !in_range(s_right) {
            s_right
        } else {
            return None;
        };
        Some(index_error_text(
            self.design,
            self.proc_id,
            None,
            prefix_sym,
            bad,
            pleft,
            pdir == Dir::To,
            plen,
        ))
    }

    fn check_case_expr_length<B>(
        &mut self,
        sv: &SimVal,
        alts: &[(Vec<Choice>, B)],
        span: Span,
    ) {
        if !self.state.strict_runtime {
            return;
        }
        let Some(got) = Self::simval_array_len(sv) else {
            return;
        };
        let Some(want) = alts.iter().find_map(|(choices, _)| {
            choices.iter().find_map(|c| self.static_choice_array_len(c))
        }) else {
            return;
        };
        if got == want as i64 {
            return;
        }
        self.case_expr_len_error_cold(got, want, span);
    }

    fn static_choice_array_len(&self, choice: &Choice) -> Option<usize> {
        let Choice::Expr(e) = choice else {
            return None;
        };
        match &self.design.hir_files[self.file_idx].expr(*e).kind {
            Expr::StringLit(s) => Some(s.len()),
            Expr::BitStringLit(s) => {
                let v = crate::value::parse_bit_string_literal(s);
                Self::simval_array_len(&v).map(|n| n as usize)
            }
            Expr::Aggregate(elems)
                if elems.iter().all(|el| el.choices.is_empty()) =>
            {
                Some(elems.len())
            }
            _ => None,
        }
    }

    #[cold]
    #[inline(never)]
    fn case_expr_len_error_cold(&mut self, got: i64, want: usize, span: Span) {
        self.state.report_runtime_error_at(
            format!("expression length {got} does not match case choice length {want}"),
            span,
        );
    }

    #[cold]
    #[inline(never)]
    fn scalar_range_error_cold(&mut self, n: i64, typ: Symbol, lo: i64, hi: i64) {
        let tname = self.design.interner.resolve(typ).to_ascii_uppercase();
        self.state.report_runtime_error(format!(
            "value {n} outside of {tname} range {lo} to {hi}"
        ));
    }

    fn type_or_subtype_decl_span(&self, typ: Symbol) -> Option<Span> {
        for (_, ds, _) in self.nested_decls.iter().rev() {
            for d in ds.iter() {
                match d {
                    Decl::Type { name, span, .. } | Decl::Subtype { name, span, .. }
                        if *name == typ =>
                    {
                        return Some(*span);
                    }
                    _ => {}
                }
            }
        }
        if let Some(proc) = self.design.processes.get(self.proc_id.0 as usize)
            && let ElabProcKind::Sequential { decls, .. } = &proc.kind
        {
            for d in decls {
                match d {
                    Decl::Type { name, span, .. } | Decl::Subtype { name, span, .. }
                        if *name == typ =>
                    {
                        return Some(*span);
                    }
                    _ => {}
                }
            }
        }
        None
    }

    fn agg_elem_assoc_span(&self, file_idx: usize, el: &AggElem) -> Span {
        let hir = &self.design.hir_files[file_idx];
        let mut sp = hir.expr(el.value).span;
        for ch in &el.choices {
            match ch {
                Choice::Expr(ce) => sp = sp.merge(hir.expr(*ce).span),
                Choice::Range(r) => {
                    let rsp = match r {
                        RangeHir::Bounds { span, .. }
                        | RangeHir::Attr { span, .. }
                        | RangeHir::Unconstrained { span, .. } => *span,
                    };
                    sp = sp.merge(rsp);
                }
                Choice::Others => {}
            }
        }
        sp
    }

    /// Named aggregate of an array of unconstrained vectors: every element must
    /// have the same length (NVC array15). The first composite element sets
    /// the expected length.
    #[cold]
    #[inline(never)]
    fn report_named_array_elem_len_mismatch(
        &mut self,
        file_idx: usize,
        elems: &[AggElem],
        out: &[SimVal],
        amin: i64,
    ) -> bool {
        let Some(expected) = out.iter().find_map(Self::simval_array_len) else {
            return false;
        };
        let expected = expected as usize;
        let mut mismatch: Option<(usize, Span)> = None;
        for el in elems {
            let mut indices: Vec<i64> = Vec::new();
            for ch in &el.choices {
                match ch {
                    Choice::Expr(ce) => {
                        if let Some(idx) = static_int_expr(&self.design.hir_files[file_idx], *ce) {
                            indices.push(idx);
                        }
                    }
                    Choice::Range(r) => {
                        if let Some((l, d, rgt)) =
                            static_index_range_bounds(&self.design.hir_files[file_idx], r)
                        {
                            let (lo, hi) = if d == Dir::To { (l, rgt) } else { (rgt, l) };
                            if lo <= hi && (hi - lo) <= 4096 {
                                indices.extend(lo..=hi);
                            }
                        }
                    }
                    Choice::Others => {}
                }
            }
            for idx in indices {
                let pos = (idx - amin) as usize;
                if pos < out.len()
                    && let Some(got) = Self::simval_array_len(&out[pos])
                    && got as usize != expected
                {
                    mismatch = Some((got as usize, self.agg_elem_assoc_span(file_idx, el)));
                    break;
                }
            }
            if mismatch.is_some() {
                break;
            }
        }
        if mismatch.is_none() {
            for v in out {
                if let Some(got) = Self::simval_array_len(v)
                    && got as usize != expected
                {
                    mismatch = Some((got as usize, Span::DUMMY));
                    break;
                }
            }
        }
        let Some((got, span)) = mismatch else {
            return false;
        };
        let msg = format!("choice length {got} does not match expected length {expected}");
        if span == Span::DUMMY {
            self.state.report_runtime_error(msg);
        } else {
            self.state.report_runtime_error_at(msg, span);
        }
        true
    }

    /// Flattened positional aggregate longer (or shorter) than the target
    /// (NVC bounds34). Gold uses the flattened length as the out-of-range index.
    #[cold]
    #[inline(never)]
    fn report_flattened_aggregate_len_error(
        &mut self,
        spliced_len: usize,
        left: i64,
        right: i64,
        span: Span,
    ) {
        let lo = left.min(right);
        let hi = left.max(right);
        self.state.report_runtime_error_at(
            format!("index {spliced_len} outside of INTEGER range {lo} to {hi}"),
            span,
        );
    }

    /// Builtin type conversion for IEEE vectors. Applies the NATURAL-index
    /// check (NVC issue617) after preserving the operand's bounds.
    fn builtin_ieee_vector_conv(&mut self, args: &[SimVal], signed: bool) -> Option<SimVal> {
        let converted = match args.first()?.clone() {
            SimVal::LogicVec {
                bits,
                left,
                dir,
                right,
                ..
            } => SimVal::LogicVec {
                bits,
                left,
                dir,
                right,
                signed,
            },
            other => other,
        };
        if self.report_if_outside_natural_index_val(&converted) {
            return Some(SimVal::Null);
        }
        Some(converted)
    }

    /// Type conversion to a NATURAL-indexed IEEE vector (`bit_vector(sfixed(31 downto -32))`,
    /// NVC issue617). Null ranges are legal even when both bounds are negative.
    fn report_if_outside_natural_index(&mut self, typ: Symbol, val: &SimVal) -> bool {
        let is_natural = matches!(
            self.design.interner.resolve(typ),
            "bit_vector"
                | "std_logic_vector"
                | "std_ulogic_vector"
                | "unsigned"
                | "unresolved_unsigned"
                | "u_unsigned"
                | "signed"
                | "unresolved_signed"
        );
        is_natural && self.report_if_outside_natural_index_val(val)
    }

    fn report_if_outside_natural_index_val(&mut self, val: &SimVal) -> bool {
        let (left, right, len) = match val {
            SimVal::LogicVec { left, right, bits, .. } => (*left, *right, bits.len()),
            SimVal::Array { left, right, elems, .. } => (*left, *right, elems.len()),
            _ => return false,
        };
        if len == 0 {
            return false;
        }
        let max = i32::MAX as i64;
        if left >= 0 && right >= 0 && left <= max && right <= max {
            return false;
        }
        self.report_outside_natural_index_cold(left, right)
    }

    #[cold]
    #[inline(never)]
    fn report_outside_natural_index_cold(&mut self, left: i64, right: i64) -> bool {
        let max = i32::MAX as i64;
        let idx = if left < 0 || left > max { left } else { right };
        self.state.report_runtime_error(format!(
            "index {idx} outside of INTEGER range 0 to 2147483647"
        ));
        true
    }

    /// True when `v` carries a real array/vector constraint, not the
    /// unconstrained 1-element 0-to-0 / 0-downto-0 placeholder.
    fn record_field_is_constrained_target(v: &SimVal) -> bool {
        match v {
            SimVal::LogicVec {
                bits, left, right, ..
            } => !(bits.len() == 1 && *left == 0 && *right == 0),
            SimVal::Array {
                elems, left, right, ..
            } => !(elems.len() == 1 && *left == 0 && *right == 0),
            SimVal::Str(s) => !s.is_empty(),
            _ => false,
        }
    }

    /// Unconstrained record out-formal inherits the actual's field constraints
    /// (NVC bounds33). A later assignment must not change a field's length.
    #[cold]
    #[inline(never)]
    fn record_assign_field_len_mismatch(
        &mut self,
        existing: &[(Symbol, SimVal)],
        newf: &[(Symbol, SimVal)],
    ) -> bool {
        for (name, nv) in newf {
            let Some((_, ev)) = existing.iter().find(|(n, _)| n == name) else {
                continue;
            };
            // An unconstrained field may still have a 1-element 0-to-0 / 0-downto-0
            // placeholder when element constraints were not applied (or not inherited).
            // That is not a constrained target (gna issue807); overwriting it is legal.
            if !Self::record_field_is_constrained_target(ev) {
                continue;
            }
            let Some(alen) = Self::simval_array_len(nv) else {
                continue;
            };
            let Some(elen) = Self::simval_array_len(ev) else {
                continue;
            };
            if alen != elen {
                self.state.report_runtime_error(format!(
                    "value length {alen} does not match target length {elen}"
                ));
                return true;
            }
        }
        false
    }

    #[cold]
    #[inline(never)]
    fn value_attr_range_error_cold(
        &mut self,
        n: i64,
        tname: &str,
        lo: i64,
        hi: i64,
        typ: Option<Symbol>,
    ) {
        self.state.report_runtime_error(format!(
            "value {n} outside of {} range {lo} to {hi}",
            tname.to_ascii_uppercase()
        ));
        if let Some(sym) = typ
            && let Some(sp) = self.type_or_subtype_decl_span(sym)
        {
            self.state.attach_span_to_last_error(sp);
        }
        self.state
            .push_trace_frame(&format!("Attribute {}'VALUE", tname.to_ascii_uppercase()));
    }
}

// Note: fix `pending_probe_wait` cleanly — `p_wait_until_eq` pushes directly onto
// `self.state.procs[pid].stack` which we merge back in `step_stack`!

fn static_int_expr(hir: &forkline_hir::FileHir, e: ExprId) -> Option<i64> {
    match hir.expr(e).kind {
        Expr::IntLit(n) => Some(n),
        Expr::Unary {
            op: forkline_hir::UnaryOp::Minus,
            rhs,
        } => static_int_expr(hir, rhs).map(|n| -n),
        _ => None,
    }
}

fn static_index_range_bounds(
    hir: &forkline_hir::FileHir,
    range: &RangeHir,
) -> Option<(i64, Dir, i64)> {
    let RangeHir::Bounds { lhs, dir, rhs, .. } = range else {
        return None;
    };
    Some((static_int_expr(hir, *lhs)?, *dir, static_int_expr(hir, *rhs)?))
}

fn static_index_range_len(hir: &forkline_hir::FileHir, range: &RangeHir) -> Option<i64> {
    let (l, d, r) = static_index_range_bounds(hir, range)?;
    Some(match d {
        Dir::To => (r - l + 1).max(0),
        Dir::Downto => (l - r + 1).max(0),
    })
}

fn type_marks_agree(ret: &[Symbol], expected: &[Symbol]) -> bool {
    match (ret.last(), expected.last()) {
        (Some(r), Some(e)) if r == e => {
            if ret.len() >= 2 && expected.len() >= 2 {
                ret[ret.len() - 2] == expected[expected.len() - 2]
            } else {
                true
            }
        }
        _ => false,
    }
}

fn frame_stmt_idx(f: &ExecFrame) -> usize {
    match *f {
        ExecFrame::Block { stmt_idx }
        | ExecFrame::IfBranch { stmt_idx, .. }
        | ExecFrame::CaseBranch { stmt_idx, .. }
        | ExecFrame::Loop { stmt_idx, .. }
        | ExecFrame::ProcCall { stmt_idx, .. } => stmt_idx,
        ExecFrame::ProbeWaitEq { .. } => 0,
    }
}

fn advance_top(stack: &mut [ExecFrame]) {
    if let Some(top) = stack.last_mut() {
        match top {
            ExecFrame::Block { stmt_idx }
            | ExecFrame::IfBranch { stmt_idx, .. }
            | ExecFrame::CaseBranch { stmt_idx, .. }
            | ExecFrame::Loop { stmt_idx, .. }
            | ExecFrame::ProcCall { stmt_idx, .. } => *stmt_idx += 1,
            ExecFrame::ProbeWaitEq { .. } => {}
        }
    }
}

fn advance_parent(stack: &mut [ExecFrame]) {
    advance_top(stack);
}

fn resolve_active_stmts<'a>(root: &'a [SeqStmt], stack: &'a [ExecFrame]) -> Option<&'a [SeqStmt]> {
    // Start from the innermost ProcCall frame if present, otherwise from `root`.
    let start_frame = stack
        .iter()
        .rposition(|f| matches!(f, ExecFrame::ProcCall { .. }))
        .unwrap_or(0);
    let mut cur: &'a [SeqStmt] = match &stack[start_frame] {
        ExecFrame::ProcCall { body, .. } => body.as_slice(),
        _ => root,
    };
    for i in (start_frame + 1)..stack.len() {
        let parent_idx = frame_stmt_idx(&stack[i - 1]);
        let stmt = cur.get(parent_idx)?;
        match (&stack[i], stmt) {
            (
                ExecFrame::IfBranch { branch, .. },
                SeqStmt::If {
                    then_stmts,
                    elsifs,
                    else_stmts,
                    ..
                },
            ) => {
                if *branch == 0 {
                    cur = then_stmts;
                } else if *branch <= elsifs.len() {
                    cur = &elsifs[*branch - 1].1;
                } else {
                    cur = else_stmts;
                }
            }
            (ExecFrame::CaseBranch { alt_idx, .. }, SeqStmt::Case { alts, .. }) => {
                cur = &alts.get(*alt_idx)?.1;
            }
            (ExecFrame::Loop { .. }, SeqStmt::Loop { body, .. }) => {
                cur = body;
            }
            _ => return None,
        }
    }
    Some(cur)
}

fn resolve_parent_stmt<'a>(root: &'a [SeqStmt], stack: &'a [ExecFrame]) -> Option<&'a SeqStmt> {
    let stmts = resolve_active_stmts(root, stack)?;
    let idx = frame_stmt_idx(stack.last()?);
    stmts.get(idx)
}

fn const_to_simval(cv: &ConstVal) -> SimVal {
    match cv {
        ConstVal::Int(n) => SimVal::Int(*n),
        ConstVal::Real(r) => SimVal::Real(*r),
        ConstVal::Bool(b) => SimVal::Bool(*b),
        ConstVal::TimeFs(t) => SimVal::TimeFs(*t),
        ConstVal::Enum { idx, .. } => SimVal::Enum(*idx, idx.to_string()),
        ConstVal::Str(s) => SimVal::Str(s.clone()),
        ConstVal::Logic(c) => logic9_from_std_logic_char(&c.to_string())
            .map(SimVal::Logic)
            .unwrap_or_else(|| SimVal::Str(c.to_string())),
        ConstVal::Bits(s) => SimVal::from_bin_str(s, false).unwrap_or_else(|| SimVal::Str(s.clone())),
        ConstVal::FloatBits {
            bits,
            exp_w,
            frac_w,
        } => match SimVal::from_bin_str(bits, false) {
            Some(SimVal::LogicVec {
                bits: b, signed, ..
            }) => SimVal::LogicVec {
                bits: b,
                left: *exp_w,
                dir: forkline_hir::Dir::Downto,
                right: -*frac_w,
                signed,
            },
            Some(other) => other,
            None => SimVal::Str(bits.clone()),
        },
        ConstVal::Record(fields) => SimVal::Record(
            fields
                .iter()
                .map(|(k, v)| (*k, const_to_simval(v)))
                .collect(),
        ),
        ConstVal::Array {
            elems,
            left,
            dir,
            right,
        } => SimVal::Array {
            elems: elems.iter().map(const_to_simval).collect(),
            left: *left,
            dir: *dir,
            right: *right,
        },
    }
}

pub(crate) fn eval_unary(op: UnaryOp, rv: SimVal) -> SimVal {
    match (op, rv) {
        (UnaryOp::Plus, v) => v,
        (UnaryOp::Minus, SimVal::Int(n)) => SimVal::Int(n.wrapping_neg()),
        (UnaryOp::Minus, SimVal::Real(r)) => SimVal::Real(-r),
        (UnaryOp::Minus, SimVal::TimeFs(t)) => SimVal::TimeFs(-t),
        (
            UnaryOp::Minus,
            SimVal::LogicVec {
                bits,
                left,
                dir,
                right,
                signed,
            },
        ) => {
            let n = bits.len();
            let has_meta = bits
                .iter()
                .any(|b| !matches!(b.to_x01(), Logic9::Zero | Logic9::One));
            let out = if has_meta {
                SmallBits::filled(Logic9::X, n)
            } else {
                // Two's complement negation: invert all bits and add 1 (works for any width).
                let mut res = SmallBits::filled(Logic9::Zero, n);
                let mut carry = true;
                for i in (0..n).rev() {
                    let inv = bits[i].to_x01() == Logic9::Zero;
                    let sum = inv ^ carry;
                    carry = inv && carry;
                    res[i] = if sum { Logic9::One } else { Logic9::Zero };
                }
                res
            };
            SimVal::LogicVec {
                bits: out,
                left,
                dir,
                right,
                signed,
            }
        }
        (UnaryOp::Abs, SimVal::Int(n)) => SimVal::Int(n.wrapping_abs()),
        (UnaryOp::Abs, SimVal::Real(r)) => SimVal::Real(r.abs()),
        (
            UnaryOp::Abs,
            SimVal::LogicVec {
                bits,
                left,
                dir,
                right,
                signed,
            },
        ) => {
            let n = bits.len();
            let has_meta = bits
                .iter()
                .any(|b| !matches!(b.to_x01(), Logic9::Zero | Logic9::One));
            let out = if has_meta {
                SmallBits::filled(Logic9::X, n)
            } else if signed && n > 0 && bits[0].to_x01() == Logic9::One {
                let mut res = SmallBits::filled(Logic9::Zero, n);
                let mut carry = true;
                for i in (0..n).rev() {
                    let inv = bits[i].to_x01() == Logic9::Zero;
                    let sum = inv ^ carry;
                    carry = inv && carry;
                    res[i] = if sum { Logic9::One } else { Logic9::Zero };
                }
                res
            } else {
                bits
            };
            SimVal::LogicVec {
                bits: out,
                left,
                dir,
                right,
                signed,
            }
        }
        (UnaryOp::Not, SimVal::Bool(b)) => SimVal::Bool(!b),
        (UnaryOp::Not, SimVal::Logic(l)) => SimVal::Logic(l.not()),
        (
            UnaryOp::Not,
            SimVal::LogicVec {
                mut bits,
                left,
                dir,
                right,
                signed,
            },
        ) => {
            for b in bits.iter_mut() {
                *b = b.not();
            }
            SimVal::LogicVec {
                bits,
                left,
                dir,
                right,
                signed,
            }
        }
        (UnaryOp::Cond, v) => SimVal::Bool(v.to_bool()),
        (UnaryOp::RedXor, SimVal::LogicVec { bits, .. }) => {
            let acc = bits.iter().copied().fold(Logic9::Zero, Logic9::xor);
            SimVal::Logic(acc)
        }
        (UnaryOp::RedAnd, SimVal::LogicVec { bits, .. }) => {
            let acc = bits.iter().copied().fold(Logic9::One, Logic9::and);
            SimVal::Logic(acc)
        }
        (UnaryOp::RedOr, SimVal::LogicVec { bits, .. }) => {
            let acc = bits.iter().copied().fold(Logic9::Zero, Logic9::or);
            SimVal::Logic(acc)
        }
        (UnaryOp::RedNand, SimVal::LogicVec { bits, .. }) => {
            let acc = bits.iter().copied().fold(Logic9::One, Logic9::and).not();
            SimVal::Logic(acc)
        }
        (UnaryOp::RedNor, SimVal::LogicVec { bits, .. }) => {
            let acc = bits.iter().copied().fold(Logic9::Zero, Logic9::or).not();
            SimVal::Logic(acc)
        }
        (UnaryOp::RedXnor, SimVal::LogicVec { bits, .. }) => {
            let acc = bits.iter().copied().fold(Logic9::Zero, Logic9::xor).not();
            SimVal::Logic(acc)
        }
        (UnaryOp::Not, SimVal::Array { mut elems, left, dir, right }) => {
            for e in elems.iter_mut() {
                let cur = std::mem::replace(e, SimVal::Null);
                *e = not_logical_elem(cur);
            }
            SimVal::Array {
                elems,
                left,
                dir,
                right,
            }
        }
        (_, v) => v,
    }
}

#[inline]
fn logic9_std_match(a: Logic9, b: Logic9) -> bool {
    if a == Logic9::Dash || b == Logic9::Dash {
        return true;
    }
    matches!(
        (a.to_x01(), b.to_x01()),
        (Logic9::Zero, Logic9::Zero) | (Logic9::One, Logic9::One)
    )
}

fn simval_std_match(a: &SimVal, b: &SimVal) -> bool {
    match (a, b) {
        (SimVal::Logic(x), SimVal::Logic(y)) => logic9_std_match(*x, *y),
        (SimVal::LogicVec { bits: x, .. }, SimVal::LogicVec { bits: y, .. }) => {
            x.len() == y.len()
                && x.iter()
                    .zip(y.iter())
                    .all(|(&lx, &ly)| logic9_std_match(lx, ly))
        }
        (SimVal::LogicVec { bits, .. }, SimVal::Str(s))
        | (SimVal::Str(s), SimVal::LogicVec { bits, .. }) => {
            let parsed: Option<Vec<Logic9>> = s.chars().map(Logic9::from_char).collect();
            parsed.is_some_and(|ys| {
                bits.len() == ys.len()
                    && bits
                        .iter()
                        .zip(ys.iter())
                        .all(|(&lx, &ly)| logic9_std_match(lx, ly))
            })
        }
        (SimVal::Str(sa), SimVal::Str(sb)) => {
            let pa: Option<Vec<Logic9>> = sa.chars().map(Logic9::from_char).collect();
            let pb: Option<Vec<Logic9>> = sb.chars().map(Logic9::from_char).collect();
            match (pa, pb) {
                (Some(xa), Some(xb)) => {
                    xa.len() == xb.len()
                        && xa
                            .iter()
                            .zip(xb.iter())
                            .all(|(&lx, &ly)| logic9_std_match(lx, ly))
                }
                _ => sa == sb,
            }
        }
        _ => values_equal(a, b),
    }
}

fn eval_seq_stmt_span(stmt: &SeqStmt) -> Span {
    match stmt {
        SeqStmt::Wait { span, .. }
        | SeqStmt::SigAssign { span, .. }
        | SeqStmt::VarAssign { span, .. }
        | SeqStmt::Force { span, .. }
        | SeqStmt::Release { span, .. }
        | SeqStmt::If { span, .. }
        | SeqStmt::Case { span, .. }
        | SeqStmt::Loop { span, .. }
        | SeqStmt::Exit { span, .. }
        | SeqStmt::Next { span, .. }
        | SeqStmt::Return { span, .. }
        | SeqStmt::Assert { span, .. }
        | SeqStmt::Report { span, .. }
        | SeqStmt::Call { span, .. }
        | SeqStmt::Null { span } => *span,
    }
}

#[inline]
pub(crate) fn logic9_qeq(a: Logic9, b: Logic9) -> Logic9 {
    if a == Logic9::Dash || b == Logic9::Dash {
        return Logic9::One;
    }
    if a == Logic9::U || b == Logic9::U {
        return Logic9::U;
    }
    match (a.to_x01(), b.to_x01()) {
        (Logic9::Zero, Logic9::Zero) | (Logic9::One, Logic9::One) => Logic9::One,
        (Logic9::Zero, Logic9::One) | (Logic9::One, Logic9::Zero) => Logic9::Zero,
        _ => Logic9::X,
    }
}

fn eval_qeq(lv: &SimVal, rv: &SimVal) -> Logic9 {
    match (lv, rv) {
        (SimVal::Logic(a), SimVal::Logic(b)) => logic9_qeq(*a, *b),
        (SimVal::Logic(a), SimVal::Str(s)) | (SimVal::Str(s), SimVal::Logic(a)) => {
            if let Some(ch) = s.chars().next().filter(|_| s.chars().count() == 1)
                && let Some(b) = Logic9::from_char(ch) {
                    return logic9_qeq(*a, b);
                }
            Logic9::Zero
        }
        (
            SimVal::LogicVec {
                bits: a,
                signed: sa,
                ..
            },
            SimVal::LogicVec {
                bits: b,
                signed: sb,
                ..
            },
        ) => {
            if a.is_empty() || b.is_empty() {
                return Logic9::Zero;
            }
            if a.len() == b.len() {
                return a
                    .iter()
                    .zip(b.iter())
                    .fold(Logic9::One, |acc, (&x, &y)| acc.and(logic9_qeq(x, y)));
            }
            let is_s = *sa || *sb;
            let w = a.len().max(b.len());
            let pad_a = if is_s { a[0] } else { Logic9::Zero };
            let pad_b = if is_s { b[0] } else { Logic9::Zero };
            let mut acc = Logic9::One;
            for i in 0..w {
                let xa = if i < w - a.len() {
                    pad_a
                } else {
                    a[i - (w - a.len())]
                };
                let xb = if i < w - b.len() {
                    pad_b
                } else {
                    b[i - (w - b.len())]
                };
                acc = acc.and(logic9_qeq(xa, xb));
            }
            acc
        }
        (SimVal::LogicVec { bits, .. }, SimVal::Str(s))
        | (SimVal::Str(s), SimVal::LogicVec { bits, .. }) => {
            let Some(ys): Option<Vec<Logic9>> = s.chars().map(Logic9::from_char).collect() else {
                return Logic9::Zero;
            };
            if bits.len() != ys.len() {
                return Logic9::Zero;
            }
            bits.iter()
                .zip(ys.iter())
                .fold(Logic9::One, |acc, (&x, &y)| acc.and(logic9_qeq(x, y)))
        }
        (SimVal::Str(sa), SimVal::Str(sb)) => {
            let pa: Option<Vec<Logic9>> = sa.chars().map(Logic9::from_char).collect();
            let pb: Option<Vec<Logic9>> = sb.chars().map(Logic9::from_char).collect();
            match (pa, pb) {
                (Some(xa), Some(xb)) => {
                    if xa.len() != xb.len() {
                        Logic9::Zero
                    } else {
                        xa.iter()
                            .zip(xb.iter())
                            .fold(Logic9::One, |acc, (&x, &y)| acc.and(logic9_qeq(x, y)))
                    }
                }
                _ => {
                    if sa == sb {
                        Logic9::One
                    } else {
                        Logic9::Zero
                    }
                }
            }
        }
        _ => {
            if values_equal(lv, rv) {
                Logic9::One
            } else {
                Logic9::Zero
            }
        }
    }
}

fn eval_qrel(op: BinaryOp, lv: &SimVal, rv: &SimVal) -> Logic9 {
    let to_vec = |v: &SimVal, signed_hint: bool| -> Option<(SmallBits, bool)> {
        match v {
            SimVal::LogicVec { bits, signed, .. } => Some((bits.clone(), *signed)),
            SimVal::Str(s) => match SimVal::from_bin_str(s, signed_hint) {
                Some(SimVal::LogicVec { bits, signed, .. }) => Some((bits, signed)),
                _ => None,
            },
            _ => None,
        }
    };
    if let (SimVal::Logic(a), SimVal::Logic(b)) = (lv, rv) {
        if *a == Logic9::U || *b == Logic9::U {
            return Logic9::U;
        }
        if a.is_x() || b.is_x() {
            return Logic9::X;
        }
        let ai = u8::from(a.to_x01() == Logic9::One);
        let bi = u8::from(b.to_x01() == Logic9::One);
        let ok = match op {
            BinaryOp::QLt => ai < bi,
            BinaryOp::QLe => ai <= bi,
            BinaryOp::QGt => ai > bi,
            BinaryOp::QGe => ai >= bi,
            _ => false,
        };
        return if ok { Logic9::One } else { Logic9::Zero };
    }
    let ls_hint = matches!(lv, SimVal::LogicVec { signed: true, .. });
    let rs_hint = matches!(rv, SimVal::LogicVec { signed: true, .. });
    if let (Some((lb, ls)), Some((rb, rs))) =
        (to_vec(lv, ls_hint || rs_hint), to_vec(rv, ls_hint || rs_hint))
    {
        if lb.contains(&Logic9::Dash)
            || rb.contains(&Logic9::Dash)
            || bits_has_meta(&lb)
            || bits_has_meta(&rb)
            || lb.is_empty()
            || rb.is_empty()
        {
            return Logic9::X;
        }
        let Some(ord) = logicvec_cmp(&lb, ls, &rb, rs) else {
            return Logic9::X;
        };
        let ok = matches!(
            (op, ord),
            (BinaryOp::QLt, std::cmp::Ordering::Less)
                | (
                    BinaryOp::QLe,
                    std::cmp::Ordering::Less | std::cmp::Ordering::Equal
                )
                | (BinaryOp::QGt, std::cmp::Ordering::Greater)
                | (
                    BinaryOp::QGe,
                    std::cmp::Ordering::Greater | std::cmp::Ordering::Equal
                )
        );
        return if ok { Logic9::One } else { Logic9::Zero };
    }
    Logic9::X
}

fn eval_shift_rotate(op: BinaryOp, lv: SimVal, rv: SimVal) -> SimVal {
    let vec_lv = match lv {
        v @ SimVal::LogicVec { .. } => v,
        SimVal::Str(ref s) => match SimVal::from_bin_str(s, false) {
            Some(v) => v,
            None => return lv,
        },
        other => return other,
    };
    let SimVal::LogicVec {
        bits,
        left,
        dir,
        right,
        signed,
    } = vec_lv
    else {
        unreachable!()
    };
    let Some(n) = rv.to_int() else {
        return SimVal::LogicVec {
            bits: SmallBits::filled(Logic9::X, bits.len()),
            left,
            dir,
            right,
            signed,
        };
    };
    let len = bits.len();
    if len == 0 || n == 0 {
        return SimVal::LogicVec {
            bits,
            left,
            dir,
            right,
            signed,
        };
    }
    let (eff_op, k) = if n < 0 {
        let rev = match op {
            BinaryOp::Sll => BinaryOp::Srl,
            BinaryOp::Srl => BinaryOp::Sll,
            BinaryOp::Sla => BinaryOp::Sra,
            BinaryOp::Sra => BinaryOp::Sla,
            BinaryOp::Rol => BinaryOp::Ror,
            BinaryOp::Ror => BinaryOp::Rol,
            other => other,
        };
        (rev, n.unsigned_abs())
    } else {
        (op, n as u64)
    };
    let out = match eff_op {
        BinaryOp::Sll => {
            let mut out = SmallBits::filled(Logic9::Zero, len);
            if k < len as u64 {
                let sh = k as usize;
                for i in sh..len {
                    out[i - sh] = bits[i];
                }
            }
            out
        }
        BinaryOp::Srl => {
            let mut out = SmallBits::filled(Logic9::Zero, len);
            if k < len as u64 {
                let sh = k as usize;
                for i in 0..(len - sh) {
                    out[i + sh] = bits[i];
                }
            }
            out
        }
        BinaryOp::Sla => {
            // IEEE 1076-2008: numeric_std `signed` `sla` fills '0' (SHIFT_LEFT);
            // `bit_vector`/`std_logic_vector` replicates rightmost bit (bits[len - 1]).
            let fill = if signed { Logic9::Zero } else { bits[len - 1] };
            let mut out = SmallBits::filled(fill, len);
            if k < len as u64 {
                let sh = k as usize;
                for i in sh..len {
                    out[i - sh] = bits[i];
                }
            }
            out
        }
        BinaryOp::Sra => {
            let fill = bits[0];
            let mut out = SmallBits::filled(fill, len);
            if k < len as u64 {
                let sh = k as usize;
                for i in 0..(len - sh) {
                    out[i + sh] = bits[i];
                }
            }
            out
        }
        BinaryOp::Rol => {
            let mut out = SmallBits::filled(Logic9::Zero, len);
            let r = (k % (len as u64)) as usize;
            for i in 0..len {
                out[i] = bits[(i + r) % len];
            }
            out
        }
        BinaryOp::Ror => {
            let mut out = SmallBits::filled(Logic9::Zero, len);
            let r = (k % (len as u64)) as usize;
            for i in 0..len {
                out[(i + r) % len] = bits[i];
            }
            out
        }
        _ => bits,
    };
    SimVal::LogicVec {
        bits: out,
        left,
        dir,
        right,
        signed,
    }
}

fn is_predefined_attribute(name: &str) -> bool {
    matches!(
        name,
        "base"
            | "left"
            | "right"
            | "high"
            | "low"
            | "ascending"
            | "image"
            | "value"
            | "pos"
            | "val"
            | "succ"
            | "pred"
            | "leftof"
            | "rightof"
            | "length"
            | "range"
            | "reverse_range"
            | "element"
            | "delayed"
            | "stable"
            | "quiet"
            | "transaction"
            | "event"
            | "active"
            | "last_event"
            | "last_active"
            | "last_value"
            | "driving"
            | "driving_value"
            | "simple_name"
            | "path_name"
            | "instance_name"
            | "subtype"
            | "index"
            | "designated_subtype"
            | "foreign"
    )
}

pub(crate) fn file_imports_pkg(design: &ElaboratedDesign, file_idx: usize, name: &str) -> bool {

    design
        .file_imported_pkgs
        .get(file_idx)
        .is_some_and(|pkgs| pkgs.iter().any(|&p| design.interner.resolve(p) == name))
}

fn logicvec_range_is_null(left: i64, dir: forkline_hir::Dir, right: i64) -> bool {
    match dir {
        forkline_hir::Dir::To => right < left,
        forkline_hir::Dir::Downto => left < right,
    }
}

fn simval_is_null_vec(v: &SimVal) -> bool {
    match v {
        SimVal::LogicVec { bits, left, dir, right, .. } => {
            bits.is_empty() || logicvec_range_is_null(*left, *dir, *right)
        }
        _ => false,
    }
}

fn simval_is_meta_vec(v: &SimVal) -> bool {
    match v {
        SimVal::LogicVec { bits, .. } => !bits.is_empty() && bits_has_meta(bits),
        _ => false,
    }
}

/// Emit NUMERIC_STD null/metavalue warnings only on that compare branch.
/// Safe no-op when `state.numeric_std_warn` is false or the operands are not a null/meta compare.
#[cold]
#[inline(never)]
pub(crate) fn numeric_std_cmp_warn(state: &mut SimState, op: BinaryOp, lv: &SimVal, rv: &SimVal) {
    if !state.numeric_std_warn {
        return;
    }
    if !matches!(
        op,
        BinaryOp::Eq
            | BinaryOp::Neq
            | BinaryOp::Lt
            | BinaryOp::Le
            | BinaryOp::Gt
            | BinaryOp::Ge
    ) {
        return;
    }
    // Only warn for numeric-style vector (or vec-vs-int) compares.
    let vecish = matches!(lv, SimVal::LogicVec { .. }) || matches!(rv, SimVal::LogicVec { .. });
    if !vecish {
        return;
    }
    let null = simval_is_null_vec(lv) || simval_is_null_vec(rv);
    let meta = !null && (simval_is_meta_vec(lv) || simval_is_meta_vec(rv));
    if !null && !meta {
        return;
    }
    let kind = if null {
        "null argument"
    } else {
        "metavalue"
    };
    state.report_warning(format!(
        "NUMERIC_STD.{}: {kind} detected, returning FALSE",
        op.operator_symbol()
    ));
}

fn type_mark_of_named_object(decls: &[Decl], name: Symbol) -> Option<Symbol> {
    for d in decls {
        match d {
            Decl::Variable { names, subtype, .. }
            | Decl::Signal { names, subtype, .. }
            | Decl::Constant { names, subtype, .. }
                if names.contains(&name) =>
            {
                return subtype.type_mark.last().copied();
            }
            _ => {}
        }
    }
    None
}

fn type_mark_in_conc_stmts(stmts: &[ConcStmt], name: Symbol) -> Option<Symbol> {
    for s in stmts {
        match s {
            ConcStmt::Process { decls, .. } => {
                if let Some(t) = type_mark_of_named_object(decls, name) {
                    return Some(t);
                }
            }
            ConcStmt::Block { decls, stmts, .. } => {
                if let Some(t) = type_mark_of_named_object(decls, name) {
                    return Some(t);
                }
                if let Some(t) = type_mark_in_conc_stmts(stmts, name) {
                    return Some(t);
                }
            }
            ConcStmt::ForGenerate { body, .. } => {
                if let Some(t) = type_mark_of_named_object(&body.decls, name) {
                    return Some(t);
                }
                if let Some(t) = type_mark_in_conc_stmts(&body.stmts, name) {
                    return Some(t);
                }
            }
            ConcStmt::IfGenerate {
                branches,
                else_branch,
                ..
            } => {
                for b in branches {
                    if let Some(t) = type_mark_of_named_object(&b.body.decls, name) {
                        return Some(t);
                    }
                    if let Some(t) = type_mark_in_conc_stmts(&b.body.stmts, name) {
                        return Some(t);
                    }
                }
                if let Some(eb) = else_branch {
                    if let Some(t) = type_mark_of_named_object(&eb.decls, name) {
                        return Some(t);
                    }
                    if let Some(t) = type_mark_in_conc_stmts(&eb.stmts, name) {
                        return Some(t);
                    }
                }
            }
            ConcStmt::CaseGenerate { branches, .. } => {
                for b in branches {
                    if let Some(t) = type_mark_of_named_object(&b.body.decls, name) {
                        return Some(t);
                    }
                    if let Some(t) = type_mark_in_conc_stmts(&b.body.stmts, name) {
                        return Some(t);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn type_mark_of_named_object_in_file(
    files: &[std::sync::Arc<forkline_hir::FileHir>],
    file_idx: usize,
    name: Symbol,
) -> Option<Symbol> {
    let hir = files.get(file_idx)?;
    for u in &hir.units {
        match &u.unit {
            UnitKind::Arch(a) => {
                if let Some(t) = type_mark_of_named_object(&a.decls, name) {
                    return Some(t);
                }
                if let Some(t) = type_mark_in_conc_stmts(&a.stmts, name) {
                    return Some(t);
                }
            }
            UnitKind::Entity(e) => {
                if let Some(t) = type_mark_of_named_object(&e.decls, name) {
                    return Some(t);
                }
            }
            _ => {}
        }
    }
    None
}

fn array_is_empty(v: &SimVal) -> bool {
    match v {
        SimVal::Array { elems, .. } => elems.is_empty(),
        SimVal::LogicVec { bits, .. } => bits.is_empty(),
        SimVal::Str(s) => s.is_empty(),
        _ => false,
    }
}

pub(crate) fn eval_binary(op: BinaryOp, lv: SimVal, rv: SimVal) -> SimVal {

    match op {
        BinaryOp::Eq => SimVal::Bool(values_equal(&lv, &rv)),
        BinaryOp::Neq => SimVal::Bool(!values_equal(&lv, &rv)),
        BinaryOp::QEq => SimVal::Logic(eval_qeq(&lv, &rv)),
        BinaryOp::QNeq => SimVal::Logic(eval_qeq(&lv, &rv).not()),
        BinaryOp::QLt | BinaryOp::QLe | BinaryOp::QGt | BinaryOp::QGe => {
            SimVal::Logic(eval_qrel(op, &lv, &rv))
        }
        BinaryOp::Concat => eval_concat(lv, rv),
        BinaryOp::Sll
        | BinaryOp::Srl
        | BinaryOp::Sla
        | BinaryOp::Sra
        | BinaryOp::Rol
        | BinaryOp::Ror => eval_shift_rotate(op, lv, rv),
        BinaryOp::And | BinaryOp::Or | BinaryOp::Xor | BinaryOp::Nand | BinaryOp::Nor | BinaryOp::Xnor => {
            eval_logical_bin(op, lv, rv)
        }
        BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
            let has_fixed_or_float = matches!(&lv, SimVal::LogicVec { right, .. } if *right < 0)
                || matches!(&rv, SimVal::LogicVec { right, .. } if *right < 0);
            let res = if has_fixed_or_float
                || matches!((&lv, &rv), (SimVal::Real(_), _) | (_, SimVal::Real(_)))
            {
                let a = fixed_or_float_to_f64(&lv);
                let b = fixed_or_float_to_f64(&rv);
                match op {
                    BinaryOp::Lt => a < b,
                    BinaryOp::Le => a <= b,
                    BinaryOp::Gt => a > b,
                    BinaryOp::Ge => a >= b,
                    _ => false,
                }
            } else if matches!(
                (&lv, &rv),
                (SimVal::Str(_), SimVal::Str(_) | SimVal::Logic(_))
                    | (SimVal::Logic(_), SimVal::Str(_))
            ) {
                let a = match &lv {
                    SimVal::Str(s) => s.as_str(),
                    SimVal::Logic(l) => match l {
                        Logic9::Zero => "0",
                        Logic9::One => "1",
                        Logic9::U => "U",
                        Logic9::X => "X",
                        Logic9::Z => "Z",
                        Logic9::W => "W",
                        Logic9::L => "L",
                        Logic9::H => "H",
                        Logic9::Dash => "-",
                    },
                    _ => "",
                };
                let b = match &rv {
                    SimVal::Str(s) => s.as_str(),
                    SimVal::Logic(l) => match l {
                        Logic9::Zero => "0",
                        Logic9::One => "1",
                        Logic9::U => "U",
                        Logic9::X => "X",
                        Logic9::Z => "Z",
                        Logic9::W => "W",
                        Logic9::L => "L",
                        Logic9::H => "H",
                        Logic9::Dash => "-",
                    },
                    _ => "",
                };
                match op {
                    BinaryOp::Lt => a < b,
                    BinaryOp::Le => a <= b,
                    BinaryOp::Gt => a > b,
                    BinaryOp::Ge => a >= b,
                    _ => false,
                }
            } else if matches!((&lv, &rv), (SimVal::LogicVec { .. }, _) | (_, SimVal::LogicVec { .. })) {
                let ord = match (&lv, &rv) {
                    (
                        SimVal::LogicVec { bits: lb, signed: ls, .. },
                        SimVal::LogicVec { bits: rb, signed: rs, .. },
                    ) => logicvec_cmp(lb, *ls, rb, *rs),
                    (SimVal::LogicVec { bits: lb, signed: ls, .. }, SimVal::Int(n)) => {
                        if bits_has_meta(lb) || lb.is_empty() {
                            None
                        } else if !*ls && *n < 0 {
                            Some(std::cmp::Ordering::Greater)
                        } else {
                            let rw = lb.len().max(64);
                            let rb = int_to_bits(*n, rw, *ls);
                            logicvec_cmp(lb, *ls, &rb, *ls)
                        }
                    }
                    (SimVal::Int(n), SimVal::LogicVec { bits: rb, signed: rs, .. }) => {
                        if bits_has_meta(rb) || rb.is_empty() {
                            None
                        } else if !*rs && *n < 0 {
                            Some(std::cmp::Ordering::Less)
                        } else {
                            let lw = rb.len().max(64);
                            let lb = int_to_bits(*n, lw, *rs);
                            logicvec_cmp(&lb, *rs, rb, *rs)
                        }
                    }
                    _ => {
                        let a = lv.to_int().unwrap_or(0);
                        let b = rv.to_int().unwrap_or(0);
                        Some(a.cmp(&b))
                    }
                };
                matches!(
                    (op, ord),
                    (BinaryOp::Lt, Some(std::cmp::Ordering::Less))
                        | (BinaryOp::Le, Some(std::cmp::Ordering::Less | std::cmp::Ordering::Equal))
                        | (BinaryOp::Gt, Some(std::cmp::Ordering::Greater))
                        | (BinaryOp::Ge, Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal))
                )
            } else if let (
                SimVal::Array { elems: le, .. },
                SimVal::Array { elems: re, .. },
            ) = (&lv, &rv)
            {
                // IEEE 1076-2008 §9.2.3: lexicographic order on 1-D arrays.
                let n = le.len().min(re.len());
                let mut ord = std::cmp::Ordering::Equal;
                for i in 0..n {
                    if eval_binary(BinaryOp::Lt, le[i].clone(), re[i].clone()).to_bool() {
                        ord = std::cmp::Ordering::Less;
                        break;
                    }
                    if eval_binary(BinaryOp::Gt, le[i].clone(), re[i].clone()).to_bool() {
                        ord = std::cmp::Ordering::Greater;
                        break;
                    }
                }
                if ord == std::cmp::Ordering::Equal {
                    ord = le.len().cmp(&re.len());
                }
                matches!(
                    (op, ord),
                    (BinaryOp::Lt, std::cmp::Ordering::Less)
                        | (BinaryOp::Le, std::cmp::Ordering::Less | std::cmp::Ordering::Equal)
                        | (BinaryOp::Gt, std::cmp::Ordering::Greater)
                        | (
                            BinaryOp::Ge,
                            std::cmp::Ordering::Greater | std::cmp::Ordering::Equal
                        )
                )
            } else {
                let a = lv.to_int().unwrap_or(0);
                let b = rv.to_int().unwrap_or(0);
                match op {
                    BinaryOp::Lt => a < b,
                    BinaryOp::Le => a <= b,
                    BinaryOp::Gt => a > b,
                    BinaryOp::Ge => a >= b,
                    _ => false,
                }
            };
            SimVal::Bool(res)
        }
        BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod | BinaryOp::Rem | BinaryOp::Pow => {
            eval_arith(op, lv, rv)
        }
    }
}

fn values_equal(a: &SimVal, b: &SimVal) -> bool {
    match (a, b) {
        (SimVal::Logic(x), SimVal::Logic(y)) => x == y,
        (SimVal::Logic(l), SimVal::Str(s)) | (SimVal::Str(s), SimVal::Logic(l)) => {
            s.len() == 1 && s.as_bytes()[0] == l.to_char() as u8
        }
        (SimVal::Bool(x), SimVal::Bool(y)) => x == y,
        (SimVal::Int(x), SimVal::Int(y)) => x == y,
        (SimVal::TimeFs(x), SimVal::TimeFs(y)) => x == y,
        (SimVal::Enum(x, _), SimVal::Enum(y, _)) => x == y,
        (SimVal::Enum(pos, name), SimVal::Str(s)) | (SimVal::Str(s), SimVal::Enum(pos, name)) => {
            // Character literals compare exactly ('a' /= 'A'); identifiers ignore case.
            if let Some(c) = crate::value::char_array_text(std::slice::from_ref(&SimVal::Enum(*pos, name.clone())))
                .and_then(|t| t.chars().next())
            {
                let mut it = s.chars();
                return match (it.next(), it.next()) {
                    (Some(x), None) => x == c,
                    _ => s.len() == 3 && s.starts_with('\'') && s.ends_with('\'') && s[1..].starts_with(c),
                };
            }
            let a = name.trim_matches('\'').trim_matches('"');
            let b = s.trim_matches('\'').trim_matches('"');
            a.eq_ignore_ascii_case(b)
        }
        (SimVal::Enum(_, name), SimVal::Logic(l) | SimVal::OthersLogic(l))
        | (SimVal::Logic(l) | SimVal::OthersLogic(l), SimVal::Enum(_, name)) => {
            let quote = char::from_u32(39).unwrap();
            name.trim_matches(quote).eq_ignore_ascii_case(&l.to_char().to_string())
        }
        (SimVal::Str(x), SimVal::Str(y)) => x == y,
        // A 1-to-n ASCII character array may decode as Str. `(others => 's')` is
        // OthersVal(Str("s")) or a nested OthersVal: every character must match.
        (SimVal::Str(s), SimVal::OthersVal(inner))
        | (SimVal::OthersVal(inner), SimVal::Str(s)) => s
            .chars()
            .all(|c| values_equal(&SimVal::Str(c.to_string()), inner)),
        (SimVal::Enum(pos, name), SimVal::OthersVal(inner))
        | (SimVal::OthersVal(inner), SimVal::Enum(pos, name)) => {
            values_equal(&SimVal::Enum(*pos, name.clone()), inner)
        }
        (SimVal::Str(s), SimVal::Array { elems, .. })
        | (SimVal::Array { elems, .. }, SimVal::Str(s)) => {
            // Character arrays may decode as Str while a typeless aggregate
            // such as `('$', '$', '$')` stays an Array of single-char values.
            fn elem_char(v: &SimVal) -> Option<char> {
                match v {
                    SimVal::Str(t) => {
                        let mut cs = t.chars();
                        let c = cs.next()?;
                        if cs.next().is_some() {
                            None
                        } else {
                            Some(c)
                        }
                    }
                    SimVal::Enum(_, name) => {
                        let t = name.trim_matches('\'').trim_matches('"');
                        let mut cs = t.chars();
                        cs.next().filter(|_| cs.next().is_none())
                    }
                    _ => None,
                }
            }
            let schars: Vec<char> = s.chars().collect();
            elems.len() == schars.len()
                && elems
                    .iter()
                    .zip(schars.iter())
                    .all(|(e, c)| elem_char(e) == Some(*c))
        }
        (SimVal::Access(x), SimVal::Access(y)) => x == y,
        (SimVal::Access(0), SimVal::Null) | (SimVal::Null, SimVal::Access(0)) => true,
        (SimVal::Line(s), SimVal::Access(0) | SimVal::Null)
        | (SimVal::Access(0) | SimVal::Null, SimVal::Line(s)) => s.is_empty(),
        (SimVal::Record(x), SimVal::Record(y)) => {
            x.len() == y.len()
                && x.iter().all(|(kx, vx)| {
                    y.iter()
                        .find(|(ky, _)| ky == kx)
                        .is_some_and(|(_, vy)| values_equal(vx, vy))
                })
        }
        (SimVal::Record(fields), SimVal::Array { elems, .. })
        | (SimVal::Array { elems, .. }, SimVal::Record(fields)) => {
            fields.len() == elems.len()
                && fields
                    .iter()
                    .zip(elems.iter())
                    .all(|((_, fv), ev)| values_equal(fv, ev))
        }
        (SimVal::Record(fields), SimVal::LogicVec { bits, .. })
        | (SimVal::LogicVec { bits, .. }, SimVal::Record(fields)) => {
            fields.len() == bits.len()
                && fields
                    .iter()
                    .zip(bits.iter())
                    .all(|((_, fv), &b)| values_equal(fv, &SimVal::Logic(b)))
        }
        (SimVal::Record(fields), SimVal::OthersVal(inner))
        | (SimVal::OthersVal(inner), SimVal::Record(fields)) => {
            fields.iter().all(|(_, fv)| values_equal(fv, inner))
        }
        (SimVal::Record(fields), SimVal::OthersLogic(l))
        | (SimVal::OthersLogic(l), SimVal::Record(fields)) => fields
            .iter()
            .all(|(_, fv)| values_equal(fv, &SimVal::Logic(*l))),
        (SimVal::Array { elems, .. }, SimVal::OthersVal(inner))
        | (SimVal::OthersVal(inner), SimVal::Array { elems, .. }) => {
            elems.iter().all(|ev| values_equal(ev, inner))
        }
        (SimVal::Array { elems: x, .. }, SimVal::Array { elems: y, .. }) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(a, b)| values_equal(a, b))
        }
        (SimVal::LogicVec { bits, .. }, SimVal::OthersLogic(l))
        | (SimVal::OthersLogic(l), SimVal::LogicVec { bits, .. }) => bits.iter().all(|&b| b == *l),
        (SimVal::LogicVec { bits, .. }, SimVal::OthersVal(inner))
        | (SimVal::OthersVal(inner), SimVal::LogicVec { bits, .. }) => {
            bits.iter().all(|&b| values_equal(&SimVal::Logic(b), inner))
        }
        (SimVal::Logic(l), SimVal::OthersLogic(m)) | (SimVal::OthersLogic(m), SimVal::Logic(l)) => {
            l == m
        }
        (SimVal::Logic(l), SimVal::OthersVal(inner))
        | (SimVal::OthersVal(inner), SimVal::Logic(l)) => values_equal(&SimVal::Logic(*l), inner),
        (SimVal::Array { elems, .. }, SimVal::OthersLogic(l))
        | (SimVal::OthersLogic(l), SimVal::Array { elems, .. }) => {
            elems.iter().all(|ev| values_equal(ev, &SimVal::Logic(*l)))
        }
        (SimVal::Array { elems, .. }, SimVal::LogicVec { bits, .. })
        | (SimVal::LogicVec { bits, .. }, SimVal::Array { elems, .. }) => {
            elems.len() == bits.len()
                && elems
                    .iter()
                    .zip(bits.iter())
                    .all(|(e, &b)| values_equal(e, &SimVal::Logic(b)))
        }
        (SimVal::LogicVec { bits: x, .. }, SimVal::LogicVec { bits: y, .. }) => x == y,
        (SimVal::LogicVec { bits, signed, .. }, SimVal::Int(n))
        | (SimVal::Int(n), SimVal::LogicVec { bits, signed, .. }) => {
            crate::value::bits_to_int(bits, *signed) == Some(*n)
        }
        (SimVal::LogicVec { bits, .. }, SimVal::Str(s))
        | (SimVal::Str(s), SimVal::LogicVec { bits, .. }) => {
            let bs: String = bits.iter().map(|c| c.to_char()).collect();
            bs.eq_ignore_ascii_case(s)
        }
        _ => a == b,
    }
}

fn eval_concat(lv: SimVal, rv: SimVal) -> SimVal {
    match (lv, rv) {
        (SimVal::Str(a), SimVal::Str(b)) => SimVal::Str(format!("{a}{b}")),
        // String & character enumeration value (e.g. `"xY" & nul`), either order.
        (SimVal::Str(a), e @ SimVal::Enum(..)) if crate::value::char_array_text(std::slice::from_ref(&e)).is_some() => {
            SimVal::Str(format!("{a}{}", crate::value::char_array_text(std::slice::from_ref(&e)).unwrap_or_default()))
        }
        (e @ SimVal::Enum(..), SimVal::Str(b)) if crate::value::char_array_text(std::slice::from_ref(&e)).is_some() => {
            SimVal::Str(format!("{}{b}", crate::value::char_array_text(std::slice::from_ref(&e)).unwrap_or_default()))
        }
        (SimVal::Str(a), SimVal::Logic(l)) => SimVal::Str(format!("{a}{}", l.to_char())),
        (SimVal::Logic(l), SimVal::Str(b)) => SimVal::Str(format!("{}{b}", l.to_char())),
        (SimVal::Logic(a), SimVal::Logic(b)) => {
            SimVal::logic_vec(SmallBits::from_slice(&[a, b]), false)
        }
        (SimVal::LogicVec { mut bits, signed, .. }, SimVal::Logic(b)) => {
            bits.push(b);
            SimVal::logic_vec(bits, signed)
        }
        (SimVal::Logic(a), SimVal::LogicVec { bits, signed, .. }) => {
            let mut out = SmallBits::new();
            out.push(a);
            out.extend_from_slice(&bits);
            SimVal::logic_vec(out, signed)
        }
        (SimVal::LogicVec { mut bits, signed, .. }, SimVal::LogicVec { bits: rb, .. }) => {
            bits.extend_from_slice(&rb);
            SimVal::logic_vec(bits, signed)
        }
        (SimVal::Str(a), SimVal::LogicVec { bits: rb, signed, .. })
            if a.chars().all(|c| c == '_' || Logic9::from_char(c).is_some()) =>
        {
            let mut out = SmallBits::new();
            for ch in a.chars() {
                if let Some(l) = Logic9::from_char(ch) {
                    out.push(l);
                }
            }
            out.extend_from_slice(&rb);
            SimVal::logic_vec(out, signed)
        }
        (SimVal::LogicVec { mut bits, signed, .. }, SimVal::Str(b))
            if b.chars().all(|c| c == '_' || Logic9::from_char(c).is_some()) =>
        {
            for ch in b.chars() {
                if let Some(l) = Logic9::from_char(ch) {
                    bits.push(l);
                }
            }
            SimVal::logic_vec(bits, signed)
        }
        // STRING values held as element arrays (e.g. a string signal read back) next to
        // a string literal: concatenate as text, not as a 3-element array.
        (SimVal::Str(a), SimVal::Array { elems, .. }) if crate::value::char_array_text(&elems).is_some() => {
            SimVal::Str(format!("{a}{}", crate::value::char_array_text(&elems).unwrap_or_default()))
        }
        (SimVal::Array { elems, .. }, SimVal::Str(b)) if crate::value::char_array_text(&elems).is_some() => {
            SimVal::Str(format!("{}{b}", crate::value::char_array_text(&elems).unwrap_or_default()))
        }
        (
            SimVal::Array {
                mut elems,
                left,
                dir,
                ..
            },
            SimVal::Array { elems: re, .. },
        ) => {
            elems.extend(re);
            let right = match dir {
                Dir::To => left + (elems.len() as i64) - 1,
                Dir::Downto => left - (elems.len() as i64) + 1,
            };
            SimVal::Array {
                elems,
                left,
                dir,
                right,
            }
        }
        (
            SimVal::Array {
                mut elems,
                left,
                dir,
                ..
            },
            elem,
        ) => {
            elems.push(elem);
            let right = match dir {
                Dir::To => left + (elems.len() as i64) - 1,
                Dir::Downto => left - (elems.len() as i64) + 1,
            };
            SimVal::Array {
                elems,
                left,
                dir,
                right,
            }
        }
        (
            elem,
            SimVal::Array {
                elems: re,
                left,
                dir,
                ..
            },
        ) => {
            let mut elems = Vec::with_capacity(1 + re.len());
            elems.push(elem);
            elems.extend(re);
            let right = match dir {
                Dir::To => left + (elems.len() as i64) - 1,
                Dir::Downto => left - (elems.len() as i64) + 1,
            };
            SimVal::Array {
                elems,
                left,
                dir,
                right,
            }
        }
        (a @ SimVal::Int(_), b @ SimVal::Int(_))
        | (a @ SimVal::Real(_), b @ SimVal::Real(_))
        | (a @ SimVal::Bool(_), b @ SimVal::Bool(_))
        | (a @ SimVal::Enum(_, _), b @ SimVal::Enum(_, _)) => SimVal::Array {
            elems: vec![a, b],
            left: 0,
            dir: Dir::To,
            right: 1,
        },
        (a, b) => SimVal::Str(format!("{}{}", a.to_bit_string(), b.to_bit_string())),
    }
}

fn logical_bit_is_one(v: &SimVal) -> Option<bool> {
    match v {
        SimVal::Bool(b) => Some(*b),
        SimVal::Logic(l) => match l.to_x01() {
            Logic9::One => Some(true),
            Logic9::Zero => Some(false),
            _ => None,
        },
        SimVal::Enum(ord, s) => {
            let t = s.trim_matches('\'').trim_matches('"');
            if t.eq_ignore_ascii_case("true") || t == "1" {
                Some(true)
            } else if t.eq_ignore_ascii_case("false") || t == "0" {
                Some(false)
            } else if *ord <= 1 {
                Some(*ord != 0)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn apply_logical_bool(op: BinaryOp, a: bool, b: bool) -> bool {
    match op {
        BinaryOp::And => a && b,
        BinaryOp::Or => a || b,
        BinaryOp::Xor => a ^ b,
        BinaryOp::Nand => !(a && b),
        BinaryOp::Nor => !(a || b),
        BinaryOp::Xnor => a == b,
        _ => false,
    }
}

fn restore_logical_elem(template: &SimVal, bit: bool) -> SimVal {
    match template {
        SimVal::Bool(_) => SimVal::Bool(bit),
        SimVal::Logic(_) => SimVal::Logic(if bit { Logic9::One } else { Logic9::Zero }),
        SimVal::Enum(_, s) => {
            let t = s.trim_matches('\'').trim_matches('"');
            if t.eq_ignore_ascii_case("true") || t.eq_ignore_ascii_case("false") {
                SimVal::Enum(usize::from(bit), if bit { "TRUE".to_owned() } else { "FALSE".to_owned() })
            } else {
                SimVal::Enum(usize::from(bit), if bit { "'1'".to_owned() } else { "'0'".to_owned() })
            }
        }
        _ => SimVal::Bool(bit),
    }
}

fn eval_logical_elem(op: BinaryOp, a: SimVal, b: SimVal) -> SimVal {
    match (&a, &b) {
        (SimVal::Bool(_), SimVal::Bool(_)) | (SimVal::Logic(_), SimVal::Logic(_)) => {
            eval_logical_bin(op, a, b)
        }
        _ => {
            if let (Some(l), Some(r)) = (logical_bit_is_one(&a), logical_bit_is_one(&b)) {
                restore_logical_elem(&a, apply_logical_bool(op, l, r))
            } else {
                eval_logical_bin(op, a, b)
            }
        }
    }
}

fn not_logical_elem(v: SimVal) -> SimVal {
    match v {
        SimVal::Bool(b) => SimVal::Bool(!b),
        SimVal::Logic(l) => SimVal::Logic(l.not()),
        other => {
            if let Some(b) = logical_bit_is_one(&other) {
                restore_logical_elem(&other, !b)
            } else {
                eval_unary(UnaryOp::Not, other)
            }
        }
    }
}

/// IEEE 1076-2008 §9.2.2: element-wise logical op on 1-D BOOLEAN/BIT arrays stored as SimVal::Array.
/// None means the operands have different lengths (caller reports a runtime error).
#[cold]
#[inline(never)]
fn try_eval_logical_array(op: BinaryOp, lv: SimVal, rv: SimVal) -> Option<SimVal> {
    match (lv, rv) {
        (
            SimVal::Array {
                elems: a,
                left,
                dir,
                right,
            },
            SimVal::Array { elems: b, .. },
        ) => {
            if a.len() != b.len() {
                return None;
            }
            let mut elems = Vec::with_capacity(a.len());
            for (x, y) in a.into_iter().zip(b.into_iter()) {
                elems.push(eval_logical_elem(op, x, y));
            }
            Some(SimVal::Array {
                elems,
                left,
                dir,
                right,
            })
        }
        (lv, rv) => Some(eval_logical_bin(op, lv, rv)),
    }
}

/// Like eval_binary, but Array/Array logical ops go through the cold §9.2.2 path
/// and a length mismatch is reported as a runtime error.
fn eval_binary_logical_array(state: &mut SimState, op: BinaryOp, lv: SimVal, rv: SimVal) -> SimVal {
    if matches!(
        op,
        BinaryOp::And
            | BinaryOp::Or
            | BinaryOp::Xor
            | BinaryOp::Nand
            | BinaryOp::Nor
            | BinaryOp::Xnor
    ) {
        if matches!(
            (&lv, &rv),
            (SimVal::Array { .. }, SimVal::Array { .. })
        ) {
            return match try_eval_logical_array(op, lv, rv) {
                Some(v) => v,
                None => {
                    state.report_runtime_error(
                        "predefined logical operator arguments are not of the same length",
                    );
                    SimVal::Null
                }
            };
        }
        if std_logic_vec_len_mismatch(&lv, &rv) {
            report_std_logic_1164_length(state, op);
            return SimVal::Null;
        }
    }
    eval_binary(op, lv, rv)
}

/// Bit length of a typeless bit-string stored as `SimVal::Str`, when every character is a
/// std_logic digit (underscores ignored). `None` when the text is not a bit string.
#[inline]
fn bit_string_len(s: &str) -> Option<usize> {
    let mut n = 0usize;
    for c in s.chars() {
        if c == '_' {
            continue;
        }
        if Logic9::from_char(c).is_none() {
            return None;
        }
        n += 1;
    }
    Some(n)
}

/// `true` when both sides are logic vectors of known length (a `LogicVec`, or a `LogicVec`
/// paired with a typeless bit-string) and those lengths differ. Equal `LogicVec`s are one
/// length compare and a predicted branch.
#[inline(always)]
fn std_logic_vec_len_mismatch(lv: &SimVal, rv: &SimVal) -> bool {
    match (lv, rv) {
        (SimVal::LogicVec { bits: a, .. }, SimVal::LogicVec { bits: b, .. }) => a.len() != b.len(),
        (SimVal::LogicVec { bits: a, .. }, SimVal::Str(s))
        | (SimVal::Str(s), SimVal::LogicVec { bits: a, .. }) => {
            bit_string_len(s).is_some_and(|n| n != a.len())
        }
        _ => false,
    }
}

#[cold]
#[inline(never)]
pub(crate) fn report_std_logic_1164_length(state: &mut SimState, op: BinaryOp) {
    let name = match op {
        BinaryOp::And => "and",
        BinaryOp::Or => "or",
        BinaryOp::Xor => "xor",
        BinaryOp::Nand => "nand",
        BinaryOp::Nor => "nor",
        BinaryOp::Xnor => "xnor",
        _ => return,
    };
    state.report_runtime_error(format!(
        "STD_LOGIC_1164.\"{name}\": arguments of overloaded '{name}' operator are not of the same length"
    ));
}

fn eval_logical_bin(op: BinaryOp, lv: SimVal, rv: SimVal) -> SimVal {
    let apply_bit = |a: Logic9, b: Logic9| match op {
        BinaryOp::And => a.and(b),
        BinaryOp::Or => a.or(b),
        BinaryOp::Xor => a.xor(b),
        BinaryOp::Nand => a.and(b).not(),
        BinaryOp::Nor => a.or(b).not(),
        BinaryOp::Xnor => a.xor(b).not(),
        _ => Logic9::X,
    };
    match (lv, rv) {
        (SimVal::Bool(a), SimVal::Bool(b)) => {
            let r = match op {
                BinaryOp::And => a && b,
                BinaryOp::Or => a || b,
                BinaryOp::Xor => a ^ b,
                BinaryOp::Nand => !(a && b),
                BinaryOp::Nor => !(a || b),
                BinaryOp::Xnor => !(a ^ b),
                _ => false,
            };
            SimVal::Bool(r)
        }
        (SimVal::Logic(a), SimVal::Logic(b)) => SimVal::Logic(apply_bit(a, b)),
        (
            SimVal::LogicVec {
                bits: mut a,
                left,
                dir,
                right,
                signed,
            },
            SimVal::LogicVec { bits: b, .. },
        ) => {
            for (x, &y) in a.iter_mut().zip(b.iter()) {
                *x = apply_bit(*x, y);
            }
            SimVal::LogicVec {
                bits: a,
                left,
                dir,
                right,
                signed,
            }
        }
        (
            SimVal::LogicVec {
                bits: mut a,
                left,
                dir,
                right,
                signed,
            },
            SimVal::Str(s),
        ) => {
            if let Some(SimVal::LogicVec { bits: b, .. }) = SimVal::from_bin_str(&s, signed) {
                for (x, &y) in a.iter_mut().zip(b.iter()) {
                    *x = apply_bit(*x, y);
                }
            }
            SimVal::LogicVec {
                bits: a,
                left,
                dir,
                right,
                signed,
            }
        }
        (
            SimVal::Str(s),
            SimVal::LogicVec {
                bits: mut b,
                left,
                dir,
                right,
                signed,
            },
        ) => {
            if let Some(SimVal::LogicVec { bits: a, .. }) = SimVal::from_bin_str(&s, signed) {
                for (&x, y) in a.iter().zip(b.iter_mut()) {
                    *y = apply_bit(x, *y);
                }
            }
            SimVal::LogicVec {
                bits: b,
                left,
                dir,
                right,
                signed,
            }
        }
        (
            SimVal::LogicVec {
                bits: mut a,
                left,
                dir,
                right,
                signed,
            },
            SimVal::OthersLogic(l),
        ) => {
            for x in a.iter_mut() {
                *x = apply_bit(*x, l);
            }
            SimVal::LogicVec {
                bits: a,
                left,
                dir,
                right,
                signed,
            }
        }
        (
            SimVal::OthersLogic(l),
            SimVal::LogicVec {
                bits: mut b,
                left,
                dir,
                right,
                signed,
            },
        ) => {
            for y in b.iter_mut() {
                *y = apply_bit(l, *y);
            }
            SimVal::LogicVec {
                bits: b,
                left,
                dir,
                right,
                signed,
            }
        }
        (
            lv @ SimVal::Array { .. },
            rv @ SimVal::Array { .. },
        ) => try_eval_logical_array(op, lv, rv).unwrap_or(SimVal::Null),
        (lv, rv) => {
            // IEEE 1076 mixed scalar/array logicals: `bit and bit_vector` broadcasts the scalar.
            if let Some(a) = simval_as_logic9(&lv) {
                if let SimVal::LogicVec {
                    mut bits,
                    left,
                    dir,
                    right,
                    signed,
                } = rv
                {
                    for y in bits.iter_mut() {
                        *y = apply_bit(a, *y);
                    }
                    return SimVal::LogicVec {
                        bits,
                        left,
                        dir,
                        right,
                        signed,
                    };
                }
            }
            if let Some(b) = simval_as_logic9(&rv) {
                if let SimVal::LogicVec {
                    mut bits,
                    left,
                    dir,
                    right,
                    signed,
                } = lv
                {
                    for x in bits.iter_mut() {
                        *x = apply_bit(*x, b);
                    }
                    return SimVal::LogicVec {
                        bits,
                        left,
                        dir,
                        right,
                        signed,
                    };
                }
            }
            SimVal::Bool(false)
        }
    }
}

fn simval_as_logic9(v: &SimVal) -> Option<Logic9> {
    match v {
        SimVal::Logic(l) | SimVal::OthersLogic(l) => Some(*l),
        SimVal::Enum(ord, name) => logic9_from_std_logic_char(name.trim_matches('\'')).or_else(|| {
            if *ord == 0 {
                Some(Logic9::Zero)
            } else if *ord == 1 {
                Some(Logic9::One)
            } else {
                None
            }
        }),
        SimVal::Str(s) => logic9_from_std_logic_char(s),
        _ => None,
    }
}

fn is_ieee_float_vec(v: &SimVal) -> bool {
    matches!(
        v,
        SimVal::LogicVec {
            bits,
            left: 8,
            right: -23,
            signed: false,
            ..
        } if bits.len() == 32
    ) || matches!(
        v,
        SimVal::LogicVec {
            bits,
            left: 11,
            right: -52,
            signed: false,
            ..
        } if bits.len() == 64
    )
}

fn fixed_or_float_to_f64(v: &SimVal) -> f64 {
    match v {
        SimVal::Real(r) => *r,
        SimVal::Int(n) => *n as f64,
        SimVal::LogicVec {
            bits,
            left,
            right,
            signed,
            ..
        } => {
            if *left == 8 && *right == -23 && !*signed && bits.len() == 32 {
                let mut u = 0u32;
                for &b in bits.iter() {
                    u = (u << 1) | u32::from(b.to_x01() == Logic9::One);
                }
                return f32::from_bits(u) as f64;
            }
            if *left == 11 && *right == -52 && !*signed && bits.len() == 64 {
                let mut u = 0u64;
                for &b in bits.iter() {
                    u = (u << 1) | u64::from(b.to_x01() == Logic9::One);
                }
                return f64::from_bits(u);
            }
            let raw = v.to_int().unwrap_or(0) as f64;
            if *right < 0 {
                raw * 2.0_f64.powi(*right as i32)
            } else {
                raw
            }
        }
        other => other.to_int().unwrap_or(0) as f64,
    }
}

fn encode_fixed_f64(val: f64, left: i64, right: i64, signed: bool) -> SimVal {
    let w = (left - right + 1).max(1) as usize;
    let scaled = (val * 2.0_f64.powi((-right) as i32)).round();
    let mut bits = SmallBits::filled(Logic9::Zero, w);
    if signed {
        let min_v = if w >= 64 {
            i64::MIN as f64
        } else {
            -((1i64 << (w - 1)) as f64)
        };
        let max_v = if w >= 64 {
            i64::MAX as f64
        } else {
            ((1i64 << (w - 1)) - 1) as f64
        };
        let clamped = scaled.clamp(min_v, max_v) as i64;
        for i in 0..w {
            let bit_pos = w - 1 - i;
            let is_one = if bit_pos < 64 {
                ((clamped as u64 >> bit_pos) & 1) != 0
            } else {
                clamped < 0
            };
            bits[i] = if is_one { Logic9::One } else { Logic9::Zero };
        }
    } else {
        let max_v = if w >= 64 {
            u64::MAX as f64
        } else {
            ((1u64 << w) - 1) as f64
        };
        let clamped = scaled.clamp(0.0, max_v) as u64;
        for i in 0..w {
            let bit_pos = w - 1 - i;
            let is_one = bit_pos < 64 && ((clamped >> bit_pos) & 1) != 0;
            bits[i] = if is_one { Logic9::One } else { Logic9::Zero };
        }
    }
    SimVal::LogicVec {
        bits,
        left,
        dir: Dir::Downto,
        right,
        signed,
    }
}

fn encode_ieee_float(val: f64, exp_w: i64, frac_w: i64) -> SimVal {
    let w = (1 + exp_w + frac_w).max(1) as usize;
    let mut bits = SmallBits::filled(Logic9::Zero, w);
    if exp_w == 8 && frac_w == 23 {
        let u = (val as f32).to_bits();
        for i in 0..32 {
            bits[i] = if ((u >> (31 - i)) & 1) != 0 {
                Logic9::One
            } else {
                Logic9::Zero
            };
        }
    } else if exp_w == 11 && frac_w == 52 {
        let u = val.to_bits();
        for i in 0..64 {
            bits[i] = if ((u >> (63 - i)) & 1) != 0 {
                Logic9::One
            } else {
                Logic9::Zero
            };
        }
    }
    SimVal::LogicVec {
        bits,
        left: exp_w,
        dir: Dir::Downto,
        right: -frac_w,
        signed: false,
    }
}

fn eval_arith(op: BinaryOp, lv: SimVal, rv: SimVal) -> SimVal {
    // Handle IEEE 1076.3 `float_pkg` (`float32`/`float64`) and `fixed_pkg` (`sfixed`/`ufixed`)
    if is_ieee_float_vec(&lv) || is_ieee_float_vec(&rv) {
        let (exp_w, frac_w) = match (&lv, &rv) {
            (SimVal::LogicVec { left, right, .. }, _) if is_ieee_float_vec(&lv) => (*left, -*right),
            (_, SimVal::LogicVec { left, right, .. }) => (*left, -*right),
            _ => (8, 23),
        };
        let a = fixed_or_float_to_f64(&lv);
        let b = fixed_or_float_to_f64(&rv);
        let r = match op {
            BinaryOp::Add => a + b,
            BinaryOp::Sub => a - b,
            BinaryOp::Mul => a * b,
            BinaryOp::Div if b != 0.0 => a / b,
            _ => 0.0,
        };
        return encode_ieee_float(r, exp_w, frac_w);
    }
    if matches!(&lv, SimVal::LogicVec { right, .. } if *right < 0)
        || matches!(&rv, SimVal::LogicVec { right, .. } if *right < 0)
    {
        let (la, ra, sa) = match &lv {
            SimVal::LogicVec {
                left,
                right,
                signed,
                ..
            } => (*left, *right, *signed),
            _ => (15, 0, true),
        };
        let (lb, rb, sb) = match &rv {
            SimVal::LogicVec {
                left,
                right,
                signed,
                ..
            } => (*left, *right, *signed),
            _ => (15, 0, true),
        };
        let a = fixed_or_float_to_f64(&lv);
        let b = fixed_or_float_to_f64(&rv);
        let (res, out_l, out_r) = match op {
            BinaryOp::Add => (a + b, la.max(lb) + 1, ra.min(rb)),
            BinaryOp::Sub => (a - b, la.max(lb) + 1, ra.min(rb)),
            BinaryOp::Mul => (a * b, la + lb + 1, ra + rb),
            BinaryOp::Div if b != 0.0 => (a / b, la - rb, ra - lb - 1),
            _ => (0.0, la, ra),
        };
        return encode_fixed_f64(res, out_l, out_r, sa || sb);
    }
    // Handle `real` floating-point arithmetic (`check_near`, DSP models, etc.)
    if matches!((&lv, &rv), (SimVal::Real(_), _) | (_, SimVal::Real(_))) {
        let a = match lv {
            SimVal::Real(r) => r,
            other => other.to_int().unwrap_or(0) as f64,
        };
        let b = match rv {
            SimVal::Real(r) => r,
            other => other.to_int().unwrap_or(0) as f64,
        };
        let r = match op {
            BinaryOp::Add => a + b,
            BinaryOp::Sub => a - b,
            BinaryOp::Mul => a * b,
            BinaryOp::Div if b != 0.0 => a / b,
            BinaryOp::Pow => a.powf(b),
            _ => 0.0,
        };
        return SimVal::Real(r);
    }
    // Handle `time / time -> integer` (e.g. `now / 1 ns` in `tb_fi_parity`!)
    if let (SimVal::TimeFs(a), SimVal::TimeFs(b)) = (&lv, &rv) {
        return match op {
            BinaryOp::Add => SimVal::TimeFs(a.saturating_add(*b)),
            BinaryOp::Sub => SimVal::TimeFs(a.saturating_sub(*b)),
            BinaryOp::Div if *b != 0 => SimVal::Int(a.wrapping_div(*b)),
            _ => SimVal::TimeFs(0),
        };
    }
    if let (SimVal::TimeFs(t), SimVal::Int(n)) | (SimVal::Int(n), SimVal::TimeFs(t)) = (&lv, &rv) {
        return match op {
            BinaryOp::Mul => SimVal::TimeFs(t.saturating_mul(*n)),
            BinaryOp::Div if *n != 0 => SimVal::TimeFs(t.wrapping_div(*n)),
            _ => SimVal::TimeFs(*t),
        };
    }

    // Handle `unsigned` / `signed` vector arithmetic (IEEE 1076 `numeric_std` widths & wrapping!)
    let vec_info = match (&lv, &rv) {
        (
            SimVal::LogicVec {
                bits: lb,
                signed: ls,
                ..
            },
            SimVal::LogicVec {
                bits: rb,
                signed: rs,
                ..
            },
        ) => {
            if lb.is_empty() || rb.is_empty() {
                return SimVal::LogicVec {
                    bits: SmallBits::new(),
                    left: -1,
                    dir: Dir::Downto,
                    right: 0,
                    signed: *ls || *rs,
                };
            }
            let w = match op {
                BinaryOp::Mul => lb.len().saturating_add(rb.len()),
                BinaryOp::Div => lb.len(),
                BinaryOp::Mod | BinaryOp::Rem => rb.len(),
                _ => lb.len().max(rb.len()),
            };
            Some((w, *ls || *rs))
        }
        (SimVal::LogicVec { bits, signed, .. }, _) => {
            if bits.is_empty() {
                return SimVal::LogicVec {
                    bits: SmallBits::new(),
                    left: -1,
                    dir: Dir::Downto,
                    right: 0,
                    signed: *signed,
                };
            }
            let w = match op {
                BinaryOp::Mul => bits.len().saturating_mul(2),
                _ => bits.len(),
            };
            Some((w, *signed))
        }
        (_, SimVal::LogicVec { bits, signed, .. }) => {
            if bits.is_empty() {
                return SimVal::LogicVec {
                    bits: SmallBits::new(),
                    left: -1,
                    dir: Dir::Downto,
                    right: 0,
                    signed: *signed,
                };
            }
            let w = match op {
                BinaryOp::Mul => bits.len().saturating_mul(2),
                _ => bits.len(),
            };
            Some((w, *signed))
        }
        _ => None,
    };

    if let Some((w, signed)) = vec_info {
        let (lb, ls): (SmallBits, bool) = match &lv {
            SimVal::LogicVec { bits, signed: s, .. } => (bits.clone(), *s),
            other => {
                let n = other.to_int().unwrap_or(0);
                let iw = match &rv {
                    SimVal::LogicVec { bits, .. } => bits.len().max(1),
                    _ => w.max(1),
                };
                (int_to_bits(n, iw, signed), signed)
            }
        };
        let (rb, rs): (SmallBits, bool) = match &rv {
            SimVal::LogicVec { bits, signed: s, .. } => (bits.clone(), *s),
            other => {
                let n = other.to_int().unwrap_or(0);
                let iw = match &lv {
                    SimVal::LogicVec { bits, .. } => bits.len().max(1),
                    _ => w.max(1),
                };
                (int_to_bits(n, iw, signed), signed)
            }
        };
        return match op {
            BinaryOp::Add => logicvec_add_sub(&lb, ls, &rb, rs, w, false),
            BinaryOp::Sub => logicvec_add_sub(&lb, ls, &rb, rs, w, true),
            BinaryOp::Mul => logicvec_mul(&lb, ls, &rb, rs, w),
            BinaryOp::Div | BinaryOp::Rem | BinaryOp::Mod => {
                logicvec_div_rem_mod(&lb, ls, &rb, rs, w, op)
            }
            _ => {
                let a = lv.to_int().unwrap_or(0);
                let b = rv.to_int().unwrap_or(0);
                let res = if matches!(op, BinaryOp::Pow) && b >= 0 {
                    a.wrapping_pow(b as u32)
                } else {
                    0
                };
                if signed {
                    SimVal::from_signed_int(res, w)
                } else {
                    SimVal::from_unsigned_int(res as u64, w)
                }
            }
        };
    }

    let a = lv.to_int().unwrap_or(0);
    let b = rv.to_int().unwrap_or(0);
    let res = match op {
        BinaryOp::Add => a.wrapping_add(b),
        BinaryOp::Sub => a.wrapping_sub(b),
        BinaryOp::Mul => a.wrapping_mul(b),
        BinaryOp::Div if b != 0 => a.wrapping_div(b),
        BinaryOp::Rem if b != 0 => a.wrapping_rem(b),
        BinaryOp::Mod if b != 0 => {
            let r = a.wrapping_rem(b);
            if r != 0 && ((r < 0) != (b < 0)) {
                r.wrapping_add(b)
            } else {
                r
            }
        }
        BinaryOp::Pow if b >= 0 => a.wrapping_pow(b as u32),
        _ => 0,
    };
    SimVal::Int(res)
}

#[inline]
fn bits_has_meta(bits: &[Logic9]) -> bool {
    bits.iter()
        .any(|b| !matches!(b.to_x01(), Logic9::Zero | Logic9::One))
}

#[inline]
fn bits_bit_at(bits: &[Logic9], signed: bool, lsb_idx: usize) -> bool {
    if lsb_idx < bits.len() {
        bits[bits.len() - 1 - lsb_idx].to_x01() == Logic9::One
    } else if signed && !bits.is_empty() {
        bits[0].to_x01() == Logic9::One
    } else {
        false
    }
}

fn int_to_bits(val: i64, width: usize, signed: bool) -> SmallBits {
    let mut out = SmallBits::filled(Logic9::Zero, width);
    let u = val as u64;
    for k in 0..width {
        let bit = if k < 64 {
            ((u >> k) & 1) != 0
        } else {
            signed && val < 0
        };
        if bit {
            out[width - 1 - k] = Logic9::One;
        }
    }
    out
}

fn logicvec_cmp(lb: &[Logic9], ls: bool, rb: &[Logic9], rs: bool) -> Option<std::cmp::Ordering> {
    if lb.is_empty() || rb.is_empty() || bits_has_meta(lb) || bits_has_meta(rb) {
        return None;
    }
    let is_signed = ls || rs;
    if is_signed {
        let a_neg = ls && lb[0].to_x01() == Logic9::One;
        let b_neg = rs && rb[0].to_x01() == Logic9::One;
        if a_neg != b_neg {
            return Some(if a_neg {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            });
        }
    }
    let w = lb.len().max(rb.len());
    for k in (0..w).rev() {
        let a = bits_bit_at(lb, ls, k);
        let b = bits_bit_at(rb, rs, k);
        if a != b {
            return Some(if a {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Less
            });
        }
    }
    Some(std::cmp::Ordering::Equal)
}

fn logicvec_add_sub(
    lb: &[Logic9],
    ls: bool,
    rb: &[Logic9],
    rs: bool,
    out_w: usize,
    is_sub: bool,
) -> SimVal {
    let signed = ls || rs;
    if out_w == 0 {
        return SimVal::logic_vec(SmallBits::new(), signed);
    }
    if bits_has_meta(lb) || bits_has_meta(rb) {
        return SimVal::logic_vec(SmallBits::filled(Logic9::X, out_w), signed);
    }
    let mut out = SmallBits::filled(Logic9::Zero, out_w);
    let mut carry = is_sub;
    for k in 0..out_w {
        let a = bits_bit_at(lb, ls, k);
        let b_raw = bits_bit_at(rb, rs, k);
        let b = if is_sub { !b_raw } else { b_raw };
        let sum = a ^ b ^ carry;
        carry = (a && b) || (carry && (a ^ b));
        out[out_w - 1 - k] = if sum { Logic9::One } else { Logic9::Zero };
    }
    SimVal::logic_vec(out, signed)
}

fn logicvec_mul(lb: &[Logic9], ls: bool, rb: &[Logic9], rs: bool, out_w: usize) -> SimVal {
    let signed = ls || rs;
    if out_w == 0 {
        return SimVal::logic_vec(SmallBits::new(), signed);
    }
    if bits_has_meta(lb) || bits_has_meta(rb) {
        return SimVal::logic_vec(SmallBits::filled(Logic9::X, out_w), signed);
    }
    // Two's-complement multiply mod 2^out_w is exact via unsigned base-2^32 limb multiply
    // on operands sign/zero-extended to `out_w` bits!
    let n_limbs = out_w.div_ceil(32);
    let mut a_limbs = vec![0u32; n_limbs];
    let mut b_limbs = vec![0u32; n_limbs];
    for k in 0..out_w {
        if bits_bit_at(lb, ls, k) {
            a_limbs[k / 32] |= 1u32 << (k % 32);
        }
        if bits_bit_at(rb, rs, k) {
            b_limbs[k / 32] |= 1u32 << (k % 32);
        }
    }
    let mut prod = vec![0u32; n_limbs];
    for i in 0..n_limbs {
        if a_limbs[i] == 0 {
            continue;
        }
        let mut carry: u64 = 0;
        let av = a_limbs[i] as u64;
        for j in 0..(n_limbs - i) {
            let cur = prod[i + j] as u64 + av * (b_limbs[j] as u64) + carry;
            prod[i + j] = cur as u32;
            carry = cur >> 32;
        }
    }
    let mut out = SmallBits::filled(Logic9::Zero, out_w);
    for k in 0..out_w {
        if ((prod[k / 32] >> (k % 32)) & 1) != 0 {
            out[out_w - 1 - k] = Logic9::One;
        }
    }
    SimVal::logic_vec(out, signed)
}

fn logicvec_neg_bits(bits: &[Logic9]) -> SmallBits {
    let n = bits.len();
    let mut out = SmallBits::filled(Logic9::Zero, n);
    let mut carry = true;
    for i in (0..n).rev() {
        let inv = bits[i].to_x01() == Logic9::Zero;
        let sum = inv ^ carry;
        carry = inv && carry;
        out[i] = if sum { Logic9::One } else { Logic9::Zero };
    }
    out
}

fn logicvec_div_rem_mod(
    lb: &[Logic9],
    ls: bool,
    rb: &[Logic9],
    rs: bool,
    out_w: usize,
    op: BinaryOp,
) -> SimVal {
    let signed = ls || rs;
    if out_w == 0 {
        return SimVal::logic_vec(SmallBits::new(), signed);
    }
    if bits_has_meta(lb) || bits_has_meta(rb) {
        return SimVal::logic_vec(SmallBits::filled(Logic9::X, out_w), signed);
    }
    // Check divisor == 0
    if rb.iter().all(|b| b.to_x01() == Logic9::Zero) {
        return SimVal::logic_vec(SmallBits::filled(Logic9::X, out_w), signed);
    }
    // Exact restoring binary division on unsigned magnitudes of width `mw`
    let mw = lb.len().max(rb.len()).max(out_w);
    let a_neg = ls && !lb.is_empty() && lb[0].to_x01() == Logic9::One;
    let b_neg = rs && !rb.is_empty() && rb[0].to_x01() == Logic9::One;
    let mut a_ext = SmallBits::filled(Logic9::Zero, mw);
    let mut b_ext = SmallBits::filled(Logic9::Zero, mw);
    for k in 0..mw {
        if bits_bit_at(lb, ls, k) {
            a_ext[mw - 1 - k] = Logic9::One;
        }
        if bits_bit_at(rb, rs, k) {
            b_ext[mw - 1 - k] = Logic9::One;
        }
    }
    let a_mag = if a_neg { logicvec_neg_bits(&a_ext) } else { a_ext };
    let b_mag = if b_neg { logicvec_neg_bits(&b_ext) } else { b_ext };

    let mut q_mag = SmallBits::filled(Logic9::Zero, mw);
    let mut r_mag = SmallBits::filled(Logic9::Zero, mw);
    for bit_idx in 0..mw {
        // r_mag <<= 1; r_mag[lsb] = a_mag[bit_idx]
        for j in 0..(mw - 1) {
            r_mag[j] = r_mag[j + 1];
        }
        r_mag[mw - 1] = a_mag[bit_idx];
        if matches!(
            logicvec_cmp(&r_mag, false, &b_mag, false),
            Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
        ) {
            // r_mag -= b_mag
            let mut borrow = false;
            for j in (0..mw).rev() {
                let rv = r_mag[j] == Logic9::One;
                let bv = b_mag[j] == Logic9::One;
                let diff = rv ^ bv ^ borrow;
                borrow = (!rv && bv) || (borrow && !(rv ^ bv));
                r_mag[j] = if diff { Logic9::One } else { Logic9::Zero };
            }
            q_mag[bit_idx] = Logic9::One;
        }
    }

    let raw = match op {
        BinaryOp::Div => {
            if a_neg != b_neg {
                logicvec_neg_bits(&q_mag)
            } else {
                q_mag
            }
        }
        BinaryOp::Rem => {
            if a_neg {
                logicvec_neg_bits(&r_mag)
            } else {
                r_mag
            }
        }
        BinaryOp::Mod => {
            let r_signed = if a_neg { logicvec_neg_bits(&r_mag) } else { r_mag };
            let r_nonzero = r_signed.contains(&Logic9::One);
            if r_nonzero && (a_neg != b_neg) {
                if let SimVal::LogicVec { bits, .. } =
                    logicvec_add_sub(&r_signed, true, rb, rs, mw, false)
                {
                    bits
                } else {
                    r_signed
                }
            } else {
                r_signed
            }
        }
        _ => q_mag,
    };
    let mut out = SmallBits::filled(Logic9::Zero, out_w);
    for k in 0..out_w {
        out[out_w - 1 - k] = raw[mw - 1 - k];
    }
    SimVal::logic_vec(out, signed)
}

/// IEEE 1076-2008 32-bit signed `integer` unary overflow check (`-i32::MIN`, `abs(i32::MIN)`).
pub(crate) fn check_i32_unary(op: UnaryOp, n: i64) -> Option<i64> {
    match op {
        UnaryOp::Minus => {
            let res = n.checked_neg()?;
            if res < i32::MIN as i64 || res > i32::MAX as i64 {
                None
            } else {
                Some(res)
            }
        }
        UnaryOp::Abs => {
            let res = n.checked_abs()?;
            if res < i32::MIN as i64 || res > i32::MAX as i64 {
                None
            } else {
                Some(res)
            }
        }
        _ => Some(n),
    }
}

/// Index subtype name of an array type mark, from its declaration (no guessing).
fn array_index_type_name(design: &ElaboratedDesign, tsym: Symbol) -> Option<String> {
    if let Some(&it) = design.array_index_types.get(&tsym) {
        return Some(design.interner.resolve(it).to_owned());
    }
    match design.interner.resolve(tsym) {
        "bit_vector" | "std_logic_vector" | "std_ulogic_vector" | "unsigned" | "signed"
        | "u_unsigned" | "u_signed" | "unresolved_unsigned" | "unresolved_signed"
        | "boolean_vector" | "integer_vector" | "real_vector" | "time_vector" => {
            return Some("natural".into());
        }
        "string" => return Some("positive".into()),
        _ => {}
    }
    let (fidx, r) = design.array_type_bounds.get(&tsym)?;
    let hir = &design.hir_files[*fidx];
    match r {
        RangeHir::Attr { expr, .. } => match hir.expr(*expr).kind {
            Expr::Name(n) => Some(design.interner.resolve(n).to_owned()),
            _ => None,
        },
        RangeHir::Bounds { lhs, rhs, span, .. } => {
            // `type_mark range a to b` keeps no type mark in HIR: unknown.
            if hir.expr(*lhs).span.start != span.start {
                return None;
            }
            let is_int = |id: ExprId| match &hir.expr(id).kind {
                Expr::IntLit(_) => true,
                Expr::Unary { rhs, .. } => matches!(hir.expr(*rhs).kind, Expr::IntLit(_)),
                _ => false,
            };
            (is_int(*lhs) && is_int(*rhs)).then(|| "integer".to_owned())
        }
        RangeHir::Unconstrained { .. } => None,
    }
}

/// Index subtype name of object `sym`, when every declaration of that name in process
/// `pid` and the design's units/subprograms agrees; `None` when unknown or ambiguous.
fn decl_type_marks(design: &ElaboratedDesign, pid: ProcId, sym: Symbol) -> Vec<Symbol> {
    fn walk(decls: &[Decl], sym: Symbol, out: &mut Vec<Symbol>) {
        for d in decls {
            match d {
                Decl::Variable { names, subtype, .. }
                | Decl::Constant { names, subtype, .. }
                | Decl::Signal { names, subtype, .. }
                    if names.contains(&sym) =>
                {
                    if let Some(&t) = subtype.type_mark.last() {
                        out.push(t);
                    }
                }
                Decl::Subprogram { params, decls, .. } => {
                    for p in params {
                        if p.names.contains(&sym)
                            && let Some(&t) = p.subtype.type_mark.last()
                        {
                            out.push(t);
                        }
                    }
                    walk(decls, sym, out);
                }
                _ => {}
            }
        }
    }
    let mut marks = Vec::new();
    if let Some(proc) = design.processes.get(pid.0 as usize)
        && let ElabProcKind::Sequential { decls, .. } = &proc.kind
    {
        walk(decls, sym, &mut marks);
    }
    for hir in &design.hir_files {
        for unit in &hir.units {
            let decls: &[Decl] = match &unit.unit {
                UnitKind::Entity(e) => &e.decls,
                UnitKind::Arch(a) => &a.decls,
                UnitKind::Package(p) => &p.decls,
                UnitKind::PackageBody(p) => &p.decls,
                _ => continue,
            };
            walk(decls, sym, &mut marks);
        }
    }
    marks
}

/// Index subtype name of object `sym`, when every declaration of that name in process
/// `pid` and the design's units/subprograms agrees; `None` when unknown or ambiguous.
pub(crate) fn decl_index_type_name(design: &ElaboratedDesign, pid: ProcId, sym: Symbol) -> Option<String> {
    let marks = decl_type_marks(design, pid, sym);
    let mut name: Option<String> = None;
    for t in marks {
        let n = array_index_type_name(design, t)?;
        match &name {
            Some(prev) if *prev != n => return None,
            _ => name = Some(n),
        }
    }
    name
}

/// Declared (sub)type name of scalar object `sym`, when all declarations agree.
pub(crate) fn decl_scalar_type_name(design: &ElaboratedDesign, pid: ProcId, sym: Symbol) -> Option<String> {
    let marks = decl_type_marks(design, pid, sym);
    let first = *marks.first()?;
    marks
        .iter()
        .all(|&m| m == first)
        .then(|| design.interner.resolve(first).to_owned())
}

/// NVC wording: `index I outside of TYPE range L to R`; `TYPE` omitted when the
/// declaration does not determine it.
#[cold]
#[inline(never)]
pub(crate) fn index_error_text(
    design: &ElaboratedDesign,
    pid: ProcId,
    idx_ty: Option<String>,
    sym: Option<Symbol>,
    idx: i64,
    left: i64,
    dir_to: bool,
    len: usize,
) -> String {
    let right = if dir_to { left + len as i64 - 1 } else { left - len as i64 + 1 };
    let d = if dir_to { "to" } else { "downto" };
    // NVC names the index expression's type when it is a declared object, else the
    // array's index subtype.
    // `Some("")`: the index is a name whose type is not determinable -> neutral text.
    // A name without a declared scalar type (a loop parameter): NVC names the base type of
    // the array's index subtype (`natural range <>` -> INTEGER).
    if idx_ty.as_deref() == Some("") {
        return match sym.and_then(|s| decl_index_type_name(design, pid, s)) {
            Some(t) => {
                let base = match t.to_ascii_lowercase().as_str() {
                    "natural" | "positive" => "INTEGER".to_owned(),
                    _ => t.to_uppercase(),
                };
                format!("index {idx} outside of {base} range {left} {d} {right}")
            }
            None => format!("index {idx} outside of range {left} {d} {right}"),
        };
    }
    match idx_ty.or_else(|| sym.and_then(|s| decl_index_type_name(design, pid, s))) {
        Some(t) => format!("index {idx} outside of {} range {left} {d} {right}", t.to_uppercase()),
        None => format!("index {idx} outside of range {left} {d} {right}"),
    }
}

/// `character'image` of CHARACTER position `n`: `'c'`, or the control literal name.
pub(crate) fn char_pos_image(n: i64) -> String {
    const CTRL: [&str; 32] = [
        "nul", "soh", "stx", "etx", "eot", "enq", "ack", "bel", "bs", "ht", "lf", "vt", "ff", "cr",
        "so", "si", "dle", "dc1", "dc2", "dc3", "dc4", "nak", "syn", "etb", "can", "em", "sub",
        "esc", "fsp", "gsp", "rsp", "usp",
    ];
    match n {
        0..=31 => CTRL[n as usize].to_owned(),
        127 => "del".to_owned(),
        128..=159 => format!("c{n}"),
        32..=255 => format!("'{}'", char::from(n as u8)),
        _ => n.to_string(),
    }
}

/// `right` bound of an array layout (`left` for non-arrays).
fn sig_layout_right(l: &ValueLayout) -> i64 {
    match l {
        ValueLayout::Array { right, .. } => *right,
        _ => 0,
    }
}

/// Error text for a `check_i32_binary` failure.
#[cold]
#[inline(never)]
pub(crate) fn int_op_error_msg(op: BinaryOp, a: i64, b: i64) -> String {
    if op == BinaryOp::Pow && b < 0 {
        format!("negative exponent {b} only allowed for floating-point types")
    } else {
        // NVC: `result of 479001600 * 13 cannot be represented as INTEGER`.
        format!(
            "result of {a} {} {b} cannot be represented as INTEGER",
            op.operator_symbol().trim_matches('"')
        )
    }
}

/// IEEE 1076-2008 32-bit signed `integer` binary arithmetic overflow check (`+`, `-`, `*`, `/`, `**`).
pub(crate) fn check_i32_binary(op: BinaryOp, a: i64, b: i64) -> Option<i64> {
    let res = match op {
        BinaryOp::Add => a.checked_add(b)?,
        BinaryOp::Sub => a.checked_sub(b)?,
        BinaryOp::Mul => a.checked_mul(b)?,
        BinaryOp::Div => {
            if b == 0 {
                return Some(0);
            }
            a.checked_div(b)?
        }
        BinaryOp::Pow => {
            if b < 0 {
                return None;
            }
            if b > 63 {
                return if a == 0 {
                    Some(0)
                } else if a == 1 {
                    Some(1)
                } else if a == -1 {
                    Some(if b % 2 == 0 { 1 } else { -1 })
                } else {
                    None
                };
            }
            a.checked_pow(b as u32)?
        }
        _ => return Some(0),
    };
    if res < i32::MIN as i64 || res > i32::MAX as i64 {
        None
    } else {
        Some(res)
    }
}

/// Enforce IEEE 1076 §14.7 scalar subtype bounds and 1D logic/bit vector length matching on a signal write.
fn free_local_protected_vars(
    state: &mut SimState,
    decls: &[Decl],
    map: &HashMap<Symbol, SimVal>,
) {
    for d in decls {
        if let Decl::Variable { names, .. } = d {
            for nm in names {
                if let Some(val) = map.get(nm) {
                    free_protected_in_val(state, val);
                }
            }
        }
    }
}

fn free_protected_in_val(state: &mut SimState, val: &SimVal) {
    match val {
        SimVal::Protected(oid) => state.protected.free(*oid),
        SimVal::Array { elems, .. } => {
            for e in elems {
                free_protected_in_val(state, e);
            }
        }
        SimVal::Record(fields) => {
            for (_, f) in fields {
                free_protected_in_val(state, f);
            }
        }
        _ => {}
    }
}

pub(crate) fn check_simval_for_sig(
    state: &mut SimState,
    sig: &forkline_elab::SignalInfo,
    val: &SimVal,
) {
    if !state.strict_runtime {
        return;
    }
    if let (Some((lo, hi)), SimVal::Int(n)) = (sig.scalar_range, val)
        && (*n < lo || *n > hi) {
            let ty = sig.type_name.as_deref().unwrap_or("integer");
            let name = if sig.display_name.is_empty() {
                crate::state::path_leaf(&sig.path)
            } else {
                sig.display_name.as_str()
            };
            state.report_runtime_error(crate::state::fmt_range_violation(
                &n.to_string(),
                ty,
                &lo.to_string(),
                &hi.to_string(),
                "signal",
                name,
            ));
            return;
        }
    check_simval_for_layout(state, &sig.path, &sig.layout, val, None);
}

/// `field`: set when checking a record element; NVC then words the error as
/// `target length` and the statement points the snippet at that element's value.
fn check_simval_for_layout(
    state: &mut SimState,
    path: &str,
    layout: &ValueLayout,
    val: &SimVal,
    field: Option<&str>,
) {
    match layout {
        ValueLayout::Array {
            left,
            dir,
            right,
            elem,
            ..
        } => {
            let lhs_len = match dir {
                Dir::To => (right - left + 1).max(0) as usize,
                Dir::Downto => (left - right + 1).max(0) as usize,
            };
            let is_bit_or_logic = matches!(**elem, ValueLayout::Logic9)
                || matches!(
                    elem.as_ref(),
                    ValueLayout::Enum { variants } if crate::value::is_bit_enum(variants)
                );
            let rhs_len = match val {
                SimVal::LogicVec { bits, .. } if is_bit_or_logic => Some(bits.len()),
                SimVal::Str(s) if is_bit_or_logic => Some(s.len()),
                SimVal::Array { elems, .. } => Some(elems.len()),
                _ => None,
            };
            if let Some(rl) = rhs_len
                && rl != lhs_len
            {
                sig_len_mismatch_cold(state, path, field, rl, lhs_len);
                return;
            }
            if let SimVal::Array { elems, .. } = val {
                for el in elems {
                    check_simval_for_layout(state, path, elem, el, field);
                    if state.stopped {
                        return;
                    }
                }
            }
        }
        ValueLayout::Record { fields } => {
            if let SimVal::Record(rfields) = val {
                for ((fname, _, flayout), (_, fval)) in fields.iter().zip(rfields.iter()) {
                    let sub_path = format!("{path}.{fname}");
                    check_simval_for_layout(state, &sub_path, flayout, fval, Some(fname.as_str()));
                    if state.stopped {
                        return;
                    }
                }
            }
        }
        _ => {}
    }
}

#[cold]
#[inline(never)]
fn sig_len_mismatch_cold(state: &mut SimState, path: &str, field: Option<&str>, rl: usize, lhs_len: usize) {
    let msg = match field {
        Some(_) => crate::state::fmt_length_mismatch("", None, rl, lhs_len),
        None => crate::state::fmt_length_mismatch("signal", Some(crate::state::path_leaf(path)), rl, lhs_len),
    };
    state.report_runtime_error(msg);
    state.len_err_field = Some(field.unwrap_or("").to_owned());
}

fn slide_to_existing(existing: &SimVal, val: SimVal) -> SimVal {
    match (existing, val) {
        (
            SimVal::LogicVec {
                bits: ex_bits,
                left,
                dir,
                right,
                signed,
            },
            SimVal::LogicVec { bits, .. },
        ) if ex_bits.len() == bits.len() => SimVal::LogicVec {
            bits,
            left: *left,
            dir: *dir,
            right: *right,
            signed: *signed,
        },
        (
            SimVal::LogicVec {
                bits: ex_bits,
                left,
                dir,
                right,
                signed,
            },
            SimVal::OthersLogic(l),
        ) => SimVal::LogicVec {
            bits: SmallBits::filled(l, ex_bits.len()),
            left: *left,
            dir: *dir,
            right: *right,
            signed: *signed,
        },
        (
            SimVal::LogicVec {
                bits: ex_bits,
                left,
                dir,
                right,
                signed,
            },
            SimVal::Str(s),
        ) if s
            .chars()
            .all(|c| c == '_' || Logic9::from_char(c).is_some()) =>
        {
            let mut bits = SmallBits::new();
            for ch in s.chars() {
                if let Some(l) = Logic9::from_char(ch) {
                    bits.push(l);
                }
            }
            if bits.len() == ex_bits.len() {
                SimVal::LogicVec {
                    bits,
                    left: *left,
                    dir: *dir,
                    right: *right,
                    signed: *signed,
                }
            } else {
                SimVal::Str(s)
            }
        }
        (
            SimVal::Array {
                elems: ex_elems,
                left,
                dir,
                right,
            },
            SimVal::Array { elems, .. },
        ) => {
            let elems = elems
                .into_iter()
                .enumerate()
                .map(|(i, el)| match ex_elems.get(i).or_else(|| ex_elems.first()) {
                    Some(ex) => slide_to_existing(ex, el),
                    None => el,
                })
                .collect();
            SimVal::Array {
                elems,
                left: *left,
                dir: *dir,
                right: *right,
            }
        }
        (
            SimVal::Array {
                elems: ex_elems,
                left,
                dir,
                right,
            },
            SimVal::OthersVal(inner),
        ) => {
            let elems = ex_elems
                .iter()
                .map(|ex| slide_to_existing(ex, (*inner).clone()))
                .collect();
            SimVal::Array {
                elems,
                left: *left,
                dir: *dir,
                right: *right,
            }
        }
        (SimVal::Record(ex_fields), SimVal::Record(new_fields)) => {
            let out = new_fields
                .into_iter()
                .map(|(fnm, fv)| {
                    if let Some((_, ex)) = ex_fields.iter().find(|(enm, _)| *enm == fnm) {
                        (fnm, slide_to_existing(ex, fv))
                    } else {
                        (fnm, fv)
                    }
                })
                .collect();
            SimVal::Record(out)
        }
        (_, other) => other,
    }
}

fn eval_index(base: SimVal, idx: i64) -> SimVal {
    match base {
        SimVal::LogicVec {
            bits,
            left,
            dir,
            ..
        } => {
            let pos = match dir {
                Dir::Downto => left - idx,
                Dir::To => idx - left,
            };
            let b = bits
                .get(pos as usize)
                .copied()
                .unwrap_or(Logic9::U);
            SimVal::Logic(b)
        }
        SimVal::Array {
            elems, left, dir, ..
        } => {
            let pos = match dir {
                Dir::Downto => left - idx,
                Dir::To => idx - left,
            };
            elems
                .get(pos as usize)
                .cloned()
                .unwrap_or(SimVal::Null)
        }
        SimVal::Str(s) => {
            // VHDL strings are 1-indexed! (`DIGITS(hi + 1)`)
            let pos = (idx - 1).max(0) as usize;
            let ch = s.as_bytes().get(pos).copied().unwrap_or(b' ') as char;
            SimVal::Str(ch.to_string())
        }
        SimVal::OthersVal(inner) => *inner,
        SimVal::OthersLogic(l) => SimVal::Logic(l),
        other => other,
    }
}

#[inline]
fn set_vhdl_str_char(s: &mut String, idx: i64, val: &SimVal) {
    let pos = (idx - 1).max(0) as usize;
    let ch = match val {
        SimVal::Str(cs) | SimVal::Line(cs) => cs.chars().next().unwrap_or(' '),
        SimVal::Logic(l) => l.to_char(),
        _ => val.to_bit_string().chars().next().unwrap_or(' '),
    };
    if ch.is_ascii() {
        let mut buf = [0u8; 1];
        buf[0] = ch as u8;
        let ch_s = std::str::from_utf8(&buf).unwrap_or(" ");
        if pos < s.len() && s.is_char_boundary(pos) && s.is_char_boundary(pos + 1) {
            // O(1) in-place single-byte write without scanning or reallocating the whole string!
            s.replace_range(pos..pos + 1, ch_s);
            return;
        }
        if pos >= s.len() && s.is_ascii() {
            if pos > s.len() {
                s.extend(std::iter::repeat_n(' ', pos - s.len()));
            }
            s.push(ch);
            return;
        }
    }
    let mut chars: Vec<char> = s.chars().collect();
    if pos >= chars.len() {
        chars.resize(pos + 1, ' ');
    }
    chars[pos] = ch;
    *s = chars.into_iter().collect();
}


fn eval_slice(base: &SimVal, s_left: i64, s_dir: Dir, s_right: i64) -> SimVal {
    match base {
        SimVal::LogicVec {
            bits,
            left,
            dir,
            signed,
            ..
        } => {
            let mut out = SmallBits::new();
            let step = if s_dir == Dir::To { 1 } else { -1 };
            let mut cur = s_left;
            loop {
                if (step > 0 && cur > s_right) || (step < 0 && cur < s_right) {
                    break;
                }
                let pos = match dir {
                    Dir::Downto => *left - cur,
                    Dir::To => cur - *left,
                };
                out.push(bits.get(pos as usize).copied().unwrap_or(Logic9::U));
                cur += step;
            }
            SimVal::LogicVec {
                bits: out,
                left: s_left,
                dir: s_dir,
                right: s_right,
                signed: *signed,
            }
        }
        SimVal::Array {
            elems,
            left,
            dir,
            ..
        } => {
            let mut out = Vec::new();
            let step = if s_dir == Dir::To { 1 } else { -1 };
            let mut cur = s_left;
            loop {
                if (step > 0 && cur > s_right) || (step < 0 && cur < s_right) {
                    break;
                }
                let pos = match dir {
                    Dir::Downto => *left - cur,
                    Dir::To => cur - *left,
                };
                out.push(elems.get(pos as usize).cloned().unwrap_or(SimVal::Null));
                cur += step;
            }
            SimVal::Array {
                elems: out,
                left: s_left,
                dir: s_dir,
                right: s_right,
            }
        }
        SimVal::Str(s) => {
            let bytes = s.as_bytes();
            let mut out = String::new();
            let step = if s_dir == Dir::To { 1 } else { -1 };
            let mut cur = s_left;
            loop {
                if (step > 0 && cur > s_right) || (step < 0 && cur < s_right) {
                    break;
                }
                let pos = (cur - 1).max(0) as usize;
                if let Some(&b) = bytes.get(pos) {
                    out.push(b as char);
                }
                cur += step;
            }
            SimVal::Str(out)
        }
        other => other.clone(),
    }
}

fn is_builtin_proc_name(name: &str) -> bool {
    matches!(
        name,
        "stop"
            | "finish"
            | "write"
            | "swrite"
            | "hwrite"
            | "bwrite"
            | "owrite"
            | "writeline"
            | "tee"
            | "readline"
            | "read"
            | "sread"
            | "string_read"
            | "hread"
            | "bread"
            | "oread"
            | "file_open"
            | "file_close"
            | "flush"
            | "deallocate"
            | "p_force"
            | "p_force_bit"
            | "p_deposit"
            | "p_release"
            | "p_release_all"
            | "p_expect_eq"
            | "p_wait_until_eq"
            | "p_expect_push"
            | "p_expect_next"
            | "p_expect_done"
            | "p_dump_tree"
            | "p_release_on_fail"
            | "p_fault_start"
            | "p_fault_end"
            | "p_fault_report"
            | "tbf_cov_delta"
            | "tbf_cone_dump"
            | "tbf_net_write_frame"
            | "tbf_net_flush_pcap"
            | "tbf_hal_caps"
            | "tbf_hal_wall_ns"
            | "tbf_hal_attach"
            | "tbf_hal_write_u8"
            | "tbf_hal_write_i32"
            | "tbf_hal_write_f64"
            | "tbf_hal_read_u8"
            | "tbf_hal_read_i32"
            | "tbf_hal_read_f64"
            | "tbf_hal_save_u8"
            | "tbf_hal_load_u8"
            | "tbf_hal_free"
            | "tbf_hal_clear"
            | "tbf_hal_checkpoint"
            | "tbf_checkpoint"
            | "uniform"
    )
}

fn glob_match(pat: &str, text: &str) -> bool {
    let p: Vec<char> = pat.chars().collect();
    let t: Vec<char> = text.chars().collect();
    let (mut pi, mut ti) = (0usize, 0usize);
    let (mut star, mut match_ti) = (None, 0usize);
    while ti < t.len() {
        if pi < p.len() && (p[pi] == '?' || p[pi] == t[ti]) {
            pi += 1;
            ti += 1;
        } else if pi < p.len() && p[pi] == '*' {
            star = Some(pi);
            pi += 1;
            match_ti = ti;
        } else if let Some(sp) = star {
            pi = sp + 1;
            match_ti += 1;
            ti = match_ti;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == '*' {
        pi += 1;
    }
    pi == p.len()
}

fn wrap_principal_value(x: f64) -> f64 {
    let two_pi = 2.0 * std::f64::consts::PI;
    let mut r = x % two_pi;
    if r <= -std::f64::consts::PI {
        r += two_pi;
    } else if r > std::f64::consts::PI {
        r -= two_pi;
    }
    if r == -0.0 { 0.0 } else { r }
}

fn simval_to_f64(val: &SimVal) -> f64 {
    match val {
        SimVal::Real(r) => *r,
        other => other.to_int().unwrap_or(0) as f64,
    }
}

fn simval_to_u8_bytes(val: &SimVal) -> Vec<u8> {
    match val {
        SimVal::Str(s) => s.chars().map(|c| c as u8).collect(),
        SimVal::Array { elems, .. } => elems
            .iter()
            .map(|e| e.to_int().unwrap_or(0).clamp(0, 255) as u8)
            .collect(),
        SimVal::LogicVec { bits, .. } => bits.iter().map(|&b| b as u8).collect(),
        other => other.to_bit_string().into_bytes(),
    }
}

fn simval_to_i32_bytes(val: &SimVal) -> Vec<u8> {
    match val {
        SimVal::Array { elems, .. } => {
            let mut out = Vec::with_capacity(elems.len() * 4);
            for e in elems {
                let v = e.to_int().unwrap_or(0) as i32;
                out.extend_from_slice(&v.to_le_bytes());
            }
            out
        }
        other => (other.to_int().unwrap_or(0) as i32).to_le_bytes().to_vec(),
    }
}

fn simval_to_f64_bytes(val: &SimVal) -> Vec<u8> {
    match val {
        SimVal::Array { elems, .. } => {
            let mut out = Vec::with_capacity(elems.len() * 8);
            for e in elems {
                let f = match e {
                    SimVal::Real(r) => *r,
                    o => o.to_int().unwrap_or(0) as f64,
                };
                out.extend_from_slice(&f.to_le_bytes());
            }
            out
        }
        SimVal::Real(r) => r.to_le_bytes().to_vec(),
        other => (other.to_int().unwrap_or(0) as f64).to_le_bytes().to_vec(),
    }
}

/// Format a predefined `to_string` value with a second argument: `TIME` unit,
/// `REAL` digits, or a `REAL` format string (IEEE 1076-2008 §5.7 / NVC `standard.c`).
fn format_predef_to_string_1(val: &SimVal, unit: Option<&str>) -> String {
    match val {
        // IEEE 1076-2008 §5.2.6 / §16.2: identifier enumeration literals are lowercase.
        SimVal::Enum(_, name) => {
            if name.starts_with('\'') || name.starts_with('\\') {
                name.clone()
            } else {
                name.to_ascii_lowercase()
            }
        }
        SimVal::TimeFs(t) => format!("{t} {}", unit.unwrap_or("fs")),
        other => other.to_bit_string(),
    }
}

fn format_predef_to_string(value: &SimVal, arg2: &SimVal) -> String {
    match (value, arg2) {
        (SimVal::TimeFs(fs), SimVal::TimeFs(unit)) if *unit != 0 => {
            format_time_in_unit(*fs, *unit)
        }
        (SimVal::Real(r), SimVal::Int(digits)) => {
            if *digits == 0 {
                format_g(*r, 17)
            } else {
                format!("{r:.prec$}", prec = (*digits).max(0) as usize)
            }
        }
        (SimVal::Real(r), SimVal::Str(fmt)) => format_real_with_spec(*r, fmt),
        _ => value.to_bit_string(),
    }
}

/// C `printf("%.*g", prec, x)` close enough for NVC `DBL_DIG` (15) and `%.17g`.
fn format_g(x: f64, prec: usize) -> String {
    if !x.is_finite() {
        return x.to_string();
    }
    if x == 0.0 {
        return "0".to_owned();
    }
    let prec = prec.max(1);
    let abs = x.abs();
    let exp = abs.log10().floor() as i32;
    if exp < -4 || exp >= prec as i32 {
        let s = format!("{:.*e}", prec.saturating_sub(1), x);
        return trim_sci(s);
    }
    let decimals = (prec as i32 - exp - 1).max(0) as usize;
    let s = format!("{x:.decimals$}");
    trim_trailing_frac_zeros(&s)
}

fn trim_trailing_frac_zeros(s: &str) -> String {
    if !s.contains('.') {
        return s.to_owned();
    }
    let t = s.trim_end_matches('0').trim_end_matches('.');
    if t.is_empty() || t == "-" {
        "0".to_owned()
    } else {
        t.to_owned()
    }
}

fn trim_sci(s: String) -> String {
    // Rust `1.23e0` / `1.2300e-04` → C-like `1.23e-4` is not required by predef1;
    // keep a trimmed mantissa.
    if let Some(epos) = s.find('e').or_else(|| s.find('E')) {
        let (mant, exp) = s.split_at(epos);
        let mant = trim_trailing_frac_zeros(mant);
        format!("{mant}{exp}")
    } else {
        s
    }
}

/// Minimal printf for `to_string(real, "%1.1f")` and similar IEEE format strings.
fn format_real_with_spec(x: f64, spec: &str) -> String {
    let bytes = spec.as_bytes();
    let pct = match bytes.iter().position(|&b| b == b'%') {
        Some(p) => p,
        None => return format_g(x, 15),
    };
    let rest = &spec[pct + 1..];
    // skip flags
    let mut i = 0usize;
    let rb = rest.as_bytes();
    while i < rb.len() && matches!(rb[i], b'-' | b'+' | b' ' | b'#' | b'0') {
        i += 1;
    }
    // width
    while i < rb.len() && rb[i].is_ascii_digit() {
        i += 1;
    }
    let mut prec = 6usize;
    if i < rb.len() && rb[i] == b'.' {
        i += 1;
        let start = i;
        while i < rb.len() && rb[i].is_ascii_digit() {
            i += 1;
        }
        prec = rest[start..i].parse().unwrap_or(0);
    }
    let conv = rest[i..].chars().next().unwrap_or('g');
    match conv {
        'f' | 'F' => format!("{x:.prec$}"),
        'e' | 'E' => format!("{x:.prec$e}"),
        _ => format_g(x, prec.max(1)),
    }
}

fn format_time_in_unit(fs: i64, unit_fs: i64) -> String {
    let (u, dec_places, label) = match unit_fs {
        1 => (1i128, Some(0usize), "fs"),
        1_000 => (1_000i128, Some(3), "ps"),
        1_000_000 => (1_000_000i128, Some(6), "ns"),
        1_000_000_000 => (1_000_000_000i128, Some(9), "us"),
        1_000_000_000_000 => (1_000_000_000_000i128, Some(12), "ms"),
        1_000_000_000_000_000 => (1_000_000_000_000_000i128, Some(15), "sec"),
        60_000_000_000_000_000 => (60_000_000_000_000_000i128, None, "min"),
        3_600_000_000_000_000_000 => (3_600_000_000_000_000_000i128, None, "hr"),
        _ => return format!("{fs} fs"),
    };
    let neg = fs < 0;
    let abs_fs = (fs as i128).abs();
    let sign = if neg { "-" } else { "" };
    let whole = abs_fs / u;
    let rem = abs_fs % u;
    if rem == 0 {
        format!("{sign}{whole} {label}")
    } else if let Some(places) = dec_places {
        let frac = format!("{rem:0places$}");
        let trimmed = frac.trim_end_matches('0');
        format!("{sign}{whole}.{trimmed} {label}")
    } else {
        let val = (fs as f64) / (u as f64);
        format!("{} {label}", format_g(val, 15))
    }
}

fn stmt_slice_is_wait_and_call_free(stmts: &[SeqStmt]) -> bool {
    stmts.iter().all(|s| match s {
        SeqStmt::Wait { .. } | SeqStmt::Call { .. } | SeqStmt::Return { .. } => false,
        SeqStmt::If {
            then_stmts,
            elsifs,
            else_stmts,
            ..
        } => {
            stmt_slice_is_wait_and_call_free(then_stmts)
                && elsifs.iter().all(|(_, bs)| stmt_slice_is_wait_and_call_free(bs))
                && stmt_slice_is_wait_and_call_free(else_stmts)
        }
        SeqStmt::Case { alts, .. } => alts
            .iter()
            .all(|(_, bs)| stmt_slice_is_wait_and_call_free(bs)),
        SeqStmt::Loop { body, .. } => stmt_slice_is_wait_and_call_free(body),
        _ => true,
    })
}

#[allow(dead_code)] // unscoped entry; callers with a declarative region use `subprogram_may_wait`
pub(crate) fn stmt_slice_may_wait(
    design: &ElaboratedDesign,
    file_idx: usize,
    stmts: &[SeqStmt],
    depth: usize,
) -> bool {
    let mut visiting = Vec::new();
    stmts_may_wait_scoped(design, file_idx, &[], stmts, depth, &mut visiting)
}

/// Whether a subprogram body can suspend, including procedures declared in `decls`.
pub(crate) fn subprogram_may_wait(
    design: &ElaboratedDesign,
    file_idx: usize,
    decls: &[Decl],
    body: &[SeqStmt],
    depth: usize,
) -> bool {
    let mut visiting = Vec::new();
    stmts_may_wait_scoped(design, file_idx, &[decls], body, depth, &mut visiting)
}

/// `visiting` holds `body.as_ptr()` of each procedure body currently on the
/// analysis stack. A cycle (overloaded procedures calling each other) adds no
/// new statements, so the callee is skipped. Empty bodies are skipped.
fn stmts_may_wait_scoped(
    design: &ElaboratedDesign,
    file_idx: usize,
    scopes: &[&[Decl]],
    stmts: &[SeqStmt],
    depth: usize,
    visiting: &mut Vec<*const SeqStmt>,
) -> bool {
    if depth >= 6 {
        return true;
    }
    for s in stmts {
        match s {
            SeqStmt::Wait { .. } => return true,
            SeqStmt::Call { expr, .. } => {
                // Protected method calls (`obj.method(...)`) can never wait in VHDL-2008.
                let callee_sym = match &design.hir_files[file_idx].expr(*expr).kind {
                    Expr::Name(sym) => Some(*sym),
                    Expr::IndexedOrCall { prefix, .. } => {
                        match &design.hir_files[file_idx].expr(*prefix).kind {
                            Expr::Name(sym) => Some(*sym),
                            Expr::Selected { field, .. } => {
                                if design.pkg_subprograms.contains_key(field)
                                    || scopes.iter().rev().any(|scope| {
                                        scope_has_procedure(scope, *field)
                                    })
                                {
                                    Some(*field)
                                } else {
                                    None // protected method (cannot suspend in VHDL-2008)
                                }
                            }
                            _ => return true,
                        }
                    }
                    Expr::Selected { field, .. } => {
                        if design.pkg_subprograms.contains_key(field)
                            || scopes.iter().rev().any(|scope| scope_has_procedure(scope, *field))
                        {
                            Some(*field)
                        } else {
                            None
                        }
                    }
                    _ => return true,
                };
                if let Some(csym) = callee_sym {
                    let cname = design.interner.resolve(csym);
                    if matches!(
                        cname,
                        "write"
                            | "hwrite"
                            | "owrite"
                            | "bwrite"
                            | "swrite"
                            | "writeline"
                            | "tee"
                            | "read"
                            | "hread"
                            | "oread"
                            | "bread"
                            | "sread"
                            | "string_read"
                            | "readline"
                            | "file_open"
                            | "file_close"
                            | "flush"
                            | "deallocate"
                            | "stop"
                            | "finish"
                            | "tbf_cov_delta"
                            | "tbf_cone_dump"
                            | "tbf_net_write_frame"
                            | "tbf_net_flush_pcap"
                    ) {
                        continue;
                    }
                    // Innermost declarative region hides outer homonyms (search last scope first).
                    let mut found_nested = false;
                    for scope in scopes.iter().rev() {
                        let procs: Vec<&Decl> = scope
                            .iter()
                            .filter(|d| {
                                matches!(
                                    d,
                                    Decl::Subprogram {
                                        kind: SubprogKind::Procedure,
                                        name,
                                        ..
                                    } if *name == csym
                                )
                            })
                            .collect();
                        if procs.is_empty() {
                            continue;
                        }
                        found_nested = true;
                        for d in procs {
                            if let Decl::Subprogram {
                                decls: ndecls,
                                body: Some(b),
                                ..
                            } = d
                                && procedure_body_may_wait(
                                    design,
                                    file_idx,
                                    scopes,
                                    ndecls,
                                    b,
                                    depth,
                                    visiting,
                                )
                            {
                                return true;
                            }
                        }
                        break;
                    }
                    if found_nested {
                        continue;
                    }
                    // Check all matching package procedures conservatively: if any can wait, return true.
                    let Some(list) = design.pkg_subprograms.get(&csym) else {
                        return true;
                    };
                    if list.is_empty() {
                        return true;
                    }
                    for (cfidx, d) in list {
                        if let Decl::Subprogram {
                            kind: SubprogKind::Procedure,
                            decls: ndecls,
                            body: Some(cbody),
                            ..
                        } = d
                            && procedure_body_may_wait(
                                design,
                                *cfidx,
                                &[],
                                ndecls,
                                cbody,
                                depth,
                                visiting,
                            )
                        {
                            return true;
                        }
                    }
                }
            }
            SeqStmt::If {
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                if stmts_may_wait_scoped(design, file_idx, scopes, then_stmts, depth, visiting)
                    || elsifs.iter().any(|(_, bs)| {
                        stmts_may_wait_scoped(design, file_idx, scopes, bs, depth, visiting)
                    })
                    || stmts_may_wait_scoped(design, file_idx, scopes, else_stmts, depth, visiting)
                {
                    return true;
                }
            }
            SeqStmt::Case { alts, .. } => {
                if alts.iter().any(|(_, bs)| {
                    stmts_may_wait_scoped(design, file_idx, scopes, bs, depth, visiting)
                }) {
                    return true;
                }
            }
            SeqStmt::Loop { body, .. }
                if stmts_may_wait_scoped(design, file_idx, scopes, body, depth, visiting) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn procedure_body_may_wait(
    design: &ElaboratedDesign,
    file_idx: usize,
    scopes: &[&[Decl]],
    ndecls: &[Decl],
    body: &[SeqStmt],
    depth: usize,
    visiting: &mut Vec<*const SeqStmt>,
) -> bool {
    if body.is_empty() {
        return false;
    }
    let key = body.as_ptr();
    if visiting.contains(&key) {
        return false;
    }
    visiting.push(key);
    let mut ext: Vec<&[Decl]> = Vec::with_capacity(scopes.len() + 1);
    ext.extend_from_slice(scopes);
    ext.push(ndecls);
    let waits = stmts_may_wait_scoped(design, file_idx, &ext, body, depth + 1, visiting);
    visiting.pop();
    waits
}

fn scope_has_procedure(scope: &[Decl], name: Symbol) -> bool {
    scope.iter().any(|d| {
        matches!(
            d,
            Decl::Subprogram {
                kind: SubprogKind::Procedure,
                name: n,
                ..
            } if *n == name
        )
    })
}


fn apply_elem_constraint_to_subtype(base: &SubtypeInd, extra: &SubtypeInd) -> SubtypeInd {
    let mut s = base.clone();
    if !extra.index_constraints.is_empty() {
        s.index_constraints = extra.index_constraints.clone();
    }
    if !extra.record_constraints.is_empty() {
        s.record_constraints = extra.record_constraints.clone();
    }
    if extra.range.is_some() {
        s.range = extra.range.clone();
    }
    s
}


fn default_val_like(v: &SimVal) -> SimVal {
    match v {
        SimVal::Record(fields) => SimVal::Record(
            fields
                .iter()
                .map(|(n, fv)| (*n, default_val_like(fv)))
                .collect(),
        ),
        SimVal::Array {
            elems,
            left,
            dir,
            right,
        } => SimVal::Array {
            elems: elems.iter().map(default_val_like).collect(),
            left: *left,
            dir: *dir,
            right: *right,
        },
        SimVal::LogicVec {
            bits,
            left,
            dir,
            right,
            signed,
        } => SimVal::LogicVec {
            bits: SmallBits::filled(
                if *signed { Logic9::U } else { Logic9::Zero },
                bits.len(),
            ),
            left: *left,
            dir: *dir,
            right: *right,
            signed: *signed,
        },
        SimVal::Str(s) => SimVal::Str(" ".repeat(s.len())),
        SimVal::Int(_) => SimVal::Int(i32::MIN as i64),
        SimVal::Bool(_) => SimVal::Bool(false),
        SimVal::Logic(_) => SimVal::Logic(Logic9::U),
        SimVal::TimeFs(_) => SimVal::TimeFs(0),
        SimVal::Real(_) => SimVal::Real(-1.797_693_134_862_315_7e308),
        SimVal::Null | SimVal::Access(_) => SimVal::Null,
        other => other.clone(),
    }
}

/// A value that is itself an array or record (not one scalar element). A one-character
/// `Str` is a CHARACTER value.
fn simval_is_composite(v: &SimVal) -> bool {
    match v {
        SimVal::Array { .. }
        | SimVal::LogicVec { .. }
        | SimVal::Record(_)
        | SimVal::OthersVal(_)
        | SimVal::OthersLogic(_) => true,
        SimVal::Str(s) => s.chars().count() != 1,
        _ => false,
    }
}

/// NVC wording for `character'val(n)` out of range.
#[cold]
#[inline(never)]
pub(crate) fn character_val_range_msg(n: i64) -> String {
    format!(
        "value {n} outside of CHARACTER range {} to {} for attribute 'VAL",
        char_pos_image(0).to_ascii_uppercase(),
        char_pos_image(255)
    )
}

/// LRM 16.2: T'VALUE(X) is an error when X is not a legal literal of T.
#[cold]
#[inline(never)]
fn value_attr_parse_error(state: &mut SimState, tname: &str, text: &str) -> SimVal {
    state.report_runtime_error(format!("{tname}'value: \"{text}\" is not a valid literal"));
    SimVal::Null
}

/// NVC wording for a failed `integer'value` parse.
#[cold]
#[inline(never)]
fn value_attr_invalid_integer(state: &mut SimState, text: &str) -> SimVal {
    state.report_runtime_error(format!("invalid integer value \"{text}\""));
    SimVal::Null
}

/// NVC wording for a slice whose direction differs from the prefix.
#[cold]
#[inline(never)]
fn slice_dir_error_cold(s_dir: Dir, p_dir: Dir) -> String {
    let s = if s_dir == Dir::To { "TO" } else { "DOWNTO" };
    let p = if p_dir == Dir::To { "TO" } else { "DOWNTO" };
    format!("range direction of slice {s} does not match prefix {p}")
}
