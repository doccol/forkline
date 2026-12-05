use std::collections::HashMap;

use forkline_base::{DiagBag, Span, Symbol, SymbolInterner};
use forkline_hir::{
    AggElem, Assoc, BinaryOp, Choice, Expr, ExprId, FileHir, RangeHir, SubprogKind, UnaryOp,
};

use crate::stdlib::{BuiltinTypes, ObjectKind, PackageScope};
use crate::types::{SubprogId, SubprogSig, TypeArena, TypeId, TypeKind};

/// Candidate set computed during Pass 1 (bottom-up) of bidirectional overload resolution.
#[derive(Clone, Debug, Default)]
pub struct CandidateSet {
    pub types: Vec<TypeId>,
    pub any_string_like: bool,
    /// When set with `any_string_like`, the literal has a non-bit/std_logic
    /// graphic (e.g. `"hello"`). It matches 1-D arrays of CHARACTER only,
    /// not `bit_vector` / `std_logic_vector` (IEEE 1076 §9.3.2). Bit and
    /// std_logic graphics, and bit-string literals, leave this clear and
    /// stay on the cheap `is_string_like_array` path.
    pub char_array_lit_only: bool,
    pub any_composite: bool,
    pub any_null_access: bool,
    pub matched_subprogs: Vec<(SubprogId, TypeId)>,
}

impl CandidateSet {
    pub fn single(ty: TypeId) -> Self {
        Self {
            types: vec![ty],
            ..Default::default()
        }
    }

    pub fn push_type(&mut self, ty: TypeId) {
        if !self.types.contains(&ty) {
            self.types.push(ty);
        }
    }

    pub fn is_empty(&self) -> bool {
        self.types.is_empty()
            && !self.any_string_like
            && !self.any_composite
            && !self.any_null_access
    }

    pub fn string_like_matches(&self, target: TypeId, types: &TypeArena) -> bool {
        if !self.any_string_like || !types.is_string_like_array(target) {
            return false;
        }
        if self.char_array_lit_only {
            return types.array_elem_is_character(target)
                || types.array_elem_is_non_logic_character(target);
        }
        true
    }

    pub fn matches_type(&self, target: TypeId, types: &TypeArena) -> bool {
        if self.types.iter().any(|&t| types.is_assignable(t, target)) {
            return true;
        }
        if self.string_like_matches(target, types) {
            return true;
        }
        if self.any_composite && (types.is_array(target) || types.is_record(target)) {
            return true;
        }
        if self.any_null_access && matches!(types.get(types.base_of(target)), TypeKind::Access { .. })
        {
            return true;
        }
        false
    }
}

#[derive(Copy, Clone, Debug)]
pub enum ExpectedType {
    Any,
    Exact(TypeId),
    Boolean,
    Discrete,
}

#[derive(Clone, Debug)]
pub struct ResolvedExpr {
    pub ty: TypeId,
    pub subprog: Option<SubprogId>,
}

/// Active lexical + imported visibility stack for resolving names & overloads.
#[derive(Clone, Debug, Default)]
pub struct ScopeStack {
    /// Scopes ordered innermost-last.
    pub scopes: Vec<PackageScope>,
    /// Named packages accessible via qualified name `pkg.item` (or `lib.pkg.item`).
    pub named_packages: HashMap<Symbol, PackageScope>,
}

impl ScopeStack {
    pub fn push_scope(&mut self, scope: PackageScope) {
        self.scopes.push(scope);
    }

    pub fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    pub fn current_mut(&mut self) -> &mut PackageScope {
        if self.scopes.is_empty() {
            self.scopes.push(PackageScope::default());
        }
        self.scopes.last_mut().unwrap()
    }

    pub fn lookup_type(&self, sym: Symbol) -> Option<TypeId> {
        for s in self.scopes.iter().rev() {
            if let Some(&t) = s.types.get(&sym) {
                return Some(t);
            }
        }
        None
    }

    pub fn lookup_object(&self, sym: Symbol) -> Option<TypeId> {
        for s in self.scopes.iter().rev() {
            if let Some(&t) = s.objects.get(&sym) {
                return Some(t);
            }
        }
        None
    }

    pub fn lookup_object_kind(&self, sym: Symbol) -> Option<ObjectKind> {
        for s in self.scopes.iter().rev() {
            if let Some(&k) = s.object_kinds.get(&sym) {
                return Some(k);
            }
            // Stop at the scope that shadows `sym` as an object even if kind wasn't recorded.
            if s.objects.contains_key(&sym) {
                return None;
            }
        }
        None
    }

    pub fn lookup_implicit_guard(&self, sym: Symbol) -> bool {
        self.scopes.iter().rev().any(|s| s.implicit_guards.contains(&sym))
    }

    pub fn lookup_signal_param(&self, sym: Symbol) -> bool {
        for s in self.scopes.iter().rev() {
            if s.signal_params.contains(&sym) {
                return true;
            }
            if s.objects.contains_key(&sym) {
                return false;
            }
        }
        false
    }

    pub fn lookup_package(&self, pkg_sym: Symbol) -> Option<&PackageScope> {
        self.named_packages.get(&pkg_sym)
    }

    pub fn lookup_attr(&self, sym: Symbol) -> Option<TypeId> {
        for s in self.scopes.iter().rev() {
            if let Some(&ty) = s.attrs.get(&sym) {
                return Some(ty);
            }
        }
        None
    }

    pub fn lookup_package_subprogs(&self, pkg_sym: Symbol, sym: Symbol) -> Vec<SubprogId> {
        if let Some(pkg) = self.named_packages.get(&pkg_sym)
            && let Some(list) = pkg.subprogs.get(&sym) {
                return list.clone();
            }
        Vec::new()
    }

    pub fn lookup_enum_lits(&self, sym: Symbol) -> Vec<TypeId> {
        let mut out = Vec::new();
        for s in self.scopes.iter().rev() {
            if let Some(list) = s.enum_lits.get(&sym) {
                for &t in list {
                    if !out.contains(&t) {
                        out.push(t);
                    }
                }
            }
        }
        out
    }

    pub fn lookup_char_lits(&self, ch: char) -> Vec<TypeId> {
        let mut out = Vec::new();
        for s in self.scopes.iter().rev() {
            if let Some(list) = s.char_lits.get(&ch) {
                for &t in list {
                    if !out.contains(&t) {
                        out.push(t);
                    }
                }
            }
        }
        out
    }

    pub fn lookup_subprogs(&self, sym: Symbol) -> Vec<SubprogId> {
        let mut out = Vec::new();
        for s in self.scopes.iter().rev() {
            if let Some(list) = s.subprogs.get(&sym) {
                for &id in list {
                    if !out.contains(&id) {
                        out.push(id);
                    }
                }
            }
        }
        out
    }

    pub fn lookup_component(
        &self,
        sym: Symbol,
    ) -> Option<&[(Symbol, TypeId, forkline_hir::PortMode, bool)]> {
        for s in self.scopes.iter().rev() {
            if let Some(list) = s.components.get(&sym) {
                return Some(list.as_slice());
            }
        }
        None
    }
}

pub const MAX_SEMA_DEPTH: usize = 64;

pub struct OverloadResolver<'a> {
    pub hir: &'a FileHir,
    pub types: &'a TypeArena,
    pub subprogs: &'a [SubprogSig],
    pub builtins: BuiltinTypes,
    pub scopes: &'a ScopeStack,
    pub interner: &'a SymbolInterner,
    pub diags: &'a mut DiagBag,
    pub strict_sema: bool,
    pub depth: usize,
    pub analysis_lib: Symbol,
    pub work_lib: Symbol,
    pub packages: &'a HashMap<(Symbol, Symbol), PackageScope>,
}

impl<'a> OverloadResolver<'a> {
    fn package_from_lib_prefix(&self, prefix: ExprId, pkg_sym: Symbol) -> Option<&PackageScope> {
        let Expr::Name(lib_sym) = self.hir.expr(prefix).kind else { return None; };
        let lib = if lib_sym == self.work_lib { self.analysis_lib } else { lib_sym };
        self.packages.get(&(lib, pkg_sym))
    }

    /// Two-pass bidirectional resolution of an expression given an expected type context.
    pub fn resolve_expr(&mut self, expr_id: ExprId, expected: ExpectedType) -> ResolvedExpr {
        let mut memo: HashMap<ExprId, CandidateSet> = HashMap::new();
        let cands = self.pass1_collect_memo(expr_id, &mut memo);
        self.pass2_select_memo(expr_id, &cands, expected, &memo)
    }

    /// Resolve a procedure call statement (`p_force(path, val)` etc.) across visible overloads.
    pub fn resolve_proc_call(&mut self, expr_id: ExprId) -> Option<SubprogId> {
        let mut memo: HashMap<ExprId, CandidateSet> = HashMap::new();
        let span = self.hir.expr(expr_id).span;
        let (pkg_prefix, sym, args) = match &self.hir.expr(expr_id).kind {
            Expr::Name(s) => (None, *s, &[][..]),
            Expr::Selected { prefix, field } => (Some(*prefix), *field, &[][..]),
            Expr::IndexedOrCall { prefix, args } => match &self.hir.expr(*prefix).kind {
                Expr::Name(s) => (None, *s, args.as_slice()),
                Expr::Selected { prefix: p, field } => (Some(*p), *field, args.as_slice()),
                _ => return None,
            },
            _ => return None,
        };

        // Check for protected-type method call (`shared_var.method(...)`) first.
        if let Some(p_expr) = pkg_prefix
            && let Expr::Name(psym) = self.hir.expr(p_expr).kind
                && let Some(pty) = self.scopes.lookup_object(psym)
                    && matches!(self.types.get(self.types.base_of(pty)), TypeKind::Protected { .. })
                    {
                        for a in args {
                            if let Some(e) = a.actual {
                                let cs = self.pass1_collect_memo(e, &mut memo);
                                let _ = self.pass2_select_memo(e, &cs, ExpectedType::Any, &memo);
                            }
                        }
                        return None;
                    }

        let overloads = if let Some(p_expr) = pkg_prefix {
            match &self.hir.expr(p_expr).kind {
                Expr::Name(pkg_sym) => self.scopes.lookup_package_subprogs(*pkg_sym, sym),
                Expr::Selected { field: pkg_sym, prefix: p } => {
                    let from_use = self.scopes.lookup_package_subprogs(*pkg_sym, sym);
                    if !from_use.is_empty() {
                        from_use
                    } else {
                        self.package_from_lib_prefix(*p, *pkg_sym)
                            .and_then(|pkg| pkg.subprogs.get(&sym).cloned())
                            .unwrap_or_default()
                    }
                }
                _ => self.scopes.lookup_subprogs(sym),
            }
        } else {
            self.scopes.lookup_subprogs(sym)
        };

        let arg_cands: Vec<(Option<ExprId>, CandidateSet)> = args
            .iter()
            .map(|a| {
                let formal = a.formal;
                let cs = a
                    .actual
                    .map(|e| self.pass1_collect_memo(e, &mut memo))
                    .unwrap_or_default();
                (formal, cs)
            })
            .collect();

        self.check_named_then_positional(args, span);

        let check_proc_args = |this: &mut Self, chosen: Option<SubprogId>| {
            for (idx, a) in args.iter().enumerate() {
                if let Some(e) = a.actual {
                    let exp = if let Some(sid) = chosen {
                        let sig = &this.subprogs[sid.0 as usize];
                        let (_pidx, exp) = this.assoc_expected(arg_cands[idx].0, idx, sig);
                        exp
                    } else {
                        ExpectedType::Any
                    };
                    this.pass2_select_memo(e, &arg_cands[idx].1, exp, &memo);
                }
            }
        };

        if overloads.is_empty() {
            if self.strict_sema {
                // Allow package-qualified calls to std/ieee/unimported-body procs if prefix wasn't a known package
                let is_unknown_pkg = pkg_prefix.is_some_and(|p| match self.hir.expr(p).kind {
                    Expr::Name(ps) => !self.scopes.named_packages.contains_key(&ps),
                    _ => true,
                });
                if !is_unknown_pkg {
                    self.diags.error(
                        "E_UNDECLARED_NAME",
                        span,
                        format!("undeclared procedure `{}`", self.interner.display(sym)),
                    );
                }
            }
            check_proc_args(self, None);
            return None;
        }

        let mut proc_count = 0usize;
        let mut matching = Vec::new();
        for sid in overloads {
            let sig = &self.subprogs[sid.0 as usize];
            if sig.kind != SubprogKind::Procedure {
                continue;
            }
            proc_count += 1;
            if self.args_match_sig(&arg_cands, sig) {
                matching.push(sid);
            }
        }

        if matching.len() == 1 {
            check_proc_args(self, Some(matching[0]));
            return Some(matching[0]);
        }
        if matching.len() > 1 {
            // Deduplicate identical signatures (e.g. package declaration + package body implementation).
            let mut dedup: Vec<SubprogId> = Vec::new();
            for &sid in &matching {
                let s1 = &self.subprogs[sid.0 as usize];
                let dup = dedup.iter().any(|&other| {
                    let s2 = &self.subprogs[other.0 as usize];
                    s1.params.len() == s2.params.len()
                        && s1
                            .params
                            .iter()
                            .zip(&s2.params)
                            .all(|(a, b)| self.types.base_of(a.ty) == self.types.base_of(b.ty))
                });
                if !dup {
                    dedup.push(sid);
                }
            }
            if dedup.len() == 1 {
                check_proc_args(self, Some(dedup[0]));
                return Some(dedup[0]);
            }
            // Prefer exact non-universal match if possible
            if let Some(best) = self.disambiguate_proc(&dedup, &arg_cands) {
                check_proc_args(self, Some(best));
                return Some(best);
            }
            let any_arg_err = arg_cands
                .iter()
                .any(|(_, cs)| cs.types.contains(&self.builtins.error));
            if !any_arg_err {
                self.diags.error(
                    "E_AMBIGUOUS_CALL",
                    span,
                    format!(
                        "ambiguous call to overloaded procedure `{}` ({} candidates match)",
                        self.interner.display(sym),
                        dedup.len()
                    ),
                );
            }
            return dedup.first().copied();
        }
        if self.strict_sema && proc_count > 0 {
            let any_arg_err = arg_cands
                .iter()
                .any(|(_, cs)| cs.is_empty() || cs.types.contains(&self.builtins.error));
            if !any_arg_err {
                self.diags.error(
                    "E_NO_OVERLOAD",
                    span,
                    format!(
                        "no matching overload for procedure `{}` with {} argument(s)",
                        self.interner.display(sym),
                        args.len()
                    ),
                );
            }
        } else if self.strict_sema && proc_count == 0 {
            self.diags.error(
                "E_UNDECLARED_NAME",
                span,
                format!(
                    "`{}` is not a procedure",
                    self.interner.display(sym)
                ),
            );
        }
        None
    }

    // -------------------------------------------------------------------------
    // Pass 1: Bottom-up candidate collection
    // -------------------------------------------------------------------------

    pub fn pass1_collect(&mut self, expr_id: ExprId) -> CandidateSet {
        let mut memo = HashMap::new();
        self.pass1_collect_memo(expr_id, &mut memo)
    }

    fn pass1_collect_memo(
        &mut self,
        expr_id: ExprId,
        memo: &mut HashMap<ExprId, CandidateSet>,
    ) -> CandidateSet {
        if let Some(cached) = memo.get(&expr_id) {
            return cached.clone();
        }
        if self.depth >= MAX_SEMA_DEPTH {
            return CandidateSet::single(self.builtins.error);
        }
        self.depth += 1;
        let res = self.pass1_collect_inner(expr_id, memo);
        self.depth -= 1;
        memo.insert(expr_id, res.clone());
        res
    }

    fn pass1_collect_inner(
        &mut self,
        expr_id: ExprId,
        memo: &mut HashMap<ExprId, CandidateSet>,
    ) -> CandidateSet {
        let span = self.hir.expr(expr_id).span;
        match &self.hir.expr(expr_id).kind {
            Expr::IntLit(_) => CandidateSet::single(self.builtins.universal_int),
            Expr::RealLit(_) => CandidateSet::single(self.builtins.universal_real),
            Expr::PhysicalLit { unit, .. } => {
                // The literal's type is the physical type that declares the unit.
                let mut cs = CandidateSet::default();
                for i in 0..self.types.len() {
                    let id = TypeId(i as u32);
                    if let TypeKind::Physical { units, .. } = self.types.get(id)
                        && units.iter().any(|(u, _)| u == unit)
                    {
                        cs.push_type(id);
                    }
                }
                if cs.is_empty() {
                    cs.push_type(self.builtins.time);
                }
                cs
            }
            Expr::CharLit(c) => {
                let mut cs = CandidateSet::default();
                for t in self.scopes.lookup_char_lits(*c) {
                    cs.push_type(t);
                }
                cs.push_type(self.builtins.character);
                cs
            }
            Expr::StringLit(s) => {
                // IEEE 1076 §9.3.2: the type is determined by context, and may
                // be any 1-D array of CHARACTER — not only predefined STRING.
                // Bit / std_logic graphic strings stay on the cheap path
                // (`char_array_lit_only` clear): `is_string_like_array` only.
                // Other literals match CHARACTER arrays without a per-match
                // character scan, and do not match bit_vector / std_logic_vector.
                let char_array_lit_only = !s.is_empty()
                    && !s.chars().all(|c| {
                        matches!(c, '0' | '1' | 'U' | 'X' | 'Z' | 'W' | 'L' | 'H' | '-')
                    });
                CandidateSet {
                    any_string_like: true,
                    char_array_lit_only,
                    ..Default::default()
                }
            }
            Expr::BitStringLit(_) => CandidateSet {
                any_string_like: true,
                ..Default::default()
            },
            Expr::Null => CandidateSet {
                any_null_access: true,
                ..Default::default()
            },
            Expr::Aggregate(elems) => {
                for el in elems {
                    let _ = self.pass1_collect_memo(el.value, memo);
                    for ch in &el.choices {
                        if let Choice::Range(RangeHir::Bounds { lhs, rhs, .. }) = ch {
                            let _ = self.pass1_collect_memo(*lhs, memo);
                            let _ = self.pass1_collect_memo(*rhs, memo);
                        }
                    }
                }
                CandidateSet {
                    any_composite: true,
                    ..Default::default()
                }
            }
            Expr::Paren(inner) => self.pass1_collect_memo(*inner, memo),
            Expr::Name(sym) => {
                let mut cs = CandidateSet::default();
                // IEEE 1076-2008 §12.3: walk lexical scopes innermost-first; an object declaration
                // in an inner scope hides outer objects, enum literals, and subprograms.
                for s in self.scopes.scopes.iter().rev() {
                    if let Some(&ty) = s.objects.get(sym) {
                        cs.push_type(ty);
                        break;
                    }
                    if let Some(elits) = s.enum_lits.get(sym) {
                        for &ety in elits {
                            cs.push_type(ety);
                        }
                    }
                    if let Some(sids) = s.subprogs.get(sym) {
                        for &sid in sids {
                            let sig = &self.subprogs[sid.0 as usize];
                            if sig.kind == SubprogKind::Function
                                && sig.params.iter().all(|p| p.has_default)
                                && let Some(ret) = sig.ret {
                                    cs.push_type(ret);
                                    cs.matched_subprogs.push((sid, ret));
                                }
                        }
                    }
                }
                if cs.is_empty() && self.strict_sema {
                    self.diags.error(
                        "E_UNDECLARED_NAME",
                        span,
                        format!("undeclared identifier `{}`", self.interner.display(*sym)),
                    );
                    return CandidateSet::single(self.builtins.error);
                }
                cs
            }
            Expr::Selected { prefix, field } => {
                // Check package-qualified name first (`pkg.item` or `lib.pkg.item`)
                let pkg_hit = match &self.hir.expr(*prefix).kind {
                    Expr::Name(pkg_sym) => self
                        .scopes
                        .named_packages
                        .get(pkg_sym)
                        .map(|pkg| (*pkg_sym, pkg)),
                    Expr::Selected { prefix: lib_expr, field: pkg_sym } => {
                        if let Some(pkg) = self.scopes.named_packages.get(pkg_sym) {
                            Some((*pkg_sym, pkg))
                        } else {
                            self.package_from_lib_prefix(*lib_expr, *pkg_sym)
                                .map(|pkg| (*pkg_sym, pkg))
                        }
                    }
                    _ => None,
                };
                if let Some((pkg_sym, pkg)) = pkg_hit {
                        let mut cs = CandidateSet::default();
                        if let Some(&ty) = pkg.objects.get(field) {
                            cs.push_type(ty);
                        }
                        if let Some(lits) = pkg.enum_lits.get(field) {
                            for &t in lits {
                                cs.push_type(t);
                            }
                        }
                        if let Some(sids) = pkg.subprogs.get(field) {
                            for &sid in sids {
                                let sig = &self.subprogs[sid.0 as usize];
                                if sig.kind == SubprogKind::Function
                                    && sig.params.iter().all(|p| p.has_default)
                                    && let Some(ret) = sig.ret {
                                        cs.push_type(ret);
                                        cs.matched_subprogs.push((sid, ret));
                                    }
                            }
                        }
                        if !cs.is_empty() {
                            return cs;
                        }
                        if self.strict_sema {
                            self.diags.error(
                                "E_UNDECLARED_NAME",
                                span,
                                format!(
                                    "no item `{}` in package `{}`",
                                    self.interner.display(*field),
                                    self.interner.display(pkg_sym)
                                ),
                            );
                            return CandidateSet::single(self.builtins.error);
                        }
                    }
                let p_cands = self.pass1_collect_memo(*prefix, memo);
                if p_cands.types.contains(&self.builtins.error) {
                    return CandidateSet::single(self.builtins.error);
                }
                let mut cs = CandidateSet::default();
                let all_sym = self.interner.lookup_vhdl("all");
                let mut saw_record = false;
                let mut saw_protected = false;
                for &pt in &p_cands.types {
                    match self.types.get(self.types.base_of(pt)) {
                        TypeKind::Record { .. } => {
                            saw_record = true;
                            if let Some(fty) = self.types.field_type(pt, *field) {
                                cs.push_type(fty);
                            }
                        }
                        TypeKind::Access { target } if Some(*field) == all_sym => {
                            cs.push_type(*target);
                        }
                        TypeKind::Protected { .. } => {
                            saw_protected = true;
                        }
                        _ => {}
                    }
                }
                if cs.is_empty() && saw_protected {
                    return CandidateSet::single(self.builtins.error);
                }
                if cs.is_empty() && saw_record && self.strict_sema {
                    self.diags.error(
                        "E_UNKNOWN_FIELD",
                        span,
                        format!(
                            "unknown record field `{}`",
                            self.interner.display(*field)
                        ),
                    );
                    return CandidateSet::single(self.builtins.error);
                }
                cs
            }
            Expr::Slice { prefix, range } => {
                if let RangeHir::Bounds { lhs, rhs, .. } = range {
                    let _ = self.pass1_collect_memo(*lhs, memo);
                    let _ = self.pass1_collect_memo(*rhs, memo);
                }
                let p_cands = self.pass1_collect_memo(*prefix, memo);
                // IEEE 1076-2008 §8.5: slicing an access-to-array implicitly dereferences `.all`!
                let mut cs = CandidateSet::default();
                for &pt in &p_cands.types {
                    match self.types.get(self.types.base_of(pt)) {
                        TypeKind::Access { target } => cs.push_type(*target),
                        _ => cs.push_type(pt),
                    }
                }
                cs.any_string_like = p_cands.any_string_like;
                cs.char_array_lit_only = p_cands.char_array_lit_only;
                cs.any_composite = p_cands.any_composite;
                cs
            }
            Expr::Qualified { type_mark, expr } => {
                let target_ty = self.lookup_qualified_type(type_mark);
                if let Some(ty) = target_ty {
                    let ic = self.pass1_collect_memo(*expr, memo);
                    if self.strict_sema
                        && !ic.is_empty()
                        && !ic.types.contains(&self.builtins.error)
                        && !ic.matches_type(ty, self.types)
                    {
                        self.diags.error(
                            "E_TYPE_MISMATCH",
                            span,
                            "qualified expression operand is not of the indicated type".to_owned(),
                        );
                    }
                    return CandidateSet::single(ty);
                }
                if self.strict_sema && !type_mark.is_empty() {
                    let last = *type_mark.last().unwrap();
                    self.diags.error(
                        "E_UNDECLARED_TYPE",
                        span,
                        format!(
                            "undeclared type `{}` in qualified expression",
                            self.interner.display(last)
                        ),
                    );
                }
                CandidateSet::single(self.builtins.error)
            }
            Expr::Attr { prefix, attr, arg } => {
                let aname = self.interner.resolve(*attr);
                if let Some(a) = arg {
                    let _ = self.pass1_collect_memo(*a, memo);
                }
                // Prefix of an attribute can be a type mark (`t_state'pos(...)`, `integer'high`),
                // a label (`'instance_name`, `'path_name`, `'simple_name`), or an object.
                let prefix_type = match self.hir.expr(*prefix).kind {
                    Expr::Name(sym) => self.scopes.lookup_type(sym),
                    _ => None,
                };
                if matches!(aname, "instance_name" | "path_name" | "simple_name") {
                    return CandidateSet::single(self.builtins.string);
                }
                if let Some(attr_ty) = self.scopes.lookup_attr(*attr) {
                    return CandidateSet::single(attr_ty);
                }
                // `work.entity'user_attr` (NVC issue197): the prefix is a
                // library-qualified unit, not an object. Do not collect it as
                // a name, or `work` is reported undeclared.
                let prefix_is_lib_unit = match self.hir.expr(*prefix).kind {
                    Expr::Selected { prefix: p, .. } => match self.hir.expr(p).kind {
                        Expr::Name(lib_sym) => {
                            lib_sym == self.work_lib || lib_sym == self.analysis_lib
                        }
                        _ => false,
                    },
                    _ => false,
                };
                let p_cands = if prefix_is_lib_unit {
                    CandidateSet::default()
                } else if let Some(pty) = prefix_type {
                    CandidateSet::single(pty)
                } else {
                    self.pass1_collect_memo(*prefix, memo)
                };
                match aname {
                    "event" | "active" | "stable" | "quiet" | "ascending" | "driving" => {
                        CandidateSet::single(self.builtins.boolean)
                    }
                    "length" | "left" | "right" | "high" | "low" | "pos" => {
                        // For enum types (`t_fsm'left`, `t_fsm'high`), left/right/high/low return the enum type!
                        if matches!(aname, "left" | "right" | "high" | "low")
                            && let Some(pty) = prefix_type
                                && matches!(
                                    self.types.get(self.types.base_of(pty)),
                                    TypeKind::Enum { .. } | TypeKind::Physical { .. } | TypeKind::Real { .. }
                                ) {
                                    return CandidateSet::single(pty);
                                }
                        CandidateSet::single(self.builtins.universal_int)
                    }
                    "image" => CandidateSet::single(self.builtins.string),
                    "last_event" | "last_active" => CandidateSet::single(self.builtins.time),
                    "delayed" | "last_value" | "driving_value" | "val" | "succ" | "pred"
                    | "leftof" | "rightof" | "value" => p_cands,
                    "transaction" => CandidateSet::single(self.builtins.bit),
                    "subtype" | "element" | "base" => p_cands,
                    _ => CandidateSet::single(self.builtins.universal_int),
                }
            }
            Expr::IndexedOrCall { prefix, args } => {
                self.collect_indexed_or_call(*prefix, args, span, memo)
            }
            Expr::Binary { op, lhs, rhs } => self.collect_binary(*op, *lhs, *rhs, span, memo),
            Expr::Unary { op, rhs } => self.collect_unary(*op, *rhs, span, memo),
            Expr::ExternalName { subtype, .. } => {
                if let Some(&last) = subtype.type_mark.last() {
                    if let Some(ty) = self.scopes.lookup_type(last) {
                        return CandidateSet::single(ty);
                    }
                    if self.strict_sema {
                        self.diags.error(
                            "E_UNDECLARED_TYPE",
                            span,
                            format!(
                                "undeclared type `{}` in external name",
                                self.interner.display(last)
                            ),
                        );
                    }
                }
                CandidateSet::single(self.builtins.error)
            }
            Expr::Allocator(inner) => {
                match &self.hir.expr(*inner).kind {
                    Expr::Slice { prefix, range } => {
                        if let RangeHir::Bounds { lhs, rhs, .. } = range {
                            let _ = self.pass1_collect_memo(*lhs, memo);
                            let _ = self.pass1_collect_memo(*rhs, memo);
                        }
                        if let Expr::Name(tsym) = self.hir.expr(*prefix).kind
                            && self.scopes.lookup_type(tsym).is_none() && self.strict_sema {
                                self.diags.error(
                                    "E_UNDECLARED_TYPE",
                                    self.hir.expr(*prefix).span,
                                    format!(
                                        "undeclared type `{}` in allocator",
                                        self.interner.display(tsym)
                                    ),
                                );
                            }
                    }
                    Expr::Name(tsym) => {
                        match self.scopes.lookup_type(*tsym) {
                            None if self.strict_sema => {
                                self.diags.error(
                                    "E_UNDECLARED_TYPE",
                                    self.hir.expr(*inner).span,
                                    format!(
                                        "undeclared type `{}` in allocator",
                                        self.interner.display(*tsym)
                                    ),
                                );
                            }
                            Some(ty)
                                if self.strict_sema && self.types.is_unconstrained_array(ty) =>
                            {
                                self.diags.error(
                                    "E_ALLOCATOR",
                                    self.hir.expr(*inner).span,
                                    "allocator subtype indication cannot be an unconstrained array type"
                                        .to_owned(),
                                );
                            }
                            _ => {}
                        }
                    }
                    _ => {
                        let _ = self.pass1_collect_memo(*inner, memo);
                    }
                }
                CandidateSet {
                    any_null_access: true,
                    ..Default::default()
                }
            }
            Expr::Error => CandidateSet::single(self.builtins.error),
        }
    }

    fn lookup_qualified_type(&self, type_mark: &[Symbol]) -> Option<TypeId> {
        if type_mark.len() >= 3 {
            let lib_sym = type_mark[0];
            let lib = if lib_sym == self.work_lib {
                self.analysis_lib
            } else {
                lib_sym
            };
            let pkg_sym = type_mark[1];
            let ty_sym = *type_mark.last()?;
            if let Some(pkg) = self.packages.get(&(lib, pkg_sym))
                && let Some(&t) = pkg.types.get(&ty_sym)
            {
                return Some(t);
            }
            return None;
        }
        if type_mark.len() == 2 {
            let pkg_sym = type_mark[0];
            let ty_sym = type_mark[1];
            if let Some(pkg) = self.scopes.named_packages.get(&pkg_sym)
                && let Some(&t) = pkg.types.get(&ty_sym)
            {
                return Some(t);
            }
            return None;
        }
        type_mark.last().and_then(|&last| self.scopes.lookup_type(last))
    }

    fn collect_indexed_or_call(
        &mut self,
        prefix: ExprId,
        args: &[Assoc],
        span: Span,
        memo: &mut HashMap<ExprId, CandidateSet>,
    ) -> CandidateSet {
        let mut cs = CandidateSet::default();

        // IEEE 1076-2008 §8.5: slice name whose discrete_range is `T'range`, `T'reverse_range`,
        // or a discrete subtype name (`vec(MyRangeSubtype)`), parsed syntactically as 1-arg IndexedOrCall.
        if args.len() == 1
            && args[0].formal.is_none()
            && let Some(arg_e) = args[0].actual
        {
            let is_range_attr = matches!(
                self.hir.expr(arg_e).kind,
                Expr::Attr { attr, .. }
                    if matches!(self.interner.resolve(attr), "range" | "reverse_range")
            );
            let is_subtype_slice = matches!(
                self.hir.expr(arg_e).kind,
                Expr::Name(tsym)
                    if self.scopes.lookup_object(tsym).is_none()
                        && self.scopes.lookup_type(tsym).is_some()
            );
            if is_range_attr || is_subtype_slice {
                let p_cands = self.pass1_collect_memo(prefix, memo);
                for &pt in &p_cands.types {
                    match self.types.get(self.types.base_of(pt)) {
                        TypeKind::Access { target } => cs.push_type(*target),
                        _ => cs.push_type(pt),
                    }
                }
                cs.any_string_like = p_cands.any_string_like;
                cs.char_array_lit_only = p_cands.char_array_lit_only;
                cs.any_composite = p_cands.any_composite;
                return cs;
            }
        }

        // Always collect argument candidates first so nested errors are reported once.
        let arg_cands: Vec<(Option<ExprId>, CandidateSet)> = args
            .iter()
            .map(|a| {
                let formal = a.formal;
                let acs = a
                    .actual
                    .map(|e| self.pass1_collect_memo(e, memo))
                    .unwrap_or_default();
                (formal, acs)
            })
            .collect();

        self.check_named_then_positional(args, span);

        // 0. Protected-type method function call (`sv.get(...)`)
        if let Expr::Selected { prefix: p, .. } = self.hir.expr(prefix).kind
            && let Expr::Name(psym) = self.hir.expr(p).kind
                && let Some(pty) = self.scopes.lookup_object(psym)
                    && matches!(self.types.get(self.types.base_of(pty)), TypeKind::Protected { .. })
                    {
                        return CandidateSet::single(self.builtins.error);
                    }

        let mut is_type_conv = false;
        let mut is_array_index = false;
        let mut type_conv_target: Option<TypeId> = None;

        // 1. Type conversion: `std_logic_vector(x)`, `unsigned(x)`, `signed(x)`, `integer(x)`, ...
        if let Expr::Name(sym) = self.hir.expr(prefix).kind
            && args.len() == 1 && args[0].formal.is_none()
                && let Some(target_ty) = self.scopes.lookup_type(sym) {
                    is_type_conv = true;
                    type_conv_target = Some(target_ty);
                    cs.push_type(target_ty);
                }

        // 2. Array indexing: `arr(i)` -> element type
        // Only treat `prefix` as a value expression if it isn't purely a type or subprogram name!
        let prefix_is_pure_fn_or_type = match &self.hir.expr(prefix).kind {
            Expr::Name(sym) => {
                self.scopes.lookup_object(*sym).is_none()
                    && (self.scopes.lookup_type(*sym).is_some()
                        || !self.scopes.lookup_subprogs(*sym).is_empty())
            }
            Expr::StringLit(s) => {
                let op_name = format!("\"{}\"", s.to_ascii_lowercase());
                self.interner
                    .lookup_vhdl(&op_name)
                    .is_some_and(|op_sym| !self.scopes.lookup_subprogs(op_sym).is_empty())
            }
            Expr::Selected { prefix: p, field } => match &self.hir.expr(*p).kind {
                Expr::Name(psym) => {
                    self.scopes.named_packages.contains_key(psym)
                        && !self.scopes.lookup_package_subprogs(*psym, *field).is_empty()
                }
                Expr::Selected { field: psym, .. } => {
                    self.scopes.named_packages.contains_key(psym)
                        && !self.scopes.lookup_package_subprogs(*psym, *field).is_empty()
                }
                _ => false,
            },
            _ => false,
        };

        if !prefix_is_pure_fn_or_type {
            // Check if prefix is an object or compound expression before collecting to avoid
            // double-reporting undeclared function names.
            let should_collect_prefix = match &self.hir.expr(prefix).kind {
                Expr::Name(sym) => self.scopes.lookup_object(*sym).is_some(),
                _ => true,
            };
            if should_collect_prefix {
                let p_cands = self.pass1_collect_memo(prefix, memo);
                if p_cands.types.contains(&self.builtins.error) {
                    return CandidateSet::single(self.builtins.error);
                }
                for &pt in &p_cands.types {
                    // IEEE 1076-2008 §8.4: indexing an access-to-array implicitly dereferences `.all`!
                    let eff_pt = match self.types.get(self.types.base_of(pt)) {
                        TypeKind::Access { target } => *target,
                        _ => pt,
                    };
                    if let Some(elem) = self.types.array_elem(eff_pt) {
                        is_array_index = true;
                        cs.push_type(elem);
                    }
                }
            }
        }

        // 3. Overloaded function call
        let (fn_sym, overloads) = match &self.hir.expr(prefix).kind {
            Expr::Name(s) => (Some(*s), self.scopes.lookup_subprogs(*s)),
            Expr::StringLit(s) => {
                let op_name = format!("\"{}\"", s.to_ascii_lowercase());
                if let Some(op_sym) = self.interner.lookup_vhdl(&op_name) {
                    (Some(op_sym), self.scopes.lookup_subprogs(op_sym))
                } else {
                    (None, Vec::new())
                }
            }
            Expr::Selected { prefix: p, field } => {
                let pkg_list = match self.hir.expr(*p).kind {
                    Expr::Name(ps) => self.scopes.lookup_package_subprogs(ps, *field),
                    Expr::Selected { field: ps, .. } => {
                        self.scopes.lookup_package_subprogs(ps, *field)
                    }
                    _ => Vec::new(),
                };
                if !pkg_list.is_empty() {
                    (Some(*field), pkg_list)
                } else {
                    (Some(*field), self.scopes.lookup_subprogs(*field))
                }
            }
            _ => (None, Vec::new()),
        };

        let mut fn_candidates_total = 0usize;
        if fn_sym.is_some() && !overloads.is_empty() {
            for sid in &overloads {
                let sig = &self.subprogs[sid.0 as usize];
                if sig.kind != SubprogKind::Function {
                    continue;
                }
                fn_candidates_total += 1;
                if self.args_match_sig(&arg_cands, sig)
                    && let Some(ret) = sig.ret {
                        cs.push_type(ret);
                        cs.matched_subprogs.push((*sid, ret));
                    }
            }
        }

        // Validate type conversions (IEEE 1076-1993 §7.3.5 / 2008 §9.3.6).
        if self.strict_sema && is_type_conv && !is_array_index && cs.matched_subprogs.is_empty()
            && let Some(target_ty) = type_conv_target
        {
            if let Some(arg_e) = args[0].actual {
                match &self.hir.expr(arg_e).kind {
                    Expr::StringLit(_)
                    | Expr::BitStringLit(_)
                    | Expr::Aggregate(_)
                    | Expr::Allocator(_)
                    | Expr::Null => {
                        self.diags.error(
                            "E_TYPE_CONV",
                            span,
                            "type conversion operand cannot be a string literal, allocator, aggregate, or null"
                                .to_owned(),
                        );
                        return CandidateSet::single(self.builtins.error);
                    }
                    _ => {}
                }
            }
            let acs = &arg_cands[0].1;
            if !acs.types.contains(&self.builtins.error) {
                let unique_base = self.unique_candidate_base(acs);
                if unique_base.is_none() && acs.types.len() > 1 {
                    self.diags.error(
                        "E_TYPE_CONV",
                        span,
                        "type of a type conversion operand must be determinable independently of the context"
                            .to_owned(),
                    );
                    return CandidateSet::single(self.builtins.error);
                }
                if !acs.is_empty() && !self.is_closely_related_conversion(acs, target_ty) {
                    self.diags.error(
                        "E_TYPE_MISMATCH",
                        span,
                        "illegal type conversion between unrelated types".to_owned(),
                    );
                    return CandidateSet::single(self.builtins.error);
                }
            }
        }

        if cs.is_empty() && self.strict_sema {
            let any_arg_err = arg_cands
                .iter()
                .any(|(_, acs)| acs.is_empty() || acs.types.contains(&self.builtins.error));
            if let Some(sym) = fn_sym {
                if fn_candidates_total > 0 {
                    if !any_arg_err {
                        self.diags.error(
                            "E_NO_OVERLOAD",
                            span,
                            format!(
                                "no matching overload for function `{}` with {} argument(s)",
                                self.interner.display(sym),
                                args.len()
                            ),
                        );
                    }
                    return CandidateSet::single(self.builtins.error);
                }
                if !is_type_conv && !is_array_index && self.scopes.lookup_object(sym).is_none() {
                    self.diags.error(
                        "E_UNDECLARED_NAME",
                        span,
                        format!(
                            "undeclared function or array `{}`",
                            self.interner.display(sym)
                        ),
                    );
                    return CandidateSet::single(self.builtins.error);
                }
            }
        }

        cs
    }

    fn unique_concrete_numeric(&self, cs: &CandidateSet, want_real: bool) -> Option<TypeId> {
        let mut found = None;
        for &t in &cs.types {
            let b = self.types.base_of(t);
            let is_conc = if want_real {
                matches!(self.types.get(b), TypeKind::Real { .. })
            } else {
                matches!(self.types.get(b), TypeKind::Integer { .. })
            };
            let is_univ = if want_real {
                matches!(self.types.get(b), TypeKind::UniversalReal)
            } else {
                matches!(self.types.get(b), TypeKind::UniversalInt)
            };
            if is_conc {
                match found {
                    None => found = Some(b),
                    Some(prev) if prev != b => return None,
                    _ => {}
                }
            } else if !is_univ {
                return None;
            }
        }
        found
    }

    fn is_only_universal(&self, cs: &CandidateSet, want_real: bool) -> bool {
        !cs.types.is_empty()
            && cs.types.iter().all(|&t| {
                let k = self.types.get(self.types.base_of(t));
                if want_real {
                    matches!(k, TypeKind::UniversalReal)
                } else {
                    matches!(k, TypeKind::UniversalInt)
                }
            })
    }

    fn unique_candidate_base(&self, cs: &CandidateSet) -> Option<TypeId> {
        let mut found = None;
        for &t in &cs.types {
            if t == self.builtins.error {
                continue;
            }
            let b = self.types.base_of(t);
            match found {
                None => found = Some(b),
                Some(prev) if prev != b => return None,
                _ => {}
            }
        }
        found
    }

    fn is_closely_related_conversion(&self, arg_cands: &CandidateSet, target_ty: TypeId) -> bool {
        if arg_cands.string_like_matches(target_ty, self.types) {
            return true;
        }
        if arg_cands.any_composite && (self.types.is_array(target_ty) || self.types.is_record(target_ty)) {
            return true;
        }
        let tb = self.types.base_of(target_ty);
        for &at in &arg_cands.types {
            let ab = self.types.base_of(at);
            if ab == tb {
                return true;
            }
            match (self.types.get(ab), self.types.get(tb)) {
                (TypeKind::Error, _) | (_, TypeKind::Error) => return true,
                // Abstract numeric types (integer <-> real) are closely related in IEEE 1076 §9.3.6
                (
                    TypeKind::Integer { .. } | TypeKind::UniversalInt | TypeKind::Real { .. } | TypeKind::UniversalReal,
                    TypeKind::Integer { .. } | TypeKind::UniversalInt | TypeKind::Real { .. } | TypeKind::UniversalReal,
                ) => return true,
                // Arrays with same dimensionality and identical base element type (e.g. slv <-> unsigned <-> signed)
                (
                    TypeKind::Array { elem: e1, dims: d1, .. },
                    TypeKind::Array { elem: e2, dims: d2, .. },
                ) if d1.len() == d2.len()
                    && self.types.base_of(*e1) == self.types.base_of(*e2) =>
                {
                    return true;
                }
                _ => {}
            }
        }
        false
    }

    fn is_phys_set_impl(&self, c: &CandidateSet) -> bool {
        c.types
            .iter()
            .any(|&t| matches!(self.types.get(self.types.base_of(t)), TypeKind::Physical { .. }))
    }

    fn collect_binary(
        &mut self,
        op: BinaryOp,
        lhs: ExprId,
        rhs: ExprId,
        span: Span,
        memo: &mut HashMap<ExprId, CandidateSet>,
    ) -> CandidateSet {
        let lc = self.pass1_collect_memo(lhs, memo);
        let rc = self.pass1_collect_memo(rhs, memo);
        if lc.types.contains(&self.builtins.error) || rc.types.contains(&self.builtins.error) {
            return CandidateSet::single(self.builtins.error);
        }
        let mut cs = CandidateSet::default();

        // Implicit IEEE 1076 `=` and `/=` exist on EVERY type (including user enums/records/arrays).
        // Matching `?=` / `?/=` are predefined only for BIT and STD_ULOGIC (and 1-D arrays of
        // those); the result type is that same element type (IEEE 1076-2008 §9.2.3).
        if matches!(op, BinaryOp::Eq | BinaryOp::Neq) {
            for &lt in &lc.types {
                if rc.matches_type(lt, self.types) {
                    cs.push_type(self.builtins.boolean);
                    break;
                }
            }
            if cs.is_empty() {
                for &rt in &rc.types {
                    if lc.matches_type(rt, self.types) {
                        cs.push_type(self.builtins.boolean);
                        break;
                    }
                }
            }
        }
        if matches!(op, BinaryOp::QEq | BinaryOp::QNeq) {
            let bit_base = self.types.base_of(self.builtins.bit);
            let sul_base = self.types.base_of(self.builtins.std_ulogic);
            let matching_ret = |t: TypeId| -> Option<TypeId> {
                let b = self.types.base_of(t);
                if b == bit_base {
                    return Some(self.builtins.bit);
                }
                if b == sul_base {
                    return Some(self.builtins.std_ulogic);
                }
                if let Some(elem) = self.types.array_elem(t) {
                    let eb = self.types.base_of(elem);
                    if eb == bit_base {
                        return Some(self.builtins.bit);
                    }
                    if eb == sul_base {
                        return Some(self.builtins.std_ulogic);
                    }
                }
                None
            };
            let mut saw_bit = false;
            let mut saw_sul = false;
            for &lt in &lc.types {
                if rc.matches_type(lt, self.types) {
                    match matching_ret(lt) {
                        Some(r) if r == self.builtins.bit => saw_bit = true,
                        Some(_) => saw_sul = true,
                        None => {}
                    }
                }
            }
            for &rt in &rc.types {
                if lc.matches_type(rt, self.types) {
                    match matching_ret(rt) {
                        Some(r) if r == self.builtins.bit => saw_bit = true,
                        Some(_) => saw_sul = true,
                        None => {}
                    }
                }
            }
            if saw_bit {
                cs.push_type(self.builtins.bit);
            }
            if saw_sul {
                cs.push_type(self.builtins.std_ulogic);
            }
        }

        // Implicit ordering `<`, `<=`, `>`, `>=` on scalar (enum/int/real/physical) & 1D discrete arrays
        if matches!(
            op,
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge
        ) {
            for &lt in &lc.types {
                let is_ord = self.types.is_discrete(lt)
                    || self.types.is_real(lt)
                    || matches!(self.types.get(self.types.base_of(lt)), TypeKind::Physical { .. })
                    || self.types.array_elem(lt).is_some_and(|e| self.types.is_discrete(e));
                if is_ord && rc.matches_type(lt, self.types) {
                    cs.push_type(self.builtins.boolean);
                    break;
                }
            }
        }

        // Lookup visible overloaded operator functions (e.g. `"+"`, `"&"`, `"<"`, `"and"`)
        if let Some(op_sym) = self.interner.lookup_vhdl(op.operator_symbol()) {
            let pair = vec![(None, lc.clone()), (None, rc.clone())];
            for sid in self.scopes.lookup_subprogs(op_sym) {
                let sig = &self.subprogs[sid.0 as usize];
                if sig.kind == SubprogKind::Function
                    && sig.params.len() == 2
                    && self.args_match_sig(&pair, sig)
                    && let Some(ret) = sig.ret {
                        cs.push_type(ret);
                        cs.matched_subprogs.push((sid, ret));
                    }
            }
        }

        // Predefined arithmetic on a single named integer or real type: T op T -> T, and
        // T op universal / universal op T -> T. Distinct named types do not combine.
        if cs.is_empty()
            && matches!(
                op,
                BinaryOp::Add
                    | BinaryOp::Sub
                    | BinaryOp::Mul
                    | BinaryOp::Div
                    | BinaryOp::Mod
                    | BinaryOp::Rem
                    | BinaryOp::Pow
            )
        {
            if op == BinaryOp::Pow {
                // IEEE 1076: T ** integer -> T for integer or real T.
                let exp_ok = self.is_only_universal(&rc, false)
                    || self.unique_concrete_numeric(&rc, false)
                        == Some(self.types.base_of(self.builtins.integer));
                if exp_ok {
                    if let Some(a) = self.unique_concrete_numeric(&lc, false) {
                        cs.push_type(a);
                    } else if let Some(a) = self.unique_concrete_numeric(&lc, true) {
                        cs.push_type(a);
                    }
                }
            } else {
                let int_op = self.unique_concrete_numeric(&lc, false);
                let int_or = self.unique_concrete_numeric(&rc, false);
                match (int_op, int_or) {
                    (Some(a), Some(b)) if a == b => cs.push_type(a),
                    (Some(a), None) if self.is_only_universal(&rc, false) => cs.push_type(a),
                    (None, Some(b)) if self.is_only_universal(&lc, false) => cs.push_type(b),
                    _ => {}
                }
                if cs.is_empty() && !matches!(op, BinaryOp::Mod | BinaryOp::Rem) {
                    let real_op = self.unique_concrete_numeric(&lc, true);
                    let real_or = self.unique_concrete_numeric(&rc, true);
                    match (real_op, real_or) {
                        (Some(a), Some(b)) if a == b => cs.push_type(a),
                        (Some(a), None) if self.is_only_universal(&rc, true) => cs.push_type(a),
                        (None, Some(b)) if self.is_only_universal(&lc, true) => cs.push_type(b),
                        _ => {}
                    }
                }
            }
        }

        // Universal numeric arithmetic fallback (`1 + 2` -> universal_int, `1.5 + 2.0` -> universal_real)
        // Two *different* named integer types never combine (IEEE 1076 §9.2: no implicit conversion
        // between distinct integer types): the universal fallback only applies when *both* operands
        // are universal (literals). Named integer/real types are handled above as T op T -> T.
        // (`**` is exempt: any integer type may be raised to an `integer` exponent.)
        let distinct_int_types = self.strict_sema
            && op != BinaryOp::Pow
            && lc.types.len() == 1
            && rc.types.len() == 1
            && {
                let (lb, rb) = (self.types.base_of(lc.types[0]), self.types.base_of(rc.types[0]));
                lb != rb
                    && matches!(self.types.get(lb), TypeKind::Integer { .. })
                    && matches!(self.types.get(rb), TypeKind::Integer { .. })
            };
        let distinct_real_types = self.strict_sema
            && lc.types.len() == 1
            && rc.types.len() == 1
            && {
                let (lb, rb) = (self.types.base_of(lc.types[0]), self.types.base_of(rc.types[0]));
                lb != rb
                    && matches!(self.types.get(lb), TypeKind::Real { .. })
                    && matches!(self.types.get(rb), TypeKind::Real { .. })
            };
        if cs.is_empty()
            && !distinct_int_types
            && self.is_only_universal(&lc, false)
            && self.is_only_universal(&rc, false)
        {
            match op {
                BinaryOp::Add
                | BinaryOp::Sub
                | BinaryOp::Mul
                | BinaryOp::Div
                | BinaryOp::Mod
                | BinaryOp::Rem
                | BinaryOp::Pow => cs.push_type(self.builtins.universal_int),
                BinaryOp::Eq
                | BinaryOp::Neq
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge => cs.push_type(self.builtins.boolean),
                _ => {}
            }
        }
        if cs.is_empty()
            && !distinct_real_types
            && self.is_only_universal(&lc, true)
            && self.is_only_universal(&rc, true)
        {
            match op {
                BinaryOp::Add
                | BinaryOp::Sub
                | BinaryOp::Mul
                | BinaryOp::Div
                | BinaryOp::Pow => cs.push_type(self.builtins.universal_real),
                BinaryOp::Eq
                | BinaryOp::Neq
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge => cs.push_type(self.builtins.boolean),
                _ => {}
            }
        }

        // Predefined arithmetic on user-declared physical types (IEEE 1076 §7.2.6 / §3.1.3).
        if cs.is_empty()
            && matches!(
                op,
                BinaryOp::Add
                    | BinaryOp::Sub
                    | BinaryOp::Mul
                    | BinaryOp::Div
                    | BinaryOp::Mod
                    | BinaryOp::Rem
            )
        {
            let is_phys = |s: &Self, t: TypeId| {
                matches!(s.types.get(s.types.base_of(t)), TypeKind::Physical { .. })
            };
            let num = |s: &Self, c: &CandidateSet| {
                c.matches_type(s.builtins.universal_int, s.types)
                    || c.matches_type(s.builtins.universal_real, s.types)
            };
            for &lt in &lc.types {
                if !is_phys(self, lt) {
                    continue;
                }
                match op {
                    BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mod | BinaryOp::Rem
                        if rc.matches_type(lt, self.types) =>
                    {
                        cs.push_type(lt)
                    }
                    BinaryOp::Mul | BinaryOp::Div if num(self, &rc) && !self.is_phys_set_impl(&rc) => {
                        cs.push_type(lt)
                    }
                    BinaryOp::Div if rc.matches_type(lt, self.types) => {
                        cs.push_type(self.builtins.universal_int)
                    }
                    _ => {}
                }
            }
            if op == BinaryOp::Mul {
                for &rt in &rc.types {
                    if is_phys(self, rt) && num(self, &lc) && !self.is_phys_set_impl(&lc) {
                        cs.push_type(rt);
                    }
                }
            }
        }

        // Array concatenation (`a & b`) works for any 1D array type (including user array types,
        // and `elem & elem -> array_type` per IEEE 1076-2008 §9.2.5)
        if op == BinaryOp::Concat && cs.is_empty() {
            for &lt in &lc.types {
                if let Some(elem) = self.types.array_elem(lt)
                    && (rc.matches_type(lt, self.types) || rc.matches_type(elem, self.types)) {
                        cs.push_type(lt);
                    }
            }
            for &rt in &rc.types {
                if let Some(elem) = self.types.array_elem(rt)
                    && (lc.matches_type(rt, self.types) || lc.matches_type(elem, self.types)) {
                        cs.push_type(rt);
                    }
            }
            if cs.is_empty() {
                for scope in self.scopes.scopes.iter().rev() {
                    for &tid in scope.types.values() {
                        if let Some(elem) = self.types.array_elem(tid)
                            && lc.matches_type(elem, self.types)
                            && rc.matches_type(elem, self.types)
                        {
                            cs.push_type(tid);
                        }
                    }
                }
            }
        }

        // Shift/rotate operators (`sll`, `srl`, `sla`, `sra`, `rol`, `ror`) are implicitly defined
        // for any 1D array of `bit`, `boolean`, or `std_ulogic` (IEEE 1076-2008 §9.2.4).
        if matches!(
            op,
            BinaryOp::Sll
                | BinaryOp::Srl
                | BinaryOp::Sla
                | BinaryOp::Sra
                | BinaryOp::Rol
                | BinaryOp::Ror
        ) && cs.is_empty()
            && rc.matches_type(self.builtins.integer, self.types)
        {
            for &lt in &lc.types {
                if let Some(elem) = self.types.array_elem(lt) {
                    let eb = self.types.base_of(elem);
                    if eb == self.types.base_of(self.builtins.bit)
                        || eb == self.types.base_of(self.builtins.boolean)
                        || eb == self.types.base_of(self.builtins.std_ulogic)
                    {
                        cs.push_type(lt);
                    }
                }
            }
        }

        // Logical operators are predefined for any one-dimensional array type whose element
        // type is BIT or BOOLEAN (IEEE 1076-2008 §9.2.2): `"and"(L, R: T) return T`.
        // std_ulogic arrays stay with the IEEE.STD_LOGIC_1164 declarations.
        if matches!(
            op,
            BinaryOp::And
                | BinaryOp::Or
                | BinaryOp::Nand
                | BinaryOp::Nor
                | BinaryOp::Xor
                | BinaryOp::Xnor
        ) && cs.is_empty()
        {
            for &lt in &lc.types {
                if let Some(elem) = self.types.array_elem(lt) {
                    let one_d = matches!(
                        self.types.get(self.types.base_of(lt)),
                        TypeKind::Array { dims, .. } if dims.len() == 1
                    );
                    let eb = self.types.base_of(elem);
                    if one_d
                        && (eb == self.types.base_of(self.builtins.bit)
                            || eb == self.types.base_of(self.builtins.boolean))
                        && rc.matches_type(lt, self.types)
                    {
                        cs.push_type(lt);
                        break;
                    }
                }
            }
            if cs.is_empty() {
                for &rt in &rc.types {
                    if let Some(elem) = self.types.array_elem(rt) {
                        let one_d = matches!(
                            self.types.get(self.types.base_of(rt)),
                            TypeKind::Array { dims, .. } if dims.len() == 1
                        );
                        let eb = self.types.base_of(elem);
                        if one_d
                            && (eb == self.types.base_of(self.builtins.bit)
                                || eb == self.types.base_of(self.builtins.boolean))
                            && lc.matches_type(rt, self.types)
                        {
                            cs.push_type(rt);
                            break;
                        }
                    }
                }
            }
        }

        if cs.is_empty() && self.strict_sema && !lc.is_empty() && !rc.is_empty() {
            self.diags.error(
                "E_NO_OVERLOAD",
                span,
                format!(
                    "no matching operator {} for operand types",
                    op.operator_symbol()
                ),
            );
            return CandidateSet::single(self.builtins.error);
        }

        cs
    }

    fn collect_unary(
        &mut self,
        op: UnaryOp,
        rhs: ExprId,
        span: Span,
        memo: &mut HashMap<ExprId, CandidateSet>,
    ) -> CandidateSet {
        let rc = self.pass1_collect_memo(rhs, memo);
        if rc.types.contains(&self.builtins.error) {
            return CandidateSet::single(self.builtins.error);
        }
        match op {
            UnaryOp::Cond => {
                if self.strict_sema && !rc.is_empty() && !self.is_condition_convertible(&rc) {
                    self.diags.error(
                        "E_TYPE_MISMATCH",
                        span,
                        "condition operator `??` requires bit, std_ulogic, or boolean operand"
                            .to_owned(),
                    );
                    return CandidateSet::single(self.builtins.error);
                }
                CandidateSet::single(self.builtins.boolean)
            }
            UnaryOp::Plus | UnaryOp::Minus | UnaryOp::Abs => {
                if !self.strict_sema || rc.is_empty() {
                    return rc;
                }
                let mut cs = CandidateSet::default();
                let sgn_base = self.types.base_of(self.builtins.signed);
                for &rt in &rc.types {
                    let rb = self.types.base_of(rt);
                    if self.types.is_integer(rt)
                        || self.types.is_real(rt)
                        || matches!(self.types.get(rb), TypeKind::Physical { .. })
                        || rb == sgn_base
                    {
                        cs.push_type(rt);
                    }
                }
                // Check user/stdlib unary operator overloads (e.g. sfixed, float, custom types)
                let op_name = match op {
                    UnaryOp::Plus => "\"+\"",
                    UnaryOp::Minus => "\"-\"",
                    UnaryOp::Abs => "\"abs\"",
                    _ => unreachable!(),
                };
                if let Some(op_sym) = self.interner.lookup_vhdl(op_name) {
                    let single = vec![(None, rc.clone())];
                    for sid in self.scopes.lookup_subprogs(op_sym) {
                        let sig = &self.subprogs[sid.0 as usize];
                        if sig.kind == SubprogKind::Function
                            && sig.params.len() == 1
                            && self.args_match_sig(&single, sig)
                            && let Some(ret) = sig.ret {
                                cs.push_type(ret);
                                cs.matched_subprogs.push((sid, ret));
                            }
                    }
                }
                if cs.is_empty() {
                    self.diags.error(
                        "E_NO_OVERLOAD",
                        span,
                        format!("no matching unary operator {op_name} for operand type"),
                    );
                    return CandidateSet::single(self.builtins.error);
                }
                cs
            }
            UnaryOp::Not => {
                if !self.strict_sema || rc.is_empty() || rc.any_string_like || rc.any_composite {
                    return rc;
                }
                let mut cs = CandidateSet::default();
                if let Some(op_sym) = self.interner.lookup_vhdl("\"not\"") {
                    let single = vec![(None, rc.clone())];
                    for sid in self.scopes.lookup_subprogs(op_sym) {
                        let sig = &self.subprogs[sid.0 as usize];
                        if sig.kind == SubprogKind::Function
                            && sig.params.len() == 1
                            && self.args_match_sig(&single, sig)
                            && let Some(ret) = sig.ret {
                                cs.push_type(ret);
                                cs.matched_subprogs.push((sid, ret));
                            }
                    }
                }
                for &rt in &rc.types {
                    if let Some(elem) = self.types.array_elem(rt) {
                        let eb = self.types.base_of(elem);
                        if eb == self.types.base_of(self.builtins.boolean)
                            || eb == self.types.base_of(self.builtins.bit)
                            || eb == self.types.base_of(self.builtins.std_ulogic)
                        {
                            cs.push_type(rt);
                        }
                    }
                }
                if cs.is_empty() {
                    self.diags.error(
                        "E_NO_OVERLOAD",
                        span,
                        "no matching unary operator \"not\" for operand type".to_owned(),
                    );
                    return CandidateSet::single(self.builtins.error);
                }
                cs
            }
            UnaryOp::RedAnd
            | UnaryOp::RedOr
            | UnaryOp::RedNand
            | UnaryOp::RedNor
            | UnaryOp::RedXor
            | UnaryOp::RedXnor => {
                let mut cs = CandidateSet::default();
                for &rt in &rc.types {
                    if let Some(elem) = self.types.array_elem(rt) {
                        cs.push_type(elem);
                    }
                }
                if cs.is_empty() {
                    if self.strict_sema && !rc.is_empty() && !rc.any_string_like && !rc.any_composite {
                        self.diags.error(
                            "E_NO_OVERLOAD",
                            span,
                            "unary reduction operator requires a 1D bit/logic array operand"
                                .to_owned(),
                        );
                        return CandidateSet::single(self.builtins.error);
                    }
                    cs.push_type(self.builtins.std_logic);
                }
                cs
            }
        }
    }

    fn is_condition_convertible(&self, cands: &CandidateSet) -> bool {
        cands.matches_type(self.builtins.boolean, self.types)
            || cands.matches_type(self.builtins.bit, self.types)
            || cands.matches_type(self.builtins.std_ulogic, self.types)
    }

    fn peel_paren(&self, mut expr: ExprId) -> ExprId {
        for _ in 0..32 {
            match &self.hir.expr(expr).kind {
                Expr::Paren(inner) => expr = *inner,
                _ => break,
            }
        }
        expr
    }

    fn expr_root_symbol(&self, mut expr: ExprId) -> Option<Symbol> {
        for _ in 0..32 {
            match &self.hir.expr(expr).kind {
                Expr::Name(s) => return Some(*s),
                Expr::Paren(inner) => expr = *inner,
                Expr::Slice { prefix, .. }
                | Expr::IndexedOrCall { prefix, .. }
                | Expr::Selected { prefix, .. } => expr = *prefix,
                _ => return None,
            }
        }
        None
    }

    fn conversion_inner(&self, formal: ExprId) -> Option<(ExprId, ExprId)> {
        let formal = self.peel_paren(formal);
        match &self.hir.expr(formal).kind {
            Expr::IndexedOrCall { prefix, args } if args.len() == 1 => {
                args[0].actual.map(|inner| (*prefix, inner))
            }
            _ => None,
        }
    }

    fn conversion_target_type(&self, prefix: ExprId) -> Option<TypeId> {
        let prefix = self.peel_paren(prefix);
        match &self.hir.expr(prefix).kind {
            Expr::Name(sym) => {
                let sym = *sym;
                if let Some(ty) = self.scopes.lookup_type(sym) {
                    return Some(ty);
                }
                let rets: Vec<TypeId> = self
                    .scopes
                    .lookup_subprogs(sym)
                    .into_iter()
                    .filter_map(|sid| self.subprogs[sid.0 as usize].ret)
                    .collect();
                if !rets.is_empty()
                    && rets
                        .iter()
                        .all(|&t| self.types.base_of(t) == self.types.base_of(rets[0]))
                {
                    Some(rets[0])
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn formal_subelement_type(&self, formal: ExprId, root_ty: TypeId) -> Option<TypeId> {
        let formal = self.peel_paren(formal);
        match &self.hir.expr(formal).kind {
            Expr::Name(_) => Some(root_ty),
            Expr::Selected { prefix, field } => {
                let pty = self.formal_subelement_type(*prefix, root_ty)?;
                self.types.field_type(pty, *field)
            }
            Expr::Slice { prefix, .. } => {
                let pty = self.formal_subelement_type(*prefix, root_ty)?;
                if self.types.is_array(pty) {
                    Some(pty)
                } else {
                    None
                }
            }
            Expr::IndexedOrCall { prefix, .. } => {
                let pty = self.formal_subelement_type(*prefix, root_ty)?;
                self.types.array_elem(pty)
            }
            _ => None,
        }
    }

    fn resolve_assoc_formal(&self, formal: ExprId, sig: &SubprogSig) -> Option<(usize, TypeId)> {
        if let Some(root) = self.expr_root_symbol(formal) {
            if let Some(idx) = sig.params.iter().position(|p| p.name == root) {
                let ty = self.formal_subelement_type(formal, sig.params[idx].ty)?;
                return Some((idx, ty));
            }
        }
        if let Some((prefix, inner)) = self.conversion_inner(formal) {
            if let Some(iroot) = self.expr_root_symbol(inner) {
                if let Some(idx) = sig.params.iter().position(|p| p.name == iroot) {
                    if let Some(cty) = self.conversion_target_type(prefix) {
                        return Some((idx, cty));
                    }
                }
            }
        }
        None
    }

    /// True when `formal` is a type/function conversion around a parameter
    /// (`f1(b)`), not a parameter name or subelement (`b`, `p(1)`).
    fn is_conversion_assoc_formal(&self, formal: ExprId, sig: &SubprogSig) -> bool {
        if let Some(root) = self.expr_root_symbol(formal) {
            if sig.params.iter().any(|p| p.name == root) {
                return false;
            }
        }
        if let Some((_prefix, inner)) = self.conversion_inner(formal) {
            if let Some(iroot) = self.expr_root_symbol(inner) {
                return sig.params.iter().any(|p| p.name == iroot);
            }
        }
        false
    }

    fn assoc_expected(
        &self,
        formal: Option<ExprId>,
        pos: usize,
        sig: &SubprogSig,
    ) -> (usize, ExpectedType) {
        if let Some(f) = formal {
            if let Some((idx, ty)) = self.resolve_assoc_formal(f, sig) {
                if self.is_conversion_assoc_formal(f, sig) {
                    return (idx, ExpectedType::Any);
                }
                return (idx, ExpectedType::Exact(ty));
            }
            return (pos, ExpectedType::Any);
        }
        if let Some(p) = sig.params.get(pos) {
            (pos, ExpectedType::Exact(p.ty))
        } else {
            (pos, ExpectedType::Any)
        }
    }

    /// Expected type of one association against `sig`.
    /// `None` when a named formal does not resolve to a parameter of this signature.
    fn assoc_match_ty(
        &self,
        formal: Option<ExprId>,
        pos: usize,
        sig: &SubprogSig,
    ) -> Option<TypeId> {
        if let Some(f) = formal {
            self.resolve_assoc_formal(f, sig).map(|(_, ty)| ty)
        } else {
            sig.params.get(pos).map(|p| p.ty)
        }
    }

    fn args_match_sig(&self, args: &[(Option<ExprId>, CandidateSet)], sig: &SubprogSig) -> bool {
        // 0 = unbound, 1 = associated as a whole, 2 = associated by subelement.
        let mut bound: Vec<u8> = vec![0; sig.params.len()];
        for (idx, (formal, cs)) in args.iter().enumerate() {
            let (param_idx, exp_ty) = if let Some(f) = formal {
                let Some(resolved) = self.resolve_assoc_formal(*f, sig) else {
                    return false;
                };
                resolved
            } else {
                let Some(p) = sig.params.get(idx) else {
                    return false;
                };
                (idx, p.ty)
            };
            if param_idx >= sig.params.len() {
                return false;
            }
            // Positional, simple-name, and type-conversion formals bind the
            // whole formal. A selected/indexed formal binds one subelement.
            let partial = if let Some(f) = formal {
                !matches!(self.hir.expr(self.peel_paren(*f)).kind, Expr::Name(_))
                    && !self.is_conversion_assoc_formal(*f, sig)
            } else {
                false
            };
            if partial {
                if bound[param_idx] == 1 {
                    return false;
                }
                bound[param_idx] = 2;
            } else {
                if bound[param_idx] != 0 {
                    return false;
                }
                bound[param_idx] = 1;
            }
            let conversion_formal = if let Some(f) = formal {
                self.is_conversion_assoc_formal(*f, sig)
            } else {
                false
            };
            if !conversion_formal && !cs.is_empty() && !cs.matches_type(exp_ty, self.types) {
                return false;
            }
        }
        // Every unbound parameter must have a default value.
        for (i, &is_bound) in bound.iter().enumerate() {
            if is_bound == 0 && !sig.params[i].has_default {
                return false;
            }
        }
        true
    }

    fn disambiguate_proc(
        &self,
        matching: &[SubprogId],
        args: &[(Option<ExprId>, CandidateSet)],
    ) -> Option<SubprogId> {
        // Prefer an overload where every non-universal candidate matches base type directly.
        let mut exact_matches = Vec::new();
        for &sid in matching {
            let sig = &self.subprogs[sid.0 as usize];
            let all_direct = args.iter().enumerate().all(|(i, (formal, cs))| {
                let Some(exp_ty) = self.assoc_match_ty(*formal, i, sig) else {
                    return false;
                };
                let pty = self.types.base_of(exp_ty);
                cs.types.iter().any(|&t| self.types.base_of(t) == pty)
            });
            if all_direct {
                exact_matches.push(sid);
            }
        }
        if exact_matches.len() == 1 {
            Some(exact_matches[0])
        } else {
            None
        }
    }

    /// Filter and disambiguate overloaded function/operator candidates under `expected`.
    /// Returns `Ok(Some(sid))` when uniquely resolved, `Ok(None)` when no subprogram applies or
    /// resolution is deferred (`ExpectedType::Any` with distinct return base types), or `Err(count)`
    /// when genuinely ambiguous per IEEE 1076-2008 §12.5.
    fn select_subprog_for_expected(
        &self,
        matched: &[(SubprogId, TypeId)],
        expected: ExpectedType,
        args: &[(Option<ExprId>, CandidateSet)],
    ) -> Result<Option<SubprogId>, usize> {
        if matched.is_empty() {
            return Ok(None);
        }
        let viable: Vec<(SubprogId, TypeId)> = match expected {
            ExpectedType::Exact(target) => matched
                .iter()
                .copied()
                .filter(|(_, rt)| self.types.is_assignable(*rt, target))
                .collect(),
            ExpectedType::Boolean => {
                let bool_direct: Vec<(SubprogId, TypeId)> = matched
                    .iter()
                    .copied()
                    .filter(|(_, rt)| self.types.is_assignable(*rt, self.builtins.boolean))
                    .collect();
                if !bool_direct.is_empty() {
                    bool_direct
                } else {
                    matched
                        .iter()
                        .copied()
                        .filter(|(_, rt)| {
                            self.types.is_assignable(*rt, self.builtins.bit)
                                || self.types.is_assignable(*rt, self.builtins.std_ulogic)
                        })
                        .collect()
                }
            }
            ExpectedType::Discrete => matched
                .iter()
                .copied()
                .filter(|(_, rt)| self.types.is_discrete(*rt))
                .collect(),
            ExpectedType::Any => matched.to_vec(),
        };

        if viable.is_empty() {
            return Ok(None);
        }

        // Deduplicate homographs (identical parameter base types & return base type, IEEE 1076 §4.5),
        // preferring user-defined declarations over builtin stubs.
        let mut dedup: Vec<(SubprogId, Vec<TypeId>, TypeId)> = Vec::new();
        for (sid, rt) in viable {
            let sig = &self.subprogs[sid.0 as usize];
            let p_bases: Vec<TypeId> = sig.params.iter().map(|p| self.types.base_of(p.ty)).collect();
            let r_base = self.types.base_of(rt);
            if let Some(existing) = dedup
                .iter_mut()
                .find(|(_, pb, rb)| *pb == p_bases && *rb == r_base)
            {
                if !sig.is_builtin && self.subprogs[existing.0.0 as usize].is_builtin {
                    existing.0 = sid;
                }
            } else {
                dedup.push((sid, p_bases, r_base));
            }
        }

        if dedup.len() == 1 {
            return Ok(Some(dedup[0].0));
        }

        // Universal numeric preference (IEEE 1076-2008 §9.3.6 / §12.5):
        // When all arguments are universal_integer (or universal_real), prefer the predefined
        // `integer` (or `real`) operator signature.
        if !args.is_empty()
            && args
                .iter()
                .all(|(_, cs)| cs.types.contains(&self.builtins.universal_int))
        {
            let int_base = self.types.base_of(self.builtins.integer);
            let int_matches: Vec<SubprogId> = dedup
                .iter()
                .filter(|(sid, _, _)| {
                    let sig = &self.subprogs[sid.0 as usize];
                    args.iter().enumerate().all(|(i, (formal, _))| {
                        self.assoc_match_ty(*formal, i, sig)
                            .is_some_and(|ty| self.types.base_of(ty) == int_base)
                    })
                })
                .map(|(sid, _, _)| *sid)
                .collect();
            if int_matches.len() == 1 {
                return Ok(Some(int_matches[0]));
            }
        }
        if !args.is_empty()
            && args
                .iter()
                .all(|(_, cs)| cs.types.contains(&self.builtins.universal_real))
        {
            let real_base = self.types.base_of(self.builtins.real);
            let real_matches: Vec<SubprogId> = dedup
                .iter()
                .filter(|(sid, _, _)| {
                    let sig = &self.subprogs[sid.0 as usize];
                    args.iter().enumerate().all(|(i, (formal, _))| {
                        self.assoc_match_ty(*formal, i, sig)
                            .is_some_and(|ty| self.types.base_of(ty) == real_base)
                    })
                })
                .map(|(sid, _, _)| *sid)
                .collect();
            if real_matches.len() == 1 {
                return Ok(Some(real_matches[0]));
            }
        }

        // Direct non-universal base-type match (without relying on untyped string/aggregate wildcards):
        let direct: Vec<SubprogId> = dedup
            .iter()
            .filter(|(sid, _, _)| {
                let sig = &self.subprogs[sid.0 as usize];
                args.iter().enumerate().all(|(i, (formal, cs))| {
                    self.assoc_match_ty(*formal, i, sig).is_some_and(|ty| {
                        let p_base = self.types.base_of(ty);
                        cs.types.iter().any(|&t| self.types.base_of(t) == p_base)
                    })
                })
            })
            .map(|(sid, _, _)| *sid)
            .collect();
        if direct.len() == 1 {
            return Ok(Some(direct[0]));
        }

        // If `expected` is `Any` and candidates return distinct base types, an outer untyped
        // context (such as a component port map) may have omitted the target type; only flag
        // `ExpectedType::Any` when all remaining candidates collapse to the SAME return base type
        // (e.g. `("01" & "10") = "0110"` where every `"="` returns `boolean`).
        if matches!(expected, ExpectedType::Any) {
            let first_ret = dedup[0].2;
            let same_ret = dedup.iter().all(|(_, _, rb)| *rb == first_ret);
            if !same_ret {
                return Ok(None);
            }
        }

        Err(dedup.len())
    }

    // -------------------------------------------------------------------------
    // Pass 2: Top-down expected-type selection & overload ambiguity verification
    // -------------------------------------------------------------------------

    fn check_named_then_positional(&mut self, args: &[Assoc], span: Span) {
        if !self.strict_sema {
            return;
        }
        let mut seen_named = false;
        for a in args {
            if a.formal.is_some() {
                seen_named = true;
            } else if seen_named {
                self.diags.error(
                    "E_ASSOC",
                    span,
                    "positional association cannot follow a named association".to_owned(),
                );
            }
        }
        self.check_conversion_formals(args, span);
    }

    /// Type-check `conv(formal) => actual` associations (VESTS tc144).
    fn check_conversion_formals(&mut self, args: &[Assoc], span: Span) {
        for a in args {
            let Some(f) = a.formal else { continue };
            let Some(actual) = a.actual else { continue };
            let Expr::IndexedOrCall { prefix, args: fargs } = &self.hir.expr(f).kind else {
                continue;
            };
            if fargs.len() != 1 {
                continue;
            }
            let conv_ty = match self.hir.expr(*prefix).kind {
                Expr::Name(sym) => {
                    if let Some(ty) = self.scopes.lookup_type(sym) {
                        Some(ty)
                    } else {
                        let rets: Vec<TypeId> = self
                            .scopes
                            .lookup_subprogs(sym)
                            .into_iter()
                            .filter_map(|sid| self.subprogs[sid.0 as usize].ret)
                            .collect();
                        if !rets.is_empty()
                            && rets.iter().all(|&t| self.types.base_of(t) == self.types.base_of(rets[0]))
                        {
                            Some(rets[0])
                        } else {
                            None
                        }
                    }
                }
                _ => None,
            };
            let Some(cty) = conv_ty else { continue };
            if cty == self.builtins.error {
                continue;
            }
            // `F1(formal) => F2(actual)` is a pair of conversion functions (VESTS tc154).
            // Only check when the actual is a simple object name (VESTS tc144).
            if !matches!(self.hir.expr(actual).kind, Expr::Name(_)) {
                continue;
            }
            let at = self.resolve_expr(actual, ExpectedType::Any);
            if at.ty == self.builtins.error {
                continue;
            }
            if !self.types.is_assignable(at.ty, cty) && !self.types.is_assignable(cty, at.ty) {
                self.diags.error(
                    "E_TYPE_MISMATCH",
                    span,
                    "the type of an association actual does not match the conversion formal"
                        .to_owned(),
                );
            }
        }
    }

    /// Structurally illegal aggregates (VESTS 07.03). Named-then-positional is legal;
    /// positional-then-named is not. `others` must be alone in the last element.
    fn check_aggregate_shape(&mut self, elems: &[AggElem], span: Span) {
        if !self.strict_sema {
            return;
        }
        let mut seen_named = false;
        let mut others_count = 0usize;
        let last = elems.len().saturating_sub(1);
        for (i, el) in elems.iter().enumerate() {
            let positional = el.choices.is_empty();
            if positional && seen_named {
                self.diags.error(
                    "E_AGGREGATE",
                    span,
                    "positional association follows a named association in an aggregate".to_owned(),
                );
            }
            if !positional {
                seen_named = true;
            }
            let has_others = el.choices.iter().any(|c| matches!(c, Choice::Others));
            if has_others {
                others_count += 1;
                if el.choices.len() != 1 {
                    self.diags.error(
                        "E_AGGREGATE",
                        span,
                        "`others` must be the only choice in its aggregate association".to_owned(),
                    );
                }
                if i != last {
                    self.diags.error(
                        "E_AGGREGATE",
                        span,
                        "`others` must be the last association in an aggregate".to_owned(),
                    );
                }
            }
        }
        if others_count > 1 {
            self.diags.error(
                "E_AGGREGATE",
                span,
                "aggregate has more than one `others` choice".to_owned(),
            );
        }

        let mut seen_ints = Vec::new();
        let mut seen_names = Vec::new();
        let mut seen_chars = Vec::new();
        for el in elems {
            for ch in &el.choices {
                let Choice::Expr(id) = ch else { continue };
                match self.hir.expr(*id).kind {
                    Expr::IntLit(v) => {
                        if seen_ints.contains(&v) {
                            self.diags.error(
                                "E_AGGREGATE",
                                span,
                                "duplicate choice in aggregate".to_owned(),
                            );
                        } else {
                            seen_ints.push(v);
                        }
                    }
                    Expr::Name(sym) => {
                        if seen_names.contains(&sym) {
                            self.diags.error(
                                "E_AGGREGATE",
                                span,
                                "duplicate choice in aggregate".to_owned(),
                            );
                        } else {
                            seen_names.push(sym);
                        }
                    }
                    Expr::CharLit(c) => {
                        if seen_chars.contains(&c) {
                            self.diags.error(
                                "E_AGGREGATE",
                                span,
                                "duplicate choice in aggregate".to_owned(),
                            );
                        } else {
                            seen_chars.push(c);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    /// For an aggregate with a known target type: record fields, 1-D array element type,
    /// whether the target is an array (any dimensionality), and whether any index is unconstrained.
    #[allow(clippy::type_complexity)]
    fn aggregate_target(
        &self,
        expected: ExpectedType,
    ) -> (
        Option<Vec<(Symbol, TypeId)>>,
        Option<TypeId>,
        bool,
        bool,
        Option<Vec<crate::types::ArrayBound>>,
    ) {
        let ExpectedType::Exact(t) = expected else {
            return (None, None, false, false, None);
        };
        match self.types.get(self.types.base_of(t)) {
            TypeKind::Record { fields, .. } => {
                let fts = fields
                    .iter()
                    .map(|(n, fty)| (*n, self.types.field_type(t, *n).unwrap_or(*fty)))
                    .collect();
                (Some(fts), None, false, false, None)
            }
            TypeKind::Array { .. } => {
                let bounds = self.types.index_bounds_of(t);
                let one_d = bounds.as_ref().is_some_and(|b| b.len() == 1);
                let uncon = bounds.as_ref().is_some_and(|b| {
                    b.iter()
                        .any(|x| matches!(x, crate::types::ArrayBound::Unconstrained(_)))
                });
                let elem = if one_d { self.types.array_elem(t) } else { None };
                (None, elem, true, uncon, bounds)
            }
            _ => (None, None, false, false, None),
        }
    }

    /// Field types an element of a record aggregate covers (positional, named, `|` or `others`).
    fn record_choice_types(
        &self,
        elems: &[AggElem],
        idx: usize,
        fields: &[(Symbol, TypeId)],
    ) -> Option<Vec<TypeId>> {
        let el = &elems[idx];
        if el.choices.is_empty() {
            return fields.get(idx).map(|f| vec![f.1]);
        }
        let mut out = Vec::new();
        for ch in &el.choices {
            match ch {
                Choice::Expr(c) => {
                    if let Expr::Name(sym) = self.hir.expr(*c).kind {
                        out.push(fields.iter().find(|(n, _)| *n == sym)?.1);
                    } else {
                        return None;
                    }
                }
                Choice::Others => {
                    let mut named: Vec<Symbol> = Vec::new();
                    for (j, e) in elems.iter().enumerate() {
                        if e.choices.is_empty()
                            && let Some(f) = fields.get(j)
                        {
                            named.push(f.0);
                        }
                        for c in &e.choices {
                            if let Choice::Expr(c) = c
                                && let Expr::Name(sym) = self.hir.expr(*c).kind
                            {
                                named.push(sym);
                            }
                        }
                    }
                    out.extend(fields.iter().filter(|(n, _)| !named.contains(n)).map(|f| f.1));
                }
                Choice::Range(_) => return None,
            }
        }
        Some(out)
    }

    fn name_is_visible(&self, sym: Symbol) -> bool {
        self.scopes.lookup_type(sym).is_some()
            || self.scopes.scopes.iter().any(|s| {
                s.objects.contains_key(&sym)
                    || s.enum_lits.contains_key(&sym)
                    || s.subprogs.contains_key(&sym)
            })
    }

    fn expr_tree_has_others(&self, expr: ExprId) -> bool {
        match &self.hir.expr(expr).kind {
            Expr::Aggregate(inner) => inner.iter().any(|el| {
                el.choices.iter().any(|c| matches!(c, Choice::Others))
                    || self.expr_tree_has_others(el.value)
            }),
            Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } => {
                self.expr_tree_has_others(*inner)
            }
            _ => false,
        }
    }

    fn choice_static_index(&self, id: ExprId) -> Option<i64> {
        match self.hir.expr(id).kind {
            Expr::IntLit(v) => Some(v),
            _ => None,
        }
    }

    /// Type-aware aggregate checks (VESTS 07.03): record field names, `others` with an
    /// unconstrained array target, mixed positional/named array associations, out-of-range
    /// named choices, and n-1-dimensional element associations.
    fn check_aggregate_typed(
        &mut self,
        elems: &[AggElem],
        span: Span,
        rec_fields: Option<&[(Symbol, TypeId)]>,
        is_array: bool,
        arr_unconstrained: bool,
        arr_bounds: Option<&[crate::types::ArrayBound]>,
        deferred_constraint: bool,
    ) {
        if is_array {
            let has_pos = elems.iter().any(|e| e.choices.is_empty());
            let has_named = elems.iter().any(|e| {
                !e.choices.is_empty()
                    && e.choices.iter().any(|c| !matches!(c, Choice::Others))
            });
            if has_pos && has_named {
                self.diags.error(
                    "E_AGGREGATE",
                    span,
                    "array aggregate element associations must be all positional or all named (apart from a final `others`)"
                        .to_owned(),
                );
            }
            // Nested `others` is only illegal when remaining dimensions are also
            // unconstrained (e.g. a 2-D unconstrained qualified aggregate). A
            // 1-D unconstrained array of a *constrained* element type may use
            // `others` in the element aggregates (Ashenden ch_04_fg_04_03).
            if arr_unconstrained && !deferred_constraint {
                let ndims = arr_bounds.map(|b| b.len()).unwrap_or(1);
                let has_others = elems.iter().any(|e| {
                    e.choices.iter().any(|c| matches!(c, Choice::Others))
                        || (ndims >= 2 && self.expr_tree_has_others(e.value))
                });
                if has_others {
                    self.diags.error(
                        "E_AGGREGATE",
                        span,
                        "`others` is not allowed in an aggregate of an unconstrained array type"
                            .to_owned(),
                    );
                }
            }
            if let Some(bounds) = arr_bounds {
                if let Some(crate::types::ArrayBound::Constrained { left, dir, right }) =
                    bounds.first()
                {
                    let in_range = |v: i64| match dir {
                        forkline_hir::Dir::To => v >= *left && v <= *right,
                        forkline_hir::Dir::Downto => v <= *left && v >= *right,
                    };
                    for el in elems {
                        for ch in &el.choices {
                            if let Choice::Expr(c) = ch
                                && let Some(v) = self.choice_static_index(*c)
                                && !in_range(v)
                            {
                                self.diags.error(
                                    "E_AGGREGATE",
                                    span,
                                    "aggregate choice is not a value of the array index range"
                                        .to_owned(),
                                );
                            }
                        }
                    }
                    let pos_n = elems.iter().filter(|e| e.choices.is_empty()).count();
                    // Too many positional associations is always wrong. Too few without
                    // `others` is also a width error, but some currently accepted 1-D
                    // forms still rely on later width checks, so only reject overfill here.
                    if let Some(n) = bounds[0].len()
                        && pos_n > n
                        && elems
                            .iter()
                            .all(|e| e.choices.is_empty() || e.choices.iter().any(|c| matches!(c, Choice::Others)))
                    {
                        self.diags.error(
                            "E_AGGREGATE",
                            span,
                            "each element of an array aggregate must be represented once and only once"
                                .to_owned(),
                        );
                    }
                }
                if bounds.len() >= 2 {
                    if let Some(n) = bounds.get(1).and_then(|b| b.len()) {
                        for el in elems {
                            match &self.hir.expr(el.value).kind {
                                Expr::Aggregate(inner) => {
                                    let pos = inner.iter().filter(|e| e.choices.is_empty()).count();
                                    let has_others = inner.iter().any(|e| {
                                        e.choices.iter().any(|c| matches!(c, Choice::Others))
                                    });
                                    if pos > n || (!has_others && pos != n && inner.iter().all(|e| {
                                        e.choices.is_empty()
                                            || e.choices.iter().any(|c| matches!(c, Choice::Others))
                                    }))
                                    {
                                        self.diags.error(
                                            "E_AGGREGATE",
                                            span,
                                            "element association of a multi-dimensional aggregate does not match the index range of that dimension"
                                                .to_owned(),
                                        );
                                    }
                                }
                                Expr::StringLit(st) | Expr::BitStringLit(st)
                                    if st.chars().count() != n =>
                                {
                                    self.diags.error(
                                        "E_AGGREGATE",
                                        span,
                                        "element association of a multi-dimensional aggregate does not match the index range of that dimension"
                                            .to_owned(),
                                    );
                                }
                                _ => {}
                            }
                        }
                    }
                    for el in elems {
                        match &self.hir.expr(el.value).kind {
                            Expr::Aggregate(_)
                            | Expr::Qualified { .. }
                            | Expr::Name(_)
                            | Expr::IndexedOrCall { .. }
                            | Expr::Selected { .. }
                            | Expr::Paren(_) => {}
                            // String/bit-string literals are 1-D array values (NVC issue840:
                            // `s <= ("101", "110", "111")` for a 2-D array of bit).
                            Expr::IntLit(_) | Expr::RealLit(_) | Expr::CharLit(_) | Expr::Null => {
                                self.diags.error(
                                    "E_AGGREGATE",
                                    span,
                                    "each element association of an n-dimensional array aggregate must be an (n-1)-dimensional array value"
                                        .to_owned(),
                                );
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        for (i, el) in elems.iter().enumerate() {
            if let Some(fields) = rec_fields {
                if el.choices.is_empty() && i >= fields.len() {
                    self.diags.error(
                        "E_AGGREGATE",
                        span,
                        "too many positional associations for record aggregate".to_owned(),
                    );
                }
                if el.choices.iter().any(|c| matches!(c, Choice::Others)) {
                    match self.record_choice_types(elems, i, fields) {
                        Some(ts) if ts.is_empty() => {
                            self.diags.error(
                                "E_AGGREGATE",
                                span,
                                "`others` in a record aggregate must represent at least one element"
                                    .to_owned(),
                            );
                        }
                        _ => {}
                    }
                }
                if let Some(ts) = self.record_choice_types(elems, i, fields)
                    && let Some(&t0) = ts.first()
                {
                    let b0 = self.types.base_of(t0);
                    if ts.iter().any(|&t| self.types.base_of(t) != b0) {
                        self.diags.error(
                            "E_AGGREGATE",
                            span,
                            "record aggregate association covers fields of different types"
                                .to_owned(),
                        );
                    }
                }
                for ch in &el.choices {
                    match ch {
                        Choice::Others => {}
                        Choice::Expr(c) => match self.hir.expr(*c).kind {
                            Expr::Name(sym) if fields.iter().any(|(n, _)| *n == sym) => {}
                            _ => self.diags.error(
                                "E_AGGREGATE",
                                span,
                                "record aggregate choice is not a field of the record".to_owned(),
                            ),
                        },
                        Choice::Range(_) => self.diags.error(
                            "E_AGGREGATE",
                            span,
                            "record aggregate choice must be a field name".to_owned(),
                        ),
                    }
                }
            } else if is_array {
                for ch in &el.choices {
                    match ch {
                        Choice::Others => {
                            if arr_unconstrained && !deferred_constraint {
                                self.diags.error(
                                    "E_AGGREGATE",
                                    span,
                                    "`others` is not allowed in an aggregate of an unconstrained array type"
                                        .to_owned(),
                                );
                            }
                        }
                        Choice::Expr(c) => {
                            if let Expr::Name(sym) = self.hir.expr(*c).kind
                                && !self.name_is_visible(sym)
                            {
                                self.diags.error(
                                    "E_UNDECLARED_NAME",
                                    span,
                                    format!(
                                        "undeclared identifier `{}` in array aggregate choice",
                                        self.interner.display(sym)
                                    ),
                                );
                            }
                        }
                        Choice::Range(_) => {}
                    }
                }
            }
        }
    }

    fn pass2_select_memo(
        &mut self,
        expr_id: ExprId,
        cands: &CandidateSet,
        expected: ExpectedType,
        memo: &HashMap<ExprId, CandidateSet>,
    ) -> ResolvedExpr {
        if self.depth >= MAX_SEMA_DEPTH {
            return ResolvedExpr {
                ty: self.builtins.error,
                subprog: None,
            };
        }
        self.depth += 1;
        let res = self.pass2_select_inner(expr_id, cands, expected, memo);
        self.depth -= 1;
        res
    }

    fn pass2_select_inner(
        &mut self,
        expr_id: ExprId,
        cands: &CandidateSet,
        expected: ExpectedType,
        memo: &HashMap<ExprId, CandidateSet>,
    ) -> ResolvedExpr {
        let span = self.hir.expr(expr_id).span;
        let has_err = cands.types.contains(&self.builtins.error);
        if has_err {
            let ty = match expected {
                ExpectedType::Exact(t) => t,
                ExpectedType::Boolean => self.builtins.boolean,
                ExpectedType::Discrete => self.builtins.integer,
                ExpectedType::Any => self.builtins.error,
            };
            return ResolvedExpr { ty, subprog: None };
        }

        // Unwrap parentheses transparently so expected type flows inward.
        if let Expr::Paren(inner) = &self.hir.expr(expr_id).kind
            && let Some(ic) = memo.get(inner)
        {
            return self.pass2_select_memo(*inner, ic, expected, memo);
        }

        // Check overload ambiguity and propagate parameter types top-down into sub-expressions.
        if self.strict_sema {
            match &self.hir.expr(expr_id).kind {
                Expr::Qualified { type_mark, expr } => {
                    if let Some(ty) = self.lookup_qualified_type(type_mark)
                        && let Some(ic) = memo.get(expr)
                    {
                        let _ = self.pass2_select_memo(*expr, ic, ExpectedType::Exact(ty), memo);
                    }
                }
                Expr::Binary { op, lhs, rhs } => {
                    let lc = memo.get(lhs).cloned().unwrap_or_default();
                    let rc = memo.get(rhs).cloned().unwrap_or_default();
                    if !lc.types.contains(&self.builtins.error)
                        && !rc.types.contains(&self.builtins.error)
                    {
                        let pair = [(None, lc.clone()), (None, rc.clone())];
                        match self.select_subprog_for_expected(
                            &cands.matched_subprogs,
                            expected,
                            &pair,
                        ) {
                            Ok(Some(sid)) => {
                                let sig = &self.subprogs[sid.0 as usize];
                                if sig.params.len() == 2 {
                                    let _ = self.pass2_select_memo(
                                        *lhs,
                                        &lc,
                                        ExpectedType::Exact(sig.params[0].ty),
                                        memo,
                                    );
                                    let _ = self.pass2_select_memo(
                                        *rhs,
                                        &rc,
                                        ExpectedType::Exact(sig.params[1].ty),
                                        memo,
                                    );
                                }
                            }
                            Ok(None) => {
                                let _ =
                                    self.pass2_select_memo(*lhs, &lc, ExpectedType::Any, memo);
                                let _ =
                                    self.pass2_select_memo(*rhs, &rc, ExpectedType::Any, memo);
                            }
                            Err(n_cands) => {
                                self.diags.error(
                                    "E_AMBIGUOUS_EXPR",
                                    span,
                                    format!(
                                        "ambiguous overloaded operator {} ({n_cands} candidate signatures match; qualify operand type)",
                                        op.operator_symbol()
                                    ),
                                );
                                let fallback = match expected {
                                    ExpectedType::Exact(t) => t,
                                    ExpectedType::Boolean => self.builtins.boolean,
                                    ExpectedType::Discrete => self.builtins.integer,
                                    ExpectedType::Any => {
                                        cands.types.first().copied().unwrap_or(self.builtins.error)
                                    }
                                };
                                return ResolvedExpr {
                                    ty: fallback,
                                    subprog: None,
                                };
                            }
                        }
                    }
                }
                Expr::Unary { op, rhs } => {
                    if let Some(rc) = memo.get(rhs)
                        && !rc.types.contains(&self.builtins.error)
                    {
                        if *op == UnaryOp::Cond {
                            let _ = self.pass2_select_memo(*rhs, rc, ExpectedType::Boolean, memo);
                        } else if matches!(
                            op,
                            UnaryOp::Plus | UnaryOp::Minus | UnaryOp::Abs | UnaryOp::Not
                        ) {
                            let single = [(None, rc.clone())];
                            match self.select_subprog_for_expected(
                                &cands.matched_subprogs,
                                expected,
                                &single,
                            ) {
                                Ok(Some(sid)) => {
                                    let sig = &self.subprogs[sid.0 as usize];
                                    if let Some(p0) = sig.params.first() {
                                        let _ = self.pass2_select_memo(
                                            *rhs,
                                            rc,
                                            ExpectedType::Exact(p0.ty),
                                            memo,
                                        );
                                    }
                                }
                                Ok(None) => {
                                    let sub_exp = match expected {
                                        ExpectedType::Exact(t) => ExpectedType::Exact(t),
                                        _ => ExpectedType::Any,
                                    };
                                    let _ = self.pass2_select_memo(*rhs, rc, sub_exp, memo);
                                }
                                Err(n_cands) => {
                                    self.diags.error(
                                        "E_AMBIGUOUS_EXPR",
                                        span,
                                        format!(
                                            "ambiguous unary operator ({n_cands} candidate signatures match)"
                                        ),
                                    );
                                }
                            }
                        } else {
                            let _ = self.pass2_select_memo(*rhs, rc, ExpectedType::Any, memo);
                        }
                    }
                }
                Expr::IndexedOrCall { prefix, args } => {
                    let is_array_obj = match &self.hir.expr(*prefix).kind {
                        Expr::Name(sym) => self.scopes.lookup_object(*sym).is_some_and(|t| {
                            let eff = match self.types.get(self.types.base_of(t)) {
                                TypeKind::Access { target } => *target,
                                _ => t,
                            };
                            self.types.is_array(eff)
                        }),
                        _ => memo.get(prefix).is_some_and(|pc| {
                            pc.types.iter().any(|&t| {
                                let eff = match self.types.get(self.types.base_of(t)) {
                                    TypeKind::Access { target } => *target,
                                    _ => t,
                                };
                                self.types.is_array(eff)
                            })
                        }),
                    };
                    let is_type_conv = match &self.hir.expr(*prefix).kind {
                        Expr::Name(sym) => {
                            args.len() == 1
                                && args[0].formal.is_none()
                                && self.scopes.lookup_type(*sym).is_some()
                        }
                        _ => false,
                    };

                    let arg_cands: Vec<(Option<ExprId>, CandidateSet)> = args
                        .iter()
                        .map(|a| {
                            let formal = a.formal;
                            let acs = a
                                .actual
                                .and_then(|e| memo.get(&e).cloned())
                                .unwrap_or_default();
                            (formal, acs)
                        })
                        .collect();
                    let any_arg_err = arg_cands
                        .iter()
                        .any(|(_, acs)| acs.types.contains(&self.builtins.error));

                    if !any_arg_err
                        && !is_array_obj
                        && !is_type_conv
                        && !cands.matched_subprogs.is_empty()
                    {
                        match self.select_subprog_for_expected(
                            &cands.matched_subprogs,
                            expected,
                            &arg_cands,
                        ) {
                            Ok(Some(sid)) => {
                                let sig = &self.subprogs[sid.0 as usize];
                                for (i, a) in args.iter().enumerate() {
                                    if let Some(e) = a.actual {
                                        let (_pidx, exp) =
                                            self.assoc_expected(arg_cands[i].0, i, sig);
                                        let _ = self.pass2_select_memo(
                                            e,
                                            &arg_cands[i].1,
                                            exp,
                                            memo,
                                        );
                                    }
                                }
                            }
                            Ok(None) => {
                                for (i, a) in args.iter().enumerate() {
                                    if let Some(e) = a.actual {
                                        let _ = self.pass2_select_memo(
                                            e,
                                            &arg_cands[i].1,
                                            ExpectedType::Any,
                                            memo,
                                        );
                                    }
                                }
                            }
                            Err(n_cands) => {
                                let fn_disp = match &self.hir.expr(*prefix).kind {
                                    Expr::Name(s) => self.interner.display(*s).to_owned(),
                                    Expr::Selected { field, .. } => {
                                        self.interner.display(*field).to_owned()
                                    }
                                    _ => "<call>".to_owned(),
                                };
                                self.diags.error(
                                    "E_AMBIGUOUS_CALL",
                                    span,
                                    format!(
                                        "ambiguous call to overloaded function `{fn_disp}` ({n_cands} candidates match)"
                                    ),
                                );
                            }
                        }
                    } else {
                        for (i, a) in args.iter().enumerate() {
                            if let Some(e) = a.actual {
                                let _ = self.pass2_select_memo(
                                    e,
                                    &arg_cands[i].1,
                                    ExpectedType::Any,
                                    memo,
                                );
                            }
                        }
                    }
                }
                Expr::Aggregate(elems) => {
                    let owned = elems.clone();
                    self.check_aggregate_shape(&owned, span);
                    let (rec_fields, arr_elem, is_array, arr_unconstrained, arr_bounds) =
                        self.aggregate_target(expected);
                    if self.strict_sema {
                        self.check_aggregate_typed(
                            &owned,
                            span,
                            rec_fields.as_deref(),
                            is_array,
                            arr_unconstrained,
                            arr_bounds.as_deref(),
                            matches!(
                                expected,
                                ExpectedType::Exact(t) if self.types.is_deferred_constraint(t)
                            ),
                        );
                    }
                    for (ei, el) in owned.iter().enumerate() {
                        if let Some(ec) = memo.get(&el.value) {
                            let vexp = if !self.strict_sema {
                                ExpectedType::Any
                            } else if let Some(fields) = &rec_fields {
                                let tys = self.record_choice_types(&owned, ei, fields);
                                match tys {
                                    Some(ts) if !ts.is_empty() => {
                                        let b0 = self.types.base_of(ts[0]);
                                        if ts.iter().all(|&t| self.types.base_of(t) == b0) {
                                            ExpectedType::Exact(ts[0])
                                        } else {
                                            ExpectedType::Any
                                        }
                                    }
                                    _ => ExpectedType::Any,
                                }
                            } else if let Some(et) = arr_elem {
                                // IEEE 1076 §9.3.3.3: a 1-D association may be an element
                                // or a slice (a value of the array type itself), e.g.
                                // `(3 downto 0 => X"C", others => '0')` or `("hello", others => NUL)`.
                                if ec.matches_type(et, self.types) {
                                    ExpectedType::Exact(et)
                                } else if let ExpectedType::Exact(at) = expected
                                    && ec.matches_type(at, self.types)
                                {
                                    ExpectedType::Exact(at)
                                } else {
                                    ExpectedType::Exact(et)
                                }
                            } else {
                                ExpectedType::Any
                            };
                            let _ = self.pass2_select_memo(el.value, ec, vexp, memo);
                        }
                        for ch in &el.choices {
                            if let Choice::Range(RangeHir::Bounds { lhs, rhs, .. }) = ch {
                                if let Some(lc) = memo.get(lhs) {
                                    let _ =
                                        self.pass2_select_memo(*lhs, lc, ExpectedType::Any, memo);
                                }
                                if let Some(rc) = memo.get(rhs) {
                                    let _ =
                                        self.pass2_select_memo(*rhs, rc, ExpectedType::Any, memo);
                                }
                            }
                        }
                    }
                }
                Expr::Slice { prefix, range } => {
                    if let RangeHir::Bounds { lhs, rhs, .. } = range {
                        if let Some(lc) = memo.get(lhs) {
                            let _ = self.pass2_select_memo(*lhs, lc, ExpectedType::Any, memo);
                        }
                        if let Some(rc) = memo.get(rhs) {
                            let _ = self.pass2_select_memo(*rhs, rc, ExpectedType::Any, memo);
                        }
                    }
                    if let Some(pc) = memo.get(prefix) {
                        let _ = self.pass2_select_memo(*prefix, pc, ExpectedType::Any, memo);
                    }
                }
                Expr::Attr { prefix, arg, .. } => {
                    if let Some(a) = arg
                        && let Some(ac) = memo.get(a)
                    {
                        let _ = self.pass2_select_memo(*a, ac, ExpectedType::Any, memo);
                    }
                    if let Some(pc) = memo.get(prefix) {
                        let _ = self.pass2_select_memo(*prefix, pc, ExpectedType::Any, memo);
                    }
                }
                _ => {}
            }
        }

        match expected {
            ExpectedType::Exact(target) => {
                if target == self.builtins.error {
                    return ResolvedExpr {
                        ty: target,
                        subprog: None,
                    };
                }
                if cands.matches_type(target, self.types) {
                    let subprog = cands
                        .matched_subprogs
                        .iter()
                        .find(|(_, rt)| self.types.is_assignable(*rt, target))
                        .map(|(id, _)| *id);
                    return ResolvedExpr {
                        ty: target,
                        subprog,
                    };
                }
                if !cands.is_empty() {
                    self.diags.error(
                        "E_TYPE_MISMATCH",
                        span,
                        format!(
                            "expression type does not match expected target type ({} candidate(s))",
                            cands.types.len()
                        ),
                    );
                }
                ResolvedExpr {
                    ty: target,
                    subprog: None,
                }
            }
            ExpectedType::Boolean => {
                if self.is_condition_convertible(cands) {
                    return ResolvedExpr {
                        ty: self.builtins.boolean,
                        subprog: cands
                            .matched_subprogs
                            .iter()
                            .find(|(_, rt)| self.types.is_assignable(*rt, self.builtins.boolean))
                            .map(|(id, _)| *id),
                    };
                }
                if self.strict_sema && !cands.is_empty() {
                    self.diags.error(
                        "E_TYPE_MISMATCH",
                        span,
                        "condition expression must be boolean, bit, or std_ulogic".to_owned(),
                    );
                }
                ResolvedExpr {
                    ty: self.builtins.boolean,
                    subprog: None,
                }
            }
            ExpectedType::Discrete => {
                if let Some(&ty) = cands.types.iter().find(|&&t| self.types.is_discrete(t)) {
                    return ResolvedExpr { ty, subprog: None };
                }
                if self.strict_sema && !cands.is_empty() {
                    self.diags.error(
                        "E_TYPE_MISMATCH",
                        span,
                        "expected discrete (integer or enumeration) expression".to_owned(),
                    );
                }
                ResolvedExpr {
                    ty: self.builtins.integer,
                    subprog: None,
                }
            }
            ExpectedType::Any => {
                if cands.types.len() == 1 {
                    let ty = cands.types[0];
                    let subprog = cands
                        .matched_subprogs
                        .iter()
                        .find(|(_, rt)| *rt == ty)
                        .map(|(id, _)| *id);
                    return ResolvedExpr { ty, subprog };
                }
                if cands.types.contains(&self.builtins.universal_int) {
                    return ResolvedExpr {
                        ty: self.builtins.universal_int,
                        subprog: None,
                    };
                }
                if let Some(&first) = cands.types.first() {
                    return ResolvedExpr {
                        ty: first,
                        subprog: cands.matched_subprogs.first().map(|(id, _)| *id),
                    };
                }
                if cands.any_string_like {
                    return ResolvedExpr {
                        ty: self.builtins.string,
                        subprog: None,
                    };
                }
                ResolvedExpr {
                    ty: self.builtins.error,
                    subprog: None,
                }
            }
        }
    }
}
