use std::collections::HashMap;

use forkline_base::{Symbol, SymbolInterner};
use forkline_hir::{BinaryOp, Choice, Decl, Dir, EnumLit, Expr, ExprId, FileHir, RangeHir, SeqStmt, UnaryOp};

use crate::types::{ArrayBound, TypeArena, TypeId, TypeKind};

#[derive(Clone, Debug, PartialEq)]
pub enum ConstVal {
    Int(i64),
    Real(f64),
    Bool(bool),
    TimeFs(i64),
    Enum { ty: TypeId, idx: usize },
    Str(String),
    /// Bit/logic vector literal (e.g. `x"80000000"`, `"1010"` on a logic/bit vector type),
    /// stored as expanded bit characters (`'0'`, `'1'`, `'U'`, `'X'`, `'Z'`, `'-'`, etc.).
    Bits(String),
    /// IEEE `float_pkg` value (`float32`/`float64`) with exponent/fraction widths so
    /// `const_to_simval` can restore `left = exp_w`, `right = -frac_w`.
    FloatBits {
        bits: String,
        exp_w: i64,
        frac_w: i64,
    },
    /// Compile-time record value (e.g. `secded_indices(DATA_SIZE)` returning `ecc_range`).
    Record(Vec<(Symbol, ConstVal)>),
    /// Single `std_ulogic` / `std_logic` / `bit` scalar (the VHDL character, e.g. `'0'`).
    /// Distinct from `Str` so a character `'0'` stays a string while a typed logic
    /// constant becomes `SimVal::Logic` at simulation time.
    Logic(char),
    /// Compile-time 1D array value (e.g. `TAPS : integer_vector := (8, 16, 24, 16, 8)`).
    Array {
        elems: Vec<ConstVal>,
        left: i64,
        dir: Dir,
        right: i64,
    },
}

impl ConstVal {
    pub fn as_int(&self) -> Option<i64> {
        match *self {
            ConstVal::Int(n) => Some(n),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match *self {
            ConstVal::Bool(b) => Some(b),
            ConstVal::Int(n) => Some(n != 0),
            _ => None,
        }
    }

    pub fn as_real(&self) -> Option<f64> {
        match *self {
            ConstVal::Real(r) => Some(r),
            ConstVal::Int(n) => Some(n as f64),
            _ => None,
        }
    }
}

/// Compile-time environment for generic/constant/generate evaluation.
///
/// Local declarations live in `values`. Use-clause imports live in
/// `use_values` and are consulted only on a miss, so a use-visible name
/// can never hide a local declaration, and a later local always overwrites
/// a use-imported entry of the same simple name.
#[derive(Clone, Debug, Default)]
pub struct ConstEnv {
    pub values: HashMap<Symbol, ConstVal>,
    pub use_values: HashMap<Symbol, ConstVal>,
    pub array_bounds: HashMap<Symbol, (i64, Dir, i64)>,
}

impl ConstEnv {
    /// Insert a local binding, evicting any use-imported entry of the same name.
    pub fn insert(&mut self, sym: Symbol, val: ConstVal) {
        self.use_values.remove(&sym);
        self.values.insert(sym, val);
    }

    /// Import a use-visible binding. Does not overwrite a local key.
    pub fn insert_use(&mut self, sym: Symbol, val: ConstVal) {
        if !self.values.contains_key(&sym) {
            self.use_values.insert(sym, val);
        }
    }

    /// Import a use-visible binding only if the name is not already visible.
    pub fn insert_use_if_absent(&mut self, sym: Symbol, val: ConstVal) {
        if !self.values.contains_key(&sym) && !self.use_values.contains_key(&sym) {
            self.use_values.insert(sym, val);
        }
    }

    /// Hide a use-imported name (e.g. it became ambiguous). Locals are left alone.
    pub fn remove_use(&mut self, sym: Symbol) {
        self.use_values.remove(&sym);
    }

    pub fn get(&self, sym: Symbol) -> Option<&ConstVal> {
        self.values.get(&sym).or_else(|| self.use_values.get(&sym))
    }

    pub fn get_val_mut(&mut self, sym: Symbol) -> Option<&mut ConstVal> {
        if self.values.contains_key(&sym) {
            self.values.get_mut(&sym)
        } else {
            self.use_values.get_mut(&sym)
        }
    }

    /// Absorb another environment as use-visible. Locals already present win.
    pub fn import_from(&mut self, other: &ConstEnv) {
        for (&k, v) in &other.values {
            self.insert_use_if_absent(k, v.clone());
        }
        for (&k, v) in &other.use_values {
            self.insert_use_if_absent(k, v.clone());
        }
        for (&k, &b) in &other.array_bounds {
            self.array_bounds.entry(k).or_insert(b);
        }
    }

    /// All visible bindings, with locals winning over use-imported names.
    pub fn visible_owned(&self) -> HashMap<Symbol, ConstVal> {
        let mut m = self.use_values.clone();
        m.extend(self.values.iter().map(|(&k, v)| (k, v.clone())));
        m
    }
}

/// Context for evaluating pure user-defined constant functions (e.g. `clog2`, `max`, `log2ceil`, etc.).
#[derive(Clone)]
pub struct ConstFuncRef<'a> {
    pub hir: &'a FileHir,
    pub params: Vec<Symbol>,
    pub param_types: Vec<Option<Symbol>>,
    pub decls: &'a [Decl],
    pub body: &'a [SeqStmt],
}

fn const_val_param_score(val: &ConstVal, ty_sym: Option<Symbol>, interner: &SymbolInterner) -> i32 {
    let Some(ts) = ty_sym else { return 0 };
    let tname = interner.resolve(ts);
    match val {
        ConstVal::Int(_) => match tname {
            "integer" | "natural" | "positive" => 2,
            "real" => -2,
            _ => 0,
        },
        ConstVal::Real(_) => match tname {
            "real" => 2,
            "integer" | "natural" | "positive" => -2,
            _ => 0,
        },
        ConstVal::Bool(_) => match tname {
            "boolean" => 2,
            _ => -1,
        },
        ConstVal::TimeFs(_) => match tname {
            "time" => 2,
            _ => -1,
        },
        ConstVal::Logic(_) => match tname {
            "std_logic" | "std_ulogic" | "bit" => 2,
            _ => -1,
        },
        ConstVal::FloatBits { .. } => match tname {
            "float" | "float32" | "float64" | "unresolved_float" => 2,
            _ => 0,
        },
        ConstVal::Str(_) | ConstVal::Bits(_) => match tname {
            "string"
            | "character"
            | "std_logic"
            | "std_ulogic"
            | "std_logic_vector"
            | "std_ulogic_vector"
            | "unsigned"
            | "signed"
            | "bit"
            | "bit_vector" => 2,
            "integer" | "natural" | "positive" | "real" | "boolean" => -2,
            _ => 0,
        },
        ConstVal::Enum { .. } | ConstVal::Record(_) | ConstVal::Array { .. } => 0,
    }
}


fn default_array_from_subtype(
    hir: &FileHir,
    subtype: &forkline_hir::SubtypeInd,
    env: &ConstEnv,
    types: &TypeArena,
    interner: &SymbolInterner,
    funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    depth: usize,
) -> Option<ConstVal> {
    let range = subtype
        .index_constraints
        .first()
        .and_then(|v| v.first())
        .or(subtype.range.as_ref())?;
    if matches!(range, RangeHir::Unconstrained { .. }) {
        return None;
    }
    let (l, dir, r) = eval_range(hir, range, env, types, interner, funcs, depth)?;
    let len_i = match dir {
        Dir::To => (r as i128) - (l as i128) + 1,
        Dir::Downto => (l as i128) - (r as i128) + 1,
    };
    if !(0..=65536).contains(&len_i) {
        return None;
    }
    Some(ConstVal::Array {
        elems: vec![ConstVal::Int(0); len_i as usize],
        left: l,
        dir,
        right: r,
    })
}

fn bind_const_func_decls(
    fref: &ConstFuncRef<'_>,
    local_env: &mut ConstEnv,
    types: &TypeArena,
    interner: &SymbolInterner,
    funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    depth: usize,
) -> bool {
    for d in fref.decls {
        let (names, subtype, init) = match d {
            Decl::Variable {
                names, subtype, init, ..
            }
            | Decl::Constant {
                names, subtype, init, ..
            } => (names, subtype, init),
            _ => continue,
        };
        let val = if let Some(ie) = init {
            match eval_const_expr(
                fref.hir,
                *ie,
                local_env,
                types,
                interner,
                funcs,
                depth + 1,
            ) {
                Some(iv) => iv,
                None => return false,
            }
        } else if let Some(iv) = default_array_from_subtype(
            fref.hir,
            subtype,
            local_env,
            types,
            interner,
            funcs,
            depth + 1,
        ) {
            iv
        } else {
            continue;
        };
        for &n in names {
            if let ConstVal::Array {
                left,
                dir,
                right,
                ..
            } = &val
            {
                local_env.array_bounds.insert(n, (*left, *dir, *right));
            }
            local_env.insert(n, val.clone());
        }
    }
    true
}


fn const_encode_ieee_float(val: f64, exp_w: i64, frac_w: i64) -> Option<ConstVal> {
    let bits = if exp_w == 8 && frac_w == 23 {
        format!("{:032b}", (val as f32).to_bits())
    } else if exp_w == 11 && frac_w == 52 {
        format!("{:064b}", val.to_bits())
    } else {
        return None;
    };
    Some(ConstVal::FloatBits {
        bits,
        exp_w,
        frac_w,
    })
}

fn record_fields_of_name(types: &TypeArena, name: Symbol) -> Option<Vec<Symbol>> {
    for tid in 0..types.len() {
        match types.get(TypeId(tid as u32)) {
            TypeKind::Record { name: n, fields } if *n == name => {
                return Some(fields.iter().map(|(s, _)| *s).collect());
            }
            TypeKind::Subtype { name: n, base, .. } if *n == name => {
                let mut cur = *base;
                for _ in 0..8 {
                    match types.get(cur) {
                        TypeKind::Record { fields, .. } => {
                            return Some(fields.iter().map(|(s, _)| *s).collect());
                        }
                        TypeKind::Subtype { base: b, .. } => cur = *b,
                        _ => break,
                    }
                }
            }
            _ => {}
        }
    }
    None
}

/// If `ty` is a record and `val` is a positional aggregate (`ConstVal::Array`)
/// of the same arity, fold it to `ConstVal::Record` so field selects (`r.z`) work
/// at elaboration (generic defaults, generic map actuals, typed constants).
pub fn fold_record_const(types: &TypeArena, ty: TypeId, val: ConstVal) -> ConstVal {
    let Some(fields) = types.record_fields(ty) else {
        return val;
    };
    match val {
        ConstVal::Array { elems, .. } if elems.len() == fields.len() => ConstVal::Record(
            fields
                .into_iter()
                .map(|(s, _)| s)
                .zip(elems)
                .collect(),
        ),
        other => other,
    }
}

pub fn eval_const_expr(
    hir: &FileHir,
    expr_id: ExprId,
    env: &ConstEnv,
    types: &TypeArena,
    interner: &SymbolInterner,
    funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    depth: usize,
) -> Option<ConstVal> {
    if depth > 64 {
        return None;
    }
    match &hir.expr(expr_id).kind {
        Expr::IntLit(n) => Some(ConstVal::Int(*n)),
        Expr::RealLit(r) => Some(ConstVal::Real(*r)),
        Expr::CharLit(c) => Some(ConstVal::Str(c.to_string())),
        Expr::StringLit(s) => Some(ConstVal::Str(s.clone())),
        Expr::BitStringLit(s) => eval_bit_string_bits(s).map(ConstVal::Bits),
        Expr::PhysicalLit {
            int_val,
            real_val,
            is_int,
            unit,
        } => {
            let mult = time_unit_fs(interner.resolve(*unit))?;
            if *is_int {
                int_val.checked_mul(mult).map(ConstVal::TimeFs)
            } else {
                Some(ConstVal::TimeFs((*real_val * mult as f64) as i64))
            }
        }
        Expr::Name(sym) => {
            if let Some(v) = env.get(*sym) {
                return Some(v.clone());
            }
            match interner.resolve(*sym) {
                "true" => return Some(ConstVal::Bool(true)),
                "false" => return Some(ConstVal::Bool(false)),
                "math_e" => return Some(ConstVal::Real(std::f64::consts::E)),
                "math_1_over_e" => return Some(ConstVal::Real(1.0 / std::f64::consts::E)),
                "math_pi" => return Some(ConstVal::Real(std::f64::consts::PI)),
                "math_2_pi" => return Some(ConstVal::Real(std::f64::consts::TAU)),
                "math_1_over_pi" => return Some(ConstVal::Real(std::f64::consts::FRAC_1_PI)),
                "math_pi_over_2" => return Some(ConstVal::Real(std::f64::consts::FRAC_PI_2)),
                "math_pi_over_4" => return Some(ConstVal::Real(std::f64::consts::FRAC_PI_4)),
                "math_sqrt_2" => return Some(ConstVal::Real(std::f64::consts::SQRT_2)),
                "math_1_over_sqrt_2" => {
                    return Some(ConstVal::Real(std::f64::consts::FRAC_1_SQRT_2));
                }
                "math_log_of_2" => return Some(ConstVal::Real(std::f64::consts::LN_2)),
                "math_log_of_10" => return Some(ConstVal::Real(std::f64::consts::LN_10)),
                _ => {}
            }
            // Enum literals used as generic/constant actuals (e.g. `NOTE`).
            if let Some(val) = lookup_enum_lit_const(types, interner, *sym) {
                return Some(val);
            }
            // Parameterless pure constant function (e.g. `TAPS => f_dut_taps`).
            if let Some(cands) = funcs.get(sym) {
                for fref in cands.iter().filter(|f| f.params.is_empty()) {
                    let mut local_env = env.clone();
                    if !bind_const_func_decls(
                        fref,
                        &mut local_env,
                        types,
                        interner,
                        funcs,
                        depth,
                    ) {
                        continue;
                    }
                    let mut fuel = DEFAULT_CONST_FUEL;
                    if let StmtOutcome::Return(res) = eval_const_stmts(
                        fref.hir,
                        fref.body,
                        &mut local_env,
                        types,
                        interner,
                        funcs,
                        depth + 1,
                        &mut fuel,
                    ) {
                        return Some(res);
                    }
                }
            }
            None
        }
        Expr::Selected { prefix, field } => {
            if let Some(ConstVal::Record(fields)) =
                eval_const_expr(hir, *prefix, env, types, interner, funcs, depth + 1)
                && let Some((_, fv)) = fields.into_iter().find(|(k, _)| *k == *field)
            {
                return Some(fv);
            }
            let f_str = interner.resolve(*field);
            match &hir.expr(*prefix).kind {
                Expr::Name(p1) => {
                    let q = format!("{}.{f_str}", interner.resolve(*p1));
                    if let Some(qsym) = interner.lookup_vhdl(&q)
                        && let Some(v) = env.get(qsym)
                    {
                        return Some(v.clone());
                    }
                }
                Expr::Selected {
                    prefix: inner,
                    field: p2,
                } => {
                    if let Expr::Name(p1) = hir.expr(*inner).kind {
                        let q3 = format!(
                            "{}.{}.{f_str}",
                            interner.resolve(p1),
                            interner.resolve(*p2)
                        );
                        if let Some(qsym) = interner.lookup_vhdl(&q3)
                            && let Some(v) = env.get(qsym)
                        {
                            return Some(v.clone());
                        }
                    }
                    let q2 = format!("{}.{f_str}", interner.resolve(*p2));
                    if let Some(qsym) = interner.lookup_vhdl(&q2)
                        && let Some(v) = env.get(qsym)
                    {
                        return Some(v.clone());
                    }
                }
                _ => {}
            }
            if let Some(v) = env.get(*field) {
                return Some(v.clone());
            }
            None
        }
        Expr::Paren(inner) => {
            eval_const_expr(hir, *inner, env, types, interner, funcs, depth + 1)
        }
        Expr::Qualified {
            type_mark,
            expr: inner,
        } => {
            let v = eval_const_expr(hir, *inner, env, types, interner, funcs, depth + 1)?;
            // `data_type'(a, b)` is lowered as a positional aggregate (Array). Fold it
            // to a Record when the type mark is a record, so field selects work later.
            if let Some(&tm) = type_mark.last()
                && let Some(fields) = record_fields_of_name(types, tm)
                && let ConstVal::Array { elems, .. } = &v
                && elems.len() == fields.len()
            {
                return Some(ConstVal::Record(
                    fields.into_iter().zip(elems.iter().cloned()).collect(),
                ));
            }
            Some(v)
        }
        Expr::Unary { op, rhs } => {
            let v = eval_const_expr(hir, *rhs, env, types, interner, funcs, depth + 1)?;
            match (op, v) {
                (UnaryOp::Plus, v) => Some(v),
                (UnaryOp::Minus, ConstVal::Int(n)) => n.checked_neg().map(ConstVal::Int),
                (UnaryOp::Minus, ConstVal::Real(r)) => Some(ConstVal::Real(-r)),
                (UnaryOp::Minus, ConstVal::TimeFs(t)) => t.checked_neg().map(ConstVal::TimeFs),
                (UnaryOp::Abs, ConstVal::Int(n)) => n.checked_abs().map(ConstVal::Int),
                (UnaryOp::Abs, ConstVal::Real(r)) => Some(ConstVal::Real(r.abs())),
                (UnaryOp::Not, ConstVal::Bool(b)) => Some(ConstVal::Bool(!b)),
                _ => None,
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let lv = eval_const_expr(hir, *lhs, env, types, interner, funcs, depth + 1)?;
            let rv = eval_const_expr(hir, *rhs, env, types, interner, funcs, depth + 1)?;
            eval_binary(*op, lv, rv)
        }
        Expr::Attr { prefix, attr, .. } => {
            let attr_name = interner.resolve(*attr);
            let bounds = if let Expr::Name(sym) = hir.expr(*prefix).kind {
                env.array_bounds.get(&sym).copied().or_else(|| {
                    match env.get(sym) {
                        Some(ConstVal::Array { left, dir, right, .. }) => {
                            Some((*left, *dir, *right))
                        }
                        Some(ConstVal::Bits(b) | ConstVal::Str(b)) => bits_default_bounds(b),
                        _ => None,
                    }
                })
            } else {
                match eval_const_expr(hir, *prefix, env, types, interner, funcs, depth + 1) {
                    Some(ConstVal::Array { left, dir, right, .. }) => Some((left, dir, right)),
                    Some(ConstVal::Bits(b) | ConstVal::Str(b)) => bits_default_bounds(&b),
                    _ => None,
                }
            };
            if let Some((l, dir, r)) = bounds {
                let (lo, hi) = if l <= r { (l, r) } else { (r, l) };
                let len: i128 = match dir {
                    Dir::To => (r as i128) - (l as i128) + 1,
                    Dir::Downto => (l as i128) - (r as i128) + 1,
                };
                return match attr_name {
                    "left" => Some(ConstVal::Int(l)),
                    "right" => Some(ConstVal::Int(r)),
                    "high" => Some(ConstVal::Int(hi)),
                    "low" => Some(ConstVal::Int(lo)),
                    "length" => i64::try_from(len.max(0)).ok().map(ConstVal::Int),
                    _ => None,
                };
            }
            None
        }
        Expr::Aggregate(elems) => {
            if elems.is_empty() {
                return None;
            }
            let all_positional = elems.iter().all(|e| e.choices.is_empty());
            if all_positional {
                let mut vals = Vec::with_capacity(elems.len());
                for el in elems {
                    vals.push(eval_const_expr(
                        hir, el.value, env, types, interner, funcs, depth + 1,
                    )?);
                }
                let right = (vals.len() as i64) - 1;
                return Some(ConstVal::Array {
                    elems: vals,
                    left: 0,
                    dir: Dir::To,
                    right,
                });
            }
            // Named integer-indexed array aggregate (e.g. `(0 => 1)` or `(0 => 8, 1 => 16)`).
            let mut pairs: Vec<(i64, ConstVal)> = Vec::new();
            for el in elems {
                if el.choices.is_empty() {
                    return None;
                }
                let val = eval_const_expr(
                    hir, el.value, env, types, interner, funcs, depth + 1,
                )?;
                for ch in &el.choices {
                    match ch {
                        Choice::Expr(ce) => {
                            let idx = eval_const_expr(
                                hir, *ce, env, types, interner, funcs, depth + 1,
                            )?
                            .as_int()?;
                            pairs.push((idx, val.clone()));
                        }
                        Choice::Range(r) => {
                            let (l, dir, ri) =
                                eval_range(hir, r, env, types, interner, funcs, depth + 1)?;
                            let (lo, hi) = if l <= ri { (l, ri) } else { (ri, l) };
                            if (hi - lo) > 4096 || (dir == Dir::To && l > ri) || (dir == Dir::Downto && l < ri) {
                                return None;
                            }
                            for idx in lo..=hi {
                                pairs.push((idx, val.clone()));
                            }
                        }
                        Choice::Others => return None,
                    }
                }
            }
            if pairs.is_empty() {
                return None;
            }
            pairs.sort_by_key(|(idx, _)| *idx);
            let lo = pairs.first()?.0;
            let hi = pairs.last()?.0;
            if (hi - lo + 1) as usize != pairs.len() {
                return None;
            }
            let vals: Vec<ConstVal> = pairs.into_iter().map(|(_, v)| v).collect();
            Some(ConstVal::Array {
                elems: vals,
                left: lo,
                dir: Dir::To,
                right: hi,
            })
        }
        Expr::IndexedOrCall { prefix, args } => {
            let fn_sym = match hir.expr(*prefix).kind {
                Expr::Name(s) => s,
                Expr::Selected { field, .. } => field,
                _ => return None,
            };
            let fn_name = interner.resolve(fn_sym);
            let mut eval_args = Vec::with_capacity(args.len());
            for a in args {
                let expr = a.actual?;
                eval_args.push(eval_const_expr(
                    hir,
                    expr,
                    env,
                    types,
                    interner,
                    funcs,
                    depth + 1,
                )?);
            }
            // Indexing a compile-time array constant/variable (e.g. `t(0)`, `TAPS(TAPS'low + k)`).
            if eval_args.len() == 1
                && let Some(ConstVal::Array {
                    elems, left, dir, ..
                }) = env.get(fn_sym)
                && let Some(idx) = eval_args[0].as_int()
            {
                let pos = match dir {
                    Dir::To => idx - *left,
                    Dir::Downto => *left - idx,
                };
                if let Ok(p) = usize::try_from(pos)
                    && let Some(ev) = elems.get(p)
                {
                    return Some(ev.clone());
                }
            }
            // Explicit type conversions
            match fn_name {
                "integer" | "natural" | "positive" => {
                    return match eval_args.first()? {
                        ConstVal::Int(n) => Some(ConstVal::Int(*n)),
                        ConstVal::Real(r) if r.is_finite() => Some(ConstVal::Int(r.round() as i64)),
                        _ => None,
                    };
                }
                "real" => return eval_args.first()?.as_real().map(ConstVal::Real),
                "unsigned" | "signed" | "std_logic_vector" | "std_ulogic_vector" | "bit_vector" => {
                    return match eval_args.first()? {
                        ConstVal::Bits(b) => Some(ConstVal::Bits(b.clone())),
                        ConstVal::Str(s) => Some(ConstVal::Bits(s.clone())),
                        _ => None,
                    };
                }
                _ => {}
            }
            // User-defined pure constant function checked BEFORE builtin helpers so user overloads
            // (e.g. `max`, `min`, `round`, `log2`) are never shadowed.
            if let Some(cands) = funcs.get(&fn_sym) {
                let mut ranked: Vec<(i32, &ConstFuncRef<'_>)> = cands
                    .iter()
                    .filter(|f| f.params.len() >= eval_args.len())
                    .map(|f| {
                        let mut score = if f.params.len() == eval_args.len() { 4 } else { 0 };
                        for (val, &pty) in eval_args.iter().zip(f.param_types.iter()) {
                            score += const_val_param_score(val, pty, interner);
                        }
                        (score, f)
                    })
                    .collect();
                ranked.sort_by_key(|a| std::cmp::Reverse(a.0));
                for (_, fref) in ranked {
                    let mut local_env = env.clone();
                    for (p, v) in fref.params.iter().zip(eval_args.iter()) {
                        local_env.insert(*p, v.clone());
                    }
                    if !bind_const_func_decls(
                        fref,
                        &mut local_env,
                        types,
                        interner,
                        funcs,
                        depth,
                    ) {
                        continue;
                    }
                    let mut fuel = DEFAULT_CONST_FUEL;
                    if let StmtOutcome::Return(res) = eval_const_stmts(
                        fref.hir,
                        fref.body,
                        &mut local_env,
                        types,
                        interner,
                        funcs,
                        depth + 1,
                        &mut fuel,
                    ) {
                        return Some(res);
                    }
                }
            }
            // Builtin pure functions commonly used in generics / ranges
            match fn_name {
                "ceil" => return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.ceil())),
                "floor" => {
                    return eval_args
                        .first()?
                        .as_real()
                        .map(|r| ConstVal::Real(r.floor()));
                }
                "round" => {
                    return eval_args
                        .first()?
                        .as_real()
                        .map(|r| ConstVal::Real(r.round()));
                }
                "log2" if matches!(eval_args.first(), Some(ConstVal::Real(_))) => {
                    return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.log2()));
                }
                "sqrt" => return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.sqrt())),
                "maximum" | "max" if eval_args.len() == 2 => match (&eval_args[0], &eval_args[1]) {
                    (ConstVal::Int(a), ConstVal::Int(b)) => return Some(ConstVal::Int((*a).max(*b))),
                    (ConstVal::Real(a), ConstVal::Real(b)) => return Some(ConstVal::Real(a.max(*b))),
                    (ConstVal::TimeFs(a), ConstVal::TimeFs(b)) => {
                        return Some(ConstVal::TimeFs((*a).max(*b)));
                    }
                    _ => {}
                },
                "minimum" | "min" if eval_args.len() == 2 => match (&eval_args[0], &eval_args[1]) {
                    (ConstVal::Int(a), ConstVal::Int(b)) => return Some(ConstVal::Int((*a).min(*b))),
                    (ConstVal::Real(a), ConstVal::Real(b)) => return Some(ConstVal::Real(a.min(*b))),
                    (ConstVal::TimeFs(a), ConstVal::TimeFs(b)) => {
                        return Some(ConstVal::TimeFs((*a).min(*b)));
                    }
                    _ => {}
                },
                "to_integer" => {
                    return match eval_args.first()? {
                        ConstVal::Int(n) => Some(ConstVal::Int(*n)),
                        ConstVal::Bits(b) | ConstVal::Str(b) => {
                            i64::from_str_radix(b, 2).ok().map(ConstVal::Int)
                        }
                        _ => None,
                    };
                }
                "to_unsigned" | "to_signed" => {
                    if let (Some(n), Some(w)) = (
                        eval_args.first().and_then(ConstVal::as_int),
                        eval_args.get(1).and_then(ConstVal::as_int),
                    ) && (0..=128).contains(&w)
                    {
                        let width = w as usize;
                        let mut bits = String::with_capacity(width);
                        for i in (0..width).rev() {
                            let bit = if i < 64 {
                                ((n as u64) >> i) & 1
                            } else if fn_name == "to_signed" && n < 0 {
                                1
                            } else {
                                0
                            };
                            bits.push(if bit == 1 { '1' } else { '0' });
                        }
                        return Some(ConstVal::Bits(bits));
                    }
                    return None;
                }
                // IEEE 1076.2 math_real (and friends used in generic defaults).
                "sin" => return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.sin())),
                "cos" => return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.cos())),
                "tan" => return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.tan())),
                "arcsin" => {
                    return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.asin()))
                }
                "arccos" => {
                    return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.acos()))
                }
                "arctan" if eval_args.len() >= 2 => {
                    let y = eval_args[0].as_real()?;
                    let x = eval_args[1].as_real()?;
                    return Some(ConstVal::Real(y.atan2(x)));
                }
                "arctan" => {
                    return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.atan()))
                }
                "sinh" => {
                    return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.sinh()))
                }
                "cosh" => {
                    return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.cosh()))
                }
                "tanh" => {
                    return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.tanh()))
                }
                "exp" => return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.exp())),
                "log" if eval_args.len() >= 2 => {
                    let x = eval_args[0].as_real()?;
                    let b = eval_args[1].as_real()?;
                    return Some(ConstVal::Real(x.log(b)));
                }
                "log" => return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.ln())),
                "log10" => {
                    return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.log10()))
                }
                "cbrt" => {
                    return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.cbrt()))
                }
                "trunc" => {
                    return eval_args.first()?.as_real().map(|r| ConstVal::Real(r.trunc()))
                }
                "to_float" => {
                    let val = eval_args.first()?.as_real()?;
                    let (exp_w, frac_w) = if eval_args.len() >= 3 {
                        (
                            eval_args[1].as_int().unwrap_or(8),
                            eval_args[2].as_int().unwrap_or(23),
                        )
                    } else {
                        (8, 23)
                    };
                    return const_encode_ieee_float(val, exp_w, frac_w);
                }
                _ => {}
            }
            None
        }
        _ => None,
    }
}

const DEFAULT_CONST_FUEL: usize = 1_000_000;

thread_local! {
    static CONST_FUEL_EXHAUSTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub fn reset_const_fuel_flag() {
    CONST_FUEL_EXHAUSTED.with(|c| c.set(false));
}

pub fn take_const_fuel_exhausted() -> bool {
    CONST_FUEL_EXHAUSTED.with(|c| c.replace(false))
}

enum StmtOutcome {
    Continue,
    Return(ConstVal),
    Exit,
    Next,
    Abort,
}

#[allow(clippy::too_many_arguments)]
fn eval_const_stmts(
    hir: &FileHir,
    stmts: &[SeqStmt],
    env: &mut ConstEnv,
    types: &TypeArena,
    interner: &SymbolInterner,
    funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    depth: usize,
    fuel: &mut usize,
) -> StmtOutcome {
    if depth > 64 {
        return StmtOutcome::Abort;
    }
    for s in stmts {
        if *fuel == 0 {
            CONST_FUEL_EXHAUSTED.with(|c| c.set(true));
            return StmtOutcome::Abort;
        }
        *fuel -= 1;
        match s {
            SeqStmt::Null { .. } => {}
            SeqStmt::Return { expr: Some(e), .. } => {
                return match eval_const_expr(hir, *e, env, types, interner, funcs, depth + 1) {
                    Some(v) => StmtOutcome::Return(v),
                    None => StmtOutcome::Abort,
                };
            }
            SeqStmt::VarAssign {
                target,
                value,
                cond_else,
                ..
            } => {
                if !cond_else.is_empty() {
                    return StmtOutcome::Abort;
                }
                match hir.expr(*target).kind {
                    Expr::Name(sym) => {
                        let Some(v) =
                            eval_const_expr(hir, *value, env, types, interner, funcs, depth + 1)
                        else {
                            return StmtOutcome::Abort;
                        };
                        env.insert(sym, v);
                    }
                    Expr::Selected { prefix, field } => {
                        let Expr::Name(sym) = hir.expr(prefix).kind else {
                            return StmtOutcome::Abort;
                        };
                        let Some(v) =
                            eval_const_expr(hir, *value, env, types, interner, funcs, depth + 1)
                        else {
                            return StmtOutcome::Abort;
                        };
                        let entry = env
                            .values
                            .entry(sym)
                            .or_insert_with(|| ConstVal::Record(Vec::new()));
                        if let ConstVal::Record(fields) = entry {
                            if let Some((_, existing)) =
                                fields.iter_mut().find(|(k, _)| *k == field)
                            {
                                *existing = v;
                            } else {
                                fields.push((field, v));
                            }
                        } else {
                            return StmtOutcome::Abort;
                        }
                    }
                    Expr::IndexedOrCall { prefix, ref args } => {
                        if let Expr::Name(sym) = hir.expr(prefix).kind
                            && args.len() == 1
                            && let Some(idx_e) = args[0].actual
                            && let Some(idx) = eval_const_expr(
                                hir, idx_e, env, types, interner, funcs, depth + 1,
                            )
                            .and_then(|v| v.as_int())
                            && let Some(v) = eval_const_expr(
                                hir, *value, env, types, interner, funcs, depth + 1,
                            )
                            && let Some(ConstVal::Array {
                                elems, left, dir, ..
                            }) = env.get_val_mut(sym)
                        {
                            let pos = match dir {
                                Dir::To => idx - *left,
                                Dir::Downto => *left - idx,
                            };
                            if let Ok(p) = usize::try_from(pos)
                                && p < elems.len()
                            {
                                elems[p] = v;
                            } else {
                                return StmtOutcome::Abort;
                            }
                        } else {
                            return StmtOutcome::Abort;
                        }
                    }
                    _ => return StmtOutcome::Abort,
                }
            }
            SeqStmt::If {
                cond,
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                let Some(c) =
                    eval_const_expr(hir, *cond, env, types, interner, funcs, depth + 1)
                        .and_then(|v| v.as_bool())
                else {
                    return StmtOutcome::Abort;
                };
                if c {
                    match eval_const_stmts(
                        hir, then_stmts, env, types, interner, funcs, depth + 1, fuel,
                    ) {
                        StmtOutcome::Continue => {}
                        other => return other,
                    }
                } else {
                    let mut matched = false;
                    for (ec, eb) in elsifs {
                        let Some(ec_b) =
                            eval_const_expr(hir, *ec, env, types, interner, funcs, depth + 1)
                                .and_then(|v| v.as_bool())
                        else {
                            return StmtOutcome::Abort;
                        };
                        if ec_b {
                            matched = true;
                            match eval_const_stmts(
                                hir, eb, env, types, interner, funcs, depth + 1, fuel,
                            ) {
                                StmtOutcome::Continue => {}
                                other => return other,
                            }
                            break;
                        }
                    }
                    if !matched {
                        match eval_const_stmts(
                            hir, else_stmts, env, types, interner, funcs, depth + 1, fuel,
                        ) {
                            StmtOutcome::Continue => {}
                            other => return other,
                        }
                    }
                }
            }
            SeqStmt::Case {
                selector,
                alts,
                matching,
                ..
            } => {
                if *matching {
                    return StmtOutcome::Abort;
                }
                let Some(sel) =
                    eval_const_expr(hir, *selector, env, types, interner, funcs, depth + 1)
                else {
                    return StmtOutcome::Abort;
                };
                let mut matched_body: Option<&[SeqStmt]> = None;
                let mut others_body: Option<&[SeqStmt]> = None;
                for (choices, body) in alts {
                    for ch in choices {
                        match ch {
                            forkline_hir::Choice::Others => others_body = Some(body.as_slice()),
                            forkline_hir::Choice::Expr(ce) => {
                                let Some(cv) = eval_const_expr(
                                    hir, *ce, env, types, interner, funcs, depth + 1,
                                ) else {
                                    return StmtOutcome::Abort;
                                };
                                if cv == sel {
                                    matched_body = Some(body.as_slice());
                                    break;
                                }
                            }
                            forkline_hir::Choice::Range(r) => {
                                let Some((l, dir, r_hi)) =
                                    eval_range(hir, r, env, types, interner, funcs, depth + 1)
                                else {
                                    return StmtOutcome::Abort;
                                };
                                let (lo, hi) = match dir {
                                    Dir::To => (l, r_hi),
                                    Dir::Downto => (r_hi, l),
                                };
                                if let Some(sv) = sel.as_int()
                                    && sv >= lo
                                    && sv <= hi
                                {
                                    matched_body = Some(body.as_slice());
                                    break;
                                }
                            }
                        }
                    }
                    if matched_body.is_some() {
                        break;
                    }
                }
                if let Some(b) = matched_body.or(others_body) {
                    match eval_const_stmts(hir, b, env, types, interner, funcs, depth + 1, fuel) {
                        StmtOutcome::Continue => {}
                        other => return other,
                    }
                }
            }
            SeqStmt::Exit { label, when, .. } => {
                if label.is_some() {
                    return StmtOutcome::Abort;
                }
                let take = if let Some(w) = when {
                    let Some(b) = eval_const_expr(hir, *w, env, types, interner, funcs, depth + 1)
                        .and_then(|v| v.as_bool())
                    else {
                        return StmtOutcome::Abort;
                    };
                    b
                } else {
                    true
                };
                if take {
                    return StmtOutcome::Exit;
                }
            }
            SeqStmt::Next { label, when, .. } => {
                if label.is_some() {
                    return StmtOutcome::Abort;
                }
                let take = if let Some(w) = when {
                    let Some(b) = eval_const_expr(hir, *w, env, types, interner, funcs, depth + 1)
                        .and_then(|v| v.as_bool())
                    else {
                        return StmtOutcome::Abort;
                    };
                    b
                } else {
                    true
                };
                if take {
                    return StmtOutcome::Next;
                }
            }
            SeqStmt::Loop { kind, body, .. } => match kind {
                forkline_hir::LoopKind::While(cond) => loop {
                    if *fuel == 0 {
                        CONST_FUEL_EXHAUSTED.with(|c| c.set(true));
                        return StmtOutcome::Abort;
                    }
                    *fuel -= 1;
                    let Some(c) =
                        eval_const_expr(hir, *cond, env, types, interner, funcs, depth + 1)
                            .and_then(|v| v.as_bool())
                    else {
                        return StmtOutcome::Abort;
                    };
                    if !c {
                        break;
                    }
                    match eval_const_stmts(hir, body, env, types, interner, funcs, depth + 1, fuel) {
                        StmtOutcome::Continue | StmtOutcome::Next => {}
                        StmtOutcome::Exit => break,
                        other => return other,
                    }
                },
                forkline_hir::LoopKind::For { var, range } => {
                    let Some((l, dir, r)) =
                        eval_range(hir, range, env, types, interner, funcs, depth + 1)
                    else {
                        return StmtOutcome::Abort;
                    };
                    let iter: Box<dyn Iterator<Item = i64>> = match dir {
                        Dir::To => Box::new(l..=r),
                        Dir::Downto => Box::new((r..=l).rev()),
                    };
                    for val in iter {
                        if *fuel == 0 {
                            CONST_FUEL_EXHAUSTED.with(|c| c.set(true));
                            return StmtOutcome::Abort;
                        }
                        *fuel -= 1;
                        env.insert(*var, ConstVal::Int(val));
                        match eval_const_stmts(
                            hir, body, env, types, interner, funcs, depth + 1, fuel,
                        ) {
                            StmtOutcome::Continue | StmtOutcome::Next => {}
                            StmtOutcome::Exit => break,
                            other => return other,
                        }
                    }
                }
                forkline_hir::LoopKind::Infinite => loop {
                    if *fuel == 0 {
                        CONST_FUEL_EXHAUSTED.with(|c| c.set(true));
                        return StmtOutcome::Abort;
                    }
                    *fuel -= 1;
                    match eval_const_stmts(hir, body, env, types, interner, funcs, depth + 1, fuel) {
                        StmtOutcome::Continue | StmtOutcome::Next => {}
                        StmtOutcome::Exit => break,
                        other => return other,
                    }
                },
            },
            _ => return StmtOutcome::Abort,
        }
    }
    StmtOutcome::Continue
}

/// Position of a character literal in `index_ty`'s base enumeration, or — when
/// no type is given — in the unique enum type that contains that literal.
/// `'0'` is ambiguous (CHARACTER, BIT, std_ulogic, …) without a type; `'a'`
/// resolves uniquely to CHARACTER.
fn char_lit_discrete_pos(c: char, index_ty: Option<TypeId>, types: &TypeArena) -> Option<i64> {
    if let Some(expected) = index_ty {
        let TypeKind::Enum { lits, .. } = types.get(types.base_of(expected)) else {
            return None;
        };
        return lits
            .iter()
            .position(|lit| matches!(lit, EnumLit::Char(ch) if *ch == c))
            .map(|i| i as i64);
    }
    let mut found: Option<i64> = None;
    for i in 0..types.len() {
        let TypeKind::Enum { lits, .. } = types.get(TypeId(i as u32)) else {
            continue;
        };
        let Some(idx) = lits
            .iter()
            .position(|lit| matches!(lit, EnumLit::Char(ch) if *ch == c))
        else {
            continue;
        };
        if found.is_some() {
            return None;
        }
        found = Some(idx as i64);
    }
    found
}

fn const_val_discrete_pos(
    v: &ConstVal,
    index_ty: Option<TypeId>,
    types: &TypeArena,
) -> Option<i64> {
    match v {
        ConstVal::Int(n) => Some(*n),
        ConstVal::Enum { ty, idx } => {
            if let Some(expected) = index_ty
                && types.base_of(*ty) != types.base_of(expected)
            {
                return None;
            }
            Some(*idx as i64)
        }
        ConstVal::Bool(b) => Some(i64::from(*b)),
        ConstVal::Str(s) => {
            let mut chs = s.chars();
            let c = chs.next()?;
            if chs.next().is_some() {
                return None;
            }
            char_lit_discrete_pos(c, index_ty, types)
        }
        ConstVal::Logic(c) => char_lit_discrete_pos(*c, index_ty, types),
        _ => None,
    }
}

fn expr_discrete_bound_pos(
    hir: &FileHir,
    expr: ExprId,
    env: &ConstEnv,
    types: &TypeArena,
    interner: &SymbolInterner,
    funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    depth: usize,
    index_ty: Option<TypeId>,
) -> Option<i64> {
    if let Some(v) = eval_const_expr(hir, expr, env, types, interner, funcs, depth)
        && let Some(n) = const_val_discrete_pos(&v, index_ty, types)
    {
        return Some(n);
    }
    match &hir.expr(expr).kind {
        Expr::CharLit(c) => char_lit_discrete_pos(*c, index_ty, types),
        Expr::Name(sym) => {
            let expected = index_ty?;
            let v = lookup_enum_lit_in_type(types, interner, expected, *sym)?;
            const_val_discrete_pos(&v, index_ty, types)
        }
        Expr::Paren(inner) => expr_discrete_bound_pos(
            hir, *inner, env, types, interner, funcs, depth, index_ty,
        ),
        _ => None,
    }
}

pub fn eval_range(
    hir: &FileHir,
    range: &RangeHir,
    env: &ConstEnv,
    types: &TypeArena,
    interner: &SymbolInterner,
    funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    depth: usize,
) -> Option<(i64, Dir, i64)> {
    eval_range_typed(hir, range, env, types, interner, funcs, depth, None)
}

/// Like [`eval_range`], but character and enumeration bounds are converted to
/// `'pos` values in `index_ty` (the range's type mark, or an array's index type).
pub fn eval_range_typed(
    hir: &FileHir,
    range: &RangeHir,
    env: &ConstEnv,
    types: &TypeArena,
    interner: &SymbolInterner,
    funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    depth: usize,
    index_ty: Option<TypeId>,
) -> Option<(i64, Dir, i64)> {
    match range {
        RangeHir::Bounds { lhs, dir, rhs, .. } => {
            let l = expr_discrete_bound_pos(
                hir, *lhs, env, types, interner, funcs, depth, index_ty,
            )?;
            let r = expr_discrete_bound_pos(
                hir, *rhs, env, types, interner, funcs, depth, index_ty,
            )?;
            Some((l, *dir, r))
        }
        RangeHir::Attr { expr, .. } => {
            match hir.expr(*expr).kind {
                Expr::Attr { prefix, attr, .. } => {
                    if let Expr::Name(sym) = hir.expr(prefix).kind
                        && let Some((l, dir, r)) = env.array_bounds.get(&sym).copied().or_else(|| {
                            if let Some(ConstVal::Array { left, dir, right, .. }) = env.get(sym) {
                                Some((*left, *dir, *right))
                            } else {
                                None
                            }
                        })
                    {
                        return match interner.resolve(attr) {
                            "range" => Some((l, dir, r)),
                            "reverse_range" => Some((
                                r,
                                if dir == Dir::To { Dir::Downto } else { Dir::To },
                                l,
                            )),
                            _ => None,
                        };
                    }
                }
                Expr::Name(sym) => {
                    // Constrained discrete type/subtype range: e.g. `array (io_devices_enum_t) of ...`
                    for tid in 0..types.len() {
                        match types.get(crate::types::TypeId(tid as u32)) {
                            crate::types::TypeKind::Enum { name, lits }
                                if *name == sym && !lits.is_empty() =>
                            {
                                return Some((0, Dir::To, (lits.len() - 1) as i64));
                            }
                            crate::types::TypeKind::Subtype {
                                name,
                                range: Some((lo, dir, hi)),
                                ..
                            } if *name == sym => {
                                return Some((*lo, *dir, *hi));
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
            None
        }
        RangeHir::Unconstrained { .. } => None,
    }
}

pub fn eval_array_bound(
    hir: &FileHir,
    range: &RangeHir,
    env: &ConstEnv,
    types: &TypeArena,
    interner: &SymbolInterner,
    funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    fallback_ty: TypeId,
) -> ArrayBound {
    if let Some((left, dir, right)) =
        eval_range_typed(hir, range, env, types, interner, funcs, 0, Some(fallback_ty))
    {
        ArrayBound::Constrained { left, dir, right }
    } else if matches!(range, RangeHir::Unconstrained { .. }) {
        ArrayBound::Unconstrained(fallback_ty)
    } else {
        ArrayBound::Dynamic(fallback_ty)
    }
}

fn eval_binary(op: BinaryOp, lv: ConstVal, rv: ConstVal) -> Option<ConstVal> {
    match (lv, rv) {
        (ConstVal::Int(a), ConstVal::Int(b)) => match op {
            BinaryOp::Add => a.checked_add(b).map(ConstVal::Int),
            BinaryOp::Sub => a.checked_sub(b).map(ConstVal::Int),
            BinaryOp::Mul => a.checked_mul(b).map(ConstVal::Int),
            BinaryOp::Div if b != 0 => a.checked_div(b).map(ConstVal::Int),
            BinaryOp::Rem if b != 0 => a.checked_rem(b).map(ConstVal::Int),
            BinaryOp::Mod if b != 0 => {
                if a == i64::MIN && b == -1 {
                    Some(ConstVal::Int(0))
                } else {
                    let r = a % b;
                    Some(ConstVal::Int(if r != 0 && (r < 0) != (b < 0) {
                        r + b
                    } else {
                        r
                    }))
                }
            }
            BinaryOp::Pow if (0..=62).contains(&b) => a.checked_pow(b as u32).map(ConstVal::Int),
            BinaryOp::Eq => Some(ConstVal::Bool(a == b)),
            BinaryOp::Neq => Some(ConstVal::Bool(a != b)),
            BinaryOp::Lt => Some(ConstVal::Bool(a < b)),
            BinaryOp::Le => Some(ConstVal::Bool(a <= b)),
            BinaryOp::Gt => Some(ConstVal::Bool(a > b)),
            BinaryOp::Ge => Some(ConstVal::Bool(a >= b)),
            _ => None,
        },
        (ConstVal::Real(a), ConstVal::Real(b)) => match op {
            BinaryOp::Add => Some(ConstVal::Real(a + b)),
            BinaryOp::Sub => Some(ConstVal::Real(a - b)),
            BinaryOp::Mul => Some(ConstVal::Real(a * b)),
            BinaryOp::Div => Some(ConstVal::Real(a / b)),
            BinaryOp::Pow => Some(ConstVal::Real(a.powf(b))),
            BinaryOp::Eq => Some(ConstVal::Bool(a == b)),
            BinaryOp::Neq => Some(ConstVal::Bool(a != b)),
            BinaryOp::Lt => Some(ConstVal::Bool(a < b)),
            BinaryOp::Le => Some(ConstVal::Bool(a <= b)),
            BinaryOp::Gt => Some(ConstVal::Bool(a > b)),
            BinaryOp::Ge => Some(ConstVal::Bool(a >= b)),
            _ => None,
        },
        (ConstVal::Bool(a), ConstVal::Bool(b)) => match op {
            BinaryOp::And => Some(ConstVal::Bool(a && b)),
            BinaryOp::Or => Some(ConstVal::Bool(a || b)),
            BinaryOp::Xor => Some(ConstVal::Bool(a ^ b)),
            BinaryOp::Nand => Some(ConstVal::Bool(!(a && b))),
            BinaryOp::Nor => Some(ConstVal::Bool(!(a || b))),
            BinaryOp::Xnor => Some(ConstVal::Bool(!(a ^ b))),
            BinaryOp::Eq => Some(ConstVal::Bool(a == b)),
            BinaryOp::Neq => Some(ConstVal::Bool(a != b)),
            _ => None,
        },
        (ConstVal::TimeFs(a), ConstVal::TimeFs(b)) => match op {
            BinaryOp::Add => a.checked_add(b).map(ConstVal::TimeFs),
            BinaryOp::Sub => a.checked_sub(b).map(ConstVal::TimeFs),
            BinaryOp::Div if b != 0 => a.checked_div(b).map(ConstVal::Int),
            BinaryOp::Eq => Some(ConstVal::Bool(a == b)),
            BinaryOp::Neq => Some(ConstVal::Bool(a != b)),
            BinaryOp::Lt => Some(ConstVal::Bool(a < b)),
            BinaryOp::Le => Some(ConstVal::Bool(a <= b)),
            BinaryOp::Gt => Some(ConstVal::Bool(a > b)),
            BinaryOp::Ge => Some(ConstVal::Bool(a >= b)),
            _ => None,
        },
        (ConstVal::TimeFs(t), ConstVal::Int(n)) | (ConstVal::Int(n), ConstVal::TimeFs(t)) => {
            match op {
                BinaryOp::Mul => t.checked_mul(n).map(ConstVal::TimeFs),
                BinaryOp::Div if n != 0 => t.checked_div(n).map(ConstVal::TimeFs),
                _ => None,
            }
        }
        (ConstVal::Str(a), ConstVal::Str(b)) => match op {
            BinaryOp::Concat => Some(ConstVal::Str(format!("{a}{b}"))),
            BinaryOp::Eq => Some(ConstVal::Bool(a == b)),
            BinaryOp::Neq => Some(ConstVal::Bool(a != b)),
            _ => None,
        },
        (ConstVal::Bits(a), ConstVal::Bits(b))
        | (ConstVal::Bits(a), ConstVal::Str(b))
        | (ConstVal::Str(a), ConstVal::Bits(b)) => match op {
            BinaryOp::Concat => Some(ConstVal::Bits(format!("{a}{b}"))),
            BinaryOp::Eq => Some(ConstVal::Bool(a.eq_ignore_ascii_case(&b))),
            BinaryOp::Neq => Some(ConstVal::Bool(!a.eq_ignore_ascii_case(&b))),
            _ => None,
        },
        _ => None,
    }
}

pub fn time_unit_fs(unit: &str) -> Option<i64> {
    match unit {
        "fs" => Some(1),
        "ps" => Some(1_000),
        "ns" => Some(1_000_000),
        "us" => Some(1_000_000_000),
        "ms" => Some(1_000_000_000_000),
        "sec" => Some(1_000_000_000_000_000),
        "min" => Some(60_000_000_000_000_000),
        "hr" => Some(3_600_000_000_000_000_000),
        _ => None,
    }
}

fn eval_bit_string_bits(raw: &str) -> Option<String> {
    let q_start = raw.find('"')?;
    let q_end = raw.rfind('"')?;
    if q_end <= q_start {
        return None;
    }
    let prefix = raw[..q_start].trim();
    let digits = &raw[q_start + 1..q_end];
    let num_end = prefix
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(prefix.len());
    let explicit_len: Option<usize> = if num_end > 0 {
        prefix[..num_end].parse::<usize>().ok()
    } else {
        None
    };
    let base_spec = prefix[num_end..].to_ascii_lowercase();
    let is_signed = base_spec.starts_with('s');
    let base_ch = base_spec.chars().last().unwrap_or('b');
    let mut out = String::new();
    if base_ch == 'd' {
        let clean: String = digits.chars().filter(|&c| c != '_').collect();
        let val = clean.parse::<u128>().ok()?;
        let bits = format!("{val:b}");
        out.push_str(&bits);
    } else {
        let bpd = match base_ch {
            'x' => 4,
            'o' => 3,
            _ => 1,
        };
        for ch in digits.chars() {
            if ch == '_' {
                continue;
            }
            if bpd == 1 {
                out.push(ch.to_ascii_uppercase());
            } else if let Some(d) = ch.to_digit(if bpd == 4 { 16 } else { 8 }) {
                for bit in (0..bpd).rev() {
                    out.push(if (d >> bit) & 1 == 1 { '1' } else { '0' });
                }
            } else {
                for _ in 0..bpd {
                    out.push(ch.to_ascii_uppercase());
                }
            }
        }
    }
    if let Some(target) = explicit_len {
        if out.len() < target {
            let pad_ch = if is_signed {
                out.chars().next().unwrap_or('0')
            } else {
                '0'
            };
            let mut padded = String::with_capacity(target);
            for _ in 0..(target - out.len()) {
                padded.push(pad_ch);
            }
            padded.push_str(&out);
            out = padded;
        } else if out.len() > target {
            out = out[out.len() - target..].to_owned();
        }
    }
    Some(out)
}

fn bits_default_bounds(bits: &str) -> Option<(i64, Dir, i64)> {
    let n = bits.chars().count() as i64;
    if n == 0 {
        None
    } else {
        Some((0, Dir::To, n - 1))
    }
}

fn enum_lit_matches(lit: &EnumLit, sym: Symbol, name: &str) -> bool {
    match lit {
        EnumLit::Ident { sym: ls, raw, .. } => *ls == sym || raw.eq_ignore_ascii_case(name),
        EnumLit::Char(_) => false,
    }
}

/// Resolve `name` as an enum literal of `expected` (after walking to the base type).
pub fn lookup_enum_lit_in_type(
    types: &TypeArena,
    interner: &SymbolInterner,
    expected: TypeId,
    sym: Symbol,
) -> Option<ConstVal> {
    let tid = types.base_of(expected);
    let TypeKind::Enum { lits, .. } = types.get(tid) else {
        return None;
    };
    let name = interner.resolve(sym);
    for (idx, lit) in lits.iter().enumerate() {
        if enum_lit_matches(lit, sym, name) {
            return Some(ConstVal::Enum { ty: tid, idx });
        }
    }
    None
}

/// Typeless enum-literal lookup used when no expected type is available
/// (e.g. a generic actual `NOTE`). Requires the literal to belong to a
/// unique enum type; a name that is a literal of two types (e.g. `red`
/// of both `color` and `rgb`) is left unresolved so a typed lookup can
/// take over.
fn lookup_enum_lit_const(
    types: &TypeArena,
    interner: &SymbolInterner,
    sym: Symbol,
) -> Option<ConstVal> {
    let name = interner.resolve(sym);
    let mut found_ty: Option<TypeId> = None;
    let mut found_idx: Option<usize> = None;
    for i in 0..types.len() {
        let tid = TypeId(i as u32);
        let TypeKind::Enum { lits, .. } = types.get(tid) else {
            continue;
        };
        for (idx, lit) in lits.iter().enumerate() {
            if !enum_lit_matches(lit, sym, name) {
                continue;
            }
            if let Some(prev_ty) = found_ty {
                if prev_ty != tid {
                    return None;
                }
            } else {
                found_ty = Some(tid);
                found_idx = Some(idx);
            }
        }
    }
    Some(ConstVal::Enum {
        ty: found_ty?,
        idx: found_idx?,
    })
}

fn std_ulogic_char(s: &str) -> Option<char> {
    let mut chars = s.chars();
    let c = chars.next()?;
    if chars.next().is_some() {
        return None;
    }
    match c {
        'U' | 'X' | '0' | '1' | 'Z' | 'W' | 'L' | 'H' | '-' => Some(c),
        _ => None,
    }
}

fn bit_char(s: &str) -> Option<char> {
    match s {
        "0" | "1" => Some(s.chars().next().unwrap()),
        _ => None,
    }
}

fn type_base_name<'a>(types: &TypeArena, ty: TypeId, interner: &'a SymbolInterner) -> Option<&'a str> {
    match types.get(types.base_of(ty)) {
        TypeKind::Enum { name, .. } | TypeKind::Subtype { name, .. } => Some(interner.resolve(*name)),
        _ => None,
    }
}

/// After typeless const-eval, apply the declared type so a constant such as
/// `constant c : std_logic := '0'` is a `Logic` value, not `Str("0")`.
/// A `character` `'0'` stays `Str`, and typeless enum lookup is unchanged.
pub fn apply_declared_const_type(
    val: ConstVal,
    expected: TypeId,
    types: &TypeArena,
    interner: &SymbolInterner,
) -> ConstVal {
    let val = coerce_const_to_type(val, expected, types);
    let Some(tname) = type_base_name(types, expected, interner) else {
        return val;
    };
    match tname {
        "std_ulogic" | "std_logic" => {
            let c = match &val {
                ConstVal::Str(s) | ConstVal::Bits(s) => std_ulogic_char(s),
                _ => None,
            };
            if let Some(c) = c {
                ConstVal::Logic(c)
            } else {
                val
            }
        }
        "bit" => {
            let c = match &val {
                ConstVal::Str(s) | ConstVal::Bits(s) => bit_char(s),
                _ => None,
            };
            if let Some(c) = c {
                ConstVal::Logic(c)
            } else {
                val
            }
        }
        "boolean" => match val {
            ConstVal::Enum { idx, .. } => ConstVal::Bool(idx != 0),
            other => other,
        },
        // `character` is already typeless-eval'd as `Str` of one character, which
        // is the representation simulation uses for CHARACTER.
        _ => val,
    }
}

/// If `expr` is a bare name, resolve it as an enum literal of `expected`
/// (so `constant x : rgb := red` can be const-eval'd when typeless lookup
/// is ambiguous across types).
pub fn enum_lit_from_expr(
    hir: &FileHir,
    expr_id: ExprId,
    types: &TypeArena,
    interner: &SymbolInterner,
    expected: TypeId,
) -> Option<ConstVal> {
    match &hir.expr(expr_id).kind {
        Expr::Name(sym) => lookup_enum_lit_in_type(types, interner, expected, *sym),
        _ => None,
    }
}

/// Coerce a positional aggregate (`ConstVal::Array`) into a record or an array
/// of records when the formal/return type is known.
pub fn coerce_const_to_type(val: ConstVal, ty: TypeId, types: &TypeArena) -> ConstVal {
    if let (ConstVal::Array { elems, .. }, TypeKind::Record { fields, .. }) =
        (&val, types.get(types.base_of(ty)))
        && elems.len() == fields.len()
    {
        let rec = fields
            .iter()
            .zip(elems.iter())
            .map(|((fs, ft), ev)| (*fs, coerce_const_to_type(ev.clone(), *ft, types)))
            .collect();
        return ConstVal::Record(rec);
    }
    if let ConstVal::Array {
        elems,
        left,
        dir,
        right,
    } = &val
        && let Some(elem_ty) = types.array_elem(ty)
    {
        let elems: Vec<ConstVal> = elems
            .iter()
            .map(|e| coerce_const_to_type(e.clone(), elem_ty, types))
            .collect();
        let (left, dir, right) = type_first_index_bounds(types, ty)
            .filter(|(l, d, r)| array_index_len(*l, *d, *r) == Some(elems.len()))
            .unwrap_or((*left, *dir, *right));
        return ConstVal::Array {
            elems,
            left,
            dir,
            right,
        };
    }
    val
}

fn array_index_len(left: i64, dir: Dir, right: i64) -> Option<usize> {
    let n = match dir {
        Dir::To => (right as i128) - (left as i128) + 1,
        Dir::Downto => (left as i128) - (right as i128) + 1,
    };
    if n < 0 {
        Some(0)
    } else {
        usize::try_from(n).ok()
    }
}

fn type_first_index_bounds(types: &TypeArena, mut id: TypeId) -> Option<(i64, Dir, i64)> {
    for _ in 0..32 {
        match types.get(id) {
            TypeKind::Subtype {
                index_bounds, base, ..
            } => {
                if let Some(ArrayBound::Constrained { left, dir, right }) = index_bounds.first() {
                    return Some((*left, *dir, *right));
                }
                id = *base;
            }
            TypeKind::Array { dims, .. } => {
                return if let Some(ArrayBound::Constrained { left, dir, right }) = dims.first() {
                    Some((*left, *dir, *right))
                } else {
                    None
                };
            }
            _ => return None,
        }
    }
    None
}
