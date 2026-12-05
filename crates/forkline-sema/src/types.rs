use std::collections::{HashMap, HashSet};
use forkline_base::{Span, Symbol};
use forkline_hir::{Dir, EnumLit, SubprogKind};

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct TypeId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct SubprogId(pub u32);

#[derive(Clone, Debug)]
pub enum ArrayBound {
    Unconstrained(TypeId),
    /// Declared with a constraint that is not statically evaluable (still a constrained type).
    Dynamic(TypeId),
    Constrained { left: i64, dir: Dir, right: i64 },
}

impl ArrayBound {
    pub fn len(&self) -> Option<usize> {
        match *self {
            ArrayBound::Unconstrained(_) | ArrayBound::Dynamic(_) => None,
            ArrayBound::Constrained { left, dir, right } => {
                let n: i128 = match dir {
                    Dir::To => (right as i128) - (left as i128) + 1,
                    Dir::Downto => (left as i128) - (right as i128) + 1,
                };
                if n <= 0 {
                    Some(0)
                } else {
                    usize::try_from(n).ok()
                }
            }
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == Some(0)
    }
}

#[derive(Clone, Debug)]
pub enum TypeKind {
    Error,
    UniversalInt,
    UniversalReal,
    Integer {
        lo: i64,
        hi: i64,
    },
    Real {
        lo: f64,
        hi: f64,
    },
    Physical {
        base_unit: Symbol,
        /// `(unit_sym, multiplier_in_base_units)`
        units: Vec<(Symbol, i64)>,
    },
    Enum {
        name: Symbol,
        lits: Vec<EnumLit>,
    },
    Array {
        name: Symbol,
        elem: TypeId,
        dims: Vec<ArrayBound>,
    },
    Record {
        name: Symbol,
        fields: Vec<(Symbol, TypeId)>,
    },
    Access {
        target: TypeId,
    },
    File {
        elem: TypeId,
    },
    Protected {
        name: Symbol,
    },
    GenericType {
        name: Symbol,
    },
    Subtype {
        name: Symbol,
        base: TypeId,
        range: Option<(i64, Dir, i64)>,
        index_bounds: Vec<ArrayBound>,
        elem_subtype: Option<TypeId>,
        resolved: bool,
    },
}

#[derive(Clone, Debug)]
pub struct ParamSig {
    pub name: Symbol,
    pub ty: TypeId,
    pub has_default: bool,
}

#[derive(Clone, Debug)]
pub struct SubprogSig {
    pub id: SubprogId,
    pub kind: SubprogKind,
    pub name: Symbol,
    pub params: Vec<ParamSig>,
    pub ret: Option<TypeId>,
    pub span: Span,
    pub is_builtin: bool,
}

#[derive(Clone, Debug, Default)]
pub struct TypeArena {
    types: Vec<TypeKind>,
    /// VHDL-2008 record element constraints on a subtype (overrides of field types).
    record_field_types: HashMap<TypeId, Vec<(Symbol, TypeId)>>,
    /// Index types of an array type or subtype, parallel to `dims` / `index_bounds`.
    /// Kept separately because `ArrayBound::Constrained` does not store a TypeId.
    array_index_tys: HashMap<TypeId, Vec<TypeId>>,
    /// Resolution function name attached to a subtype (`subtype r is resolve t`).
    resolution_fns: HashMap<TypeId, Symbol>,
    /// `'subtype` of an unconstrained interface object: bounds come from the
    /// actual at elaboration, so analyze must not reject `others` aggregates.
    deferred_constraints: HashSet<TypeId>,
}

impl TypeArena {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn alloc(&mut self, kind: TypeKind) -> TypeId {
        let id = TypeId(self.types.len() as u32);
        self.types.push(kind);
        id
    }

    pub fn mark_deferred_constraint(&mut self, id: TypeId) {
        self.deferred_constraints.insert(id);
    }

    pub fn is_deferred_constraint(&self, id: TypeId) -> bool {
        self.deferred_constraints.contains(&id)
    }


    pub fn get(&self, id: TypeId) -> &TypeKind {
        &self.types[id.0 as usize]
    }

    pub fn len(&self) -> usize {
        self.types.len()
    }

    pub fn is_empty(&self) -> bool {
        self.types.is_empty()
    }

    /// Strip `Subtype` indirections to obtain the underlying base type ID.
    pub fn base_of(&self, mut id: TypeId) -> TypeId {
        for _ in 0..32 {
            match self.get(id) {
                TypeKind::Subtype { base, .. } => id = *base,
                _ => return id,
            }
        }
        id
    }

    pub fn is_integer(&self, id: TypeId) -> bool {
        matches!(
            self.get(self.base_of(id)),
            TypeKind::Integer { .. } | TypeKind::UniversalInt
        )
    }

    pub fn is_real(&self, id: TypeId) -> bool {
        matches!(
            self.get(self.base_of(id)),
            TypeKind::Real { .. } | TypeKind::UniversalReal
        )
    }

    pub fn is_discrete(&self, id: TypeId) -> bool {
        matches!(
            self.get(self.base_of(id)),
            TypeKind::Integer { .. } | TypeKind::UniversalInt | TypeKind::Enum { .. }
        )
    }

    /// IEEE 1076-2008 scalar types: integer, real, physical, and enumeration.
    pub fn is_scalar(&self, id: TypeId) -> bool {
        matches!(
            self.get(self.base_of(id)),
            TypeKind::Integer { .. }
                | TypeKind::UniversalInt
                | TypeKind::Real { .. }
                | TypeKind::UniversalReal
                | TypeKind::Physical { .. }
                | TypeKind::Enum { .. }
        )
    }

    /// Number of index dimensions of an array type or subtype, if `id` is an array.
    pub fn array_rank(&self, id: TypeId) -> Option<usize> {
        match self.get(self.base_of(id)) {
            TypeKind::Array { dims, .. } => Some(dims.len()),
            _ => None,
        }
    }

    pub fn is_array(&self, id: TypeId) -> bool {
        matches!(self.get(self.base_of(id)), TypeKind::Array { .. })
    }

    pub fn is_record(&self, id: TypeId) -> bool {
        matches!(self.get(self.base_of(id)), TypeKind::Record { .. })
    }

    /// Record fields of `id`, with VHDL-2008 element constraints applied (outermost wins).
    pub fn record_fields(&self, mut id: TypeId) -> Option<Vec<(Symbol, TypeId)>> {
        let mut overlays: Vec<(Symbol, TypeId)> = Vec::new();
        for _ in 0..32 {
            if let Some(fields) = self.record_field_types.get(&id) {
                for &(s, t) in fields {
                    if !overlays.iter().any(|(os, _)| *os == s) {
                        overlays.push((s, t));
                    }
                }
            }
            match self.get(id) {
                TypeKind::Subtype { base, .. } => id = *base,
                TypeKind::Record { fields, .. } => {
                    let mut out = fields.clone();
                    for (s, t) in overlays {
                        if let Some(slot) = out.iter_mut().find(|(n, _)| *n == s) {
                            slot.1 = t;
                        }
                    }
                    return Some(out);
                }
                _ => return None,
            }
        }
        None
    }

    /// True when `id` is an array type or subtype whose index bounds include an unconstrained dim.
    pub fn is_unconstrained_array(&self, mut id: TypeId) -> bool {
        for _ in 0..32 {
            match self.get(id) {
                TypeKind::Subtype {
                    base, index_bounds, ..
                } => {
                    if !index_bounds.is_empty() {
                        return index_bounds
                            .iter()
                            .any(|x| matches!(x, ArrayBound::Unconstrained(_)));
                    }
                    id = *base;
                }
                TypeKind::Array { dims, .. } => {
                    return dims
                        .iter()
                        .any(|x| matches!(x, ArrayBound::Unconstrained(_)));
                }
                _ => return false,
            }
        }
        false
    }

    /// Index bounds of an array type or subtype (or of an access-to-array target).
    pub fn index_bounds_of(&self, mut id: TypeId) -> Option<Vec<ArrayBound>> {
        for _ in 0..32 {
            match self.get(id) {
                TypeKind::Subtype {
                    base, index_bounds, ..
                } => {
                    if !index_bounds.is_empty() {
                        return Some(index_bounds.clone());
                    }
                    id = *base;
                }
                TypeKind::Array { dims, .. } => return Some(dims.clone()),
                TypeKind::Access { target } => id = *target,
                _ => return None,
            }
        }
        None
    }

    pub fn set_record_field_types(&mut self, id: TypeId, fields: Vec<(Symbol, TypeId)>) {
        if !fields.is_empty() {
            self.record_field_types.insert(id, fields);
        }
    }

    pub fn set_resolution_fn(&mut self, id: TypeId, fn_sym: Symbol) {
        self.resolution_fns.insert(id, fn_sym);
    }

    /// Resolution function declared on this type or a subtype in its chain (not field/element).
    pub fn resolution_fn(&self, mut id: TypeId) -> Option<Symbol> {
        for _ in 0..32 {
            if let Some(&s) = self.resolution_fns.get(&id) {
                return Some(s);
            }
            match self.get(id) {
                TypeKind::Subtype { base, .. } => id = *base,
                _ => return None,
            }
        }
        None
    }

    /// Field type of a record or record subtype, applying VHDL-2008 element constraints.
    pub fn field_type(&self, rec_ty: TypeId, field: Symbol) -> Option<TypeId> {
        let mut cur = rec_ty;
        for _ in 0..32 {
            if let Some(fields) = self.record_field_types.get(&cur)
                && let Some((_, t)) = fields.iter().find(|(n, _)| *n == field)
            {
                return Some(*t);
            }
            match self.get(cur) {
                TypeKind::Subtype { base, .. } => cur = *base,
                TypeKind::Record { fields, .. } => {
                    return fields.iter().find(|(n, _)| *n == field).map(|f| f.1);
                }
                _ => return None,
            }
        }
        None
    }

    pub fn set_array_index_types(&mut self, id: TypeId, tys: Vec<TypeId>) {
        if !tys.is_empty() {
            self.array_index_tys.insert(id, tys);
        }
    }

    /// Index types of an array (or access-to-array), walking subtypes.
    pub fn array_index_types(&self, mut id: TypeId) -> Vec<TypeId> {
        for _ in 0..32 {
            if let Some(tys) = self.array_index_tys.get(&id)
                && !tys.is_empty()
            {
                return tys.clone();
            }
            match self.get(id) {
                TypeKind::Access { target } => id = *target,
                TypeKind::Subtype {
                    base, index_bounds, ..
                } => {
                    if let Some(tys) = Self::index_tys_from_bounds(index_bounds) {
                        return tys;
                    }
                    id = *base;
                }
                TypeKind::Array { dims, .. } => {
                    return Self::index_tys_from_bounds(dims).unwrap_or_default();
                }
                _ => return Vec::new(),
            }
        }
        Vec::new()
    }

    /// Type of the first index of an array (or access-to-array).
    pub fn array_index_type(&self, id: TypeId) -> Option<TypeId> {
        self.array_index_types(id).into_iter().next()
    }

    fn index_tys_from_bounds(bounds: &[ArrayBound]) -> Option<Vec<TypeId>> {
        if bounds.is_empty() {
            return None;
        }
        let mut tys = Vec::new();
        for b in bounds {
            match b {
                ArrayBound::Unconstrained(t) | ArrayBound::Dynamic(t) => tys.push(*t),
                ArrayBound::Constrained { .. } => return None,
            }
        }
        Some(tys)
    }

    /// Declared direction of a constrained 1-D array index, if known.
    pub fn array_index_dir(&self, mut id: TypeId) -> Option<Dir> {
        for _ in 0..32 {
            match self.get(id) {
                TypeKind::Access { target } => id = *target,
                TypeKind::Subtype {
                    base, index_bounds, ..
                } => {
                    if let Some(ArrayBound::Constrained { dir, .. }) = index_bounds.first() {
                        return Some(*dir);
                    }
                    id = *base;
                }
                TypeKind::Array { dims, .. } => {
                    return match dims.first() {
                        Some(ArrayBound::Constrained { dir, .. }) => Some(*dir),
                        _ => None,
                    };
                }
                _ => return None,
            }
        }
        None
    }

    pub fn array_elem(&self, mut id: TypeId) -> Option<TypeId> {
        for _ in 0..32 {
            match self.get(id) {
                TypeKind::Subtype {
                    base, elem_subtype, ..
                } => {
                    if let Some(es) = elem_subtype {
                        return Some(*es);
                    }
                    id = *base;
                }
                TypeKind::Array { elem, .. } => return Some(*elem),
                _ => return None,
            }
        }
        None
    }

    pub fn effective_index_bounds(&self, mut id: TypeId) -> Option<Vec<ArrayBound>> {
        for _ in 0..32 {
            match self.get(id) {
                TypeKind::Subtype {
                    base, index_bounds, ..
                } => {
                    if !index_bounds.is_empty()
                        && index_bounds
                            .iter()
                            .all(|b| matches!(b, ArrayBound::Constrained { .. }))
                    {
                        return Some(index_bounds.clone());
                    }
                    id = *base;
                }
                TypeKind::Array { dims, .. } => {
                    if dims
                        .iter()
                        .all(|b| matches!(b, ArrayBound::Constrained { .. }))
                    {
                        return Some(dims.clone());
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    /// True if `id` is a resolved type (e.g., `std_logic`, `std_logic_vector`, `unsigned`, `signed`,
    /// or a user subtype with a resolution function, or an array/record of resolved elements).
    pub fn is_resolved(&self, id: TypeId) -> bool {
        self.is_resolved_depth(id, 0)
    }

    fn is_resolved_depth(&self, id: TypeId, depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        match self.get(id) {
            TypeKind::Error => true,
            TypeKind::Subtype {
                resolved,
                base,
                elem_subtype,
                ..
            } => {
                *resolved
                    || elem_subtype.is_some_and(|es| self.is_resolved_depth(es, depth + 1))
                    || self.is_resolved_depth(*base, depth + 1)
            }
            TypeKind::Array { elem, .. } => self.is_resolved_depth(*elem, depth + 1),
            TypeKind::Record { fields, .. } => {
                !fields.is_empty()
                    && fields
                        .iter()
                        .all(|(_, ft)| self.is_resolved_depth(*ft, depth + 1))
            }
            _ => false,
        }
    }

    /// Return `(lo, hi)` bounds for an integer or integer-subtype scalar (e.g. `integer`,
    /// `natural`, `positive`, `integer range 0 to 15`). Returns `None` for non-integer types.
    pub fn scalar_range(&self, id: TypeId) -> Option<(i64, i64)> {
        self.scalar_range_depth(id, 0)
    }

    fn scalar_range_depth(&self, id: TypeId, depth: usize) -> Option<(i64, i64)> {
        if depth > 32 {
            return None;
        }
        match self.get(id) {
            TypeKind::Integer { lo, hi } => Some(((*lo).min(*hi), (*lo).max(*hi))),
            TypeKind::Subtype { base, range, .. } => {
                if let Some((l, _, r)) = range
                    && self.is_integer(*base) {
                        return Some(((*l).min(*r), (*l).max(*r)));
                    }
                self.scalar_range_depth(*base, depth + 1)
            }
            _ => None,
        }
    }

    /// Static element count for a constrained 1D array type (returns `None` for scalars, records,
    /// multi-dimensional arrays, or unconstrained arrays).
    pub fn static_1d_array_len(&self, id: TypeId) -> Option<usize> {
        match self.get(id) {
            TypeKind::Subtype {
                base, index_bounds, ..
            } => {
                if index_bounds.len() == 1 && self.is_array(*base) {
                    return index_bounds[0].len();
                }
                if index_bounds.is_empty() {
                    return self.static_1d_array_len(*base);
                }
                None
            }
            TypeKind::Array { dims, .. } if dims.len() == 1 => dims[0].len(),
            _ => None,
        }
    }

    /// True if `id` is a 1D array whose element type is an enum containing character literals
    /// (e.g., `string`, `bit_vector`, `std_logic_vector`, `unsigned`, `signed`).
    pub fn is_string_like_array(&self, id: TypeId) -> bool {
        let base = self.base_of(id);
        let TypeKind::Array { elem, dims, .. } = self.get(base) else {
            return false;
        };
        if dims.len() != 1 {
            return false;
        }
        match self.get(self.base_of(*elem)) {
            TypeKind::Enum { lits, .. } => lits.iter().any(|l| matches!(l, EnumLit::Char(_))),
            _ => false,
        }
    }

    /// True if `id` is a 1-D array whose element type is predefined CHARACTER
    /// (256 Latin-1 literals). Used so `"hello"` matches `STRING` and user
    /// arrays of CHARACTER without a per-character scan, while still
    /// rejecting `bit_vector` / `std_logic_vector`.
    pub fn array_elem_is_character(&self, id: TypeId) -> bool {
        let TypeKind::Array { elem, .. } = self.get(self.base_of(id)) else {
            return false;
        };
        let TypeKind::Enum { lits, .. } = self.get(self.base_of(*elem)) else {
            return false;
        };
        lits.len() == 256
    }

    /// True if `id` is a 1-D array of a character type that includes a graphic
    /// other than the BIT / STD_ULOGIC set. `"abc"` then matches a user
    /// `array of my_char` (and STRING) without also matching `bit_vector`.
    pub fn array_elem_is_non_logic_character(&self, id: TypeId) -> bool {
        if !self.is_string_like_array(id) {
            return false;
        }
        let Some(elem) = self.array_elem(id) else {
            return false;
        };
        let TypeKind::Enum { lits, .. } = self.get(self.base_of(elem)) else {
            return false;
        };
        lits.iter().any(|l| match l {
            EnumLit::Char(c) => !matches!(*c, '0' | '1' | 'U' | 'X' | 'Z' | 'W' | 'L' | 'H' | '-'),
            _ => false,
        })
    }

    /// Check if `actual` can be passed where `expected` is required (including subtype & universal rules).
    pub fn is_assignable(&self, actual: TypeId, expected: TypeId) -> bool {
        let ab = self.base_of(actual);
        let eb = self.base_of(expected);
        if ab == eb {
            return true;
        }
        matches!(
            (self.get(ab), self.get(eb)),
            (TypeKind::Error, _)
                | (_, TypeKind::Error)
                | (TypeKind::UniversalInt, TypeKind::Integer { .. })
                | (TypeKind::Integer { .. }, TypeKind::UniversalInt)
                | (TypeKind::UniversalReal, TypeKind::Real { .. })
                | (TypeKind::Real { .. }, TypeKind::UniversalReal)
        )
    }

    /// Compute static bit/element width if determinable (for `StaticModel` and `vhdl-sim` arena layout).
    pub fn static_width(&self, id: TypeId) -> Option<usize> {
        match self.get(id) {
            TypeKind::Subtype {
                base,
                range,
                index_bounds,
                ..
            } => {
                if !index_bounds.is_empty() {
                    let elem_w = self
                        .array_elem(id)
                        .and_then(|e| self.static_width(e))
                        .unwrap_or(1);
                    let mut total = elem_w;
                    for b in index_bounds {
                        total = total.checked_mul(b.len()?)?;
                    }
                    return Some(total);
                }
                if self.record_field_types.contains_key(&id)
                    && let Some(fields) = self.record_fields(id)
                {
                    let mut total = 0usize;
                    for (_, ft) in fields {
                        total = total.checked_add(self.static_width(ft)?)?;
                    }
                    return Some(total);
                }
                if let Some((l, dir, r)) = range {
                    let span: i128 = match dir {
                        Dir::To => (*r as i128) - (*l as i128) + 1,
                        Dir::Downto => (*l as i128) - (*r as i128) + 1,
                    };
                    let span_m1 = (span.max(1) - 1) as u128;
                    return Some((u128::BITS - span_m1.leading_zeros()).max(1) as usize);
                }
                self.static_width(*base)
            }
            TypeKind::Enum { lits, .. } => {
                let n = lits.len();
                if n <= 1 || n == 2 || n == 9 {
                    // empty/singleton (1), std_ulogic (9), bit (2), boolean (2) -> 1 bit
                    Some(1)
                } else {
                    Some((usize::BITS - (n - 1).leading_zeros()).max(1) as usize)
                }
            }
            TypeKind::Integer { .. } | TypeKind::UniversalInt => Some(32),
            TypeKind::Real { .. } | TypeKind::UniversalReal => Some(64),
            TypeKind::Physical { .. } => Some(64),
            TypeKind::Array { elem, dims, .. } => {
                let ew = self.static_width(*elem)?;
                let mut total = ew;
                for d in dims {
                    total = total.checked_mul(d.len()?)?;
                }
                Some(total)
            }
            TypeKind::Record { fields, .. } => {
                let mut total = 0usize;
                for (_, ft) in fields {
                    total = total.checked_add(self.static_width(*ft)?)?;
                }
                Some(total)
            }
            _ => None,
        }
    }

    /// Compute flat byte size for Milestone 2 `SimState` value slab (1 byte per 9-state logic/enum, 8 bytes per scalar).
    pub fn flat_state_bytes(&self, id: TypeId) -> Option<usize> {
        match self.get(id) {
            TypeKind::Subtype {
                base,
                index_bounds,
                ..
            } => {
                if !index_bounds.is_empty() {
                    let eb = self
                        .array_elem(id)
                        .and_then(|e| self.flat_state_bytes(e))
                        .unwrap_or(1);
                    let mut total = eb;
                    for b in index_bounds {
                        total = total.checked_mul(b.len()?)?;
                    }
                    return Some(total);
                }
                if self.record_field_types.contains_key(&id)
                    && let Some(fields) = self.record_fields(id)
                {
                    let mut total = 0usize;
                    for (_, ft) in fields {
                        total = total.checked_add(self.flat_state_bytes(ft)?)?;
                    }
                    return Some(total);
                }
                self.flat_state_bytes(*base)
            }
            TypeKind::Enum { lits, .. } => Some(if lits.len() <= 256 { 1 } else { 4 }),
            TypeKind::Integer { .. }
            | TypeKind::UniversalInt
            | TypeKind::Real { .. }
            | TypeKind::UniversalReal
            | TypeKind::Physical { .. } => Some(8),
            TypeKind::Array { elem, dims, .. } => {
                let eb = self.flat_state_bytes(*elem)?;
                let mut total = eb;
                for d in dims {
                    total = total.checked_mul(d.len()?)?;
                }
                Some(total)
            }
            TypeKind::Record { fields, .. } => {
                let mut total = 0usize;
                for (_, ft) in fields {
                    total = total.checked_add(self.flat_state_bytes(*ft)?)?;
                }
                Some(total)
            }
            _ => None,
        }
    }
}
