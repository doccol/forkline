use forkline_base::{FastHashMap as HashMap, FastHashSet as HashSet};

use forkline_base::{DiagBag, SourceDb, Span, Symbol};
use forkline_hir::*;
use forkline_sema::{
    ArrayBound, ConstEnv, ConstVal, ObjectKind, PackageScope, ScopeStack, SemaWorkspace, TypeId,
    TypeKind, UnitRef, apply_declared_const_type, coerce_const_to_type, eval_const_expr, eval_range,
    fold_record_const,
};

use crate::model::*;

#[derive(Clone, Debug, Default)]
pub struct ElabOptions {
    pub top_generics: std::collections::HashMap<String, ConstVal>,
    pub arch_override: Option<String>,
    pub max_depth: usize,
    pub strict_entities: bool,
    /// NVC `--relaxed`: allow a signal as a generic actual (bound to its static init).
    pub relaxed: bool,
}


fn is_predefined_integer_span(lo: i64, hi: i64) -> bool {
    // integer, natural, and positive as declared in std.standard.
    (lo == i32::MIN as i64 && hi == i32::MAX as i64)
        || (lo == 0 && hi == i32::MAX as i64)
        || (lo == 1 && hi == i32::MAX as i64)
}

fn inherit_enum_type_variants(
    enum_type_variants: &mut HashMap<Symbol, Vec<String>>,
    pkg_aliases: &HashMap<Symbol, Symbol>,
    name: Symbol,
    base: Symbol,
) -> bool {
    if enum_type_variants.contains_key(&name) {
        return true;
    }
    let mut sym = base;
    for _ in 0..8 {
        if let Some(vars) = enum_type_variants.get(&sym) {
            enum_type_variants.insert(name, vars.clone());
            return true;
        }
        if let Some(&next) = pkg_aliases.get(&sym) {
            if next == sym {
                break;
            }
            sym = next;
        } else {
            break;
        }
    }
    false
}

/// Copy a record type's field subtypes, applying a subtype indication's element
/// constraints (`cx_t(re(15 downto 0), im(15 downto 0))`) onto the matching fields.
fn apply_record_field_constraints(
    fsubs: Vec<(Symbol, usize, SubtypeInd)>,
    rec_cs: &[(Symbol, SubtypeInd)],
) -> Vec<(Symbol, usize, SubtypeInd)> {
    if rec_cs.is_empty() {
        return fsubs;
    }
    fsubs
        .into_iter()
        .map(|(fnm, ffidx, mut fsub)| {
            if let Some((_, fc)) = rec_cs.iter().find(|(n, _)| *n == fnm) {
                if !fc.index_constraints.is_empty() {
                    fsub.index_constraints = fc.index_constraints.clone();
                }
                if !fc.record_constraints.is_empty() {
                    fsub.record_constraints = fc.record_constraints.clone();
                }
                if fc.range.is_some() {
                    fsub.range = fc.range.clone();
                }
            }
            (fnm, ffidx, fsub)
        })
        .collect()
}


impl ElabOptions {
    pub fn new() -> Self {
        Self {
            top_generics: std::collections::HashMap::new(),
            arch_override: None,
            max_depth: 64,
            strict_entities: false,
            relaxed: false,
        }
    }
}

#[derive(Clone, Debug)]
struct ConfigBinding {
    target_entity: Vec<Symbol>,
    target_arch: Option<Symbol>,
    /// True when the binding is `use configuration <name>` (IEEE 1076 §7.3.2 / §3.4.1).
    uses_configuration: bool,
    /// Binding-indication generic map (§7.3.2.2); actuals may name the component's generics.
    generic_map: Vec<forkline_hir::Assoc>,
    port_map: Vec<Assoc>,
    port_map_file: usize,
}

const MAX_ELAB_AST_DEPTH: usize = 128;

/// Maximum lexical nesting of block / generate statements within one architecture body. Each level costs one
/// `elab_conc_stmts` frame (~23 KiB in debug builds), so deeper input would overflow a
/// 2 MiB thread stack; it is rejected with `E_ELAB_NESTING` instead.
pub const MAX_CONC_NESTING: usize = 32;

fn collect_config_bindings(
    block: &BlockConfigHir,
    out: &mut HashMap<(Option<Symbol>, Symbol), ConfigBinding>,
    file_idx: usize,
    depth: usize,
) {
    if depth > MAX_ELAB_AST_DEPTH {
        return;
    }
    for cc in &block.comp_configs {
        let Some(&comp_sym) = cc.comp_name.last() else {
            continue;
        };
        if cc.target_entity.is_empty() {
            continue;
        }
        let binding = ConfigBinding {
            target_entity: cc.target_entity.clone(),
            target_arch: cc.target_arch,
            uses_configuration: cc.uses_configuration,
            generic_map: cc.generic_map.clone(),
            port_map: cc.port_map.clone(),
            port_map_file: file_idx,
        };
        if cc.all_or_others || cc.inst_labels.is_empty() {
            out.insert((None, comp_sym), binding);
        } else {
            for &lbl in &cc.inst_labels {
                out.insert((Some(lbl), comp_sym), binding.clone());
            }
        }
    }
    for sub in &block.sub_blocks {
        collect_config_bindings(sub, out, file_idx, depth + 1);
    }
}

type CompConfigRestore = Vec<((Option<Symbol>, Symbol), Option<ConfigBinding>)>;

fn insert_comp_config_bindings(
    specs: &[CompConfigHir],
    out: &mut HashMap<(Option<Symbol>, Symbol), ConfigBinding>,
    file_idx: usize,
) -> CompConfigRestore {
    let mut saved = Vec::new();
    for cc in specs {
        let Some(&comp_sym) = cc.comp_name.last() else {
            continue;
        };
        if cc.target_entity.is_empty() {
            continue;
        }
        let binding = ConfigBinding {
            target_entity: cc.target_entity.clone(),
            target_arch: cc.target_arch,
            uses_configuration: cc.uses_configuration,
            generic_map: cc.generic_map.clone(),
            port_map: cc.port_map.clone(),
            port_map_file: file_idx,
        };
        let keys: Vec<(Option<Symbol>, Symbol)> = if cc.all_or_others || cc.inst_labels.is_empty() {
            vec![(None, comp_sym)]
        } else {
            cc.inst_labels.iter().map(|&lbl| (Some(lbl), comp_sym)).collect()
        };
        for key in keys {
            let prev = out.insert(key, binding.clone());
            saved.push((key, prev));
        }
    }
    saved
}

fn restore_comp_config_bindings(
    out: &mut HashMap<(Option<Symbol>, Symbol), ConfigBinding>,
    saved: CompConfigRestore,
) {
    for (key, prev) in saved.into_iter().rev() {
        match prev {
            Some(b) => {
                out.insert(key, b);
            }
            None => {
                out.remove(&key);
            }
        }
    }
}

/// Elaborate a top-level entity (or VHDL `configuration`) in `ws` into a unified [`ElaboratedDesign`].
pub fn elaborate(
    ws: &mut SemaWorkspace,
    db: &SourceDb,
    top_entity: &str,
    opts: &ElabOptions,
) -> Result<ElaboratedDesign, DiagBag> {
    let mut diags = DiagBag::new();
    let vhdl_std = ws.vhdl_std;
    let top_sym = ws.interner.intern_vhdl(top_entity);
    let mut config_arch_override: Option<String> = opts.arch_override.clone();
    let mut config_bindings: HashMap<(Option<Symbol>, Symbol), ConfigBinding> = HashMap::default();
    let top_ref = if let Some(&r) = ws.lookup_entity(ws.work_lib, top_sym) {
        r
    } else if let Some(&cfg_ref) = ws.lookup_config(ws.work_lib, top_sym) {
        let cfg = match &ws.files[cfg_ref.file_idx].units[cfg_ref.unit_idx].unit {
            UnitKind::Config(c) => c.clone(),
            _ => unreachable!(),
        };
        if let Some(ref blk) = cfg.block {
            if config_arch_override.is_none()
                && let Some(&arch_sym) = blk.arch_or_label.last() {
                    config_arch_override = Some(ws.interner.resolve(arch_sym).to_owned());
                }
            collect_config_bindings(blk, &mut config_bindings, cfg_ref.file_idx, 0);
        }
        let Some(&ent_sym) = cfg.entity.last() else {
            diags.error(
                "E_ELAB_TOP",
                cfg.span,
                format!("configuration `{top_entity}` does not specify an entity"),
            );
            return Err(diags);
        };
        let Some(&eref) = ws.lookup_entity(ws.work_lib, ent_sym) else {
            let ename = ws.interner.resolve(ent_sym);
            diags.error(
                "E_ELAB_TOP",
                cfg.span,
                format!("entity `{ename}` referenced by configuration `{top_entity}` not found"),
            );
            return Err(diags);
        };
        eref
    } else {
        diags.error(
            "E_ELAB_TOP",
            Span::DUMMY,
            format!("top-level entity or configuration `{top_entity}` not found in loaded sources"),
        );
        return Err(diags);
    };

    let ws_len = ws.files.len();
    let mut elab = Elaborator {
        ws,
        db,
        diags,
        nesting_reported: false,
        arch_base_depth: 0,
        max_depth: if opts.max_depth == 0 { 64 } else { opts.max_depth },
        strict_entities: opts.strict_entities,
        relaxed: opts.relaxed,
        config_bindings,
        warnings: Vec::new(),
    implicit_attrs: Vec::new(),
        instances: Vec::new(),
        signals: Vec::new(),
        guard_signals: Vec::new(),
        transaction_signals: Vec::new(),
        txn_attr_exprs: HashMap::default(),
        txn_unresolved: Vec::new(),
        txn_resolved: HashSet::default(),
        processes: Vec::new(),
        path_to_sig: HashMap::default(),
        path_to_inst: HashMap::default(),
        drivers: Vec::new(),
        assign_sites: Vec::new(),
        fsms: Vec::new(),
        port_conns: Vec::new(),
        connections: HashMap::default(),
        protected_bodies: HashMap::default(),
        shared_vars: Vec::new(),
        shared_var_pkg: HashMap::default(),
        inst_pkg_shared_vars: HashMap::default(),
        shared_var_decls: Vec::new(),
        aliases: HashMap::default(),
        pkg_subprograms: HashMap::default(),
        pkg_subprog_pkgs: HashMap::default(),
        pkg_subprog_owners: HashMap::default(),
        pkg_aliases: HashMap::default(),
        pkg_alias_subtypes: HashMap::default(),
        pkg_alias_sigs: HashMap::default(),
        array_type_bounds: HashMap::default(),
        array_type_dim2: HashMap::default(),
        array_ndims: HashMap::default(),
        vector_subtypes: HashMap::default(),
        array_elem_vec: HashMap::default(),
        scalar_type_ranges: HashMap::default(),
        physical_units: HashMap::default(),
        physical_base_units: HashMap::default(),
        record_types: HashSet::default(),
        access_types: HashSet::default(),
        record_type_fields: HashMap::default(),
        record_field_subtypes: HashMap::default(),
        constrained_record_subtypes: HashSet::default(),
        array_elem_subtypes: HashMap::default(),
        array_index_types: HashMap::default(),
        pkg_consts: HashMap::default(),
        pkg_file_consts: HashMap::default(),
        pkg_scoped_consts: HashMap::default(),
        pkg_const_types: HashMap::default(),
        pkg_enums: HashMap::default(),
        pkg_scoped_enums: HashMap::default(),
        enum_type_variants: HashMap::default(),
        file_imported_pkgs: vec![Vec::new(); ws_len],
        inst_imported_pkgs: HashMap::default(),
        pkg_signals: HashMap::default(),
        inst_pkg_signals: HashMap::default(),
        psl_asserts: Vec::new(),
        func_generic_consts: HashMap::default(),
        subprog_inst_decls: Default::default(),
        pkg_func_generic_consts: HashMap::default(),
        func_subprog_aliases: HashMap::default(),
        pending_port_hints: HashMap::default(),
        inst_pkg_consts: HashMap::default(),
        inst_pkg_formals: HashMap::default(),
        pkg_inst_map: HashMap::default(),
        pkg_inst_pkg_args: HashMap::default(),
        pkg_inst_subprog_args: HashMap::default(),
        attr_specs: HashMap::default(),
        synth_port_hir: FileHir {
            file: forkline_base::FileId::SYNTHETIC,
            exprs: Vec::new(),
            units: Vec::new(),
        },
        next_state_offset: 0,
    };

    // Pre-seed built-in `ieee.math_complex` record types (`complex`, `complex_polar`)
    let real_sym = elab.ws.interner.lookup_vhdl("real");
    if let (Some(csym), Some(re_s), Some(im_s)) = (
        elab.ws.interner.lookup_vhdl("complex"),
        elab.ws.interner.lookup_vhdl("re"),
        elab.ws.interner.lookup_vhdl("im"),
    ) {
        elab.record_types.insert(csym);
        elab.record_type_fields
            .insert(csym, vec![(re_s, real_sym), (im_s, real_sym)]);
    }
    if let (Some(psym), Some(mag_s), Some(arg_s)) = (
        elab.ws.interner.lookup_vhdl("complex_polar"),
        elab.ws.interner.lookup_vhdl("mag"),
        elab.ws.interner.lookup_vhdl("arg"),
    ) {
        elab.record_types.insert(psym);
        elab.record_type_fields
            .insert(psym, vec![(mag_s, real_sym), (arg_s, real_sym)]);
    }

    // Collect protected type bodies, package-level shared variables, subprogram bodies, array types, constants, and aliases
    let mut pending_subprog_decls: Vec<(usize, Vec<Decl>)> = Vec::new();
    for (fidx, fhir) in elab.ws.files.iter().enumerate() {
        for du in &fhir.units {
            // Record imported packages for this file so EvalCtx resolves colliding package symbols accurately!
            for u in &du.context.uses {
                if u.path.len() >= 2 {
                    let pname = u.path[1];
                    if !elab.file_imported_pkgs[fidx].contains(&pname) {
                        elab.file_imported_pkgs[fidx].push(pname);
                    }
                }
            }
            for ctx_path in &du.context.contexts {
                if ctx_path.len() >= 2 {
                    let cur_lib = elab.ws.file_libs[fidx];
                    let clib = elab.ws.resolve_lib_sym(cur_lib, ctx_path[0]);
                    if let Some(cclause) = elab.ws.contexts.get(&(clib, ctx_path[1])) {
                        for u in &cclause.uses {
                            if u.path.len() >= 2 {
                                let pname = u.path[1];
                                if !elab.file_imported_pkgs[fidx].contains(&pname) {
                                    elab.file_imported_pkgs[fidx].push(pname);
                                }
                            }
                        }
                    }
                }
            }
            if let UnitKind::PackageInst(pi) = &du.unit
                && let Some(&uninst) = pi.uninst_pkg.last()
            {
                elab.pkg_inst_map.insert(pi.name, uninst);
                let pkg_args = collect_pkg_inst_pkg_args(elab.ws, fidx, pi);
                if !pkg_args.is_empty() {
                    elab.pkg_inst_pkg_args.insert(pi.name, pkg_args);
                }
                let sub_args = collect_pkg_inst_subprog_args(elab.ws, fidx, pi);
                if !sub_args.is_empty() {
                    elab.pkg_inst_subprog_args.insert(pi.name, sub_args);
                }
            }
            let pkg_sym_opt = match &du.unit {
                UnitKind::Package(p) => Some(p.name),
                UnitKind::PackageBody(pb) => Some(pb.name),
                _ => None,
            };
            let is_pkg_body = matches!(&du.unit, UnitKind::PackageBody(_));
            let is_pkg_any = matches!(&du.unit, UnitKind::Package(_) | UnitKind::PackageBody(_));
            let decls: &[Decl] = match &du.unit {
                UnitKind::Package(p) => &p.decls,
                UnitKind::PackageBody(pb) => &pb.decls,
                _ => &[],
            };
            for d in decls {
                match d {
                    Decl::Type {
                        name,
                        def: Some(TypeDef::ProtectedBody(pdecls)),
                        ..
                    } => {
                        for pd in pdecls {
                            if let Decl::Type {
                                name: aname,
                                def: Some(TypeDef::Array { indices, .. }),
                                ..
                            } = pd
                                && let Some(r) = indices.first()
                                    && !matches!(r, RangeHir::Unconstrained { .. }) {
                                        elab.array_type_bounds.insert(*aname, (fidx, r.clone()));
                                    }
                        }
                        elab.protected_bodies.insert(*name, (fidx, pdecls.clone()));
                    }
                    Decl::Type {
                        name,
                        def: Some(TypeDef::Access(_)),
                        ..
                    } => {
                        elab.access_types.insert(*name);
                    }
                    Decl::Type {
                        name,
                        def: Some(TypeDef::Record(fields)),
                        ..
                    } => {
                        elab.record_types.insert(*name);
                        let mut flist = Vec::new();
                        let mut fsubs = Vec::new();
                        for f in fields {
                            let ftm = f.subtype.type_mark.last().copied();
                            for &fnm in &f.names {
                                flist.push((fnm, ftm));
                                fsubs.push((fnm, fidx, f.subtype.clone()));
                            }
                        }
                        elab.record_type_fields.insert(*name, flist);
                        elab.record_field_subtypes.insert(*name, fsubs);
                    }
                    Decl::Type {
                        name,
                        def: Some(TypeDef::Array { indices, elem }),
                        ..
                    } => {
                        elab.array_elem_subtypes.insert(*name, (fidx, elem.clone()));
                        if let Some(r) = indices.first() {
                            if let RangeHir::Unconstrained { type_mark, .. } = r {
                                if let Some(&itsym) = type_mark.last() {
                                    elab.array_index_types.insert(*name, itsym);
                                }
                            } else {
                                elab.array_type_bounds.insert(*name, (fidx, r.clone()));
                            }
                        }
                        if let Some(r2) = indices.get(1)
                            && !matches!(r2, RangeHir::Unconstrained { .. }) {
                                elab.array_type_dim2.insert(*name, (fidx, r2.clone()));
                            }
                        elab.array_ndims.insert(*name, indices.len() as u8);
                        if let Some(&esym) = elem.type_mark.last() {
                            let en = elab.ws.interner.resolve(esym);
                            if indices.len() == 1
                                && matches!(en, "std_logic" | "std_ulogic" | "bit")
                            {
                                let tnm = elab.ws.interner.resolve(*name);
                                let is_s = matches!(
                                    tnm,
                                    "signed"
                                        | "unresolved_signed"
                                        | "sfixed"
                                        | "unresolved_sfixed"
                                );
                                elab.vector_subtypes.insert(*name, is_s);
                            }
                            if matches!(
                                en,
                                "std_logic_vector"
                                    | "std_ulogic_vector"
                                    | "bit_vector"
                                    | "unsigned"
                                    | "signed"
                            )
                                && let Some(er) = elem
                                    .index_constraints
                                    .first()
                                    .and_then(|v| v.first())
                                    .or(elem.range.as_ref())
                                    && !matches!(er, RangeHir::Unconstrained { .. }) {
                                        let is_signed = en == "signed";
                                        elab.array_elem_vec
                                            .insert(*name, (fidx, er.clone(), is_signed));
                                    }
                        }
                    }
                    Decl::Type {
                        name,
                        def: Some(TypeDef::Range(r)),
                        ..
                    } => {
                        if !matches!(r, RangeHir::Unconstrained { .. }) {
                            elab.scalar_type_ranges.insert(*name, (fidx, r.clone()));
                        }
                    }
                    Decl::Type {
                        name,
                        def: Some(TypeDef::Physical { range, .. }),
                        ..
                    } => {
                        if !matches!(range, RangeHir::Unconstrained { .. }) {
                            elab.scalar_type_ranges.insert(*name, (fidx, range.clone()));
                        }
                    }
                    Decl::Subtype { name, ind, .. } => {
                        let inherited_enum = ind.type_mark.last().is_some_and(|&bs| {
                            inherit_enum_type_variants(
                                &mut elab.enum_type_variants,
                                &elab.pkg_aliases,
                                *name,
                                bs,
                            )
                        });
                        let is_scalar_base = ind.type_mark.last().is_some_and(|&bs| {
                            matches!(
                                elab.ws.interner.resolve(bs),
                                "integer" | "natural" | "positive" | "real" | "time" | "character"
                            ) || elab.scalar_type_ranges.contains_key(&bs)
                        });
                        if is_scalar_base || inherited_enum {
                            if let Some(r) = ind.range.as_ref()
                                && !matches!(r, RangeHir::Unconstrained { .. })
                            {
                                elab.scalar_type_ranges.insert(*name, (fidx, r.clone()));
                            }
                        } else if let Some(r) = ind
                            .index_constraints
                            .first()
                            .and_then(|v| v.first())
                            .or(ind.range.as_ref())
                            && !matches!(r, RangeHir::Unconstrained { .. })
                        {
                                elab.array_type_bounds.insert(*name, (fidx, r.clone()));
                            }
                        if let Some(&base_sym) = ind.type_mark.last() {
                            let bn = elab.ws.interner.resolve(base_sym);
                            if matches!(
                                bn,
                                "std_logic_vector"
                                    | "std_ulogic_vector"
                                    | "bit_vector"
                                    | "unsigned"
                                    | "unresolved_unsigned"
                                    | "signed"
                                    | "unresolved_signed"
                                    | "ufixed"
                                    | "unresolved_ufixed"
                                    | "sfixed"
                                    | "unresolved_sfixed"
                                    | "float"
                                    | "unresolved_float"
                            ) {
                                let is_signed = matches!(
                                    bn,
                                    "signed"
                                        | "unresolved_signed"
                                        | "sfixed"
                                        | "unresolved_sfixed"
                                );
                                elab.vector_subtypes.insert(*name, is_signed);
                            } else if let Some(&is_s) = elab.vector_subtypes.get(&base_sym) {
                                elab.vector_subtypes.insert(*name, is_s);
                            }
                            if let Some(es) = elab.array_elem_subtypes.get(&base_sym).cloned() {
                                elab.array_elem_subtypes.insert(*name, es);
                            }
                            if let Some(er) = ind
                                .index_constraints
                                .get(1)
                                .and_then(|v| v.first())
                                .filter(|r| !matches!(r, RangeHir::Unconstrained { .. }))
                            {
                                let is_s = elab
                                    .array_elem_subtypes
                                    .get(&base_sym)
                                    .and_then(|(_, esub)| esub.type_mark.last())
                                    .is_some_and(|&s| elab.ws.interner.resolve(s) == "signed");
                                elab.array_elem_vec.insert(*name, (fidx, er.clone(), is_s));
                            }
                            if let Some(&it) = elab.array_index_types.get(&base_sym) {
                                elab.array_index_types.insert(*name, it);
                            }
                            if let Some(fsubs) = elab.record_field_subtypes.get(&base_sym).cloned()
                            {
                                let fsubs = apply_record_field_constraints(fsubs, &ind.record_constraints);
                                if fsubs.iter().any(|(_, _, sub)| {
                                    !sub.index_constraints.is_empty() || sub.range.is_some()
                                }) {
                                    elab.constrained_record_subtypes.insert(*name);
                                }
                                elab.record_field_subtypes.insert(*name, fsubs);
                            }
                            if let Some(flist) = elab.record_type_fields.get(&base_sym).cloned() {
                                elab.record_types.insert(*name);
                                elab.record_type_fields.insert(*name, flist);
                            }
                        }
                    }
                    Decl::Type {
                        name,
                        def: Some(TypeDef::Enum(lits)),
                        ..
                    } => {
                        let mut variants = Vec::with_capacity(lits.len());
                        for (idx, lit) in lits.iter().enumerate() {
                            match lit {
                                EnumLit::Ident { sym, raw } => {
                                    variants.push(raw.clone());
                                    elab.pkg_enums.insert(*sym, (idx, raw.clone()));
                                    if let Some(psym) = pkg_sym_opt {
                                        elab.pkg_scoped_enums
                                            .insert((psym, *sym), (idx, raw.clone()));
                                    }
                                }
                                EnumLit::Char(ch) => variants.push(format!("'{ch}'")),
                            }
                        }
                        elab.enum_type_variants.insert(*name, variants);
                    }
                    Decl::Constant {
                        names,
                        subtype,
                        init: Some(init_e),
                        ..
                    } if is_pkg_any => {
                        let tsym = subtype.type_mark.last().copied();
                        for &cn in names {
                            elab.pkg_file_consts.insert((fidx, cn), *init_e);
                            elab.pkg_consts.insert(cn, (fidx, *init_e));
                            elab.pkg_const_types.insert((fidx, cn), tsym);
                            if let Some(psym) = pkg_sym_opt {
                                elab.pkg_scoped_consts.insert((psym, cn), (fidx, *init_e));
                            }
                        }
                    }
                    Decl::Variable {
                        shared: true,
                        names,
                        subtype,
                        ..
                    } => {
                        let skip_generic = matches!(&du.unit, UnitKind::Package(p) if !p.generics.is_empty());
                        if !skip_generic
                            && let Some(&tsym) = subtype.type_mark.last()
                        {
                            let qpkg = if subtype.type_mark.len() >= 2 {
                                Some(subtype.type_mark[subtype.type_mark.len() - 2])
                            } else {
                                None
                            };
                            for &vname in names {
                                elab.shared_vars.push((vname, tsym, fidx));
                                if let Some(qp) = qpkg {
                                    elab.shared_var_pkg.insert(vname, qp);
                                }
                            }
                        }
                    }
                    Decl::Subprogram {
                        name,
                        decls: sdecls,
                        body: Some(_),
                        ..
                    } if is_pkg_body => {
                        if let Some(psym) = pkg_sym_opt {
                            elab.pkg_subprog_owners.insert((fidx, *name), psym);
                        }
                        if !sdecls.is_empty() {
                            pending_subprog_decls.push((fidx, sdecls.clone()));
                        }
                        elab.pkg_subprograms
                            .entry(*name)
                            .or_default()
                            .push((fidx, d.clone()));
                        if let Some(psym) = pkg_sym_opt {
                            elab.pkg_subprog_pkgs.entry(*name).or_default().push(psym);
                        }
                    }
                    Decl::Alias {
                        name,
                        subtype,
                        target,
                        signature,
                        ..
                    } if is_pkg_any => {
                        let target_sym = match &fhir.expr(*target).kind {
                            Expr::Name(s) => Some(*s),
                            Expr::Selected { field, .. } => Some(*field),
                            Expr::StringLit(st) => {
                                elab.ws.interner.lookup_vhdl(&format!("\"{}\"", st.to_ascii_lowercase()))
                            }
                            _ => None,
                        };
                        if let Some(ts) = target_sym {
                            elab.pkg_aliases.insert(*name, ts);
                            if let Some(sub) = subtype {
                                elab.pkg_alias_subtypes.insert(*name, (fidx, sub.clone()));
                            }
                            if let Some(sig) = signature {
                                elab.pkg_alias_sigs.insert(*name, sig.clone());
                            }
                        }
                    }
                    // Package instance inside a package / package body (genpack9:
                    // `package inst is new work.pack1 generic map (n => 5)` in pack2's body).
                    // Library-level `UnitKind::PackageInst` is already recorded above;
                    // without this, `infer_active_pkg_inst` cannot bind generic `n` in `add`.
                    Decl::PackageInst(pi) if is_pkg_any => {
                        if let Some(&uninst) = pi.uninst_pkg.last() {
                            elab.pkg_inst_map.insert(pi.name, uninst);
                            let pkg_args = collect_pkg_inst_pkg_args(elab.ws, fidx, pi);
                            if !pkg_args.is_empty() {
                                elab.pkg_inst_pkg_args.insert(pi.name, pkg_args);
                            }
                            let sub_args = collect_pkg_inst_subprog_args(elab.ws, fidx, pi);
                            if !sub_args.is_empty() {
                                elab.pkg_inst_subprog_args.insert(pi.name, sub_args);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    for (sfidx, sdecls) in pending_subprog_decls {
        elab.register_subprog_enums(&sdecls);
        elab.register_runtime_decls(sfidx, &sdecls);
    }

    // Second pass over packages/package bodies to instantiate package-level generic subprograms (`gensub3`).
    let pkg_files_snapshot = elab.ws.files.clone();
    for (fidx, fhir) in pkg_files_snapshot.iter().enumerate() {
        for du in &fhir.units {
            let (pkg_sym_opt, decls): (Option<Symbol>, &[Decl]) = match &du.unit {
                UnitKind::Package(p) => (Some(p.name), &p.decls),
                UnitKind::PackageBody(pb) => (Some(pb.name), &pb.decls),
                _ => continue,
            };
            let lib = elab.ws.file_libs[fidx];
            let pkg_cenv = pkg_sym_opt
                .and_then(|ps| elab.ws.package_consts.get(&(lib, ps)))
                .cloned()
                .unwrap_or_default();
            for d in decls {
                if let Decl::SubprogInst {
                    kind,
                    name,
                    uninst,
                    generic_map,
                    ..
                } = d
                    && let Some(&src_sym) = uninst.last()
                {
                    let candidate = elab.pkg_subprograms.get(&src_sym).and_then(|v| {
                        v.iter()
                            .find(|(_, fd)| matches!(fd, Decl::Subprogram { kind: k, .. } if k == kind))
                            .cloned()
                    });
                    if let Some((src_fidx, mut decl_clone)) = candidate {
                        let (bound_consts, subprog_aliases) = elab.instantiate_subprog_decl(
                            fidx,
                            &pkg_cenv,
                            *name,
                            src_sym,
                            generic_map,
                            &mut decl_clone,
                        );
                        if let Some(psym) = pkg_sym_opt {
                            elab.pkg_subprog_owners.insert((src_fidx, *name), psym);
                        }
                        let overloads_vec = elab.pkg_subprograms.entry(*name).or_default();
                        let ov_idx = overloads_vec.len();
                        overloads_vec.push((src_fidx, decl_clone));
                        if let Some(psym) = pkg_sym_opt {
                            elab.pkg_subprog_pkgs.entry(*name).or_default().push(psym);
                        }
                        if !bound_consts.is_empty() {
                            elab.pkg_func_generic_consts
                                .insert((*name, ov_idx), bound_consts);
                        }
                        if !subprog_aliases.is_empty() {
                            elab.func_subprog_aliases
                                .insert((None, *name, ov_idx), subprog_aliases);
                        }
                    }
                }
            }
        }
    }

    let top_ent_sym = match &elab.ws.files[top_ref.file_idx].units[top_ref.unit_idx].unit {
        UnitKind::Entity(e) => e.name,
        _ => top_sym,
    };
    let top_canon = elab.ws.interner.resolve(top_ent_sym).to_owned();
    let top_path = format!(".{top_canon}");
    let empty_type_overrides = HashMap::default();
    let empty_pkg_overrides: HashMap<Symbol, PackageScope> = HashMap::default();
    let top_generics: HashMap<String, ConstVal> = opts
        .top_generics
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let top_id = elab.elab_entity_inst(
        None,
        &top_path,
        top_ref,
        config_arch_override.as_deref(),
        &top_generics,
        &empty_type_overrides,
        &empty_pkg_overrides,
        0,
    );

    // Allocate package-level signals (e.g. `tbf_ep_done_sig`, `tbf_ep_kick_sig`) on top instance
    // using their resolved declared subtype rather than hardcoding 1-byte `std_logic`.
    struct PkgSigDecl {
        fidx: usize,
        pkg_name: Symbol,
        nsym: Symbol,
        subtype: SubtypeInd,
        init_expr: Option<(usize, ExprId)>,
        span: Span,
    }
    let pkg_sig_decls: Vec<PkgSigDecl> = {
        let mut list = Vec::new();
        for (fidx, fhir) in elab.ws.files.iter().enumerate() {
            for du in &fhir.units {
                if let UnitKind::Package(p) = &du.unit {
                    // Uninstantiated generic packages do not have elaborated signals;
                    // instances get their own (inst_pkg_signals). Allocating `sigpack.s`
                    // here would also clobber the top instance's local name `s`.
                    if !p.generics.is_empty() {
                        continue;
                    }
                    for d in &p.decls {
                        if let Decl::Signal {
                            names,
                            subtype,
                            init,
                            span,
                            ..
                        } = d
                        {
                            for &nsym in names {
                                list.push(PkgSigDecl {
                                    fidx,
                                    pkg_name: p.name,
                                    nsym,
                                    subtype: subtype.clone(),
                                    init_expr: init.map(|e| (fidx, e)),
                                    span: *span,
                                });
                            }
                        }
                    }
                }
            }
        }
        list
    };
    let std_logic_ty = elab.ws.builtins.std_logic;
    for PkgSigDecl {
        fidx,
        pkg_name,
        nsym,
        subtype,
        init_expr,
        span,
    } in pkg_sig_decls
    {
        if !elab.pkg_signals.contains_key(&nsym) {
            let cur_lib = elab.ws.file_libs[fidx];
            let resolved_ty = elab
                .ws
                .packages
                .get(&(cur_lib, pkg_name))
                .and_then(|pkg| pkg.objects.get(&nsym).copied())
                .or_else(|| {
                    let fhir = elab.ws.files[fidx].clone();
                    let clause = fhir
                        .units
                        .iter()
                        .find_map(|du| match &du.unit {
                            UnitKind::Package(p) if p.name == pkg_name => Some(du.context.clone()),
                            _ => None,
                        })
                        .unwrap_or_default();
                    let (scopes, mut cenv) = elab.ws.build_context_scope(cur_lib, &clause);
                    if let Some(pc) = elab.ws.package_consts.get(&(cur_lib, pkg_name)) {
                        for (&k, v) in &pc.values {
                            cenv.insert(k, v.clone());
                        }
                    }
                    let funcs = std::collections::HashMap::new();
                    Some(
                        elab.ws
                            .resolve_subtype_ind(&fhir, &subtype, &scopes, &cenv, &funcs),
                    )
                })
                .filter(|&t| t != elab.ws.builtins.error)
                .unwrap_or(std_logic_ty);
            let sid = elab.alloc_signal(
                top_id,
                ".pkg",
                nsym,
                resolved_ty,
                false,
                None,
                init_expr,
                span,
            );
            elab.pkg_signals.insert(nsym, sid);
        }
    }

    // Library-level package instances (`package p1 is new work.sigpack generic map (3)`).
    {
        let lib_insts: Vec<(usize, PackageInstHir, forkline_hir::ContextClauseHir)> = {
            let mut list = Vec::new();
            for (fidx, fhir) in elab.ws.files.iter().enumerate() {
                for du in &fhir.units {
                    if let UnitKind::PackageInst(pi) = &du.unit {
                        list.push((fidx, pi.clone(), du.context.clone()));
                    }
                }
            }
            list
        };
        for (fidx, pi, ctx) in lib_insts {
            let lib = elab.ws.file_libs[fidx];
            let (scopes, cenv) = elab.ws.build_context_scope(lib, &ctx);
            elab.alloc_pkg_inst_signals(None, top_id, ".pkg", fidx, &pi, &scopes, &cenv);
            elab.record_pkg_inst_shared_vars(None, fidx, &pi, &scopes);
        }
    }

    if elab.ws.strict_sema {
        elab.check_unresolved_multi_drivers();
    }

    for i in 0..elab.txn_unresolved.len() {
        let (f, e, span) = elab.txn_unresolved[i];
        if !elab.txn_resolved.contains(&(f, e.0)) {
            elab.diags.error(
                "E_TRANSACTION_UNSUPPORTED",
                span,
                "`'TRANSACTION` of an element or slice with a non-static index or range is not supported"
                    .to_owned(),
            );
        }
    }

    if elab.diags.has_errors() {
        return Err(elab.diags);
    }

    let mut pkg_inst_consts: HashMap<Symbol, HashMap<Symbol, ConstVal>> = HashMap::default();
    let mut pkg_inst_const_names: forkline_base::FastHashSet<Symbol> =
        forkline_base::FastHashSet::default();
    for ((_, pkg_sym), cenv) in &elab.ws.package_consts {
        if !cenv.values.is_empty() {
            for &k in cenv.values.keys() {
                pkg_inst_const_names.insert(k);
            }
            pkg_inst_consts.insert(*pkg_sym, cenv.values.iter().map(|(&k, v)| (k, v.clone())).collect());
        }
    }

    for m in elab.inst_pkg_consts.values() {
        for &k in m.keys() {
            pkg_inst_const_names.insert(k);
        }
    }

    elab.create_implicit_attrs();

    let interner = elab.ws.interner.clone();
    let pkg_type_origins = build_pkg_type_origins(elab.ws);
    let signal_type_tree: Vec<VhdlTypeNode> = elab
        .signals
        .iter()
        .map(|s| elab.build_vhdl_type_node(s.ty, &pkg_type_origins, 0))
        .collect();

    let mut hir_files = elab.ws.files.clone();
    if !elab.synth_port_hir.exprs.is_empty() {
        hir_files.push(std::sync::Arc::new(elab.synth_port_hir));
        elab.file_imported_pkgs.push(Vec::new());
    }

    for i in 0..elab.ws.types.len() {
        if let TypeKind::Physical { base_unit, units, .. } = elab.ws.types.get(TypeId(i as u32)) {
            elab.physical_base_units.entry(*base_unit).or_insert(*base_unit);
            for &(sym, mult) in units {
                elab.physical_units.entry(sym).or_insert(mult);
                elab.physical_base_units.entry(sym).or_insert(*base_unit);
            }
        }
    }

    let mut design = ElaboratedDesign {
        top: top_id,
        top_name: top_canon,
        vhdl_std,
        interner,
        hir_files,
        instances: elab.instances,
        signals: elab.signals,
        guard_signals: elab.guard_signals,
        transaction_signals: elab.transaction_signals,
        processes: elab.processes,
        path_to_sig: elab.path_to_sig,
        path_to_inst: elab.path_to_inst,
        drivers: elab.drivers,
        assign_sites: elab.assign_sites,
        fsms: elab.fsms,
        port_conns: elab.port_conns,
        connections: elab.connections,
        protected_bodies: elab.protected_bodies,
        shared_vars: elab.shared_vars,
        shared_var_pkg: elab.shared_var_pkg,
        inst_pkg_shared_vars: elab.inst_pkg_shared_vars,
        shared_var_decls: elab.shared_var_decls,
        aliases: elab.aliases,
        pkg_subprograms: elab.pkg_subprograms,
        pkg_subprog_pkgs: elab.pkg_subprog_pkgs,
        pkg_subprog_owners: elab.pkg_subprog_owners,
        pkg_aliases: elab.pkg_aliases,
        pkg_alias_subtypes: elab.pkg_alias_subtypes,
        pkg_alias_sigs: elab.pkg_alias_sigs,
        array_type_bounds: elab.array_type_bounds,
        array_type_dim2: elab.array_type_dim2,
        array_ndims: elab.array_ndims,
        vector_subtypes: elab.vector_subtypes,
        array_elem_vec: elab.array_elem_vec,
        scalar_type_ranges: elab.scalar_type_ranges,
        physical_units: elab.physical_units,
        physical_base_units: elab.physical_base_units,
        record_types: elab.record_types,
        access_types: elab.access_types,
        record_type_fields: elab.record_type_fields,
        record_field_subtypes: elab.record_field_subtypes,
        array_elem_subtypes: elab.array_elem_subtypes,
        array_index_types: elab.array_index_types,
        pkg_consts: elab.pkg_consts,
        pkg_file_consts: elab.pkg_file_consts,
        pkg_scoped_consts: elab.pkg_scoped_consts,
        pkg_const_types: elab.pkg_const_types,
        pkg_enums: elab.pkg_enums,
        pkg_scoped_enums: elab.pkg_scoped_enums,
        enum_type_variants: elab.enum_type_variants,
        file_imported_pkgs: elab.file_imported_pkgs,
        inst_imported_pkgs: elab.inst_imported_pkgs,
        pkg_signals: elab.pkg_signals,
        inst_pkg_signals: elab.inst_pkg_signals,
        imported_bare_signals: HashMap::default(),
        psl_asserts: elab.psl_asserts,
        pkg_inst_consts,
        pkg_inst_const_names,
        inst_pkg_consts: elab.inst_pkg_consts,
        inst_pkg_formals: elab.inst_pkg_formals,
        func_generic_consts: elab.func_generic_consts,
        subprog_inst_decls: elab.subprog_inst_decls,
        pkg_func_generic_consts: elab.pkg_func_generic_consts,
        func_subprog_aliases: elab.func_subprog_aliases,
        pkg_inst_map: elab.pkg_inst_map,
        pkg_inst_pkg_args: elab.pkg_inst_pkg_args,
        pkg_inst_subprog_args: elab.pkg_inst_subprog_args,
        attr_specs: elab.attr_specs,
        warnings: elab.warnings,
        implicit_attrs: elab.implicit_attrs,
        signal_type_tree,
        total_state_bytes: elab.next_state_offset,
    };
    design.finalize_imported_bare_signals();
    Ok(design)
}

struct Elaborator<'a> {
    ws: &'a mut SemaWorkspace,
    db: &'a SourceDb,
    diags: DiagBag,
    /// `E_ELAB_NESTING` already emitted.
    nesting_reported: bool,
    /// `depth` at which the current architecture body started (nesting is per body).
    arch_base_depth: usize,
    max_depth: usize,
    strict_entities: bool,
    relaxed: bool,
    config_bindings: HashMap<(Option<Symbol>, Symbol), ConfigBinding>,
    warnings: Vec<String>,
    implicit_attrs: Vec<crate::ImplicitAttr>,
    instances: Vec<Instance>,
    signals: Vec<SignalInfo>,
    guard_signals: Vec<crate::model::GuardSignal>,
    transaction_signals: Vec<crate::model::TransactionSignal>,
    /// Per file: the `X'TRANSACTION` attribute expressions in its HIR arena (cached).
    txn_attr_exprs: HashMap<usize, Vec<ExprId>>,
    /// `'TRANSACTION` expressions whose prefix signal resolved but whose index/range was
    /// never static in any region (e.g. a loop index), and those registered somewhere.
    txn_unresolved: Vec<(usize, ExprId, Span)>,
    txn_resolved: HashSet<(usize, u32)>,
    processes: Vec<ElabProcess>,
    path_to_sig: HashMap<String, SigId>,
    path_to_inst: HashMap<String, InstId>,
    drivers: Vec<DriverEdge>,
    assign_sites: Vec<AssignSite>,
    fsms: Vec<FsmInfo>,
    port_conns: Vec<PortConn>,
    connections: HashMap<String, Vec<String>>,
    protected_bodies: HashMap<Symbol, (usize, Vec<Decl>)>,
    shared_vars: Vec<(Symbol, Symbol, usize)>,
    shared_var_pkg: HashMap<Symbol, Symbol>,
    inst_pkg_shared_vars: HashMap<(Option<InstId>, Symbol), Vec<(Symbol, Symbol, usize)>>,
    shared_var_decls: Vec<(InstId, usize, Decl)>,
    #[allow(clippy::type_complexity)]
    aliases: HashMap<
        (InstId, Symbol),
        (
            usize,
            ExprId,
            Option<forkline_hir::SubtypeInd>,
            Option<forkline_hir::AliasSignatureHir>,
        ),
    >,
    pkg_subprograms: HashMap<Symbol, Vec<(usize, Decl)>>,
    pkg_subprog_pkgs: HashMap<Symbol, Vec<Symbol>>,
    pkg_subprog_owners: HashMap<(usize, Symbol), Symbol>,
    pkg_aliases: HashMap<Symbol, Symbol>,
    pkg_alias_subtypes: HashMap<Symbol, (usize, forkline_hir::SubtypeInd)>,
    pkg_alias_sigs: HashMap<Symbol, forkline_hir::AliasSignatureHir>,
    array_type_bounds: HashMap<Symbol, (usize, RangeHir)>,
    array_type_dim2: HashMap<Symbol, (usize, RangeHir)>,
    array_ndims: HashMap<Symbol, u8>,
    vector_subtypes: HashMap<Symbol, bool>,
    array_elem_vec: HashMap<Symbol, (usize, RangeHir, bool)>,
    scalar_type_ranges: HashMap<Symbol, (usize, RangeHir)>,
    physical_units: HashMap<Symbol, i64>,
    physical_base_units: HashMap<Symbol, Symbol>,
    record_types: HashSet<Symbol>,
    access_types: HashSet<Symbol>,
    record_type_fields: HashMap<Symbol, Vec<(Symbol, Option<Symbol>)>>,
    record_field_subtypes: HashMap<Symbol, Vec<(Symbol, usize, forkline_hir::SubtypeInd)>>,
    /// Decl::Subtype names whose field subtypes carry element constraints (issue616).
    /// Looked up by this set, not by `record_field_subtypes` alone: two entities may
    /// both declare `type rec` and share a Symbol (record9).
    constrained_record_subtypes: HashSet<Symbol>,
    array_elem_subtypes: HashMap<Symbol, (usize, forkline_hir::SubtypeInd)>,
    array_index_types: HashMap<Symbol, Symbol>,
    pkg_consts: HashMap<Symbol, (usize, ExprId)>,
    pkg_file_consts: HashMap<(usize, Symbol), ExprId>,
    pkg_scoped_consts: HashMap<(Symbol, Symbol), (usize, ExprId)>,
    pkg_const_types: HashMap<(usize, Symbol), Option<Symbol>>,
    pkg_enums: HashMap<Symbol, (usize, String)>,
    pkg_scoped_enums: HashMap<(Symbol, Symbol), (usize, String)>,
    enum_type_variants: HashMap<Symbol, Vec<String>>,
    file_imported_pkgs: Vec<Vec<Symbol>>,
    inst_imported_pkgs: HashMap<InstId, Vec<Symbol>>,
    pkg_signals: HashMap<Symbol, SigId>,
    inst_pkg_signals: HashMap<(Option<InstId>, Symbol), HashMap<Symbol, SigId>>,
    psl_asserts: Vec<ElabPslAssert>,
    func_generic_consts: HashMap<(InstId, Symbol, usize), Vec<(Symbol, ConstVal)>>,
    subprog_inst_decls: std::collections::HashSet<(Symbol, Span)>,
    pkg_func_generic_consts: HashMap<(Symbol, usize), Vec<(Symbol, ConstVal)>>,
    #[allow(clippy::type_complexity)]
    func_subprog_aliases: HashMap<(Option<InstId>, Symbol, usize), Vec<(Symbol, Symbol)>>,
    /// Port subtype hints for the entity instance about to be elaborated: unconstrained array
    /// ports take their bounds from a signal actual of the parent.
    pending_port_hints: HashMap<Symbol, TypeId>,
    inst_pkg_consts: HashMap<(InstId, Symbol), HashMap<Symbol, ConstVal>>,
    inst_pkg_formals: HashMap<(InstId, Symbol), (Option<InstId>, Symbol)>,
    pkg_inst_map: HashMap<Symbol, Symbol>,
    pkg_inst_pkg_args: HashMap<Symbol, HashMap<Symbol, Symbol>>,
    pkg_inst_subprog_args: HashMap<Symbol, HashMap<Symbol, Symbol>>,
    attr_specs: HashMap<(Symbol, Symbol), (usize, ExprId)>,
    synth_port_hir: FileHir,
    next_state_offset: usize,
}

impl<'a> Elaborator<'a> {
    #[allow(clippy::type_complexity)]
    fn instantiate_subprog_decl(
        &mut self,
        file_idx: usize,
        cenv: &ConstEnv,
        inst_name: Symbol,
        src_sym: Symbol,
        generic_map: &[forkline_hir::Assoc],
        decl_clone: &mut Decl,
    ) -> (Vec<(Symbol, ConstVal)>, Vec<(Symbol, Symbol)>) {
        let mut bound_consts = Vec::new();
        let mut subprog_aliases = Vec::new();
        if src_sym != inst_name {
            // Recursive generic subprograms (`gensub4`: `fact` calling `fact(n - one)`)
            // rebind the uninstantiated self-name to the instantiated subprogram!
            subprog_aliases.push((src_sym, inst_name));
        }
        let mut type_mark_subst: HashMap<Symbol, Vec<Symbol>> = HashMap::default();
        if let Decl::Subprogram {
            name: ref mut dname,
            ref mut generics,
            ref mut params,
            ref mut ret,
            span: dspan,
            ..
        } = *decl_clone
        {
            *dname = inst_name;
            self.subprog_inst_decls.insert((inst_name, dspan));
            let hir_cur = self.ws.files[file_idx].clone();
            let mut gformals: Vec<(Symbol, u8)> = Vec::new(); // 0=obj, 1=type, 2=subprog
            for g in generics.iter() {
                let kind_tag = match g.iface_kind {
                    forkline_hir::InterfaceKind::Type => 1,
                    forkline_hir::InterfaceKind::Subprogram { .. } => 2,
                    _ => 0,
                };
                for &gn in &g.names {
                    gformals.push((gn, kind_tag));
                }
            }
            for (pos, assoc) in generic_map.iter().enumerate() {
                let fsym = assoc
                    .formal
                    .and_then(|f| match hir_cur.expr(f).kind {
                        Expr::Name(s) => Some(s),
                        _ => None,
                    })
                    .or_else(|| gformals.get(pos).map(|(n, _)| *n));
                let Some((fsym, act)) = fsym.zip(assoc.actual) else {
                    continue;
                };
                let gtag = gformals
                    .iter()
                    .find(|&&(n, _)| n == fsym)
                    .map(|&(_, t)| t)
                    .unwrap_or(0);
                if gtag == 1 {
                    let act_tm = expr_to_type_mark(&hir_cur, act);
                    if let Some(tm) = act_tm {
                        type_mark_subst.insert(fsym, tm);
                    }
                } else if gtag == 2 {
                    let act_sub = match &hir_cur.expr(act).kind {
                        Expr::Name(s) => Some(*s),
                        Expr::Selected { field, .. } => Some(*field),
                        Expr::StringLit(st) => {
                            Some(self.ws.interner.intern_vhdl(&format!("\"{}\"", st.to_ascii_lowercase())))
                        }
                        _ => None,
                    };
                    if let Some(asub) = act_sub {
                        subprog_aliases.push((fsym, asub));
                    }
                } else {
                    let cfuncs = self.ws.collect_all_const_funcs();
                    if let Some(val) = eval_const_expr(
                        &hir_cur,
                        act,
                        cenv,
                        &self.ws.types,
                        &self.ws.interner,
                        &cfuncs,
                        0,
                    ) {
                        bound_consts.push((fsym, val));
                    }
                }
            }
            if !type_mark_subst.is_empty() {
                for p in params.iter_mut() {
                    if let Some(last) = p.subtype.type_mark.last()
                        && let Some(rep) = type_mark_subst.get(last)
                    {
                        p.subtype.type_mark = rep.clone();
                    }
                }
                if let Some(rtm) = ret.as_mut()
                    && let Some(last) = rtm.last()
                    && let Some(rep) = type_mark_subst.get(last)
                {
                    *rtm = rep.clone();
                }
            }
            // Clear `generics` on the instantiated clone so runtime overload resolution knows
            // this overload IS concrete (distinguishing it from an uninstantiated template `f`!).
            generics.clear();
        }
        (bound_consts, subprog_aliases)
    }

    /// Enumeration types declared in a process: their literals resolve in the
    /// enclosing instance (an architecture-level literal of the same name wins) and
    /// their images are known.
    fn register_process_enums(&mut self, inst_id: InstId, decls: &[Decl]) {
        for d in decls {
            if let Decl::Type { name, def: Some(TypeDef::Enum(lits)), .. } = d {
                let mut variants = Vec::with_capacity(lits.len());
                for (idx, l) in lits.iter().enumerate() {
                    match l {
                        EnumLit::Ident { sym, raw } => {
                            variants.push(raw.clone());
                            self.instances[inst_id.0 as usize]
                                .local_enums
                                .entry(*sym)
                                .or_insert((idx, raw.clone()));
                        }
                        EnumLit::Char(ch) => variants.push(format!("'{ch}'")),
                    }
                }
                self.enum_type_variants.entry(*name).or_insert(variants);
            }
        }
    }

    /// Enumeration types local to a subprogram: literals resolve like package
    /// literals (an existing literal of the same name wins).
    fn register_subprog_enums(&mut self, sdecls: &[Decl]) {
        for sd in sdecls {
            if let Decl::Type { name, def: Some(TypeDef::Enum(lits)), .. } = sd {
                let mut variants = Vec::with_capacity(lits.len());
                for (idx, l) in lits.iter().enumerate() {
                    match l {
                        EnumLit::Ident { sym, raw } => {
                            variants.push(raw.clone());
                            self.pkg_enums.entry(*sym).or_insert((idx, raw.clone()));
                        }
                        EnumLit::Char(ch) => variants.push(format!("'{ch}'")),
                    }
                }
                self.enum_type_variants.entry(*name).or_insert(variants);
            }
        }
    }

    fn register_runtime_decls(&mut self, fidx: usize, decls: &[Decl]) {
        for d in decls {
            match d {
                Decl::Type {
                    name,
                    def: Some(TypeDef::ProtectedBody(pdecls)),
                    ..
                } => {
                    for pd in pdecls {
                        if let Decl::Type {
                            name: aname,
                            def: Some(TypeDef::Array { indices, .. }),
                            ..
                        } = pd
                            && let Some(r) = indices.first()
                                && !matches!(r, RangeHir::Unconstrained { .. }) {
                                    self.array_type_bounds.insert(*aname, (fidx, r.clone()));
                                }
                    }
                    self.protected_bodies.insert(*name, (fidx, pdecls.clone()));
                }
                Decl::Type {
                    name,
                    def: Some(TypeDef::Access(_)),
                    ..
                } => {
                    self.access_types.insert(*name);
                }
                Decl::Type {
                    name,
                    def: Some(TypeDef::Record(fields)),
                    ..
                } => {
                    self.record_types.insert(*name);
                    let mut flist = Vec::new();
                    let mut fsubs = Vec::new();
                    for f in fields {
                        let ftm = f.subtype.type_mark.last().copied();
                        for &fnm in &f.names {
                            flist.push((fnm, ftm));
                            fsubs.push((fnm, fidx, f.subtype.clone()));
                        }
                    }
                    self.record_type_fields.insert(*name, flist);
                    self.record_field_subtypes.insert(*name, fsubs);
                }
                Decl::Type {
                    name,
                    def: Some(TypeDef::Array { indices, elem }),
                    ..
                } => {
                    self.array_elem_subtypes.insert(*name, (fidx, elem.clone()));
                    if let Some(r) = indices.first() {
                        if let RangeHir::Unconstrained { type_mark, .. } = r {
                            if let Some(&itsym) = type_mark.last() {
                                self.array_index_types.insert(*name, itsym);
                            }
                        } else {
                            self.array_type_bounds.insert(*name, (fidx, r.clone()));
                        }
                    }
                    if let Some(r2) = indices.get(1)
                        && !matches!(r2, RangeHir::Unconstrained { .. }) {
                            self.array_type_dim2.insert(*name, (fidx, r2.clone()));
                        }
                    self.array_ndims.insert(*name, indices.len() as u8);
                    if let Some(&esym) = elem.type_mark.last() {
                        let en = self.ws.interner.resolve(esym);
                        if indices.len() == 1
                            && matches!(en, "std_logic" | "std_ulogic" | "bit")
                        {
                            let tnm = self.ws.interner.resolve(*name);
                            let is_s = matches!(
                                tnm,
                                "signed"
                                    | "unresolved_signed"
                                    | "sfixed"
                                    | "unresolved_sfixed"
                            );
                            self.vector_subtypes.insert(*name, is_s);
                        }
                        if matches!(
                            en,
                            "std_logic_vector"
                                | "std_ulogic_vector"
                                | "bit_vector"
                                | "unsigned"
                                | "signed"
                        )
                            && let Some(er) = elem
                                .index_constraints
                                .first()
                                .and_then(|v| v.first())
                                .or(elem.range.as_ref())
                                && !matches!(er, RangeHir::Unconstrained { .. }) {
                                    let is_signed = en == "signed";
                                    self.array_elem_vec
                                        .insert(*name, (fidx, er.clone(), is_signed));
                                }
                    }
                }
                Decl::Type {
                        name,
                        def: Some(TypeDef::Range(r)),
                        ..
                    } => {
                        if !matches!(r, RangeHir::Unconstrained { .. }) {
                            self.scalar_type_ranges.insert(*name, (fidx, r.clone()));
                        }
                    }
                    Decl::Type {
                        name,
                        def: Some(TypeDef::Physical { range, .. }),
                        ..
                    } => {
                        if !matches!(range, RangeHir::Unconstrained { .. }) {
                            self.scalar_type_ranges.insert(*name, (fidx, range.clone()));
                        }
                    }
                Decl::Subtype { name, ind, .. } => {
                    let inherited_enum = ind.type_mark.last().is_some_and(|&bs| {
                        inherit_enum_type_variants(
                            &mut self.enum_type_variants,
                            &self.pkg_aliases,
                            *name,
                            bs,
                        )
                    });
                    let is_scalar_base = ind.type_mark.last().is_some_and(|&bs| {
                        matches!(
                            self.ws.interner.resolve(bs),
                            "integer" | "natural" | "positive" | "real" | "time" | "character"
                        ) || self.scalar_type_ranges.contains_key(&bs)
                    });
                    if is_scalar_base || inherited_enum {
                        if let Some(r) = ind.range.as_ref()
                            && !matches!(r, RangeHir::Unconstrained { .. })
                        {
                            self.scalar_type_ranges.insert(*name, (fidx, r.clone()));
                        }
                    } else if let Some(r) = ind
                        .index_constraints
                        .first()
                        .and_then(|v| v.first())
                        .or(ind.range.as_ref())
                        && !matches!(r, RangeHir::Unconstrained { .. }) {
                            self.array_type_bounds.insert(*name, (fidx, r.clone()));
                        }
                    if let Some(&base_sym) = ind.type_mark.last() {
                        let bn = self.ws.interner.resolve(base_sym);
                        if matches!(
                            bn,
                            "std_logic_vector"
                                | "std_ulogic_vector"
                                | "bit_vector"
                                | "unsigned"
                                | "unresolved_unsigned"
                                | "signed"
                                | "unresolved_signed"
                                | "ufixed"
                                | "unresolved_ufixed"
                                | "sfixed"
                                | "unresolved_sfixed"
                                | "float"
                                | "unresolved_float"
                        ) {
                            let is_s = matches!(
                                bn,
                                "signed"
                                    | "unresolved_signed"
                                    | "sfixed"
                                    | "unresolved_sfixed"
                            );
                            self.vector_subtypes.insert(*name, is_s);
                        } else if let Some(&is_s) = self.vector_subtypes.get(&base_sym) {
                            self.vector_subtypes.insert(*name, is_s);
                        }
                        if let Some(es) = self.array_elem_subtypes.get(&base_sym).cloned() {
                            self.array_elem_subtypes.insert(*name, es);
                        }
                        if let Some(er) = ind
                            .index_constraints
                            .get(1)
                            .and_then(|v| v.first())
                            .filter(|r| !matches!(r, RangeHir::Unconstrained { .. }))
                        {
                            let is_s = self
                                .array_elem_subtypes
                                .get(&base_sym)
                                .and_then(|(_, esub)| esub.type_mark.last())
                                .is_some_and(|&s| self.ws.interner.resolve(s) == "signed");
                            self.array_elem_vec.insert(*name, (fidx, er.clone(), is_s));
                        }
                        if let Some(&it) = self.array_index_types.get(&base_sym) {
                            self.array_index_types.insert(*name, it);
                        }
                        if let Some(fsubs) = self.record_field_subtypes.get(&base_sym).cloned() {
                            let fsubs = apply_record_field_constraints(fsubs, &ind.record_constraints);
                            if fsubs.iter().any(|(_, _, sub)| {
                                !sub.index_constraints.is_empty() || sub.range.is_some()
                            }) {
                                self.constrained_record_subtypes.insert(*name);
                            }
                            self.record_field_subtypes.insert(*name, fsubs);
                        }
                        if let Some(flist) = self.record_type_fields.get(&base_sym).cloned() {
                            self.record_types.insert(*name);
                            self.record_type_fields.insert(*name, flist);
                        }
                    }
                }
                Decl::Variable {
                    shared: true,
                    names,
                    subtype,
                    ..
                } => {
                    if let Some(&tsym) = subtype.type_mark.last() {
                        let qpkg = if subtype.type_mark.len() >= 2 {
                            Some(subtype.type_mark[subtype.type_mark.len() - 2])
                        } else {
                            None
                        };
                        for &vname in names {
                            self.shared_vars.push((vname, tsym, fidx));
                            if let Some(qp) = qpkg {
                                self.shared_var_pkg.insert(vname, qp);
                            }
                        }
                    }
                }
                Decl::Subprogram { decls: sdecls, body: Some(_), .. } => {
                    self.register_runtime_decls(fidx, sdecls);
                    self.register_subprog_enums(sdecls);
                }
                Decl::AttributeSpec { attr, targets, expr, .. } => {
                    for &target in targets {
                        self.attr_specs.insert((target, *attr), (fidx, *expr));
                    }
                }
                _ => {}
            }
        }
    }

    fn span_file_line(&self, span: Span) -> (String, u32) {
        match self.db.location(span) {
            Some((path, lc)) => (path.display().to_string(), lc.line),
            None => (String::new(), 0),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn alloc_signal(
        &mut self,
        inst: InstId,
        inst_path: &str,
        sym: Symbol,
        ty: TypeId,
        is_port: bool,
        port_mode: Option<PortMode>,
        init_expr: Option<(usize, ExprId)>,
        span: Span,
    ) -> SigId {
        let local = self.ws.interner.resolve(sym).to_owned();
        let display_name = self.ws.interner.display(sym).to_owned();
        let path = format!("{inst_path}.{local}");
        let width = self.ws.types.static_width(ty);
        let base_ty = self.ws.types.base_of(ty);
        let is_sfixed = matches!(
            self.ws.types.get(base_ty),
            TypeKind::Array { name, .. } if self.ws.interner.resolve(*name) == "sfixed"
        );
        let is_signed =
            base_ty == self.ws.types.base_of(self.ws.builtins.signed) || is_sfixed;
        let is_unsigned = base_ty == self.ws.types.base_of(self.ws.builtins.unsigned);
        let is_boolean = base_ty == self.ws.types.base_of(self.ws.builtins.boolean);
        let is_resolved = self.ws.types.is_resolved(ty);
        let resolution_fn = self.ws.types.resolution_fn(ty);
        let scalar_range = self.ws.types.scalar_range(ty);
        let layout = self.build_layout(ty, 0);
        let mut elem_resolvers = Vec::new();
        if resolution_fn.is_none() {
            collect_elem_resolvers(
                &self.ws.types,
                ty,
                &layout,
                0,
                &mut elem_resolvers,
            );
        }
        let state_bytes = layout.byte_size().max(1);
        let state_offset = self.next_state_offset;
        self.next_state_offset += state_bytes;

        let id = SigId(self.signals.len() as u32);
        self.signals.push(SignalInfo {
            id,
            inst,
            path: path.clone(),
            display_name,
            ty,
            type_name: None,
            is_port,
            port_mode,
            is_signed,
            is_unsigned,
            is_boolean,
            is_resolved,
            resolution_fn,
            elem_resolvers,
            scalar_range,
            width,
            state_offset,
            state_bytes,
            layout,
            init_expr,
            span,
            guarded_kind: None,
            resolver: None,
        });
        self.path_to_sig.insert(path, id);
        self.instances[inst.0 as usize].signals.push(id);
        self.instances[inst.0 as usize].local_signals.insert(sym, id);
        id
    }

    /// User resolution function of a signal subtype indication: an inline `f T`, or a
    /// subtype declared as `subtype S is f T` anywhere in the loaded files. std_logic
    /// `resolved` is excluded (the std_logic hot path resolves it).
    fn user_resolver_of(&self, ind: &SubtypeInd) -> Option<Symbol> {
        fn walk_decls(decls: &[Decl], tm: Symbol, out: &mut Option<Symbol>) {
            for d in decls {
                if out.is_some() {
                    return;
                }
                if let Decl::Subtype { name, ind, .. } = d
                    && *name == tm
                    && let Some(r) = ind.resolution.as_ref().and_then(|r| r.last())
                {
                    *out = Some(*r);
                }
            }
        }
        fn walk_stmts(stmts: &[ConcStmt], tm: Symbol, out: &mut Option<Symbol>) {
            for st in stmts {
                if out.is_some() {
                    return;
                }
                if let ConcStmt::Block { decls, stmts, .. } = st {
                    walk_decls(decls, tm, out);
                    walk_stmts(stmts, tm, out);
                }
            }
        }
        let mut found = ind.resolution.as_ref().and_then(|r| r.last()).copied();
        if found.is_none()
            && let Some(&tm) = ind.type_mark.last()
        {
            for f in &self.ws.files {
                for du in &f.units {
                    match &du.unit {
                        UnitKind::Package(p) => walk_decls(&p.decls, tm, &mut found),
                        UnitKind::PackageBody(p) => walk_decls(&p.decls, tm, &mut found),
                        UnitKind::Entity(en) => walk_decls(&en.decls, tm, &mut found),
                        UnitKind::Arch(a) => {
                            walk_decls(&a.decls, tm, &mut found);
                            walk_stmts(&a.stmts, tm, &mut found);
                        }
                        _ => {}
                    }
                }
            }
        }
        found.filter(|&r| self.ws.interner.resolve(r) != "resolved")
    }

    /// Resolve an array index bound to static left/dir/right.
    ///
    /// `array (row, column)` stores the named range types as `ArrayBound::Dynamic`.
    /// Do not treat `ArrayBound::Unconstrained` (`range <>`) as constrained, and
    /// do not expand predefined `integer`/`natural`/`positive` ranges into a
    /// layout (those would look like a 2^31-element array).
    fn constrained_array_bound(&self, b: &ArrayBound) -> Option<(i64, Dir, i64)> {
        match *b {
            ArrayBound::Constrained { left, dir, right } => Some((left, dir, right)),
            ArrayBound::Dynamic(tid) => match self.ws.types.get(tid) {
                TypeKind::Subtype {
                    range: Some((l, d, r)),
                    ..
                } => Some((*l, *d, *r)),
                TypeKind::Integer { lo, hi } if !is_predefined_integer_span(*lo, *hi) => {
                    if *lo <= *hi {
                        Some((*lo, Dir::To, *hi))
                    } else {
                        Some((*lo, Dir::Downto, *hi))
                    }
                }
                TypeKind::Integer { .. } => None,
                _ => {
                    let (lo, hi) = self.ws.types.scalar_range(tid)?;
                    if is_predefined_integer_span(lo, hi) {
                        return None;
                    }
                    if lo <= hi {
                        Some((lo, Dir::To, hi))
                    } else {
                        Some((lo, Dir::Downto, hi))
                    }
                }
            },
            ArrayBound::Unconstrained(_) => None,
        }
    }

    fn build_layout(&self, ty: TypeId, depth: usize) -> ValueLayout {

        if depth > 16 {
            return ValueLayout::Scalar {
                bytes: 8,
                bits: 32,
                default_val: 0,
            };
        }
        match self.ws.types.get(ty) {
            TypeKind::Subtype {
                base,
                range,
                index_bounds,
                ..
            } => {
                if !index_bounds.is_empty()
                    && index_bounds
                        .iter()
                        .all(|b| matches!(b, ArrayBound::Constrained { .. }))
                    && let Some(elem_ty) = self.ws.types.array_elem(ty)
                {
                    let mut cur = self.build_layout(elem_ty, depth + 1);
                    for b in index_bounds.iter().rev() {
                        if let ArrayBound::Constrained { left, dir, right } = b {
                            let eb = cur.byte_size().max(1);
                            cur = ValueLayout::Array {
                                left: *left,
                                dir: *dir,
                                right: *right,
                                elem_bytes: eb,
                                elem: Box::new(cur),
                            };
                        }
                    }
                    return cur;
                }
                if let Some(fields) = self.ws.types.record_fields(ty) {
                    let mut out = Vec::new();
                    let mut off = 0usize;
                    for &(fsym, fty) in &fields {
                        let fl = self.build_layout(fty, depth + 1);
                        let sz = fl.byte_size().max(1);
                        out.push((self.ws.interner.resolve(fsym).to_owned(), off, fl));
                        off += sz;
                    }
                    return ValueLayout::Record { fields: out };
                }
                let mut inner = self.build_layout(*base, depth + 1);
                if let (
                    Some((l, _, _)),
                    ValueLayout::Scalar {
                        bits: 32,
                        default_val,
                        ..
                    },
                ) = (range, &mut inner)
                {
                    *default_val = *l;
                }
                inner
            }
            TypeKind::Enum { lits, .. } => {
                let is_std_ulogic = matches!(
                    lits.as_slice(),
                    [
                        EnumLit::Char('U'),
                        EnumLit::Char('X'),
                        EnumLit::Char('0'),
                        EnumLit::Char('1'),
                        EnumLit::Char('Z'),
                        EnumLit::Char('W'),
                        EnumLit::Char('L'),
                        EnumLit::Char('H'),
                        EnumLit::Char('-'),
                    ]
                );
                if is_std_ulogic {
                    ValueLayout::Logic9
                } else {
                    let variants = lits
                        .iter()
                        .map(|l| match l {
                            EnumLit::Ident { raw, .. } => raw.clone(),
                            EnumLit::Char(c) => format!("'{c}'"),
                        })
                        .collect();
                    ValueLayout::Enum { variants }
                }
            }
            TypeKind::Integer { lo, .. } => ValueLayout::Scalar {
                bytes: 8,
                bits: 32,
                default_val: *lo,
            },
            TypeKind::UniversalInt => ValueLayout::Scalar {
                bytes: 8,
                bits: 32,
                default_val: 0,
            },
            TypeKind::Real { .. } | TypeKind::UniversalReal => ValueLayout::Scalar {
                bytes: 8,
                bits: 53,
                // `real'left`: the f64 bit pattern of the lowest real.
                default_val: (-f64::MAX).to_bits() as i64,
            },
            TypeKind::Physical { .. } => ValueLayout::Scalar {
                bytes: 8,
                bits: 64,
                default_val: 0,
            },
            TypeKind::Array { elem, dims, .. } => {
                let el = self.build_layout(*elem, depth + 1);
                let eb = el.byte_size().max(1);
                let resolved: Vec<(i64, Dir, i64)> = dims
                    .iter()
                    .filter_map(|d| self.constrained_array_bound(d))
                    .collect();
                if !dims.is_empty() && resolved.len() == dims.len() {
                    let mut cur = el;
                    for &(left, dir, right) in resolved.iter().rev() {
                        let step_bytes = cur.byte_size().max(1);
                        cur = ValueLayout::Array {
                            left,
                            dir,
                            right,
                            elem_bytes: step_bytes,
                            elem: Box::new(cur),
                        };
                    }
                    cur
                } else {
                    ValueLayout::Scalar {
                        bytes: eb,
                        bits: 1,
                        default_val: 0,
                    }
                }
            }
            TypeKind::Record { fields, .. } => {
                let mut out = Vec::new();
                let mut off = 0usize;
                for &(fsym, fty) in fields {
                    let fl = self.build_layout(fty, depth + 1);
                    let sz = fl.byte_size().max(1);
                    out.push((self.ws.interner.resolve(fsym).to_owned(), off, fl));
                    off += sz;
                }
                ValueLayout::Record { fields: out }
            }
            _ => ValueLayout::Scalar {
                bytes: 8,
                bits: 32,
                default_val: 0,
            },
        }
    }

    fn build_vhdl_type_node(
        &self,
        ty: TypeId,
        pkg_origins: &HashMap<TypeId, PkgTypeOrigin>,
        depth: usize,
    ) -> VhdlTypeNode {
        if depth > 16 {
            return VhdlTypeNode::Unsupported;
        }
        let base_ty = self.ws.types.base_of(ty);
        let direct_origin = pkg_origins
            .get(&ty)
            .or_else(|| pkg_origins.get(&base_ty))
            .cloned();

        let classify_vec_kind = |arr_ty: TypeId, elem_node: &VhdlTypeNode| -> Option<LogicVecKind> {
            let b = self.ws.types.base_of(arr_ty);
            match elem_node {
                VhdlTypeNode::Bit => Some(LogicVecKind::BitVector),
                VhdlTypeNode::Logic { .. } => {
                    let is_sfixed = matches!(
                        self.ws.types.get(b),
                        TypeKind::Array { name, .. } if self.ws.interner.resolve(*name) == "sfixed"
                    );
                    if b == self.ws.types.base_of(self.ws.builtins.signed) || is_sfixed {
                        Some(LogicVecKind::Signed)
                    } else if b == self.ws.types.base_of(self.ws.builtins.unsigned) {
                        Some(LogicVecKind::Unsigned)
                    } else if self.ws.types.is_resolved(arr_ty) {
                        Some(LogicVecKind::StdLogicVector)
                    } else {
                        Some(LogicVecKind::StdUlogicVector)
                    }
                }
                _ => None,
            }
        };

        match self.ws.types.get(ty) {
            TypeKind::Subtype {
                base, index_bounds, ..
            } => {
                if !index_bounds.is_empty()
                    && index_bounds
                        .iter()
                        .all(|b| matches!(b, ArrayBound::Constrained { .. }))
                    && let Some(elem_ty) = self.ws.types.array_elem(ty)
                {
                    let elem_node = self.build_vhdl_type_node(elem_ty, pkg_origins, depth + 1);
                    if index_bounds.len() == 1
                        && let ArrayBound::Constrained { left, dir, right } = index_bounds[0]
                        && let Some(vkind) = classify_vec_kind(ty, &elem_node)
                    {
                        return VhdlTypeNode::LogicVec {
                            kind: vkind,
                            left,
                            dir,
                            right,
                            pkg_origin: pkg_origins.get(&base_ty).cloned(),
                        };
                    }
                    let mut cur_layout = self.build_layout(elem_ty, depth + 1);
                    let mut cur_node = elem_node;
                    for (idx_rev, b) in index_bounds.iter().rev().enumerate() {
                        if let ArrayBound::Constrained { left, dir, right } = *b {
                            let eb = cur_layout.byte_size().max(1);
                            cur_layout = ValueLayout::Array {
                                left,
                                dir,
                                right,
                                elem_bytes: eb,
                                elem: Box::new(cur_layout),
                            };
                            let is_outer = idx_rev + 1 == index_bounds.len();
                            cur_node = VhdlTypeNode::Array {
                                left,
                                dir,
                                right,
                                elem_bytes: eb,
                                elem: Box::new(cur_node),
                                pkg_origin: if is_outer {
                                    pkg_origins.get(&ty).cloned()
                                } else {
                                    None
                                },
                            };
                        }
                    }
                    return cur_node;
                }
                if let Some((lo, hi)) = self.ws.types.scalar_range(ty)
                    && matches!(
                        self.ws.types.get(base_ty),
                        TypeKind::Integer { .. } | TypeKind::UniversalInt
                    )
                {
                    return VhdlTypeNode::Integer { lo, hi };
                }
                let inner = self.build_vhdl_type_node(*base, pkg_origins, depth + 1);
                if let Some(orig) = pkg_origins.get(&ty).cloned() {
                    match inner {
                        VhdlTypeNode::Enum { variants, .. } => VhdlTypeNode::Enum {
                            variants,
                            pkg_origin: Some(orig),
                        },
                        VhdlTypeNode::LogicVec {
                            kind,
                            left,
                            dir,
                            right,
                            ..
                        } => VhdlTypeNode::LogicVec {
                            kind,
                            left,
                            dir,
                            right,
                            pkg_origin: Some(orig),
                        },
                        VhdlTypeNode::Array {
                            left,
                            dir,
                            right,
                            elem_bytes,
                            elem,
                            ..
                        } => VhdlTypeNode::Array {
                            left,
                            dir,
                            right,
                            elem_bytes,
                            elem,
                            pkg_origin: Some(orig),
                        },
                        VhdlTypeNode::Record { fields, .. } => VhdlTypeNode::Record {
                            fields,
                            pkg_origin: Some(orig),
                        },
                        other => other,
                    }
                } else {
                    inner
                }
            }
            TypeKind::Enum { lits, .. } => {
                let is_std_ulogic = matches!(
                    lits.as_slice(),
                    [
                        EnumLit::Char('U'),
                        EnumLit::Char('X'),
                        EnumLit::Char('0'),
                        EnumLit::Char('1'),
                        EnumLit::Char('Z'),
                        EnumLit::Char('W'),
                        EnumLit::Char('L'),
                        EnumLit::Char('H'),
                        EnumLit::Char('-'),
                    ]
                );
                if is_std_ulogic {
                    return VhdlTypeNode::Logic {
                        resolved: self.ws.types.is_resolved(ty),
                    };
                }
                if base_ty == self.ws.types.base_of(self.ws.builtins.boolean) {
                    return VhdlTypeNode::Boolean;
                }
                let is_bit = matches!(
                    lits.as_slice(),
                    [EnumLit::Char('0'), EnumLit::Char('1')]
                );
                if is_bit {
                    return VhdlTypeNode::Bit;
                }
                let variants = lits
                    .iter()
                    .map(|l| match l {
                        EnumLit::Ident { raw, .. } => raw.clone(),
                        EnumLit::Char(c) => format!("'{c}'"),
                    })
                    .collect();
                VhdlTypeNode::Enum {
                    variants,
                    pkg_origin: direct_origin,
                }
            }
            TypeKind::Integer { lo, hi } => {
                let (rlo, rhi) = self.ws.types.scalar_range(ty).unwrap_or((*lo, *hi));
                VhdlTypeNode::Integer { lo: rlo, hi: rhi }
            }
            TypeKind::UniversalInt => VhdlTypeNode::Integer {
                lo: i32::MIN as i64,
                hi: i32::MAX as i64,
            },
            TypeKind::Array { elem, dims, .. } => {
                if dims.is_empty()
                    || !dims
                        .iter()
                        .all(|d| matches!(d, ArrayBound::Constrained { .. }))
                {
                    return VhdlTypeNode::Unsupported;
                }
                let elem_node = self.build_vhdl_type_node(*elem, pkg_origins, depth + 1);
                if dims.len() == 1
                    && let ArrayBound::Constrained { left, dir, right } = dims[0]
                    && let Some(vkind) = classify_vec_kind(ty, &elem_node)
                {
                    return VhdlTypeNode::LogicVec {
                        kind: vkind,
                        left,
                        dir,
                        right,
                        pkg_origin: direct_origin,
                    };
                }
                let mut cur_layout = self.build_layout(*elem, depth + 1);
                let mut cur_node = elem_node;
                for (idx_rev, d) in dims.iter().rev().enumerate() {
                    if let ArrayBound::Constrained { left, dir, right } = *d {
                        let step_bytes = cur_layout.byte_size().max(1);
                        cur_layout = ValueLayout::Array {
                            left,
                            dir,
                            right,
                            elem_bytes: step_bytes,
                            elem: Box::new(cur_layout),
                        };
                        let is_outer = idx_rev + 1 == dims.len();
                        cur_node = VhdlTypeNode::Array {
                            left,
                            dir,
                            right,
                            elem_bytes: step_bytes,
                            elem: Box::new(cur_node),
                            pkg_origin: if is_outer {
                                direct_origin.clone()
                            } else {
                                None
                            },
                        };
                    }
                }
                cur_node
            }
            TypeKind::Record { fields, .. } => {
                let mut out = Vec::with_capacity(fields.len());
                let mut off = 0usize;
                for &(fsym, fty) in fields {
                    let fl = self.build_layout(fty, depth + 1);
                    let fn_node = self.build_vhdl_type_node(fty, pkg_origins, depth + 1);
                    let sz = fl.byte_size().max(1);
                    out.push((self.ws.interner.resolve(fsym).to_owned(), off, fn_node));
                    off += sz;
                }
                VhdlTypeNode::Record {
                    fields: out,
                    pkg_origin: direct_origin,
                }
            }
            _ => VhdlTypeNode::Unsupported,
        }
    }
}

fn build_pkg_type_origins(ws: &SemaWorkspace) -> HashMap<TypeId, PkgTypeOrigin> {
    let mut entries: Vec<(String, String, String, TypeId)> = Vec::new();
    for (&(lib_sym, pkg_sym), scope) in &ws.packages {
        if lib_sym == ws.std_lib || lib_sym == ws.ieee_lib {
            continue;
        }
        let lib = ws.interner.resolve(lib_sym).to_owned();
        let pkg = ws.interner.resolve(pkg_sym).to_owned();
        for (&ty_sym, &tid) in &scope.types {
            let tname = ws.interner.resolve(ty_sym).to_owned();
            entries.push((lib.clone(), pkg.clone(), tname, tid));
        }
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));
    let mut map = HashMap::default();
    for (lib, pkg, tname, tid) in entries {
        map.entry(tid).or_insert((lib, pkg, tname));
    }
    map
}


fn format_vhdl_hier_name(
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

impl<'a> Elaborator<'a> {

    /// Evaluate `'path_name` / `'instance_name` / `'simple_name` as a constant,
    /// including the instance label of a child being elaborated (`u1'path_name`
    /// in `generic map (g => u1'path_name)`).
    fn eval_hier_attr_const(
        &self,
        hir: &FileHir,
        expr: ExprId,
        parent_id: InstId,
        pending_label: &str,
    ) -> Option<ConstVal> {
        let Expr::Attr {
            prefix,
            attr,
            arg: None,
        } = hir.expr(expr).kind
        else {
            return None;
        };
        let aname = self.ws.interner.resolve(attr);
        if !matches!(aname, "path_name" | "instance_name" | "simple_name") {
            return None;
        }
        let mut prefix = prefix;
        while let Expr::Paren(inner) = &hir.expr(prefix).kind {
            prefix = *inner;
        }
        let sym = match hir.expr(prefix).kind {
            Expr::Name(s) => s,
            Expr::Selected { field: s, .. } => s,
            _ => return None,
        };
        let simple = self.ws.interner.resolve(sym).to_ascii_lowercase();
        if aname == "simple_name" {
            return Some(ConstVal::Str(simple));
        }
        let instance = aname == "instance_name";
        let parent = &self.instances[parent_id.0 as usize];
        let ent = parent.entity_name.to_ascii_lowercase();
        let arch = parent.arch_name.as_deref().map(|a| a.to_ascii_lowercase());
        let pending = pending_label.to_ascii_lowercase();
        let parts: &[&str] = if simple == ent {
            &[&ent]
        } else if simple == pending {
            &[&ent, &pending]
        } else {
            return None;
        };
        Some(ConstVal::Str(format_vhdl_hier_name(
            parts,
            instance,
            Some(0),
            arch.as_deref(),
        )))
    }

    /// If `act` names a signal in `parent_id`, return `(signal_name, optional static init)`.
    fn signal_generic_actual(
        &self,
        hir: &FileHir,
        act: ExprId,
        parent_id: InstId,
        cenv: &ConstEnv,
    ) -> Option<(String, Option<ConstVal>)> {
        let mut act = act;
        while let Expr::Paren(inner) = &hir.expr(act).kind {
            act = *inner;
        }
        let sym = match hir.expr(act).kind {
            Expr::Name(s) => s,
            Expr::Selected { field: s, .. } => s,
            _ => return None,
        };
        let sid = self.resolve_inst_sig(parent_id, sym)?;
        let name = self.ws.interner.resolve(sym).to_owned();
        let val = if let Some((fidx, init_e)) = self.signals[sid.0 as usize].init_expr {
            let funcs = self.ws.collect_all_const_funcs();
            eval_const_expr(
                &self.ws.files[fidx],
                init_e,
                cenv,
                &self.ws.types,
                &self.ws.interner,
                &funcs,
                0,
            )
        } else {
            Some(ConstVal::Int(0))
        };
        Some((name, val))
    }

    #[allow(clippy::too_many_arguments)]

    /// Allocate package-level signals onto `inst_id` (the top instance) and
    /// record them in `pkg_signals` so later `resolve_inst_sig` and port maps
    /// can find them. Elab-only; no per-cycle cost.
    fn alloc_package_signals(&mut self, inst_id: InstId) {
        struct PkgSigDecl {
            fidx: usize,
            pkg_name: Symbol,
            nsym: Symbol,
            subtype: SubtypeInd,
            init_expr: Option<(usize, ExprId)>,
            span: Span,
        }
        let pkg_sig_decls: Vec<PkgSigDecl> = {
            let mut list = Vec::new();
            for (fidx, fhir) in self.ws.files.iter().enumerate() {
                for du in &fhir.units {
                    if let UnitKind::Package(p) = &du.unit {
                        // Uninstantiated generic packages do not have elaborated
                        // signals; instances get their own (inst_pkg_signals).
                        // Allocating `sigpack.s` here would also clobber the
                        // top instance's local name `s`.
                        if !p.generics.is_empty() {
                            continue;
                        }
                        for d in &p.decls {
                            if let Decl::Signal {
                                names,
                                subtype,
                                init,
                                span,
                                ..
                            } = d
                            {
                                for &nsym in names {
                                    list.push(PkgSigDecl {
                                        fidx,
                                        pkg_name: p.name,
                                        nsym,
                                        subtype: subtype.clone(),
                                        init_expr: init.map(|e| (fidx, e)),
                                        span: *span,
                                    });
                                }
                            }
                        }
                    }
                }
            }
            list
        };
        let std_logic_ty = self.ws.builtins.std_logic;
        for PkgSigDecl {
            fidx,
            pkg_name,
            nsym,
            subtype,
            init_expr,
            span,
        } in pkg_sig_decls
        {
            if self.pkg_signals.contains_key(&nsym) {
                continue;
            }
            let cur_lib = self.ws.file_libs[fidx];
            let resolved_ty = self
                .ws
                .packages
                .get(&(cur_lib, pkg_name))
                .and_then(|pkg| pkg.objects.get(&nsym).copied())
                .or_else(|| {
                    let fhir = self.ws.files[fidx].clone();
                    let clause = fhir
                        .units
                        .iter()
                        .find_map(|du| match &du.unit {
                            UnitKind::Package(p) if p.name == pkg_name => Some(du.context.clone()),
                            _ => None,
                        })
                        .unwrap_or_default();
                    let (scopes, mut cenv) = self.ws.build_context_scope(cur_lib, &clause);
                    if let Some(pc) = self.ws.package_consts.get(&(cur_lib, pkg_name)) {
                        for (&k, v) in &pc.values {
                            cenv.insert(k, v.clone());
                        }
                    }
                    let funcs = std::collections::HashMap::new();
                    Some(
                        self.ws
                            .resolve_subtype_ind(&fhir, &subtype, &scopes, &cenv, &funcs),
                    )
                })
                .filter(|&t| t != self.ws.builtins.error)
                .unwrap_or(std_logic_ty);
            let sid = self.alloc_signal(
                inst_id,
                ".pkg",
                nsym,
                resolved_ty,
                false,
                None,
                init_expr,
                span,
            );
            self.pkg_signals.insert(nsym, sid);
        }
    }

    fn elab_entity_inst(
        &mut self,
        parent: Option<InstId>,
        inst_path: &str,
        entity_ref: UnitRef,
        arch_override: Option<&str>,
        generic_overrides: &HashMap<String, ConstVal>,
        type_overrides: &HashMap<String, TypeId>,
        pkg_overrides: &HashMap<Symbol, PackageScope>,
        depth: usize,
    ) -> InstId {
        let lib = self.ws.file_libs[entity_ref.file_idx];
        let e_fhir = self.ws.files[entity_ref.file_idx].clone();
        let e_du = e_fhir.units[entity_ref.unit_idx].clone();
        let UnitKind::Entity(entity) = e_du.unit else {
            unreachable!("UnitRef must point to entity");
        };

        let entity_name = self.ws.interner.resolve(entity.name).to_owned();
        let (mut scopes, mut cenv) = self.ws.build_context_scope(lib, &e_du.context);

        // Bind entity generics: start from defaults, then apply parent overrides (constants + VHDL-2008 generic types!)
        self.ws
            .register_interfaces(&e_fhir, &entity.generics, &mut scopes, &mut cenv, true);
        // Package formal `p` was bound to the *uninstantiated* package during
        // `register_interfaces`. Replace it with the actual instance's scope so
        // port subtypes like `p.t` see the instantiated generic type (real vs
        // integer), not the unbound `GenericType`.
        for (&fsym, ps) in pkg_overrides {
            scopes.named_packages.insert(fsym, ps.clone());
        }
        let mut resolved_generics = HashMap::default();
        for g in &entity.generics {
            for &gsym in &g.names {
                let gname = self.ws.interner.resolve(gsym).to_owned();
                if matches!(g.iface_kind, forkline_hir::InterfaceKind::Type) {
                    if let Some(&ty_ov) = type_overrides.get(&gname) {
                        scopes.current_mut().types.insert(gsym, ty_ov);
                    }
                    continue;
                }
                if let Some(ov) = generic_overrides.get(&gname) {
                    let ov = if let Some(ty) = scopes.lookup_object(gsym) {
                        fold_record_const(&self.ws.types, ty, ov.clone())
                    } else {
                        ov.clone()
                    };
                    if let ConstVal::Array { left, dir, right, .. } = &ov {
                        cenv.array_bounds.insert(gsym, (*left, *dir, *right));
                    }
                    cenv.insert(gsym, ov.clone());
                    resolved_generics.insert(gname, ov);
                } else if let Some(val) = cenv.get(gsym).cloned() {
                    let val = if let Some(ty) = scopes.lookup_object(gsym) {
                        fold_record_const(&self.ws.types, ty, val)
                    } else {
                        val
                    };
                    if let ConstVal::Array { left, dir, right, .. } = &val {
                        cenv.array_bounds.insert(gsym, (*left, *dir, *right));
                    }
                    cenv.insert(gsym, val.clone());
                    resolved_generics.insert(gname, val);
                }
            }
        }

        // Unmapped generic defaults that depend on earlier generics (e.g. `DIM : positive := 2**POW`
        // after `generic map (POW => 1)`) were evaluated before the overrides were bound and missed
        // the cenv. Re-evaluate them now, in declaration order, with the resolved values.
        let funcs = self.ws.collect_all_const_funcs();
        for g in &entity.generics {
            if !matches!(g.iface_kind, forkline_hir::InterfaceKind::Object) {
                continue;
            }
            let Some(def_e) = g.default else {
                continue;
            };
            for &gsym in &g.names {
                let gname = self.ws.interner.resolve(gsym).to_owned();
                if resolved_generics.contains_key(&gname) {
                    continue;
                }
                if let Some(val) = eval_const_expr(
                    &e_fhir,
                    def_e,
                    &cenv,
                    &self.ws.types,
                    &self.ws.interner,
                    &funcs,
                    0,
                ) {
                    let val = if let Some(ty) = scopes.lookup_object(gsym) {
                        fold_record_const(&self.ws.types, ty, val)
                    } else {
                        val
                    };
                    if let ConstVal::Array { left, dir, right, .. } = &val {
                        cenv.array_bounds.insert(gsym, (*left, *dir, *right));
                    }
                    cenv.insert(gsym, val.clone());
                    resolved_generics.insert(gname, val);
                }
            }
        }

        // Re-evaluate port subtypes with the resolved generic values!
        self.ws
            .register_interfaces(&e_fhir, &entity.ports, &mut scopes, &mut cenv, false);

        // Find matching architecture
        let arch_match = self.ws.lookup_archs(lib, entity.name).and_then(|archs| {
            if let Some(ao) = arch_override {
                let ao_low = ao.to_ascii_lowercase();
                archs
                    .iter()
                    .find(|(an, _)| self.ws.interner.resolve(*an) == ao_low)
                    .copied()
            } else {
                archs.last().copied()
            }
        });
        let arch_name = arch_match.map(|(an, _)| self.ws.interner.resolve(an).to_owned());

        let inst_id = InstId(self.instances.len() as u32);
        self.instances.push(Instance {
            id: inst_id,
            parent,
            path: inst_path.to_owned(),
            entity_name: entity_name.clone(),
            arch_name,
            is_generate_scope: false,
            generics: resolved_generics,
            ports: Vec::new(),
            signals: Vec::new(),
            local_signals: HashMap::default(),
            local_consts: cenv.visible_owned().into_iter().collect(),
            local_const_exprs: HashMap::default(),
            local_enums: HashMap::default(),
            local_funcs: HashMap::default(),
            children: Vec::new(),
            span: entity.span,
        });
        self.path_to_inst.insert(inst_path.to_owned(), inst_id);
        if let Some(pid) = parent {
            self.instances[pid.0 as usize].children.push(inst_id);
        }
        // Package signals must exist before child port maps and concurrent
        // assignments are wired. The late pass after elab_entity_inst used to
        // allocate them too late, so package-signal actuals were dropped.
        if parent.is_none() {
            self.alloc_package_signals(inst_id);
        }

        // Allocate port signals
        let port_hints = std::mem::take(&mut self.pending_port_hints);
        for p in &entity.ports {
            let mode = p.mode.unwrap_or(PortMode::In);
            let (_, line) = self.span_file_line(p.span);
            let init_expr = p.default.map(|e| (entity_ref.file_idx, e));
            for &psym in &p.names {
                let mut ty = scopes
                    .lookup_object(psym)
                    .unwrap_or(self.ws.builtins.std_logic);
                if p.subtype.index_constraints.is_empty()
                    && let Some(&hint) = port_hints.get(&psym)
                    && match self.build_layout(ty, 0) {
                        ValueLayout::Array { left, dir, right, .. } => match dir {
                            Dir::To => right < left,
                            Dir::Downto => left < right,
                        },
                        _ => true,
                    }
                {
                    ty = hint;
                }
                self.rebind_port_object_type(&mut scopes, &mut cenv, psym, ty);
                let sig_id = self.alloc_signal(
                    inst_id,
                    inst_path,
                    psym,
                    ty,
                    true,
                    Some(mode),
                    init_expr,
                    p.span,
                );
                let width = self.signals[sig_id.0 as usize].width;
                let pname = self.ws.interner.resolve(psym).to_owned();
                self.instances[inst_id.0 as usize].ports.push(PortInfo {
                    name: pname,
                    mode,
                    width,
                    ty,
                    sig_id,
                    line,
                });
            }
        }

        // Entity declarations
        self.ws.register_decls(&e_fhir, &entity.decls, &mut scopes, &mut cenv);
        self.register_runtime_decls(entity_ref.file_idx, &entity.decls);
        self.alloc_decl_signals(inst_id, inst_path, entity_ref.file_idx, &entity.decls, &scopes, &cenv);

        // Elaborate architecture body if present and within recursion bound
        if depth < self.max_depth
            && let Some((_, arch_ref)) = arch_match {
                let a_lib = self.ws.file_libs[arch_ref.file_idx];
                let a_fhir = self.ws.files[arch_ref.file_idx].clone();
                let a_du = a_fhir.units[arch_ref.unit_idx].clone();
                if let UnitKind::Arch(arch) = a_du.unit {
                    let (a_scopes, a_cenv) = self.ws.build_context_scope(a_lib, &a_du.context);
                    for s in a_scopes.scopes {
                        scopes.push_scope(s);
                    }
                    cenv.import_from(&a_cenv);
                    scopes.push_scope(Default::default());
                    self.ws
                        .register_decls(&a_fhir, &arch.decls, &mut scopes, &mut cenv);
                    self.instances[inst_id.0 as usize].local_consts = cenv.visible_owned().into_iter().collect();
                    self.register_runtime_decls(arch_ref.file_idx, &arch.decls);
                    self.alloc_decl_signals(inst_id, inst_path, arch_ref.file_idx, &arch.decls, &scopes, &cenv);
                    // IEEE 1076-2008 §7.3.2 / §3.4.1: architecture configuration specifications
                    // (`for T1 : model1 use entity work.model(model)`) bind a component
                    // instantiation to a design entity. Apply for this architecture only.
                    let saved_bindings =
                        insert_comp_config_bindings(&arch.config_specs, &mut self.config_bindings, arch_ref.file_idx);
                    // File-level `use work.p1.all` is recorded on the architecture file;
                    // copy it onto the instance so `resolve_signal` can find imported
                    // package-instance signals without a file index.
                    if arch_ref.file_idx < self.file_imported_pkgs.len() {
                        let imported = self.file_imported_pkgs[arch_ref.file_idx].clone();
                        let dest = self.inst_imported_pkgs.entry(inst_id).or_default();
                        for p in imported {
                            if !dest.contains(&p) {
                                dest.push(p);
                            }
                        }
                    }
                    let saved_base = std::mem::replace(&mut self.arch_base_depth, depth);
                    self.elab_conc_stmts(
                        inst_id,
                        inst_path,
                        &entity_name,
                        arch_ref.file_idx,
                        &a_fhir,
                        &arch.stmts,
                        &mut scopes,
                        &mut cenv,
                        depth,
                    );
                    restore_comp_config_bindings(&mut self.config_bindings, saved_bindings);
                    self.arch_base_depth = saved_base;
                    // Lower embedded `-- psl` assertions & covers for this architecture
                    if !arch.psl_stmts.is_empty() {
                        let mut default_clk: Option<(SigId, bool)> = None;
                        for (pi, dir) in arch.psl_stmts.iter().enumerate() {
                            match dir {
                                PslDirective::DefaultClock {
                                    clk_expr, rising, ..
                                } => {
                                    if let Some(csid) =
                                        self.resolve_expr_sig(inst_id, &a_fhir, *clk_expr)
                                    {
                                        default_clk = Some((csid, *rising));
                                    }
                                }
                                PslDirective::AssertAlways {
                                    label,
                                    antecedent,
                                    consequent,
                                    next_cycle,
                                    span,
                                } => {
                                    if let Some((clk_sig, rising)) = default_clk {
                                        let lbl = label
                                            .clone()
                                            .unwrap_or_else(|| format!("psl_{pi}"));
                                        self.psl_asserts.push(ElabPslAssert {
                                            inst: inst_id,
                                            file_idx: arch_ref.file_idx,
                                            label: format!("{inst_path}.{lbl}"),
                                            clk_sig,
                                            rising,
                                            kind: ElabPslKind::Always {
                                                antecedent: *antecedent,
                                                consequent: *consequent,
                                                next_cycle: *next_cycle,
                                            },
                                            span: *span,
                                        });
                                    }
                                }
                                PslDirective::AssertNever { label, expr, span } => {
                                    if let Some((clk_sig, rising)) = default_clk {
                                        let lbl = label
                                            .clone()
                                            .unwrap_or_else(|| format!("psl_{pi}"));
                                        self.psl_asserts.push(ElabPslAssert {
                                            inst: inst_id,
                                            file_idx: arch_ref.file_idx,
                                            label: format!("{inst_path}.{lbl}"),
                                            clk_sig,
                                            rising,
                                            kind: ElabPslKind::Never { expr: *expr },
                                            span: *span,
                                        });
                                    }
                                }
                                PslDirective::Cover { label, expr, span } => {
                                    if let Some((clk_sig, rising)) = default_clk {
                                        let lbl = label
                                            .clone()
                                            .unwrap_or_else(|| format!("psl_cov_{pi}"));
                                        self.psl_asserts.push(ElabPslAssert {
                                            inst: inst_id,
                                            file_idx: arch_ref.file_idx,
                                            label: format!("{inst_path}.{lbl}"),
                                            clk_sig,
                                            rising,
                                            kind: ElabPslKind::Cover { expr: *expr },
                                            span: *span,
                                        });
                                    }
                                }
                            }
                        }
                    }
                    self.extract_fsms(inst_id, &entity_name);
                }
            }

        inst_id
    }

    fn alloc_decl_signals(
        &mut self,
        inst_id: InstId,
        inst_path: &str,
        file_idx: usize,
        decls: &[Decl],
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) {
        // Persist resolved constants in this instance for simulation
        for (k, v) in cenv.visible_owned() {
            self.instances[inst_id.0 as usize]
                .local_consts
                .insert(k, v);
        }
        // Persist visible enum literals & user-defined subprograms
        for d in decls {
            match d {
                Decl::Signal {
                    names,
                    subtype,
                    init,
                    kind,
                    span,
                    ..
                } => {
                    let init_expr = init.map(|e| (file_idx, e));
                    let resolver = self.user_resolver_of(subtype);
                    let type_name = subtype
                        .type_mark
                        .last()
                        .map(|&s| self.ws.interner.resolve(s).to_owned());
                    for &nsym in names {
                        let ty = scopes
                            .lookup_object(nsym)
                            .unwrap_or(self.ws.builtins.std_logic);
                        let sid = self.alloc_signal(
                            inst_id, inst_path, nsym, ty, false, None, init_expr, *span,
                        );
                        let info = &mut self.signals[sid.0 as usize];
                        info.guarded_kind = *kind;
                        info.type_name = type_name.clone();
                        // Scalar user-resolved signals only; composite resolution keeps
                        // the existing per-element std_logic path.
                        if matches!(info.layout, ValueLayout::Enum { .. } | ValueLayout::Scalar { .. }) {
                            info.resolver = resolver;
                        }
                    }
                }
                Decl::Constant {
                    names,
                    subtype,
                    init: Some(init_e),
                    ..
                } => {
                    let tsym = subtype.type_mark.last().copied();
                    let first_range = subtype
                        .index_constraints
                        .first()
                        .and_then(|v| v.first())
                        .cloned();
                    for &csym in names {
                        self.instances[inst_id.0 as usize]
                            .local_const_exprs
                            .insert(csym, (file_idx, *init_e, tsym, first_range.clone()));
                    }
                    // A record subtype's element constraints are checked when the
                    // constant is materialized (`value length N does not match target
                    // length M`). Unused architecture constants are not otherwise
                    // evaluated; queue them on the shared-decl init list.
                    let constrained_record = tsym.is_some_and(|ts| {
                        self.constrained_record_subtypes.contains(&ts)
                    });
                    if constrained_record {
                        self.shared_var_decls.push((inst_id, file_idx, d.clone()));
                    }
                }
                Decl::Type {
                    name,
                    def: Some(TypeDef::Access(_)),
                    ..
                } => {
                    self.access_types.insert(*name);
                }
                Decl::Type {
                    name,
                    def: Some(TypeDef::Record(fields)),
                    ..
                } => {
                    self.record_types.insert(*name);
                    let mut flist = Vec::new();
                    let mut fsubs = Vec::new();
                    for f in fields {
                        let ftm = f.subtype.type_mark.last().copied();
                        for &fnm in &f.names {
                            flist.push((fnm, ftm));
                            fsubs.push((fnm, file_idx, f.subtype.clone()));
                        }
                    }
                    self.record_type_fields.insert(*name, flist);
                    self.record_field_subtypes.insert(*name, fsubs);
                }
                Decl::Variable { shared: true, .. } | Decl::File { .. } => {
                    self.shared_var_decls
                        .push((inst_id, file_idx, d.clone()));
                }
                Decl::Type {
                        name,
                        def: Some(TypeDef::Range(r)),
                        ..
                    } => {
                        if !matches!(r, RangeHir::Unconstrained { .. }) {
                            self.scalar_type_ranges.insert(*name, (file_idx, r.clone()));
                        }
                    }
                    Decl::Type {
                        name,
                        def: Some(TypeDef::Physical { range, .. }),
                        ..
                    } => {
                        if !matches!(range, RangeHir::Unconstrained { .. }) {
                            self.scalar_type_ranges.insert(*name, (file_idx, range.clone()));
                        }
                    }
                Decl::Type {
                    name,
                    def: Some(TypeDef::Array { indices, elem }),
                    ..
                } => {
                    self.array_elem_subtypes
                        .insert(*name, (file_idx, elem.clone()));
                    if let Some(first) = indices.first() {
                        if let RangeHir::Unconstrained { type_mark, .. } = first {
                            if let Some(&itsym) = type_mark.last() {
                                self.array_index_types.insert(*name, itsym);
                            }
                        } else {
                            self.array_type_bounds
                                .insert(*name, (file_idx, first.clone()));
                        }
                    }
                    if let Some(r2) = indices.get(1)
                        && !matches!(r2, RangeHir::Unconstrained { .. })
                    {
                        self.array_type_dim2.insert(*name, (file_idx, r2.clone()));
                    }
                    self.array_ndims.insert(*name, indices.len() as u8);
                    if indices.len() == 1
                        && let Some(&esym) = elem.type_mark.last()
                        && matches!(
                            self.ws.interner.resolve(esym),
                            "std_logic" | "std_ulogic" | "bit"
                        )
                    {
                        self.vector_subtypes.insert(*name, false);
                    }
                    if let Some(&esym) = elem.type_mark.last() {
                        let en = self.ws.interner.resolve(esym);
                        if matches!(
                            en,
                            "std_logic_vector"
                                | "std_ulogic_vector"
                                | "bit_vector"
                                | "unsigned"
                                | "signed"
                        )
                            && let Some(er) = elem
                                .index_constraints
                                .first()
                                .and_then(|v| v.first())
                                .or(elem.range.as_ref())
                            && !matches!(er, RangeHir::Unconstrained { .. })
                        {
                            self.array_elem_vec
                                .insert(*name, (file_idx, er.clone(), en == "signed"));
                        }
                    }
                }
                Decl::Subtype { name, ind, .. } => {
                    let inherited_enum = ind.type_mark.last().is_some_and(|&bs| {
                        inherit_enum_type_variants(
                            &mut self.enum_type_variants,
                            &self.pkg_aliases,
                            *name,
                            bs,
                        )
                    });
                    let is_scalar_base = ind.type_mark.last().is_some_and(|&bs| {
                        matches!(
                            self.ws.interner.resolve(bs),
                            "integer" | "natural" | "positive" | "real" | "time" | "character"
                        ) || self.scalar_type_ranges.contains_key(&bs)
                    });
                    if is_scalar_base || inherited_enum {
                        if let Some(r) = ind.range.as_ref()
                            && !matches!(r, RangeHir::Unconstrained { .. })
                        {
                            self.scalar_type_ranges.insert(*name, (file_idx, r.clone()));
                        }
                    } else if let Some(r) = ind
                        .index_constraints
                        .first()
                        .and_then(|v| v.first())
                        .or(ind.range.as_ref())
                        && !matches!(r, RangeHir::Unconstrained { .. }) {
                            self.array_type_bounds.insert(*name, (file_idx, r.clone()));
                        }
                    if let Some(&base_sym) = ind.type_mark.last() {
                        let bn = self.ws.interner.resolve(base_sym);
                        if matches!(
                            bn,
                            "std_logic_vector"
                                | "std_ulogic_vector"
                                | "bit_vector"
                                | "unsigned"
                                | "unresolved_unsigned"
                                | "signed"
                                | "unresolved_signed"
                                | "ufixed"
                                | "unresolved_ufixed"
                                | "sfixed"
                                | "unresolved_sfixed"
                                | "float"
                                | "unresolved_float"
                        ) {
                            let is_signed = matches!(
                                bn,
                                "signed"
                                    | "unresolved_signed"
                                    | "sfixed"
                                    | "unresolved_sfixed"
                            );
                            self.vector_subtypes.insert(*name, is_signed);
                        } else if let Some(&is_s) = self.vector_subtypes.get(&base_sym) {
                            self.vector_subtypes.insert(*name, is_s);
                        }
                        if let Some(fsubs) = self.record_field_subtypes.get(&base_sym).cloned() {
                            let fsubs =
                                apply_record_field_constraints(fsubs, &ind.record_constraints);
                            if fsubs.iter().any(|(_, _, sub)| {
                                !sub.index_constraints.is_empty() || sub.range.is_some()
                            }) {
                                self.constrained_record_subtypes.insert(*name);
                            }
                            self.record_field_subtypes.insert(*name, fsubs);
                        }
                    }
                }
                Decl::Type {
                    name,
                    def: Some(TypeDef::Enum(lits)),
                    ..
                } => {
                    let mut variants = Vec::with_capacity(lits.len());
                    for (idx, l) in lits.iter().enumerate() {
                        match l {
                            EnumLit::Ident { sym, raw } => {
                                variants.push(raw.clone());
                                self.instances[inst_id.0 as usize]
                                    .local_enums
                                    .insert(*sym, (idx, raw.clone()));
                            }
                            EnumLit::Char(ch) => variants.push(format!("'{ch}'")),
                        }
                    }
                    self.enum_type_variants.insert(*name, variants);
                }
                Decl::Use(items) => {
                    for u in items {
                        let pkg_opt = if u.path.len() == 1 {
                            Some(u.path[0])
                        } else if u.path.len() >= 2 {
                            Some(u.path[1])
                        } else {
                            None
                        };
                        if let Some(psym) = pkg_opt {
                            let list = self.inst_imported_pkgs.entry(inst_id).or_default();
                            if !list.contains(&psym) {
                                list.push(psym);
                            }
                        }
                    }
                }
                Decl::Subprogram {
                    name,
                    body: Some(_),
                    ..
                } => {
                    self.instances[inst_id.0 as usize]
                        .local_funcs
                        .entry(*name)
                        .or_default()
                        .push((file_idx, d.clone()));
                }
                Decl::SubprogInst {
                    kind,
                    name,
                    uninst,
                    generic_map,
                    ..
                } => {
                    if let Some(&src_sym) = uninst.last() {
                        let candidate = self.instances[inst_id.0 as usize]
                            .local_funcs
                            .get(&src_sym)
                            .and_then(|v| {
                                v.iter()
                                    .find(|(_, fd)| {
                                        matches!(
                                            fd,
                                            Decl::Subprogram {
                                                kind: k,
                                                generics: g,
                                                ..
                                            } if k == kind && !g.is_empty()
                                        )
                                    })
                                    .cloned()
                            })
                            .or_else(|| {
                                self.pkg_subprograms.get(&src_sym).and_then(|v| {
                                    v.iter()
                                        .find(|(_, fd)| matches!(fd, Decl::Subprogram { kind: k, .. } if k == kind))
                                        .cloned()
                                })
                            });
                        if let Some((src_fidx, mut decl_clone)) = candidate {
                            let (bound_consts, subprog_aliases) = self.instantiate_subprog_decl(
                                file_idx,
                                cenv,
                                *name,
                                src_sym,
                                generic_map,
                                &mut decl_clone,
                            );
                            let overloads_vec = self.instances[inst_id.0 as usize]
                                .local_funcs
                                .entry(*name)
                                .or_default();
                            let ov_idx = overloads_vec.len();
                            overloads_vec.push((src_fidx, decl_clone));
                            if !bound_consts.is_empty() {
                                self.func_generic_consts
                                    .insert((inst_id, *name, ov_idx), bound_consts);
                            }
                            if !subprog_aliases.is_empty() {
                                self.func_subprog_aliases
                                    .insert((Some(inst_id), *name, ov_idx), subprog_aliases);
                            }
                        }
                    }
                }
                Decl::PackageInst(pi) => {
                    {
                        // Instance-scoped generics: evaluate the generic map in THIS instance's
                        // environment so same-named package instances in other scopes stay separate.
                        let lib = self.ws.file_libs[file_idx];
                        let hir_f = self.ws.files[file_idx].clone();
                        let (_pscope, mut pcenv) =
                            self.ws.instantiate_package_hir(lib, pi, &hir_f, scopes, cenv);
                        pcenv
                            .values
                            .retain(|k, _| !self.ws.interner.resolve(*k).contains('.'));
                        self.inst_pkg_consts.insert(
                            (inst_id, pi.name),
                            pcenv.values.iter().map(|(&k, v)| (k, v.clone())).collect(),
                        );
                        self.alloc_pkg_inst_signals(
                            Some(inst_id),
                            inst_id,
                            inst_path,
                            file_idx,
                            pi,
                            scopes,
                            cenv,
                        );
                        self.record_pkg_inst_shared_vars(Some(inst_id), file_idx, pi, scopes);
                    }
                    if let Some(&uninst) = pi.uninst_pkg.last() {
                        self.pkg_inst_map.insert(pi.name, uninst);
                        let pkg_args = collect_pkg_inst_pkg_args(self.ws, file_idx, pi);
                        if !pkg_args.is_empty() {
                            self.pkg_inst_pkg_args.insert(pi.name, pkg_args);
                        }
                        let sub_args = collect_pkg_inst_subprog_args(self.ws, file_idx, pi);
                        if !sub_args.is_empty() {
                            self.pkg_inst_subprog_args.insert(pi.name, sub_args);
                        }
                    }
                }
                Decl::Alias {
                    name,
                    subtype,
                    target,
                    signature,
                    ..
                } => {
                    self.aliases.insert(
                        (inst_id, *name),
                        (file_idx, *target, subtype.clone(), signature.clone()),
                    );
                }
                _ => {}
            }
        }
    }

    fn call_expr_component_target(
        &self,
        hir: &FileHir,
        scopes: &ScopeStack,
        expr: ExprId,
    ) -> Option<Vec<Symbol>> {
        let path = hir.as_selected_name(expr)?;
        let cname = *path.last()?;
        if scopes.lookup_component(cname).is_some() {
            return Some(path);
        }
        if path.len() >= 2 {
            let pkg = path[path.len() - 2];
            if let Some(ps) = scopes.named_packages.get(&pkg)
                && ps.components.contains_key(&cname)
            {
                return Some(path);
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn elab_conc_stmts(
        &mut self,
        inst_id: InstId,
        inst_path: &str,
        entity_name: &str,
        file_idx: usize,
        hir: &FileHir,
        stmts: &[ConcStmt],
        scopes: &mut ScopeStack,
        cenv: &mut ConstEnv,
        depth: usize,
    ) {
        if depth > MAX_ELAB_AST_DEPTH {
            return;
        }
        if depth.saturating_sub(self.arch_base_depth) > MAX_CONC_NESTING {
            if !self.nesting_reported {
                self.nesting_reported = true;
                self.diags.error(
                    "E_ELAB_NESTING",
                    Span::DUMMY,
                    format!(
                        "block/generate statements nested deeper than {MAX_CONC_NESTING} levels in `{inst_path}`"
                    ),
                );
            }
            return;
        }
        self.register_transaction_attrs(inst_id, file_idx, hir, cenv);
        let mut proc_counter = 0usize;
        for stmt in stmts {
            match stmt {
                ConcStmt::Inst {
                    label,
                    kind,
                    target,
                    arch,
                    generic_map,
                    port_map,
                    span,
                    ..
                } => {
                    let inst_label = label
                        .map(|s| self.ws.interner.resolve(s).to_owned())
                        .unwrap_or_else(|| format!("u_{}", self.instances.len()));
                    let child_path = format!("{inst_path}.{inst_label}");

                    // Evaluate child generic map against parent's `cenv`
                    let mut child_generics = HashMap::default();
                    let Some(&target_sym) = target.last() else {
                        continue;
                    };
                    // Apply VHDL `configuration` binding overrides (or direct `configuration` instantiation)
                    let mut resolved_target_sym = target_sym;
                    let mut resolved_arch = *arch;
                    let mut binding_gmap: Vec<forkline_hir::Assoc> = Vec::new();
                    let mut cfg_port_bind: Option<(usize, Vec<Assoc>)> = None;
                    if *kind == InstKind::Configuration {
                        if let Some(&cfg_ref) = self.ws.lookup_config(self.ws.work_lib, target_sym)
                            && let UnitKind::Config(cfg) =
                                &self.ws.files[cfg_ref.file_idx].units[cfg_ref.unit_idx].unit
                            {
                                let cfg = cfg.clone();
                                if let Some(&esym) = cfg.entity.last() {
                                    resolved_target_sym = esym;
                                }
                                if let Some(ref blk) = cfg.block {
                                    if resolved_arch.is_none() {
                                        resolved_arch = blk.arch_or_label.last().copied();
                                    }
                                    collect_config_bindings(blk, &mut self.config_bindings, cfg_ref.file_idx, 0);
                                }
                            }
                    } else if let Some(b) = label
                        .and_then(|l| self.config_bindings.get(&(Some(l), target_sym)))
                        .or_else(|| self.config_bindings.get(&(None, target_sym)))
                        .cloned()
                    {
                        if b.uses_configuration {
                            // `use configuration cfg` binds the component to the entity
                            // and architecture named by that configuration, not to an
                            // entity whose name is the configuration's.
                            if let Some(&cname) = b.target_entity.last() {
                                let clib = self.ws.work_lib;
                                if let Some(&cfg_ref) = self.ws.lookup_config(clib, cname)
                                    && let UnitKind::Config(cfg) =
                                        &self.ws.files[cfg_ref.file_idx].units[cfg_ref.unit_idx].unit
                                {
                                    let cfg = cfg.clone();
                                    if let Some(&esym) = cfg.entity.last() {
                                        resolved_target_sym = esym;
                                    }
                                    if let Some(ref blk) = cfg.block {
                                        if resolved_arch.is_none() || b.target_arch.is_none() {
                                            if let Some(&asym) = blk.arch_or_label.last() {
                                                resolved_arch = Some(asym);
                                            }
                                        }
                                        collect_config_bindings(blk, &mut self.config_bindings, cfg_ref.file_idx, 0);
                                    }
                                }
                            }
                        } else if let Some(&esym) = b.target_entity.last() {
                            resolved_target_sym = esym;
                        }
                        if !b.uses_configuration && b.target_arch.is_some() {
                            resolved_arch = b.target_arch;
                        }
                        binding_gmap = b.generic_map;
                        if !b.port_map.is_empty() {
                            cfg_port_bind = Some((b.port_map_file, b.port_map));
                        }
                    }
                    let child_ref = self
                        .ws
                        .lookup_entity(self.ws.work_lib, resolved_target_sym)
                        .copied();

                    if let Some(cref) = child_ref {
                        let child_generic_info: Vec<(
                            String,
                            Symbol,
                            forkline_hir::InterfaceKind,
                            Option<TypeId>,
                        )> = {
                            let mut info = Vec::new();
                            if let UnitKind::Entity(ce) =
                                &self.ws.files[cref.file_idx].units[cref.unit_idx].unit
                            {
                                for g in &ce.generics {
                                    let gty = g.subtype.type_mark.last().and_then(|tm| {
                                        scopes.lookup_type(*tm).or_else(|| {
                                            lookup_type_in_arena(&self.ws.types, *tm)
                                        })
                                    });
                                    for &s in &g.names {
                                        info.push((
                                            self.ws.interner.resolve(s).to_owned(),
                                            s,
                                            g.iface_kind.clone(),
                                            gty,
                                        ));
                                    }
                                }
                            }
                            info
                        };
                        let mut child_type_overrides: HashMap<String, TypeId> = HashMap::default();
                        let mut child_subprog_overrides: Vec<(Symbol, Symbol)> = Vec::new();
                        let mut sub_generic_elems: HashMap<String, Vec<(i64, ConstVal)>> =
                            HashMap::default();
                        let mut child_pkg_overrides: Vec<(Symbol, Symbol)> = Vec::new();
                        // §7.3.2.2: with a binding generic map, its actuals (which may read the
                        // component's local generics) replace the instance's generic map.
                        let comp_generic_saved = if binding_gmap.is_empty() {
                            Vec::new()
                        } else {
                            self.bind_component_generics(hir, target_sym, generic_map, cenv)
                        };
                        let eff_gmap: &[forkline_hir::Assoc] =
                            if binding_gmap.is_empty() { generic_map } else { &binding_gmap };
                        for (pos, assoc) in eff_gmap.iter().enumerate() {
                            let formal_name = assoc
                                .formal
                                .and_then(|f| self.expr_root_ident(hir, f))
                                .or_else(|| child_generic_info.get(pos).map(|(nm, _, _, _)| nm.clone()));
                            if let (Some(fname), Some(act)) = (formal_name, assoc.actual) {
                                let ginfo = child_generic_info
                                    .iter()
                                    .find(|(nm, _, _, _)| nm.eq_ignore_ascii_case(&fname))
                                    .cloned();
                                if let Some((_, fsym, forkline_hir::InterfaceKind::Package { .. }, _)) = &ginfo {
                                    let act_sym_opt = match &hir.expr(act).kind {
                                        Expr::Name(s) => Some(*s),
                                        Expr::Selected { field, .. } => Some(*field),
                                        _ => None,
                                    };
                                    if let Some(asym) = act_sym_opt {
                                        child_pkg_overrides.push((*fsym, asym));
                                    }
                                    continue;
                                }
                                if let Some((_, fsym, forkline_hir::InterfaceKind::Subprogram { .. }, _)) = &ginfo {
                                    let fsym = *fsym;
                                    let act_sym_opt = match &hir.expr(act).kind {
                                        Expr::Name(s) => Some(*s),
                                        Expr::Selected { field, .. } => Some(*field),
                                        Expr::StringLit(st) => self
                                            .ws
                                            .interner
                                            .lookup_vhdl(&format!("\"{}\"", st.to_ascii_lowercase())),
                                        _ => None,
                                    };
                                    if let Some(asym) = act_sym_opt {
                                        child_subprog_overrides.push((fsym, asym));
                                    }
                                    continue;
                                }
                                // VHDL-2008 generic type actuals (`T => integer`) only apply to
                                // type formals. `real(reg'high)` is a value type conversion and
                                // must not be swallowed as a type override (tc917).
                                if matches!(
                                    ginfo.as_ref().map(|(_, _, k, _)| k),
                                    Some(forkline_hir::InterfaceKind::Type)
                                ) {
                                    let act_type = self
                                        .ws
                                        .resolve_generic_type_actual_constrained(hir, act, scopes, cenv);
                                    if let Some(tid) = act_type {
                                        child_type_overrides.insert(fname, tid);
                                        continue;
                                    }
                                }
                                {
                                    let funcs = self.ws.collect_all_const_funcs();
                                    if let Some(val) = eval_const_expr(
                                        hir,
                                        act,
                                        cenv,
                                        &self.ws.types,
                                        &self.ws.interner,
                                        &funcs,
                                        0,
                                    ) {
                                        let gty = ginfo.as_ref().and_then(|(_, _, _, t)| *t);
                                        let formal_index = assoc.formal.and_then(|f| {
                                            self.eval_generic_subelement_index(hir, f, cenv)
                                        });
                                        if let Some(idx) = formal_index {
                                            let ev = if let Some(ty) = gty {
                                                if let Some(elem_ty) = self.ws.types.array_elem(ty)
                                                {
                                                    coerce_const_to_type(
                                                        val,
                                                        elem_ty,
                                                        &self.ws.types,
                                                    )
                                                } else {
                                                    val
                                                }
                                            } else {
                                                val
                                            };
                                            sub_generic_elems
                                                .entry(fname)
                                                .or_default()
                                                .push((idx, ev));
                                        } else {
                                            let val = if let Some(ty) = gty {
                                                apply_declared_const_type(val, ty, &self.ws.types, &self.ws.interner)
                                            } else {
                                                val
                                            };
                                            child_generics.insert(fname, val);
                                        }
                                    } else if let Some(val) = self.eval_hier_attr_const(
                                        hir,
                                        act,
                                        inst_id,
                                        &inst_label,
                                    ) {
                                        // `u1'path_name` in this instance's generic map
                                        // (issue730 `G_PATH => test_mod'path_name`).
                                        child_generics.insert(fname, val);
                                    } else if let Some((sname, val)) =
                                        self.signal_generic_actual(hir, act, inst_id, cenv)
                                    {
                                        // NVC `--relaxed` / issue983: a signal actual is
                                        // bound to its static initial value. Strict mode errors.
                                        if self.relaxed {
                                            if let Some(val) = val {
                                                child_generics.insert(fname, val);
                                            }
                                        } else {
                                            self.diags.error(
                                                "E_ELAB_GENERIC",
                                                hir.expr(act).span,
                                                format!(
                                                    "signal `{sname}` is not a globally static generic actual for `{fname}` (use --relaxed)"
                                                ),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        restore_component_generics(cenv, comp_generic_saved);
                        for (fname, pairs) in sub_generic_elems {
                            let gty = child_generic_info
                                .iter()
                                .find(|(nm, _, _, _)| nm.eq_ignore_ascii_case(&fname))
                                .and_then(|(_, _, _, t)| *t);
                            if let Some(val) =
                                assemble_subelement_generic(&self.ws.types, gty, pairs)
                            {
                                child_generics.insert(fname, val);
                            }
                        }
                        // IEEE 1076 default binding: an unassociated component generic
                        // takes the default from the component declaration, and that
                        // value is passed to the like-named entity formal (overriding
                        // any entity default). Do this only on the component-instance
                        // path; do not touch elab_entity_inst defaults.
                        if *kind == InstKind::Component {
                            self.apply_unmapped_component_generic_defaults(
                                hir,
                                target_sym,
                                scopes,
                                cenv,
                                &mut child_generics,
                                &child_type_overrides,
                            );
                        }
                        let arch_str =
                            resolved_arch.map(|s| self.ws.interner.resolve(s).to_owned());
                        {
                            let mut hints: HashMap<Symbol, TypeId> = HashMap::default();
                            if let UnitKind::Entity(ent) =
                                &self.ws.files[cref.file_idx].units[cref.unit_idx].unit
                            {
                                let ent_ports = ent.ports.clone();
                                for ip in &ent_ports {
                                    for &psym in &ip.names {
                                        if let Some(ae) = port_actual_for(&ent_ports, port_map, hir, psym)
                                            && let forkline_hir::Expr::Name(asym) = hir.expr(ae).kind
                                            && let Some(psig) = self.resolve_inst_sig(inst_id, asym)
                                            && matches!(
                                                self.signals[psig.0 as usize].layout,
                                                ValueLayout::Array { .. }
                                            )
                                        {
                                            hints.insert(psym, self.signals[psig.0 as usize].ty);
                                        }
                                    }
                                }
                            }
                            self.pending_port_hints = hints;
                        }
                        let mut child_pkg_scopes: HashMap<Symbol, PackageScope> = HashMap::default();
                        for &(fsym, asym) in &child_pkg_overrides {
                            if let Some(ps) = scopes.named_packages.get(&asym).cloned().or_else(|| {
                                self.ws
                                    .packages
                                    .iter()
                                    .find(|((_, n), _)| *n == asym)
                                    .map(|(_, ps)| ps.clone())
                            }) {
                                child_pkg_scopes.insert(fsym, ps);
                            }
                        }
                        let child_id = self.elab_entity_inst(
                            Some(inst_id),
                            &child_path,
                            cref,
                            arch_str.as_deref(),
                            &child_generics,
                            &child_type_overrides,
                            &child_pkg_scopes,
                            depth + 1,
                        );
                        for (fsym, asym) in child_pkg_overrides {
                            let mut scope: Option<InstId> = None;
                            let mut cur = Some(inst_id);
                            while let Some(iid) = cur {
                                if self.inst_pkg_consts.contains_key(&(iid, asym)) {
                                    scope = Some(iid);
                                    break;
                                }
                                if let Some(&(sc, a2)) = self.inst_pkg_formals.get(&(iid, asym)) {
                                    // actual is itself a package formal of the enclosing instance
                                    self.inst_pkg_formals.insert((child_id, fsym), (sc, a2));
                                    scope = None;
                                    cur = None;
                                    continue;
                                }
                                if !self.instances[iid.0 as usize].is_generate_scope {
                                    break;
                                }
                                cur = self.instances[iid.0 as usize].parent;
                            }
                            self.inst_pkg_formals
                                .entry((child_id, fsym))
                                .or_insert((scope, asym));
                        }
                        for (fsym, asym) in child_subprog_overrides {
                            let mut copied: Vec<(usize, Decl)> = Vec::new();
                            let mut cur = Some(inst_id);
                            while let Some(iid) = cur {
                                if let Some(list) = self.instances[iid.0 as usize].local_funcs.get(&asym) {
                                    for (fidx_s, d_s) in list {
                                        let mut dc = d_s.clone();
                                        if let Decl::Subprogram { ref mut name, .. } = dc {
                                            *name = fsym;
                                        }
                                        copied.push((*fidx_s, dc));
                                    }
                                }
                                if !self.instances[iid.0 as usize].is_generate_scope {
                                    break;
                                }
                                cur = self.instances[iid.0 as usize].parent;
                            }
                            if copied.is_empty()
                                && let Some(list) = self.pkg_subprograms.get(&asym)
                            {
                                for (fidx_s, d_s) in list {
                                    let mut dc = d_s.clone();
                                    if let Decl::Subprogram { ref mut name, .. } = dc {
                                        *name = fsym;
                                    }
                                    copied.push((*fidx_s, dc));
                                }
                            }
                            if !copied.is_empty() {
                                self.instances[child_id.0 as usize]
                                    .local_funcs
                                    .entry(fsym)
                                    .or_default()
                                    .extend(copied);
                            }
                        }
                        let composed = cfg_port_bind.as_ref().and_then(|(cfidx, cpm)| {
                            let cfg_hir = self.ws.files.get(*cfidx)?;
                            let comp_ports = component_port_names(self.ws, hir, target_sym);
                            compose_config_port_map(
                                hir,
                                port_map,
                                &comp_ports,
                                cfg_hir,
                                cpm,
                                &self.ws.interner,
                            )
                        });
                        self.wire_port_map(
                            inst_id,
                            inst_path,
                            file_idx,
                            child_id,
                            &child_path,
                            hir,
                            cenv,
                            port_map,
                            composed.as_deref(),
                            *span,
                        );
                    } else {
                        let cname = self.ws.interner.resolve(resolved_target_sym).to_owned();
                        if self.strict_entities {
                            self.diags.error(
                                "E_ELAB_ENTITY",
                                *span,
                                format!(
                                    "instantiated entity `{cname}` at `{child_path}` not found (pass its source file or omit --strict-entities)"
                                ),
                            );
                        } else {
                            self.warnings.push(format!(
                                "warning: entity `{cname}` not found; elaborating `{child_path}` as black-box"
                            ));
                        }
                        // Black-box / vendor component (e.g. Altera/Xilinx IP primitive): still record instance
                        let child_id = InstId(self.instances.len() as u32);
                        self.instances.push(Instance {
                            id: child_id,
                            parent: Some(inst_id),
                            path: child_path.clone(),
                            entity_name: cname,
                            arch_name: None,
                            is_generate_scope: false,
                            generics: child_generics,
                            ports: Vec::new(),
                            signals: Vec::new(),
                            local_signals: HashMap::default(),
                            local_consts: HashMap::default(),
                            local_const_exprs: HashMap::default(),
                            local_enums: HashMap::default(),
                            local_funcs: HashMap::default(),
                            children: Vec::new(),
                            span: *span,
                        });
                        self.path_to_inst.insert(child_path, child_id);
                        self.instances[inst_id.0 as usize].children.push(child_id);
                    }
                }
                ConcStmt::ForGenerate {
                    label,
                    var,
                    range,
                    body,
                    span,
                } => {
                    let lbl = label
                        .map(|s| self.ws.interner.resolve(s).to_owned())
                        .unwrap_or_else(|| "gen_for".to_owned());
                    let funcs = self.ws.collect_all_const_funcs();
                    let bounds = eval_range(
                        hir,
                        range,
                        cenv,
                        &self.ws.types,
                        &self.ws.interner,
                        &funcs,
                        0,
                    );
                    if let Some((l, dir, r)) = bounds {
                        let iters: Vec<i64> = match dir {
                            Dir::To => (l..=r).take(1024).collect(),
                            Dir::Downto => (r..=l).rev().take(1024).collect(),
                        };
                        for val in iters {
                            let scope_path = format!("{inst_path}.{lbl}({val})");
                            let gen_inst = self.push_generate_scope(
                                inst_id,
                                &scope_path,
                                entity_name,
                                *span,
                            );
                            let mut sub_cenv = cenv.clone();
                            sub_cenv.insert(*var, ConstVal::Int(val));
                            self.instances[gen_inst.0 as usize]
                                .local_consts
                                .insert(*var, ConstVal::Int(val));
                            scopes.push_scope(Default::default());
                            self.ws.register_decls(
                                hir,
                                &body.decls,
                                scopes,
                                &mut sub_cenv,
                            );
                            self.alloc_decl_signals(
                                gen_inst,
                                &scope_path,
                                file_idx,
                                &body.decls,
                                scopes,
                                &sub_cenv,
                            );
                            self.elab_conc_stmts(
                                gen_inst,
                                &scope_path,
                                entity_name,
                                file_idx,
                                hir,
                                &body.stmts,
                                scopes,
                                &mut sub_cenv,
                                depth + 1,
                            );
                            scopes.pop_scope();
                        }
                    }
                }
                ConcStmt::IfGenerate {
                    label,
                    branches,
                    else_branch,
                    span,
                } => {
                    let lbl = label
                        .map(|s| self.ws.interner.resolve(s).to_owned())
                        .unwrap_or_else(|| "gen_if".to_owned());
                    let funcs = self.ws.collect_all_const_funcs();
                    let mut chosen: Option<&GenBody> = None;
                    for b in branches {
                        let cond = eval_const_expr(
                            hir,
                            b.cond,
                            cenv,
                            &self.ws.types,
                            &self.ws.interner,
                            &funcs,
                            0,
                        )
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                        if cond {
                            chosen = Some(&b.body);
                            break;
                        }
                    }
                    if chosen.is_none() {
                        chosen = else_branch.as_ref();
                    }
                    if let Some(body) = chosen {
                        let scope_path = format!("{inst_path}.{lbl}");
                        let gen_inst =
                            self.push_generate_scope(inst_id, &scope_path, entity_name, *span);
                        let mut sub_cenv = cenv.clone();
                        scopes.push_scope(Default::default());
                        self.ws
                            .register_decls(hir, &body.decls, scopes, &mut sub_cenv);
                        self.alloc_decl_signals(
                            gen_inst,
                            &scope_path,
                            file_idx,
                            &body.decls,
                            scopes,
                            &sub_cenv,
                        );
                        self.elab_conc_stmts(
                            gen_inst,
                            &scope_path,
                            entity_name,
                            file_idx,
                            hir,
                            &body.stmts,
                            scopes,
                            &mut sub_cenv,
                            depth + 1,
                        );
                        scopes.pop_scope();
                    }
                }
                ConcStmt::CaseGenerate {
                    label,
                    selector,
                    branches,
                    span,
                } => {
                    let lbl = label
                        .map(|s| self.ws.interner.resolve(s).to_owned())
                        .unwrap_or_else(|| "gen_case".to_owned());
                    let funcs = self.ws.collect_all_const_funcs();
                    let sel_val = eval_const_expr(
                        hir,
                        *selector,
                        cenv,
                        &self.ws.types,
                        &self.ws.interner,
                        &funcs,
                        0,
                    );
                    let mut chosen: Option<&GenBody> = None;
                    for b in branches {
                        let matched = b.choices.iter().any(|ch| match ch {
                            Choice::Others => true,
                            Choice::Expr(ce) => {
                                let cv = eval_const_expr(
                                    hir,
                                    *ce,
                                    cenv,
                                    &self.ws.types,
                                    &self.ws.interner,
                                    &funcs,
                                    0,
                                );
                                sel_val.is_some() && sel_val == cv
                            }
                            Choice::Range(r) => {
                                if let (Some(ConstVal::Int(n)), Some((l, dir, ri))) = (
                                    &sel_val,
                                    eval_range(
                                        hir,
                                        r,
                                        cenv,
                                        &self.ws.types,
                                        &self.ws.interner,
                                        &funcs,
                                        0,
                                    ),
                                ) {
                                    let (lo, hi) = if dir == Dir::To { (l, ri) } else { (ri, l) };
                                    *n >= lo && *n <= hi
                                } else {
                                    false
                                }
                            }
                        });
                        if matched {
                            chosen = Some(&b.body);
                            break;
                        }
                    }
                    if let Some(body) = chosen {
                        let scope_path = format!("{inst_path}.{lbl}");
                        let gen_inst =
                            self.push_generate_scope(inst_id, &scope_path, entity_name, *span);
                        let mut sub_cenv = cenv.clone();
                        scopes.push_scope(Default::default());
                        self.ws
                            .register_decls(hir, &body.decls, scopes, &mut sub_cenv);
                        self.alloc_decl_signals(
                            gen_inst,
                            &scope_path,
                            file_idx,
                            &body.decls,
                            scopes,
                            &sub_cenv,
                        );
                        self.elab_conc_stmts(
                            gen_inst,
                            &scope_path,
                            entity_name,
                            file_idx,
                            hir,
                            &body.stmts,
                            scopes,
                            &mut sub_cenv,
                            depth + 1,
                        );
                        scopes.pop_scope();
                    }
                }
                ConcStmt::Block {
                    label,
                    guard,
                    ports,
                    port_map,
                    decls,
                    config_specs: b_config_specs,
                    stmts: bstmts,
                    span,
                    ..
                } => {
                    let lbl = label
                        .map(|s| self.ws.interner.resolve(s).to_owned())
                        .unwrap_or_else(|| "blk".to_owned());
                    let scope_path = format!("{inst_path}.{lbl}");
                    let blk_inst =
                        self.push_generate_scope(inst_id, &scope_path, entity_name, *span);
                    let mut sub_cenv = cenv.clone();
                    scopes.push_scope(Default::default());
                    // Synthesized generics sit at the front of `decls`. Register
                    // that prefix, then ports, then the remaining decls, so a
                    // port subtype can mention a generic and a later decl can
                    // mention a port `'subtype`.
                    let prefix = self.ws.block_generic_prefix_len(decls);
                    self.ws
                        .register_decls(hir, &decls[..prefix], scopes, &mut sub_cenv);
                    self.ws
                        .register_interfaces(hir, ports, scopes, &mut sub_cenv, false);
                    // Inherit actual bounds (and rebind port types in the
                    // scope) before remaining decls, so `p'subtype` sees them.
                    self.elab_block_ports(
                        inst_id,
                        inst_path,
                        file_idx,
                        blk_inst,
                        &scope_path,
                        hir,
                        &mut sub_cenv,
                        ports,
                        port_map,
                        scopes,
                        *span,
                    );
                    self.ws
                        .register_decls(hir, &decls[prefix..], scopes, &mut sub_cenv);
                    self.alloc_decl_signals(
                        blk_inst,
                        &scope_path,
                        file_idx,
                        decls,
                        scopes,
                        &sub_cenv,
                    );
                    if let Some(gexpr) = *guard {
                        self.register_implicit_guard(blk_inst, file_idx, hir, gexpr);
                    }
                    // Block configuration specifications bind instances in this block only.
                    let saved_bindings = insert_comp_config_bindings(b_config_specs, &mut self.config_bindings, file_idx);
                    self.elab_conc_stmts(
                        blk_inst,
                        &scope_path,
                        entity_name,
                        file_idx,
                        hir,
                        bstmts,
                        scopes,
                        &mut sub_cenv,
                        depth + 1,
                    );
                    restore_comp_config_bindings(&mut self.config_bindings, saved_bindings);
                    scopes.pop_scope();
                }
                ConcStmt::Process {
                    label,
                    postponed,
                    sensitivity,
                    decls,
                    body,
                    span,
                    ..
                } => {
                    proc_counter += 1;
                    let pname = label
                        .map(|s| self.ws.interner.resolve(s).to_owned())
                        .unwrap_or_else(|| format!("p_{proc_counter}"));
                    let pid = ProcId(self.processes.len() as u32);
                    let mut ctx = DriverWalkCtx {
                        inst_id,
                        inst_path,
                        proc_name: &pname,
                        proc: pid,
                        file_idx,
                        seq: false,
                        clk: None,
                        edge: None,
                        areset: None,
                        conds: Vec::new(),
                        case_alts: Vec::new(),
                    };
                    self.register_runtime_decls(file_idx, decls);
                    self.register_process_enums(inst_id, decls);
                    self.walk_seq_stmts(hir, body, &mut ctx);

                    let mut sens_slices = Vec::new();
                    let elab_sens = match sensitivity {
                        Sensitivity::None => ElabSensitivity::WaitDriven,
                        Sensitivity::All => {
                            if !self.txn_exprs_in_span(file_idx, hir, *span).is_empty() {
                                self.diags.error(
                                    "E_TRANSACTION_UNSUPPORTED",
                                    *span,
                                    "`'TRANSACTION` read in a `process (all)` is not supported"
                                        .to_owned(),
                                );
                            }
                            ElabSensitivity::All
                        }
                        Sensitivity::List(exprs) => {
                            let mut sigs = Vec::new();
                            for &e in exprs {
                                if let Some(tsig) = self.sens_transaction_sig(inst_id, hir, cenv, e) {
                                    if !sigs.contains(&tsig) {
                                        sigs.push(tsig);
                                    }
                                    continue;
                                }
                                if let Some(sid) = self.resolve_expr_sig(inst_id, hir, e)
                                    && !sigs.contains(&sid)
                                {
                                    sigs.push(sid);
                                }
                                if let Some(sl) = self.resolve_sens_slice(inst_id, hir, cenv, e) {
                                    sens_slices.push(sl);
                                }
                            }
                            ElabSensitivity::Signals(sigs)
                        }
                    };
                    self.processes.push(ElabProcess {
                        id: pid,
                        inst: inst_id,
                        file_idx,
                        name: format!("{inst_path}.{pname}"),
                        sensitivity: elab_sens,
                        sens_slices,
                        kind: ElabProcKind::Sequential {
                            decls: decls.clone(),
                            body: body.clone(),
                        },
                        span: *span,
                        postponed: *postponed,
                        delayed_port: false,
                    });
                }
                ConcStmt::SigAssign {
                    label,
                    target,
                    waveforms,
                    span,
                } => {
                    let mut rhs = Vec::new();
                    let mut cond = Vec::new();
                    let mut ops = Vec::new();
                    let mut value = None;
                    for wf in waveforms {
                        if let Some(v) = wf.value {
                            self.collect_expr_reads(hir, v, &mut rhs, &mut ops);
                            if value.is_none() {
                                value = self.expr_simple_value(hir, v);
                            }
                        }
                        if let Some(c) = wf.cond {
                            self.collect_expr_reads(hir, c, &mut cond, &mut ops);
                        }
                    }
                    let mut sens_sigs = Vec::new();
                    for name in rhs.iter().chain(cond.iter()) {
                        if let Some(sym) = self.ws.interner.lookup_vhdl(name)
                            && let Some(sid) = self.resolve_inst_sig(inst_id, sym)
                                && !sens_sigs.contains(&sid) {
                                    sens_sigs.push(sid);
                                }
                    }
                    self.add_txn_sens_in_span(inst_id, file_idx, hir, cenv, *span, &mut sens_sigs);
                    let pid = ProcId(self.processes.len() as u32);
                    let cname = label
                        .map(|s| self.ws.interner.resolve(s).to_owned())
                        .unwrap_or_else(|| format!("assign_{}", pid.0));
                    self.processes.push(ElabProcess {
                        id: pid,
                        inst: inst_id,
                        file_idx,
                        name: format!("{inst_path}.{cname}"),
                        sensitivity: ElabSensitivity::Signals(sens_sigs),
                        sens_slices: Vec::new(),
                        kind: ElabProcKind::ConcSigAssign {
                            target: *target,
                            waveforms: waveforms.clone(),
                        },
                        span: *span,
                        postponed: false,
                        delayed_port: false,
                    });

                    self.record_assign_site(
                        pid,
                        inst_id,
                        file_idx,
                        hir,
                        *target,
                        *span,
                        &rhs,
                        &cond,
                        false,
                        None,
                    );
                    self.record_driver(
                        inst_id,
                        inst_path,
                        hir,
                        *target,
                        *span,
                        rhs,
                        cond,
                        false,
                        None,
                        None,
                        None,
                        "",
                        "sig",
                        value,
                        Vec::new(),
                        ops,
                    );
                }
                ConcStmt::SelectedAssign {
                    label,
                    selector,
                    target,
                    alts,
                    span,
                } => {
                    let mut rhs = Vec::new();
                    let mut cond = Vec::new();
                    let mut ops = Vec::new();
                    self.collect_expr_reads(hir, *selector, &mut cond, &mut ops);
                    for a in alts {
                        if let Some(v) = a.value {
                            self.collect_expr_reads(hir, v, &mut rhs, &mut ops);
                        }
                    }
                    let mut sens_sigs = Vec::new();
                    for name in rhs.iter().chain(cond.iter()) {
                        if let Some(sym) = self.ws.interner.lookup_vhdl(name)
                            && let Some(sid) = self.resolve_inst_sig(inst_id, sym)
                                && !sens_sigs.contains(&sid) {
                                    sens_sigs.push(sid);
                                }
                    }
                    self.add_txn_sens_in_span(inst_id, file_idx, hir, cenv, *span, &mut sens_sigs);
                    let pid = ProcId(self.processes.len() as u32);
                    let cname = label
                        .map(|s| self.ws.interner.resolve(s).to_owned())
                        .unwrap_or_else(|| format!("sel_{}", pid.0));
                    self.processes.push(ElabProcess {
                        id: pid,
                        inst: inst_id,
                        file_idx,
                        name: format!("{inst_path}.{cname}"),
                        sensitivity: ElabSensitivity::Signals(sens_sigs),
                        sens_slices: Vec::new(),
                        kind: ElabProcKind::ConcSelectedAssign {
                            selector: *selector,
                            target: *target,
                            alts: alts.clone(),
                        },
                        span: *span,
                        postponed: false,
                        delayed_port: false,
                    });

                    self.record_assign_site(
                        pid,
                        inst_id,
                        file_idx,
                        hir,
                        *target,
                        *span,
                        &rhs,
                        &cond,
                        false,
                        None,
                    );
                    self.record_driver(
                        inst_id,
                        inst_path,
                        hir,
                        *target,
                        *span,
                        rhs,
                        cond,
                        false,
                        None,
                        None,
                        None,
                        "",
                        "sig",
                        None,
                        Vec::new(),
                        ops,
                    );
                }
                ConcStmt::Call { label, expr, span } => {
                    if let Some(target) = self.call_expr_component_target(hir, scopes, *expr) {
                        let inst = ConcStmt::Inst {
                            label: *label,
                            kind: InstKind::Component,
                            target,
                            arch: None,
                            generic_map: Vec::new(),
                            port_map: Vec::new(),
                            span: *span,
                        };
                        self.elab_conc_stmts(
                            inst_id,
                            inst_path,
                            entity_name,
                            file_idx,
                            hir,
                            std::slice::from_ref(&inst),
                            scopes,
                            cenv,
                            depth.saturating_add(1),
                        );
                        continue;
                    }
                    let pid = ProcId(self.processes.len() as u32);
                    let cname = label
                        .map(|s| self.ws.interner.resolve(s).to_owned())
                        .unwrap_or_else(|| format!("call_{}", pid.0));
                    // IEEE 1076 §11.3: equivalent process waits on signals in
                    // actuals associated with formals of mode in or inout.
                    // Formal modes are not on the elab signature, so every
                    // signal actual is listed; constants/literals are not
                    // (keeps `p(1 ms)` a plain VM-compilable call + wait).
                    let mut wait_on = Vec::new();
                    if let Expr::IndexedOrCall { args, .. } = &hir.expr(*expr).kind {
                        for a in args {
                            if let Some(ae) = a.actual
                                && self.resolve_expr_sig(inst_id, hir, ae).is_some()
                            {
                                wait_on.push(ae);
                            }
                        }
                    }
                    self.processes.push(ElabProcess {
                        id: pid,
                        inst: inst_id,
                        file_idx,
                        name: format!("{inst_path}.{cname}"),
                        sensitivity: ElabSensitivity::WaitDriven,
                        sens_slices: Vec::new(),
                        kind: ElabProcKind::Sequential {
                            decls: Vec::new(),
                            body: vec![
                                SeqStmt::Call {
                                    expr: *expr,
                                    span: *span,
                                },
                                SeqStmt::Wait {
                                    on: wait_on,
                                    until: None,
                                    for_expr: None,
                                    span: *span,
                                },
                            ],
                        },
                        span: *span,
                        postponed: false,
                        delayed_port: false,
                    });
                }
                ConcStmt::Assert {
                    label,
                    cond,
                    report,
                    severity,
                    span,
                } => {
                    let mut cond_reads = Vec::new();
                    let mut ops = Vec::new();
                    self.collect_expr_reads(hir, *cond, &mut cond_reads, &mut ops);
                    let mut sens_sigs = Vec::new();
                    for name in &cond_reads {
                        if let Some(sym) = self.ws.interner.lookup_vhdl(name)
                            && let Some(sid) = self.resolve_inst_sig(inst_id, sym)
                                && !sens_sigs.contains(&sid) {
                                    sens_sigs.push(sid);
                                }
                    }
                    self.add_txn_sens_in_span(inst_id, file_idx, hir, cenv, *span, &mut sens_sigs);
                    let pid = ProcId(self.processes.len() as u32);
                    let cname = label
                        .map(|s| self.ws.interner.resolve(s).to_owned())
                        .unwrap_or_else(|| format!("assert_{}", pid.0));
                    self.processes.push(ElabProcess {
                        id: pid,
                        inst: inst_id,
                        file_idx,
                        name: format!("{inst_path}.{cname}"),
                        sensitivity: ElabSensitivity::Signals(sens_sigs),
                        sens_slices: Vec::new(),
                        kind: ElabProcKind::Sequential {
                            decls: Vec::new(),
                            body: vec![SeqStmt::Assert {
                                cond: *cond,
                                report: *report,
                                severity: *severity,
                                span: *span,
                            }],
                        },
                        span: *span,
                        postponed: false,
                        delayed_port: false,
                    });
                }
            }
        }
    }

    fn register_implicit_guard(
        &mut self,
        inst_id: InstId,
        file_idx: usize,
        hir: &FileHir,
        gexpr: ExprId,
    ) {
        let Some(gsym) = self.ws.interner.lookup_vhdl("guard") else {
            return;
        };
        let Some(sig) = self.resolve_inst_sig(inst_id, gsym) else {
            return;
        };
        let mut reads = Vec::new();
        let mut ops = Vec::new();
        self.collect_expr_reads(hir, gexpr, &mut reads, &mut ops);
        // A `GUARD` named in the guard expression is the enclosing region's GUARD
        // (tc3155: `block (GUARD = TRUE)`), not the implicit signal being defined; such
        // an expression is evaluated in the parent region.
        let eval_inst = if reads.iter().any(|n| n == "guard") {
            self.instances[inst_id.0 as usize].parent.unwrap_or(inst_id)
        } else {
            inst_id
        };
        let mut sens = Vec::new();
        for name in &reads {
            if let Some(sym) = self.ws.interner.lookup_vhdl(name)
                && let Some(sid) = self.resolve_inst_sig(eval_inst, sym)
                && sid != sig
                && !sens.contains(&sid)
            {
                sens.push(sid);
            }
        }
        self.guard_signals.push(crate::model::GuardSignal {
            sig,
            inst: eval_inst,
            file_idx,
            expr: gexpr,
            sens,
        });
    }

    /// IEEE 1076 §16.2.3: create the implicit `S'TRANSACTION` signals whose prefix
    /// resolves in this region. Only files that contain a `'TRANSACTION` are scanned
    /// (once per file), so designs that never use it pay nothing.
    fn register_transaction_attrs(
        &mut self,
        inst_id: InstId,
        file_idx: usize,
        hir: &FileHir,
        cenv: &ConstEnv,
    ) {
        let ids = match self.txn_attr_exprs.get(&file_idx) {
            Some(v) if v.is_empty() => return,
            Some(v) => v.clone(),
            None => {
                let v: Vec<ExprId> = hir
                    .exprs
                    .iter()
                    .enumerate()
                    .filter_map(|(i, n)| match &n.kind {
                        Expr::Attr { attr, .. }
                            if self.ws.interner.resolve(*attr).eq_ignore_ascii_case("transaction") =>
                        {
                            Some(ExprId(i as u32))
                        }
                        _ => None,
                    })
                    .collect();
                self.txn_attr_exprs.insert(file_idx, v.clone());
                if v.is_empty() {
                    return;
                }
                v
            }
        };
        for e in ids {
            let Expr::Attr { prefix, .. } = hir.expr(e).kind else {
                continue;
            };
            let Some(src) = self.resolve_expr_sig(inst_id, hir, prefix) else {
                continue;
            };
            let src_bytes = self.signals[src.0 as usize].state_bytes;
            let slice = if matches!(hir.expr(prefix).kind, Expr::Name(_)) {
                None
            } else {
                let layout = self.signals[src.0 as usize].layout.clone();
                // An index not static here (e.g. another generate iteration): skip.
                let Some((off, len)) = self.sens_layout_range(hir, cenv, prefix, &layout) else {
                    if !self.txn_unresolved.iter().any(|u| u.0 == file_idx && u.1 == e) {
                        self.txn_unresolved.push((file_idx, e, hir.expr(e).span));
                    }
                    continue;
                };
                if off == 0 && len as usize >= src_bytes {
                    None
                } else {
                    Some((off, len))
                }
            };
            self.txn_resolved.insert((file_idx, e.0));
            if self
                .transaction_signals
                .iter()
                .any(|t| t.src == src && t.slice.map(|x| x.0) == slice.map(|x| x.0))
            {
                continue;
            }
            let bit = self.ws.builtins.bit;
            let layout = self.build_layout(bit, 0);
            let state_bytes = layout.byte_size().max(1);
            let state_offset = self.next_state_offset;
            self.next_state_offset += state_bytes;
            let id = SigId(self.signals.len() as u32);
            let (src_inst, src_path, src_name) = {
                let si = &self.signals[src.0 as usize];
                (si.inst, si.path.clone(), si.display_name.clone())
            };
            let suffix = match slice {
                None => "'transaction".to_owned(),
                Some((off, _)) => format!("'transaction@{off}"),
            };
            self.signals.push(SignalInfo {
                id,
                inst: src_inst,
                path: format!("{src_path}{suffix}"),
                display_name: format!("{src_name}{suffix}"),
                ty: bit,
                type_name: None,
                is_port: false,
                port_mode: None,
                is_signed: false,
                is_unsigned: false,
                is_boolean: false,
                is_resolved: false,
                resolution_fn: None,
                elem_resolvers: Vec::new(),
                scalar_range: None,
                width: self.ws.types.static_width(bit),
                state_offset,
                state_bytes,
                layout,
                init_expr: None,
                span: hir.expr(e).span,
                guarded_kind: None,
                resolver: None,
            });
            self.transaction_signals.push(crate::model::TransactionSignal { src, slice, sig: id });
        }
    }

    /// The `'TRANSACTION` attribute expressions of `file_idx` inside `span`.
    fn txn_exprs_in_span(&self, file_idx: usize, hir: &FileHir, span: Span) -> Vec<ExprId> {
        self.txn_attr_exprs
            .get(&file_idx)
            .map(|v| {
                v.iter()
                    .copied()
                    .filter(|&e| {
                        let es = hir.expr(e).span;
                        es.file == span.file && es.start >= span.start && es.end <= span.end
                    })
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Concurrent statements are sensitive to every signal they read (IEEE 1076 §11.6),
    /// including an implicit `S'TRANSACTION` signal.
    fn add_txn_sens_in_span(
        &self,
        inst_id: InstId,
        file_idx: usize,
        hir: &FileHir,
        cenv: &ConstEnv,
        span: Span,
        sens: &mut Vec<SigId>,
    ) {
        for e in self.txn_exprs_in_span(file_idx, hir, span) {
            if let Some(t) = self.sens_transaction_sig(inst_id, hir, cenv, e)
                && !sens.contains(&t)
            {
                sens.push(t);
            }
        }
    }

    /// Sensitivity entry `S'TRANSACTION`: its implicit signal, when one was created.
    fn sens_transaction_sig(
        &self,
        inst_id: InstId,
        hir: &FileHir,
        cenv: &ConstEnv,
        expr: ExprId,
    ) -> Option<SigId> {
        let Expr::Attr { prefix, attr, .. } = hir.expr(expr).kind else {
            return None;
        };
        if !self.ws.interner.resolve(attr).eq_ignore_ascii_case("transaction") {
            return None;
        }
        let src = self.resolve_expr_sig(inst_id, hir, prefix)?;
        let slice = if matches!(hir.expr(prefix).kind, Expr::Name(_)) {
            None
        } else {
            let layout = &self.signals[src.0 as usize].layout;
            let (off, len) = self.sens_layout_range(hir, cenv, prefix, layout)?;
            (off != 0 || (len as usize) < self.signals[src.0 as usize].state_bytes).then_some((off, len))
        };
        self.transaction_signals
            .iter()
            .find(|t| t.src == src && t.slice.map(|x| x.0) == slice.map(|x| x.0))
            .map(|t| t.sig)
    }

    fn record_pkg_inst_shared_vars(
        &mut self,
        scope: Option<InstId>,
        file_idx: usize,
        pi: &PackageInstHir,
        scopes: &ScopeStack,
    ) {
        let lib = self.ws.file_libs[file_idx];
        let Some((_, _gen_fhir, p, _)) =
            self.ws.resolve_uninst_package(lib, &pi.uninst_pkg, scopes)
        else {
            return;
        };
        let mut vars = Vec::new();
        for d in &p.decls {
            if let Decl::Variable {
                shared: true,
                names,
                subtype,
                ..
            } = d
                && let Some(&tsym) = subtype.type_mark.last()
            {
                for &vname in names {
                    vars.push((vname, tsym, file_idx));
                }
            }
        }
        if !vars.is_empty() {
            self.inst_pkg_shared_vars.insert((scope, pi.name), vars);
        }
    }

    fn lookup_imported_pkg_sig(&self, mut inst_id: InstId, sig: Symbol) -> Option<SigId> {
        let orig = inst_id;
        loop {
            if let Some(pkgs) = self.inst_imported_pkgs.get(&inst_id) {
                for &pkg in pkgs {
                    if let Some(sid) = self.lookup_inst_pkg_sig(orig, pkg, sig) {
                        return Some(sid);
                    }
                }
            }
            let inst = &self.instances[inst_id.0 as usize];
            if !inst.is_generate_scope {
                break;
            }
            inst_id = inst.parent?;
        }
        None
    }

    fn lookup_inst_pkg_sig(&self, inst_id: InstId, psym: Symbol, sig: Symbol) -> Option<SigId> {
        let mut cur = Some(inst_id);
        let mut scope = None;
        let mut name = psym;
        while let Some(iid) = cur {
            if let Some(&(sc, asym)) = self.inst_pkg_formals.get(&(iid, psym)) {
                scope = sc;
                name = asym;
                break;
            }
            if self.inst_pkg_signals.contains_key(&(Some(iid), psym))
                || self.inst_pkg_consts.contains_key(&(iid, psym))
            {
                scope = Some(iid);
                name = psym;
                break;
            }
            if !self.instances[iid.0 as usize].is_generate_scope {
                break;
            }
            cur = self.instances[iid.0 as usize].parent;
        }
        self.inst_pkg_signals
            .get(&(scope, name))
            .and_then(|m| m.get(&sig).copied())
    }

    fn alloc_pkg_inst_signals(
        &mut self,
        scope: Option<InstId>,
        host: InstId,
        inst_path: &str,
        file_idx: usize,
        pi: &PackageInstHir,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) {
        let lib = self.ws.file_libs[file_idx];
        let hir_f = self.ws.files[file_idx].clone();
        let (pscope, _pcenv) = self
            .ws
            .instantiate_package_hir(lib, pi, &hir_f, scopes, cenv);
        let pkg_path = format!("{inst_path}.{}", self.ws.interner.resolve(pi.name));
        let mut init_map: HashMap<Symbol, (usize, ExprId)> = HashMap::default();
        let mut span_map: HashMap<Symbol, Span> = HashMap::default();
        if let Some((_, gen_fhir, p, _)) =
            self.ws.resolve_uninst_package(lib, &pi.uninst_pkg, scopes)
        {
            let gfidx = self
                .ws
                .files
                .iter()
                .position(|f| std::sync::Arc::ptr_eq(f, &gen_fhir))
                .unwrap_or(file_idx);
            for d in &p.decls {
                if let Decl::Signal {
                    names, init, span, ..
                } = d
                {
                    for &n in names {
                        span_map.insert(n, *span);
                        if let Some(e) = init {
                            init_map.insert(n, (gfidx, *e));
                        }
                    }
                }
            }
        }
        let mut sigs: HashMap<Symbol, SigId> = HashMap::default();
        for (&nsym, &ty) in &pscope.objects {
            if pscope.object_kinds.get(&nsym) != Some(&ObjectKind::Signal) {
                continue;
            }
            let prev = self.instances[host.0 as usize].local_signals.get(&nsym).copied();
            let sid = self.alloc_signal(
                host,
                &pkg_path,
                nsym,
                ty,
                false,
                None,
                init_map.get(&nsym).copied(),
                span_map.get(&nsym).copied().unwrap_or(pi.span),
            );
            match prev {
                Some(old) if old != sid => {
                    self.instances[host.0 as usize].local_signals.insert(nsym, old);
                }
                None => {
                    self.instances[host.0 as usize].local_signals.remove(&nsym);
                }
                Some(_) => {}
            }
            sigs.insert(nsym, sid);
        }
        if !sigs.is_empty() {
            self.inst_pkg_signals.insert((scope, pi.name), sigs);
        }
    }

    fn resolve_inst_sig(&self, mut inst_id: InstId, sym: Symbol) -> Option<SigId> {
        let orig_inst = inst_id;
        loop {
            let inst = &self.instances[inst_id.0 as usize];
            if let Some(&sid) = inst.local_signals.get(&sym) {
                return Some(sid);
            }
            if let Some(&(afidx, aexpr, _, _)) = self.aliases.get(&(inst_id, sym)) {
                return self.resolve_expr_sig(orig_inst, &self.ws.files[afidx], aexpr);
            }
            if !inst.is_generate_scope {
                break;
            }
            inst_id = inst.parent?;
        }
        if let Some(sid) = self.lookup_imported_pkg_sig(orig_inst, sym) {
            return Some(sid);
        }
        if let Some(&sid) = self.pkg_signals.get(&sym) {
            return Some(sid);
        }
        if let Some(&tsym) = self.pkg_aliases.get(&sym)
            && let Some(&sid) = self.pkg_signals.get(&tsym)
        {
            return Some(sid);
        }
        None
    }

    /// Byte range of a sliced/indexed/selected sensitivity name, or `None` for a whole signal.
    fn resolve_sens_slice(
        &self,
        inst_id: InstId,
        hir: &FileHir,
        cenv: &ConstEnv,
        expr: ExprId,
    ) -> Option<(SigId, u32, u32)> {
        let sid = self.resolve_expr_sig(inst_id, hir, expr)?;
        let layout = &self.signals[sid.0 as usize].layout;
        let (off, len) = self.sens_layout_range(hir, cenv, expr, layout)?;
        if off == 0 && len as usize >= layout.byte_size() {
            return None;
        }
        Some((sid, off, len))
    }

    fn sens_layout_range(
        &self,
        hir: &FileHir,
        cenv: &ConstEnv,
        expr: ExprId,
        layout: &ValueLayout,
    ) -> Option<(u32, u32)> {
        let funcs = self.ws.collect_all_const_funcs();
        match &hir.expr(expr).kind {
            Expr::Paren(inner) => self.sens_layout_range(hir, cenv, *inner, layout),
            Expr::Name(_) => None,
            Expr::IndexedOrCall { prefix, args } => {
                let (base_off, base_layout) = match &hir.expr(*prefix).kind {
                    Expr::Name(_) => (0u32, layout),
                    _ => return None,
                };
                let ValueLayout::Array {
                    left,
                    dir,
                    elem_bytes,
                    elem,
                    ..
                } = base_layout
                else {
                    return None;
                };
                let idx_e = args.first().and_then(|a| a.actual)?;
                let ConstVal::Int(idx) = eval_const_expr(
                    hir,
                    idx_e,
                    cenv,
                    &self.ws.types,
                    &self.ws.interner,
                    &funcs,
                    0,
                )?
                else {
                    return None;
                };
                let pos = match dir {
                    Dir::To => idx - *left,
                    Dir::Downto => *left - idx,
                };
                if pos < 0 || *elem_bytes == 0 {
                    return None;
                }
                let off = base_off + (pos as u32).saturating_mul(*elem_bytes as u32);
                Some((off, (*elem_bytes).max(elem.byte_size()).max(1) as u32))
            }
            Expr::Slice { prefix, range } => {
                let ValueLayout::Array {
                    left,
                    dir,
                    elem_bytes,
                    ..
                } = layout
                else {
                    return None;
                };
                if !matches!(hir.expr(*prefix).kind, Expr::Name(_)) {
                    return None;
                }
                let (sl, sdir, sr) = eval_range(
                    hir,
                    range,
                    cenv,
                    &self.ws.types,
                    &self.ws.interner,
                    &funcs,
                    0,
                )?;
                let n = match sdir {
                    Dir::To => (sr - sl + 1).max(0) as u32,
                    Dir::Downto => (sl - sr + 1).max(0) as u32,
                };
                let start_pos = match dir {
                    Dir::To => sl - *left,
                    Dir::Downto => *left - sl,
                };
                if start_pos < 0 || *elem_bytes == 0 {
                    return None;
                }
                let off = (start_pos as u32).saturating_mul(*elem_bytes as u32);
                Some((off, n.saturating_mul(*elem_bytes as u32).max(1)))
            }
            Expr::Selected { prefix, field } => {
                let ValueLayout::Record { fields } = layout else {
                    return None;
                };
                if !matches!(hir.expr(*prefix).kind, Expr::Name(_)) {
                    return None;
                }
                let fname = self.ws.interner.resolve(*field);
                fields.iter().find(|(n, _, _)| n.eq_ignore_ascii_case(fname)).map(
                    |(_, foff, fl)| (*foff as u32, fl.byte_size().max(1) as u32),
                )
            }
            _ => None,
        }
    }

    fn resolve_expr_sig(&self, inst_id: InstId, hir: &FileHir, expr: ExprId) -> Option<SigId> {
        let name = self.expr_root_ident(hir, expr)?;
        let sym = self.ws.interner.lookup_vhdl(&name)?;
        self.resolve_inst_sig(inst_id, sym)
    }

    fn push_generate_scope(
        &mut self,
        parent: InstId,
        path: &str,
        entity_name: &str,
        span: Span,
    ) -> InstId {
        let id = InstId(self.instances.len() as u32);
        self.instances.push(Instance {
            id,
            parent: Some(parent),
            path: path.to_owned(),
            entity_name: entity_name.to_owned(),
            arch_name: None,
            is_generate_scope: true,
            generics: HashMap::default(),
            ports: Vec::new(),
            signals: Vec::new(),
            local_signals: HashMap::default(),
            local_consts: HashMap::default(),
            local_const_exprs: HashMap::default(),
            local_enums: HashMap::default(),
            local_funcs: HashMap::default(),
            children: Vec::new(),
            span,
        });
        self.path_to_inst.insert(path.to_owned(), id);
        self.instances[parent.0 as usize].children.push(id);
        id
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_unmapped_component_generic_defaults(
        &self,
        inst_hir: &FileHir,
        comp_name: Symbol,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        child_generics: &mut HashMap<String, ConstVal>,
        child_type_overrides: &HashMap<String, TypeId>,
    ) {
        let mut apply = |hir: &FileHir, generics: &[InterfaceDecl]| {
            let funcs = self.ws.collect_all_const_funcs();
            for g in generics {
                if !matches!(g.iface_kind, forkline_hir::InterfaceKind::Object) {
                    continue;
                }
                let Some(def_e) = g.default else {
                    continue;
                };
                let gty = g.subtype.type_mark.last().and_then(|tm| {
                    scopes
                        .lookup_type(*tm)
                        .or_else(|| lookup_type_in_arena(&self.ws.types, *tm))
                });
                for &s in &g.names {
                    let fname = self.ws.interner.resolve(s).to_owned();
                    if child_generics.contains_key(&fname)
                        || child_type_overrides.contains_key(&fname)
                    {
                        continue;
                    }
                    if let Some(val) = eval_const_expr(
                        hir,
                        def_e,
                        cenv,
                        &self.ws.types,
                        &self.ws.interner,
                        &funcs,
                        0,
                    ) {
                        let val = if let Some(ty) = gty {
                            apply_declared_const_type(val, ty, &self.ws.types, &self.ws.interner)
                        } else {
                            val
                        };
                        child_generics.insert(fname, val);
                    }
                }
            }
        };
        if let Some(gens) = component_generics_in_file(inst_hir, comp_name) {
            apply(inst_hir, gens);
            return;
        }
        for f in &self.ws.files {
            if let Some(gens) = component_generics_in_file(f.as_ref(), comp_name) {
                apply(f.as_ref(), gens);
                return;
            }
        }
    }

    fn eval_generic_subelement_index(
        &self,
        hir: &FileHir,
        formal: ExprId,
        cenv: &ConstEnv,
    ) -> Option<i64> {
        let Expr::IndexedOrCall { args, .. } = &hir.expr(formal).kind else {
            return None;
        };
        if args.len() != 1 {
            return None;
        }
        let ae = args[0].actual?;
        let funcs = self.ws.collect_all_const_funcs();
        eval_const_expr(hir, ae, cenv, &self.ws.types, &self.ws.interner, &funcs, 0)?
            .as_int()
    }

    /// After an unconstrained port inherits its actual's type, put that type
    /// back into the current scope so later `'subtype` declarations see the
    /// actual bounds (NVC issue851 / wave11 / gna issue1857).
    fn rebind_port_object_type(
        &self,
        scopes: &mut ScopeStack,
        cenv: &mut ConstEnv,
        psym: Symbol,
        ty: TypeId,
    ) {
        scopes.current_mut().objects.insert(psym, ty);
        if let Some(bounds) = self.ws.types.effective_index_bounds(ty)
            && let Some(ArrayBound::Constrained { left, dir, right }) = bounds.first()
        {
            cenv.array_bounds.insert(psym, (*left, *dir, *right));
        }
    }

    fn constrain_unconstrained_port_from_actual(
        &mut self,
        parent_id: InstId,
        child_sig: SigId,
        hir: &FileHir,
        actual_e: ExprId,
        cenv: &ConstEnv,
    ) {
        let child_ty = self.signals[child_sig.0 as usize].ty;
        if !self.ws.types.is_unconstrained_array(child_ty) {
            return;
        }
        let Some((psig, sub)) =
            self.resolve_static_subtarget(parent_id, hir, actual_e, Some(cenv))
        else {
            return;
        };
        let (layout, bytes, width) = if let Some((_off, fl)) = sub {
            let bytes = fl.byte_size().max(1);
            (fl, bytes, None)
        } else {
            let a = &self.signals[psig.0 as usize];
            (a.layout.clone(), a.state_bytes.max(1), a.width)
        };
        {
            let child = &self.signals[child_sig.0 as usize];
            if !matches!(child.layout, ValueLayout::Scalar { bits: 1, .. })
                && child.state_bytes >= bytes
            {
                return;
            }
        }
        let child = &mut self.signals[child_sig.0 as usize];
        child.layout = layout;
        child.state_bytes = bytes;
        if width.is_some() {
            child.width = width;
        }
        child.state_offset = self.next_state_offset;
        self.next_state_offset += bytes;
    }

    #[allow(clippy::too_many_arguments)]

    /// Allocate a block's port signals and wire its port map (IEEE 1076 §11.2).
    /// Kept out of `elab_conc_stmts` so that function's stack frame stays small
    /// enough for the 400-deep generate/block fuzz cases on the default stack.
    #[inline(never)]
    fn elab_block_ports(
        &mut self,
        parent_id: InstId,
        parent_path: &str,
        file_idx: usize,
        blk_inst: InstId,
        scope_path: &str,
        hir: &FileHir,
        cenv: &mut ConstEnv,
        ports: &[InterfaceDecl],
        port_map: &[Assoc],
        scopes: &mut ScopeStack,
        span: Span,
    ) {
        for p in ports {
            let mode = p.mode.unwrap_or(PortMode::In);
            let (_, line) = self.span_file_line(p.span);
            let init_expr = p.default.map(|e| (file_idx, e));
            for &psym in &p.names {
                let mut ty = scopes
                    .lookup_object(psym)
                    .unwrap_or(self.ws.builtins.std_logic);
                // Unconstrained array ports inherit bounds from a signal actual
                // (nf59), then the scope is updated so later `'subtype` decls
                // and record fields see those bounds.
                if p.subtype.index_constraints.is_empty()
                    && let Some(actual_e) = port_actual_for(ports, port_map, hir, psym)
                    && let forkline_hir::Expr::Name(asym) = hir.expr(actual_e).kind
                    && let Some(psig) = self.resolve_inst_sig(parent_id, asym)
                {
                    let fl = self.build_layout(ty, 0);
                    let actual_is_array = matches!(
                        self.signals[psig.0 as usize].layout,
                        ValueLayout::Array { .. }
                    );
                    let formal_empty_or_scalar = match &fl {
                        ValueLayout::Array { left, dir, right, .. } => match dir {
                            Dir::To => *right < *left,
                            Dir::Downto => *left < *right,
                        },
                        _ => actual_is_array,
                    };
                    if formal_empty_or_scalar {
                        ty = self.signals[psig.0 as usize].ty;
                    }
                }
                self.rebind_port_object_type(scopes, cenv, psym, ty);
                let sig_id = self.alloc_signal(
                    blk_inst,
                    scope_path,
                    psym,
                    ty,
                    true,
                    Some(mode),
                    init_expr,
                    p.span,
                );
                let width = self.signals[sig_id.0 as usize].width;
                let pname = self.ws.interner.resolve(psym).to_owned();
                self.instances[blk_inst.0 as usize].ports.push(PortInfo {
                    name: pname,
                    mode,
                    width,
                    ty,
                    sig_id,
                    line,
                });
            }
        }
        if !port_map.is_empty() {
            self.wire_port_map(
                parent_id,
                parent_path,
                file_idx,
                blk_inst,
                scope_path,
                hir,
                cenv,
                port_map,
                None,
                span,
            );
        }
    }

    fn wire_port_map(
        &mut self,
        parent_id: InstId,
        parent_path: &str,
        parent_file_idx: usize,
        child_id: InstId,
        child_path: &str,
        hir: &FileHir,
        cenv: &ConstEnv,
        port_map: &[Assoc],
        bindings_override: Option<&[(String, ExprId)]>,
        span: Span,
    ) {
        let (_, line) = self.span_file_line(span);
        let child_ports: Vec<(String, PortMode, SigId)> = self.instances[child_id.0 as usize]
            .ports
            .iter()
            .map(|p| (p.name.clone(), p.mode, p.sig_id))
            .collect();

        // When a configuration port map is present, `bindings_override` already
        // maps entity formals to instance actuals (component formal → actual).
        let use_override = bindings_override.is_some();
        let over = bindings_override.unwrap_or(&[]);
        let n = if use_override { over.len() } else { port_map.len() };
        for pos in 0..n {
            let (formal_info, actual_e, assoc_span, formal_expr) = if use_override {
                let (fname, actual_e) = &over[pos];
                let info = child_ports.iter().find(|(pn, _, _)| pn == fname).cloned();
                (info, Some(*actual_e), span, None)
            } else {
                let assoc = &port_map[pos];
                let formal_info = if let Some(f) = assoc.formal {
                    let fname = self.expr_root_ident(hir, f);
                    fname
                        .and_then(|n| child_ports.iter().find(|(pn, _, _)| *pn == n).cloned())
                        .or_else(|| {
                            // IEEE 1076-2008 §6.5.7.1: formal port conversion `conv_fn(port)`
                            if let Expr::IndexedOrCall { args, .. } = &hir.expr(f).kind
                                && args.len() == 1
                                && let Some(ae) = args[0].actual
                                && let Some(inner_name) = self.expr_root_ident(hir, ae)
                            {
                                return child_ports
                                    .iter()
                                    .find(|(pn, _, _)| *pn == inner_name)
                                    .cloned();
                            }
                            None
                        })
                } else {
                    child_ports.get(pos).cloned()
                };
                (formal_info, assoc.actual, assoc.span, assoc.formal)
            };
            let (Some((pname, mode, child_sig)), Some(actual_e)) = (formal_info, actual_e)
            else {
                continue;
            };
            self.constrain_unconstrained_port_from_actual(
                parent_id,
                child_sig,
                hir,
                actual_e,
                cenv,
            );
            let assoc_formal = formal_expr;
            let delayed = !use_override && port_map.get(pos).is_some_and(|a| a.delayed);
            // Elaboration-time static width check for direct signal-to-port bindings (`port => sig`).
            if self.ws.strict_sema
                && assoc_formal
                    .is_none_or(|f| matches!(hir.expr(f).kind, Expr::Name(_)))
                && let Expr::Name(asym) = hir.expr(actual_e).kind
                    && let Some(psig) = self.resolve_inst_sig(parent_id, asym)
                        && let (
                            ValueLayout::Array {
                                left: cl,
                                dir: cd,
                                right: cr,
                                ..
                            },
                            ValueLayout::Array {
                                left: pl,
                                dir: pd,
                                right: pr,
                                ..
                            },
                        ) = (
                            &self.signals[child_sig.0 as usize].layout,
                            &self.signals[psig.0 as usize].layout,
                        ) {
                            let clen: i128 = match cd {
                                Dir::To => (*cr as i128) - (*cl as i128) + 1,
                                Dir::Downto => (*cl as i128) - (*cr as i128) + 1,
                            };
                            let plen: i128 = match pd {
                                Dir::To => (*pr as i128) - (*pl as i128) + 1,
                                Dir::Downto => (*pl as i128) - (*pr as i128) + 1,
                            };
                            if clen.max(0) != plen.max(0) {
                                self.diags.error(
                                    "E_WIDTH_MISMATCH",
                                    assoc_span,
                                    format!(
                                        "port map width mismatch for port `{pname}`: formal has length {clen}, actual `{}` has length {plen}",
                                        self.signals[psig.0 as usize].display_name
                                    ),
                                );
                            }
                        }
            let child_net = format!("{child_path}.{pname}");
            let mut reads = Vec::new();
            let mut ops = Vec::new();
            self.collect_expr_reads(hir, actual_e, &mut reads, &mut ops);

            // Emit executable zero-delay PortAssign process for simulation!
            match mode {
                PortMode::In => {
                    let mut sens = Vec::new();
                    for r in &reads {
                        if let Some(sym) = self.ws.interner.lookup_vhdl(r)
                            && let Some(psig) = self.resolve_inst_sig(parent_id, sym)
                                && !sens.contains(&psig) {
                                    sens.push(psig);
                                }
                    }
                    let pid = ProcId(self.processes.len() as u32);
                    let expr_span = hir.expr(actual_e).span;
                    let site_span = if expr_span == Span::DUMMY { span } else { expr_span };
                    if !sens.is_empty() {
                        let aid = AssignId(self.assign_sites.len() as u32);
                        self.assign_sites.push(AssignSite {
                            id: aid,
                            proc: pid,
                            inst: child_id,
                            target_sig: child_sig,
                            file_idx: parent_file_idx,
                            span: site_span,
                            read_sigs: sens.clone(),
                            is_clocked: false,
                        });
                    }
                    let dst_sub = assoc_formal
                        .and_then(|fe| self.resolve_static_subtarget(child_id, hir, fe, Some(cenv)))
                        .and_then(|(_, sub)| sub);
                    self.processes.push(ElabProcess {
                        id: pid,
                        inst: child_id,
                        file_idx: parent_file_idx,
                        name: format!("{child_net}<=port_in"),
                        sensitivity: ElabSensitivity::Signals(sens),
                        sens_slices: Vec::new(),
                        kind: ElabProcKind::PortAssign {
                            dst_sig: child_sig,
                            dst_sub,
                            src_inst: parent_id,
                            src_file_idx: parent_file_idx,
                            src_expr: actual_e,
                            formal_span: assoc_formal.map_or(Span::DUMMY, |f| hir.expr(f).span),
                        },
                        span,
                        postponed: false,
                        delayed_port: delayed,
                    });
                }
                PortMode::Out | PortMode::Buffer => {
                    if let Some((psig, sub_opt)) =
                        self.resolve_static_subtarget(parent_id, hir, actual_e, Some(cenv))
                    {
                        let pid = ProcId(self.processes.len() as u32);
                        let (src_file_idx, src_expr) = match assoc_formal {
                            Some(fe) if !matches!(hir.expr(fe).kind, Expr::Name(_)) => {
                                (parent_file_idx, fe)
                            }
                            _ => self.hir_name_for_port(child_id, &pname),
                        };
                        self.processes.push(ElabProcess {
                            id: pid,
                            inst: parent_id,
                            file_idx: parent_file_idx,
                            name: format!("{parent_path}.{pname}<=port_out"),
                            sensitivity: ElabSensitivity::Signals(vec![child_sig]),
                            sens_slices: Vec::new(),
                            kind: ElabProcKind::PortAssign {
                                dst_sig: psig,
                                dst_sub: sub_opt,
                                src_inst: child_id,
                                src_file_idx,
                                src_expr,
                                formal_span: assoc_formal.map_or(Span::DUMMY, |f| hir.expr(f).span),
                            },
                            span,
                            postponed: false,
                        delayed_port: delayed,
                        });
                    }
                }
                PortMode::InOut | PortMode::Linkage | PortMode::View(_) => {
                    // Actual may be a conversion function / type conversion (`conv(S2)`).
                    // Resolve the underlying object so the association is still wired.
                    let actual_obj =
                        self.unwrap_conversion_actual(parent_id, hir, actual_e);
                    if let Some(psig) = self.resolve_expr_sig(parent_id, hir, actual_obj) {
                        let pid_in = ProcId(self.processes.len() as u32);
                        self.processes.push(ElabProcess {
                            id: pid_in,
                            inst: child_id,
                            file_idx: parent_file_idx,
                            name: format!("{child_net}<=port_inout"),
                            sensitivity: ElabSensitivity::Signals(vec![psig]),
                            sens_slices: Vec::new(),
                            kind: ElabProcKind::PortAssign {
                                dst_sig: child_sig,
                                dst_sub: None,
                                src_inst: parent_id,
                                src_file_idx: parent_file_idx,
                                src_expr: actual_e,
                                formal_span: assoc_formal.map_or(Span::DUMMY, |f| hir.expr(f).span),
                            },
                            span,
                            postponed: false,
                        delayed_port: delayed,
                        });
                    }
                    // IEEE 1076-2008 §6.5.7.1: formal conversion on an inout/buffer/out
                    // port also drives the actual: `scalar_complex(F2) => complex_scalar(S2)`.
                    // Leave plain inout associations unchanged (in-direction PortAssign only).
                    let formal_is_conv = assoc_formal.is_some_and(|fe| {
                        self.expr_is_port_conversion(child_id, hir, fe)
                    });
                    if formal_is_conv
                        && let Some((psig, sub_opt)) = self.resolve_static_subtarget(
                            parent_id,
                            hir,
                            actual_obj,
                            Some(cenv),
                        )
                    {
                        let pid = ProcId(self.processes.len() as u32);
                        let (src_file_idx, src_expr) = match assoc_formal {
                            Some(fe) if !matches!(hir.expr(fe).kind, Expr::Name(_)) => {
                                (parent_file_idx, fe)
                            }
                            _ => self.hir_name_for_port(child_id, &pname),
                        };
                        self.processes.push(ElabProcess {
                            id: pid,
                            inst: parent_id,
                            file_idx: parent_file_idx,
                            name: format!("{parent_path}.{pname}<=port_out"),
                            sensitivity: ElabSensitivity::Signals(vec![child_sig]),
                            sens_slices: Vec::new(),
                            kind: ElabProcKind::PortAssign {
                                dst_sig: psig,
                                dst_sub: sub_opt,
                                src_inst: child_id,
                                src_file_idx,
                                src_expr,
                                formal_span: assoc_formal.map_or(Span::DUMMY, |f| hir.expr(f).span),
                            },
                            span,
                            postponed: false,
                        delayed_port: delayed,
                        });
                    }
                }
            }

            for r in reads {
                let parent_net = self
                    .ws
                    .interner
                    .lookup_vhdl(&r)
                    .and_then(|sym| self.resolve_inst_sig(parent_id, sym))
                    .map(|sid| self.signals[sid.0 as usize].path.to_ascii_lowercase())
                    .unwrap_or_else(|| format!("{parent_path}.{r}"));
                self.port_conns.push(PortConn {
                    parent_net: parent_net.clone(),
                    child_net: child_net.clone(),
                    child_mode: mode,
                    line,
                });
                match mode {
                    PortMode::In => {
                        self.connections
                            .entry(child_net.clone())
                            .or_default()
                            .push(parent_net);
                    }
                    PortMode::Out | PortMode::Buffer => {
                        self.connections
                            .entry(parent_net)
                            .or_default()
                            .push(child_net.clone());
                    }
                    PortMode::InOut | PortMode::Linkage | PortMode::View(_) => {
                        self.connections
                            .entry(child_net.clone())
                            .or_default()
                            .push(parent_net.clone());
                        self.connections
                            .entry(parent_net)
                            .or_default()
                            .push(child_net.clone());
                    }
                }
            }
        }
    }

    fn hir_name_for_port(&mut self, _child_id: InstId, pname: &str) -> (usize, ExprId) {
        let sym = self.ws.interner.intern_vhdl(pname);
        for (fidx, f) in self.ws.files.iter().enumerate() {
            for (eidx, enode) in f.exprs.iter().enumerate() {
                if matches!(enode.kind, Expr::Name(s) if s == sym) {
                    return (fidx, ExprId(eidx as u32));
                }
            }
        }
        for (eidx, enode) in self.synth_port_hir.exprs.iter().enumerate() {
            if matches!(enode.kind, Expr::Name(s) if s == sym) {
                return (self.ws.files.len(), ExprId(eidx as u32));
            }
        }
        let eid = self
            .synth_port_hir
            .alloc_expr(Expr::Name(sym), Span::DUMMY);
        (self.ws.files.len(), eid)
    }

    fn walk_seq_stmts(&mut self, hir: &FileHir, stmts: &[SeqStmt], ctx: &mut DriverWalkCtx<'_>) {
        self.walk_seq_stmts_bounded(hir, stmts, ctx, 0);
    }

    fn walk_seq_stmts_bounded(
        &mut self,
        hir: &FileHir,
        stmts: &[SeqStmt],
        ctx: &mut DriverWalkCtx<'_>,
        depth: usize,
    ) {
        if depth > MAX_ELAB_AST_DEPTH {
            return;
        }
        for stmt in stmts {
            match stmt {
                SeqStmt::SigAssign {
                    target,
                    waveforms,
                    span,
                } => {
                    let mut rhs = Vec::new();
                    let mut cond = ctx.conds.clone();
                    let mut ops = Vec::new();
                    let mut value = None;
                    for wf in waveforms {
                        if let Some(v) = wf.value {
                            self.collect_expr_reads(hir, v, &mut rhs, &mut ops);
                            if value.is_none() {
                                value = self.expr_simple_value(hir, v);
                            }
                        }
                        if let Some(c) = wf.cond {
                            self.collect_expr_reads(hir, c, &mut cond, &mut ops);
                        }
                    }
                    self.record_assign_site(
                        ctx.proc,
                        ctx.inst_id,
                        ctx.file_idx,
                        hir,
                        *target,
                        *span,
                        &rhs,
                        &cond,
                        ctx.clk.is_some(),
                        ctx.clk.as_deref(),
                    );
                    self.record_driver(
                        ctx.inst_id,
                        ctx.inst_path,
                        hir,
                        *target,
                        *span,
                        rhs,
                        cond,
                        ctx.seq,
                        ctx.clk.clone(),
                        ctx.edge.clone(),
                        ctx.areset.clone(),
                        ctx.proc_name,
                        "sig",
                        value,
                        ctx.case_alts.clone(),
                        ops,
                    );
                }
                SeqStmt::If {
                    cond,
                    then_stmts,
                    elsifs,
                    else_stmts,
                    ..
                } => {
                    // Detect `rising_edge(clk)` / `falling_edge(clk)` / `clk'event and clk = '1'`
                    if let Some((clk_name, edge_str)) = self.detect_clock_edge(hir, *cond) {
                        let prev_seq = ctx.seq;
                        let prev_clk = ctx.clk.replace(clk_name);
                        let prev_edge = ctx.edge.replace(edge_str);
                        ctx.seq = true;
                        self.walk_seq_stmts_bounded(hir, then_stmts, ctx, depth + 1);
                        ctx.seq = prev_seq;
                        ctx.clk = prev_clk;
                        ctx.edge = prev_edge;
                    } else {
                        // Check async-reset pattern: `if i_rst = '1' then ... elsif rising_edge(i_clk) then ...`
                        let has_clocked_elsif = elsifs
                            .iter()
                            .any(|(ec, _)| self.detect_clock_edge(hir, *ec).is_some());
                        let mut cond_reads = Vec::new();
                        let mut ops = Vec::new();
                        self.collect_expr_reads(hir, *cond, &mut cond_reads, &mut ops);

                        let prev_cond_len = ctx.conds.len();
                        let prev_areset = ctx.areset.clone();
                        let prev_seq = ctx.seq;
                        if has_clocked_elsif {
                            ctx.seq = true;
                            ctx.areset = cond_reads.first().cloned();
                        }
                        for r in &cond_reads {
                            if !ctx.conds.contains(r) {
                                ctx.conds.push(r.clone());
                            }
                        }
                        self.walk_seq_stmts_bounded(hir, then_stmts, ctx, depth + 1);
                        ctx.conds.truncate(prev_cond_len);
                        ctx.areset = prev_areset;
                        ctx.seq = prev_seq;
                    }

                    for (ec, eb) in elsifs {
                        if let Some((clk_name, edge_str)) = self.detect_clock_edge(hir, *ec) {
                            let prev_seq = ctx.seq;
                            let prev_clk = ctx.clk.replace(clk_name);
                            let prev_edge = ctx.edge.replace(edge_str);
                            ctx.seq = true;
                            self.walk_seq_stmts_bounded(hir, eb, ctx, depth + 1);
                            ctx.seq = prev_seq;
                            ctx.clk = prev_clk;
                            ctx.edge = prev_edge;
                        } else {
                            let prev_cond_len = ctx.conds.len();
                            let mut ops = Vec::new();
                            self.collect_expr_reads(hir, *ec, &mut ctx.conds, &mut ops);
                            self.walk_seq_stmts_bounded(hir, eb, ctx, depth + 1);
                            ctx.conds.truncate(prev_cond_len);
                        }
                    }

                    if !else_stmts.is_empty() {
                        self.walk_seq_stmts_bounded(hir, else_stmts, ctx, depth + 1);
                    }
                }
                SeqStmt::Case { selector, alts, .. } => {
                    let prev_cond_len = ctx.conds.len();
                    let mut ops = Vec::new();
                    self.collect_expr_reads(hir, *selector, &mut ctx.conds, &mut ops);
                    let sel_name = self.expr_root_ident(hir, *selector);
                    for (choices, body) in alts {
                        let prev_case_len = ctx.case_alts.len();
                        for ch in choices {
                            if let Choice::Expr(ce) = ch
                                && let Some(v) = self.expr_simple_value(hir, *ce) {
                                    if let Some(ref sn) = sel_name {
                                        ctx.case_alts.push(format!("{sn}={v}"));
                                    } else {
                                        ctx.case_alts.push(v);
                                    }
                                }
                        }
                        self.walk_seq_stmts_bounded(hir, body, ctx, depth + 1);
                        ctx.case_alts.truncate(prev_case_len);
                    }
                    ctx.conds.truncate(prev_cond_len);
                }
                SeqStmt::Loop { body, .. } => {
                    self.walk_seq_stmts_bounded(hir, body, ctx, depth + 1);
                }
                _ => {}
            }
        }
    }

    fn detect_clock_edge(&self, hir: &FileHir, expr: ExprId) -> Option<(String, String)> {
        self.detect_clock_edge_bounded(hir, expr, 0)
    }

    fn detect_clock_edge_bounded(
        &self,
        hir: &FileHir,
        expr: ExprId,
        depth: usize,
    ) -> Option<(String, String)> {
        if depth > MAX_ELAB_AST_DEPTH {
            return None;
        }
        match &hir.expr(expr).kind {
            Expr::Paren(inner) => self.detect_clock_edge_bounded(hir, *inner, depth + 1),
            Expr::IndexedOrCall { prefix, args } => {
                let fn_name = self.expr_root_ident(hir, *prefix)?;
                if fn_name == "rising_edge" || fn_name == "falling_edge" {
                    let clk = args
                        .first()
                        .and_then(|a| a.actual)
                        .and_then(|e| self.expr_root_ident(hir, e))?;
                    let edge = if fn_name == "rising_edge" {
                        "rising"
                    } else {
                        "falling"
                    };
                    return Some((clk, edge.to_owned()));
                }
                None
            }
            Expr::Binary {
                op: BinaryOp::And,
                lhs,
                rhs,
            } => {
                // `clk'event and clk = '1'`
                if let Expr::Attr { prefix, attr, .. } = hir.expr(*lhs).kind
                    && self.ws.interner.resolve(attr) == "event"
                        && let Some(clk) = self.expr_root_ident(hir, prefix) {
                            let edge = match &hir.expr(*rhs).kind {
                                Expr::Binary {
                                    op: BinaryOp::Eq,
                                    rhs: lit,
                                    ..
                                } if matches!(hir.expr(*lit).kind, Expr::CharLit('0')) => "falling",
                                _ => "rising",
                            };
                            return Some((clk, edge.to_owned()));
                        }
                None
            }
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn record_driver(
        &mut self,
        inst_id: InstId,
        inst_path: &str,
        hir: &FileHir,
        target: ExprId,
        span: Span,
        rhs: Vec<String>,
        cond: Vec<String>,
        seq: bool,
        clk: Option<String>,
        edge: Option<String>,
        areset: Option<String>,
        proc_name: &str,
        kind: &'static str,
        value: Option<String>,
        case_alts: Vec<String>,
        ops: Vec<String>,
    ) {
        let Some((local, field, indexed)) = self.extract_target(hir, target) else {
            return;
        };
        let (file, line) = self.span_file_line(span);
        let target_path = format!("{inst_path}.{local}");
        self.drivers.push(DriverEdge {
            inst: inst_id,
            target_path,
            target_local: local,
            field,
            file,
            line,
            rhs,
            cond,
            seq,
            clk,
            edge,
            areset,
            proc_name: proc_name.to_owned(),
            kind,
            value,
            case_alts,
            ops,
            indexed,
        });
    }

    #[allow(clippy::too_many_arguments)]
    fn record_assign_site(
        &mut self,
        proc: ProcId,
        inst: InstId,
        file_idx: usize,
        hir: &FileHir,
        target: ExprId,
        span: Span,
        read_names: &[String],
        cond_names: &[String],
        is_clocked: bool,
        clk_name: Option<&str>,
    ) {
        let Some((local, _, _)) = self.extract_target(hir, target) else {
            return;
        };
        let Some(tsym) = self.ws.interner.lookup_vhdl(&local) else {
            return;
        };
        let Some(target_sig) = self.resolve_inst_sig(inst, tsym) else {
            return;
        };
        let clk_sig = clk_name
            .and_then(|c| self.ws.interner.lookup_vhdl(c))
            .and_then(|sym| self.resolve_inst_sig(inst, sym));
        let mut read_sigs = Vec::new();
        for name in read_names.iter().chain(cond_names.iter()) {
            let Some(sym) = self.ws.interner.lookup_vhdl(name) else {
                continue;
            };
            let Some(sid) = self.resolve_inst_sig(inst, sym) else {
                continue;
            };
            // Keep self-dependencies (e.g. `r_cnt <= r_cnt + 1`) so causal slicing walks
            // through accumulators/FSMs, while excluding the clock edge trigger itself.
            if clk_sig == Some(sid) || read_sigs.contains(&sid) {
                continue;
            }
            read_sigs.push(sid);
        }
        let id = AssignId(self.assign_sites.len() as u32);
        self.assign_sites.push(AssignSite {
            id,
            proc,
            inst,
            target_sig,
            file_idx,
            span,
            read_sigs,
            is_clocked,
        });
    }

    fn extract_target(&self, hir: &FileHir, expr: ExprId) -> Option<(String, Option<String>, bool)> {
        self.extract_target_bounded(hir, expr, 0)
    }

    fn extract_target_bounded(
        &self,
        hir: &FileHir,
        expr: ExprId,
        depth: usize,
    ) -> Option<(String, Option<String>, bool)> {
        if depth > MAX_ELAB_AST_DEPTH {
            return None;
        }
        match &hir.expr(expr).kind {
            Expr::Name(s) => Some((self.ws.interner.resolve(*s).to_owned(), None, false)),
            Expr::Selected { prefix, field } => {
                let (root, prev_f, idx) = self.extract_target_bounded(hir, *prefix, depth + 1)?;
                let f = self.ws.interner.resolve(*field).to_owned();
                let merged = match prev_f {
                    Some(p) => Some(format!("{p}.{f}")),
                    None => Some(f),
                };
                Some((root, merged, idx))
            }
            Expr::IndexedOrCall { prefix, args } => {
                let (root, f, _) = self.extract_target_bounded(hir, *prefix, depth + 1)?;
                let non_const_idx = args.iter().any(|a| {
                    a.actual
                        .is_some_and(|e| !matches!(hir.expr(e).kind, Expr::IntLit(_)))
                });
                Some((root, f, non_const_idx))
            }
            Expr::Slice { prefix, .. } => self.extract_target_bounded(hir, *prefix, depth + 1),
            _ => None,
        }
    }

    /// §7.3.2.2: make the component's local generics (instance actual or component
    /// default) visible in `cenv` so a binding generic map can read them. Returns
    /// the previous bindings for `restore_component_generics`.
    #[inline(never)]
    fn bind_component_generics(
        &self,
        hir: &FileHir,
        comp: Symbol,
        generic_map: &[forkline_hir::Assoc],
        cenv: &mut ConstEnv,
    ) -> Vec<(Symbol, Option<ConstVal>)> {
        let mut saved = Vec::new();
        let Some(cgens) = component_generics_in_file(hir, comp) else {
            return saved;
        };
        let funcs = self.ws.collect_all_const_funcs();
        let flat: Vec<(Symbol, Option<ExprId>)> = cgens
            .iter()
            .flat_map(|g| g.names.iter().map(move |&n| (n, g.default)))
            .collect();
        let mut vals: Vec<(Symbol, ConstVal)> = Vec::new();
        for (gi, (gname, gdef)) in flat.iter().enumerate() {
            let act = generic_map
                .iter()
                .enumerate()
                .find(|(p, a)| match a.formal {
                    Some(f) => self
                        .expr_root_ident(hir, f)
                        .is_some_and(|n| n.eq_ignore_ascii_case(self.ws.interner.resolve(*gname))),
                    None => *p == gi,
                })
                .and_then(|(_, a)| a.actual)
                .or(*gdef);
            if let Some(ae) = act
                && let Some(v) = eval_const_expr(hir, ae, cenv, &self.ws.types, &self.ws.interner, &funcs, 0)
            {
                vals.push((*gname, v));
            }
        }
        for (n, v) in vals {
            saved.push((n, cenv.values.get(&n).cloned()));
            cenv.insert(n, v);
        }
        saved
    }

    fn expr_root_ident(&self, hir: &FileHir, expr: ExprId) -> Option<String> {
        self.expr_root_ident_bounded(hir, expr, 0)
    }

    /// Peel a conversion function or type conversion (`conv(obj)`, `integer(obj)`)
    /// to the underlying association object. Array / slice names such as `s(0)`
    /// are left intact.
    fn unwrap_conversion_actual(&self, inst_id: InstId, hir: &FileHir, mut expr: ExprId) -> ExprId {
        for _ in 0..8 {
            match &hir.expr(expr).kind {
                Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } => expr = *inner,
                Expr::IndexedOrCall { prefix, args }
                    if args.len() == 1 && args[0].actual.is_some() =>
                {
                    if self.resolve_expr_sig(inst_id, hir, *prefix).is_some() {
                        return expr;
                    }
                    expr = args[0].actual.unwrap();
                }
                _ => return expr,
            }
        }
        expr
    }

    /// Formal `conv_fn(port)` (prefix is not the port itself).
    fn expr_is_port_conversion(&self, inst_id: InstId, hir: &FileHir, expr: ExprId) -> bool {
        match &hir.expr(expr).kind {
            Expr::IndexedOrCall { prefix, args } if args.len() == 1 => {
                self.resolve_expr_sig(inst_id, hir, *prefix).is_none()
            }
            _ => false,
        }
    }

    fn expr_root_ident_bounded(&self, hir: &FileHir, expr: ExprId, depth: usize) -> Option<String> {
        if depth > MAX_ELAB_AST_DEPTH {
            return None;
        }
        match &hir.expr(expr).kind {
            Expr::Name(s) => Some(self.ws.interner.resolve(*s).to_owned()),
            Expr::Selected { prefix, .. }
            | Expr::IndexedOrCall { prefix, .. }
            | Expr::Slice { prefix, .. }
            | Expr::Attr { prefix, .. } => self.expr_root_ident_bounded(hir, *prefix, depth + 1),
            Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } => {
                self.expr_root_ident_bounded(hir, *inner, depth + 1)
            }
            _ => None,
        }
    }

    fn expr_simple_value(&self, hir: &FileHir, expr: ExprId) -> Option<String> {
        self.expr_simple_value_bounded(hir, expr, 0)
    }

    fn expr_simple_value_bounded(
        &self,
        hir: &FileHir,
        expr: ExprId,
        depth: usize,
    ) -> Option<String> {
        if depth > MAX_ELAB_AST_DEPTH {
            return None;
        }
        match &hir.expr(expr).kind {
            Expr::Name(s) => Some(self.ws.interner.display(*s).to_owned()),
            Expr::IntLit(n) => Some(n.to_string()),
            Expr::CharLit(c) => Some(format!("'{c}'")),
            Expr::StringLit(s) => Some(format!("\"{s}\"")),
            Expr::BitStringLit(s) => Some(s.clone()),
            Expr::Paren(inner) => self.expr_simple_value_bounded(hir, *inner, depth + 1),
            _ => None,
        }
    }

    fn collect_expr_reads(
        &self,
        hir: &FileHir,
        expr: ExprId,
        reads: &mut Vec<String>,
        ops: &mut Vec<String>,
    ) {
        self.collect_expr_reads_bounded(hir, expr, reads, ops, 0);
    }

    fn collect_expr_reads_bounded(
        &self,
        hir: &FileHir,
        expr: ExprId,
        reads: &mut Vec<String>,
        ops: &mut Vec<String>,
        depth: usize,
    ) {
        if depth > MAX_ELAB_AST_DEPTH {
            return;
        }
        match &hir.expr(expr).kind {
            Expr::Name(s) => {
                let n = self.ws.interner.resolve(*s);
                if !is_builtin_fn_or_lit(n) && !reads.iter().any(|x| x == n) {
                    reads.push(n.to_owned());
                }
            }
            Expr::Selected { prefix, .. } => {
                self.collect_expr_reads_bounded(hir, *prefix, reads, ops, depth + 1);
            }
            Expr::IndexedOrCall { prefix, args } => {
                if let Some(fn_name) = self.expr_root_ident_bounded(hir, *prefix, depth + 1) {
                    if matches!(
                        fn_name.as_str(),
                        "shift_left" | "shift_right" | "rotate_left" | "rotate_right"
                    ) || fn_name.contains("gray")
                    {
                        if !ops.contains(&fn_name) {
                            ops.push(fn_name);
                        }
                    } else if !is_builtin_fn_or_lit(&fn_name)
                        && !reads.iter().any(|x| x == &fn_name)
                    {
                        reads.push(fn_name);
                    }
                }
                for a in args {
                    if let Some(act) = a.actual {
                        self.collect_expr_reads_bounded(hir, act, reads, ops, depth + 1);
                    }
                }
            }
            Expr::Slice { prefix, range } => {
                self.collect_expr_reads_bounded(hir, *prefix, reads, ops, depth + 1);
                if let RangeHir::Bounds { lhs, rhs, .. } = range {
                    self.collect_expr_reads_bounded(hir, *lhs, reads, ops, depth + 1);
                    self.collect_expr_reads_bounded(hir, *rhs, reads, ops, depth + 1);
                }
            }
            Expr::Attr { prefix, arg, .. } => {
                self.collect_expr_reads_bounded(hir, *prefix, reads, ops, depth + 1);
                if let Some(a) = arg {
                    self.collect_expr_reads_bounded(hir, *a, reads, ops, depth + 1);
                }
            }
            Expr::Unary { rhs, .. } => {
                self.collect_expr_reads_bounded(hir, *rhs, reads, ops, depth + 1);
            }
            Expr::Binary { op, lhs, rhs } => {
                let op_tag = match op {
                    BinaryOp::Xor => Some("xor"),
                    BinaryOp::Sll => Some("sll"),
                    BinaryOp::Srl => Some("srl"),
                    BinaryOp::Concat => Some("&"),
                    _ => None,
                };
                if let Some(t) = op_tag
                    && !ops.iter().any(|x| x == t)
                {
                    ops.push(t.to_owned());
                }
                self.collect_expr_reads_bounded(hir, *lhs, reads, ops, depth + 1);
                self.collect_expr_reads_bounded(hir, *rhs, reads, ops, depth + 1);
            }
            Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } | Expr::Allocator(inner) => {
                self.collect_expr_reads_bounded(hir, *inner, reads, ops, depth + 1);
            }
            Expr::Aggregate(elems) => {
                for el in elems {
                    self.collect_expr_reads_bounded(hir, el.value, reads, ops, depth + 1);
                }
            }
            _ => {}
        }
    }

    fn extract_fsms(&mut self, inst_id: InstId, entity_name: &str) {
        let sig_ids = self.instances[inst_id.0 as usize].signals.clone();
        let inst_path = self.instances[inst_id.0 as usize].path.clone();

        for sid in sig_ids {
            let sig = self.signals[sid.0 as usize].clone();
            let base = self.ws.types.base_of(sig.ty);
            let TypeKind::Enum { name, lits } = self.ws.types.get(base) else {
                continue;
            };
            // Skip standard scalar enums (`std_ulogic`, `bit`, `boolean`, `character`, `severity_level`)
            let tname = self.ws.interner.resolve(*name);
            if matches!(
                tname,
                "std_ulogic" | "bit" | "boolean" | "character" | "severity_level"
            ) {
                continue;
            }
            let states: Vec<String> = lits
                .iter()
                .filter_map(|l| match l {
                    EnumLit::Ident { raw, .. } => Some(raw.clone()),
                    EnumLit::Char(_) => None,
                })
                .collect();
            if states.len() < 2 {
                continue;
            }
            let state_lower: HashMap<String, String> = states
                .iter()
                .map(|s| (s.to_ascii_lowercase(), s.clone()))
                .collect();

            let mut transitions = Vec::new();
            let mut seen_edges: HashSet<(String, String)> = HashSet::default();
            for drv in &self.drivers {
                if drv.target_path != sig.path {
                    continue;
                }
                let Some(ref to_raw) = drv.value else {
                    continue;
                };
                let Some(to_state) = state_lower.get(&to_raw.to_ascii_lowercase()) else {
                    continue;
                };
                let mut matched_from = false;
                for ca in &drv.case_alts {
                    if let Some((_, val)) = ca.split_once('=')
                        && let Some(from_state) = state_lower.get(&val.to_ascii_lowercase()) {
                            matched_from = true;
                            if seen_edges.insert((from_state.clone(), to_state.clone())) {
                                transitions.push(FsmTransition {
                                    from: from_state.clone(),
                                    to: to_state.clone(),
                                    line: drv.line,
                                });
                            }
                        }
                }
                if !matched_from && drv.areset.is_some()
                    && seen_edges.insert(("<reset>".to_owned(), to_state.clone())) {
                        transitions.push(FsmTransition {
                            from: "<reset>".to_owned(),
                            to: to_state.clone(),
                            line: drv.line,
                        });
                    }
            }

            let (file, line) = self.span_file_line(sig.span);
            self.fsms.push(FsmInfo {
                entity: entity_name.to_owned(),
                instance_path: inst_path.clone(),
                signal: sig.display_name,
                signal_path: sig.path,
                states,
                transitions,
                file,
                line,
            });
        }
    }

    fn resolve_inst_const_int(&self, inst_id: InstId, hir: &FileHir, expr: ExprId) -> Option<i64> {
        self.resolve_inst_const_int_bounded(inst_id, hir, expr, 0)
    }

    fn resolve_inst_const_int_bounded(
        &self,
        mut inst_id: InstId,
        hir: &FileHir,
        expr: ExprId,
        depth: usize,
    ) -> Option<i64> {
        if depth > MAX_ELAB_AST_DEPTH {
            return None;
        }
        match &hir.expr(expr).kind {
            Expr::IntLit(n) => Some(*n),
            Expr::Paren(inner) => {
                self.resolve_inst_const_int_bounded(inst_id, hir, *inner, depth + 1)
            }
            Expr::Name(sym) => {
                for _ in 0..32 {
                    let inst = &self.instances[inst_id.0 as usize];
                    if let Some(c) = inst.local_consts.get(sym) {
                        if let Some(v) = c.as_int() {
                            return Some(v);
                        }
                        if let ConstVal::Enum { idx, .. } = c {
                            return Some(*idx as i64);
                        }
                    }
                    let lname = self.ws.interner.resolve(*sym);
                    if let Some(c) = inst.generics.get(lname) {
                        if let Some(v) = c.as_int() {
                            return Some(v);
                        }
                        if let ConstVal::Enum { idx, .. } = c {
                            return Some(*idx as i64);
                        }
                    }
                    if let Some(p) = inst.parent {
                        inst_id = p;
                    } else {
                        break;
                    }
                }
                // Enum-indexed arrays (`iodev_req(IODEV_SMC)`, `firq(FIRQ_CFS)`): resolve enum literal ordinal.
                for tid in 0..self.ws.types.len() {
                    if let TypeKind::Enum { lits, .. } = self.ws.types.get(TypeId(tid as u32)) {
                        for (ord, lit) in lits.iter().enumerate() {
                            if let EnumLit::Ident { sym: esym, .. } = lit
                                && *esym == *sym
                            {
                                return Some(ord as i64);
                            }
                        }
                    }
                }
                None
            }
            Expr::Unary {
                op: UnaryOp::Minus,
                rhs,
            } => self
                .resolve_inst_const_int_bounded(inst_id, hir, *rhs, depth + 1)
                .and_then(|v| v.checked_neg()),
            Expr::Unary {
                op: UnaryOp::Plus,
                rhs,
            } => self.resolve_inst_const_int_bounded(inst_id, hir, *rhs, depth + 1),
            Expr::Binary { op, lhs, rhs } => {
                let l = self.resolve_inst_const_int_bounded(inst_id, hir, *lhs, depth + 1)?;
                let r = self.resolve_inst_const_int_bounded(inst_id, hir, *rhs, depth + 1)?;
                match op {
                    BinaryOp::Add => l.checked_add(r),
                    BinaryOp::Sub => l.checked_sub(r),
                    BinaryOp::Mul => l.checked_mul(r),
                    BinaryOp::Div if r != 0 => l.checked_div(r),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn classify_target_expr(
        &self,
        inst_id: InstId,
        hir: &FileHir,
        target: ExprId,
        out: &mut Vec<(SigId, DriverSubTarget)>,
    ) {
        self.classify_target_expr_bounded(inst_id, hir, target, out, 0);
    }

    /// Recursively resolve an arbitrarily nested static sub-target expression
    /// (`sig`, `r.field`, `arr(i)`, `iodev_rsp(IODEV_CFS).data`, `op_data(0)(31)`, `rdata(7 downto 0)`)
    /// into `(root_sig, Option<(byte_offset, sub_layout)>)`.
    /// Returns `Some((sid, None))` for whole-signal targets, `Some((sid, Some((off, layout))))`
    /// for statically resolvable sub-slices, or falls back to `None` if not a signal expression.
    fn resolve_static_subtarget(
        &self,
        inst_id: InstId,
        hir: &FileHir,
        expr: ExprId,
        cenv_opt: Option<&ConstEnv>,
    ) -> Option<(SigId, Option<(usize, ValueLayout)>)> {
        let eval_idx = |e: ExprId| -> Option<i64> {
            if let Some(cenv) = cenv_opt {
                let funcs = self.ws.collect_all_const_funcs();
                if let Some(c) = eval_const_expr(
                    hir,
                    e,
                    cenv,
                    &self.ws.types,
                    &self.ws.interner,
                    &funcs,
                    0,
                ) {
                    if let Some(v) = c.as_int() {
                        return Some(v);
                    }
                    if let ConstVal::Enum { idx, .. } = c {
                        return Some(idx as i64);
                    }
                }
            }
            self.resolve_inst_const_int(inst_id, hir, e)
        };

        enum Step {
            Field(String),
            Index(Option<i64>),
            Slice(Option<(i64, Dir, i64)>),
        }
        let mut steps: Vec<Step> = Vec::new();
        let mut cur = expr;
        let root_sid = loop {
            match &hir.expr(cur).kind {
                Expr::Paren(inner) => cur = *inner,
                Expr::Name(sym) => break self.resolve_inst_sig(inst_id, *sym)?,
                Expr::Selected { prefix, field } => {
                    if let Expr::Name(psym) = hir.expr(*prefix).kind
                        && let Some(sid) = self.lookup_inst_pkg_sig(inst_id, psym, *field)
                    {
                        break sid;
                    }
                    steps.push(Step::Field(self.ws.interner.resolve(*field).to_owned()));
                    cur = *prefix;
                }
                Expr::IndexedOrCall { prefix, args } => {
                    for arg in args.iter().rev() {
                        let iv = arg.actual.and_then(&eval_idx);
                        steps.push(Step::Index(iv));
                    }
                    cur = *prefix;
                }
                Expr::Slice { prefix, range } => {
                    let bnd = if let RangeHir::Bounds { lhs, dir, rhs, .. } = range {
                        eval_idx(*lhs)
                            .and_then(|l| eval_idx(*rhs).map(|r| (l, *dir, r)))
                    } else {
                        None
                    };
                    steps.push(Step::Slice(bnd));
                    cur = *prefix;
                }
                _ => return None,
            }
        };
        if steps.is_empty() {
            return Some((root_sid, None));
        }
        steps.reverse();
        let sig_bytes = self.signals[root_sid.0 as usize].state_bytes;
        let mut off = 0usize;
        let mut cur_layout = self.signals[root_sid.0 as usize].layout.clone();
        for st in steps {
            match st {
                Step::Field(fname) => {
                    let ValueLayout::Record { fields } = cur_layout else {
                        return Some((root_sid, None));
                    };
                    let Some((_, foff, fl)) = fields
                        .into_iter()
                        .find(|(n, _, _)| n.eq_ignore_ascii_case(&fname))
                    else {
                        return Some((root_sid, None));
                    };
                    off += foff;
                    cur_layout = fl;
                }
                Step::Index(Some(idx)) => {
                    let ValueLayout::Array {
                        left,
                        dir,
                        elem_bytes,
                        elem,
                        ..
                    } = cur_layout
                    else {
                        return Some((root_sid, None));
                    };
                    let pos: i128 = if dir == Dir::To {
                        (idx as i128) - (left as i128)
                    } else {
                        (left as i128) - (idx as i128)
                    };
                    let Ok(pos_u) = usize::try_from(pos) else {
                        return Some((root_sid, None));
                    };
                    let Some(step_off) = pos_u.checked_mul(elem_bytes) else {
                        return Some((root_sid, None));
                    };
                    if off + step_off + elem_bytes > sig_bytes {
                        return Some((root_sid, None));
                    }
                    off += step_off;
                    cur_layout = *elem;
                }
                Step::Slice(Some((sl, sdir, sr))) => {
                    let ValueLayout::Array {
                        left,
                        dir,
                        elem_bytes,
                        elem,
                        ..
                    } = cur_layout
                    else {
                        return Some((root_sid, None));
                    };
                    let n = match sdir {
                        Dir::To => (sr - sl + 1).max(0) as usize,
                        Dir::Downto => (sl - sr + 1).max(0) as usize,
                    };
                    let start_pos: i128 = match dir {
                        Dir::To => (sl as i128) - (left as i128),
                        Dir::Downto => (left as i128) - (sl as i128),
                    };
                    let Ok(pos_u) = usize::try_from(start_pos) else {
                        return Some((root_sid, None));
                    };
                    let slice_bytes = n.saturating_mul(elem_bytes);
                    let step_off = pos_u.saturating_mul(elem_bytes);
                    if slice_bytes == 0 || off + step_off + slice_bytes > sig_bytes {
                        return Some((root_sid, None));
                    }
                    off += step_off;
                    cur_layout = ValueLayout::Array {
                        left: sl,
                        right: sr,
                        dir: sdir,
                        elem_bytes,
                        elem,
                    };
                }
                Step::Index(None) | Step::Slice(None) => {
                    return Some((root_sid, None));
                }
            }
        }
        Some((root_sid, Some((off, cur_layout))))
    }

    fn classify_target_expr_bounded(
        &self,
        inst_id: InstId,
        hir: &FileHir,
        target: ExprId,
        out: &mut Vec<(SigId, DriverSubTarget)>,
        depth: usize,
    ) {
        if depth > MAX_ELAB_AST_DEPTH {
            return;
        }
        match &hir.expr(target).kind {
            Expr::Aggregate(elems) => {
                for el in elems {
                    self.classify_target_expr_bounded(inst_id, hir, el.value, out, depth + 1);
                }
            }
            Expr::Paren(inner) => {
                self.classify_target_expr_bounded(inst_id, hir, *inner, out, depth + 1);
            }
            Expr::Name(sym) => {
                if let Some(&(afidx, aexpr, _, _)) = self.aliases.get(&(inst_id, *sym)) {
                    let ahir = &self.ws.files[afidx];
                    self.classify_target_expr_bounded(inst_id, ahir, aexpr, out, depth + 1);
                    return;
                }
                if let Some(sid) = self.resolve_inst_sig(inst_id, *sym) {
                    out.push((sid, DriverSubTarget::Whole));
                }
            }
            Expr::Selected { .. } | Expr::IndexedOrCall { .. } | Expr::Slice { .. } => {
                if let Some((sid, Some((off, lay)))) =
                    self.resolve_static_subtarget(inst_id, hir, target, None)
                {
                    let bytes = lay.byte_size().max(1);
                    out.push((sid, DriverSubTarget::ByteRange(off, off + bytes - 1)));
                    return;
                }
                if let Some(sid) = self.resolve_expr_sig(inst_id, hir, target) {
                    out.push((sid, DriverSubTarget::Dynamic));
                }
            }
            _ => {}
        }
    }

    fn collect_seq_assign_targets(
        &self,
        inst_id: InstId,
        hir: &FileHir,
        stmts: &[SeqStmt],
        out: &mut Vec<(SigId, DriverSubTarget, Span)>,
    ) {
        self.collect_seq_assign_targets_bounded(inst_id, hir, stmts, out, 0);
    }

    fn collect_seq_assign_targets_bounded(
        &self,
        inst_id: InstId,
        hir: &FileHir,
        stmts: &[SeqStmt],
        out: &mut Vec<(SigId, DriverSubTarget, Span)>,
        depth: usize,
    ) {
        if depth > MAX_ELAB_AST_DEPTH {
            return;
        }
        for s in stmts {
            match s {
                SeqStmt::SigAssign { target, span, .. } => {
                    let mut tmp = Vec::new();
                    self.classify_target_expr(inst_id, hir, *target, &mut tmp);
                    for (sid, sub) in tmp {
                        out.push((sid, sub, *span));
                    }
                }
                SeqStmt::If {
                    then_stmts,
                    elsifs,
                    else_stmts,
                    ..
                } => {
                    self.collect_seq_assign_targets_bounded(
                        inst_id,
                        hir,
                        then_stmts,
                        out,
                        depth + 1,
                    );
                    for (_, eb) in elsifs {
                        self.collect_seq_assign_targets_bounded(inst_id, hir, eb, out, depth + 1);
                    }
                    self.collect_seq_assign_targets_bounded(
                        inst_id,
                        hir,
                        else_stmts,
                        out,
                        depth + 1,
                    );
                }
                SeqStmt::Case { alts, .. } => {
                    for (_, body) in alts {
                        self.collect_seq_assign_targets_bounded(
                            inst_id,
                            hir,
                            body,
                            out,
                            depth + 1,
                        );
                    }
                }
                SeqStmt::Loop { body, .. } => {
                    self.collect_seq_assign_targets_bounded(inst_id, hir, body, out, depth + 1);
                }
                _ => {}
            }
        }
    }

    /// IEEE 1076-2008 §14.7.2: reject multiple concurrent drivers on any unresolved signal
    /// (e.g. `std_ulogic`, `bit`, `integer`, `boolean`, enums) whose target sub-elements overlap.
    fn check_unresolved_multi_drivers(&mut self) {
        let mut drivers_by_sig: HashMap<SigId, Vec<(ProcId, DriverSubTarget, Span)>> =
            HashMap::default();

        for proc in &self.processes {
            let mut targets: Vec<(SigId, DriverSubTarget, Span)> = Vec::new();
            match &proc.kind {
                ElabProcKind::PortAssign {
                    dst_sig, dst_sub, ..
                } => {
                    if proc.name.ends_with("<=port_inout") {
                        continue;
                    }
                    let sub = match dst_sub {
                        None => DriverSubTarget::Whole,
                        Some((off, lay)) => {
                            let bytes = lay.byte_size().max(1);
                            DriverSubTarget::ByteRange(*off, *off + bytes - 1)
                        }
                    };
                    targets.push((*dst_sig, sub, proc.span));
                }
                ElabProcKind::ConcSigAssign { target, .. }
                | ElabProcKind::ConcSelectedAssign { target, .. } => {
                    let hir = &self.ws.files[proc.file_idx];
                    let mut tmp = Vec::new();
                    self.classify_target_expr(proc.inst, hir, *target, &mut tmp);
                    for (sid, sub) in tmp {
                        targets.push((sid, sub, proc.span));
                    }
                }
                ElabProcKind::Sequential { body, .. } => {
                    let hir = &self.ws.files[proc.file_idx];
                    self.collect_seq_assign_targets(proc.inst, hir, body, &mut targets);
                }
            }
            // Deduplicate identical `(sig, sub)` within the same process.
            let mut seen_in_proc: Vec<(SigId, DriverSubTarget)> = Vec::new();
            for (sid, sub, sp) in targets {
                if !seen_in_proc.iter().any(|(s, k)| *s == sid && *k == sub) {
                    seen_in_proc.push((sid, sub.clone()));
                    drivers_by_sig.entry(sid).or_default().push((proc.id, sub, sp));
                }
            }
        }

        let mut reported: HashSet<SigId> = HashSet::default();
        for (sid, drvs) in drivers_by_sig {
            let sinfo = &self.signals[sid.0 as usize];
            if sinfo.is_resolved {
                continue;
            }
            if drvs.len() < 2 {
                continue;
            }
            'outer: for i in 0..drvs.len() {
                for j in (i + 1)..drvs.len() {
                    if drvs[i].0 == drvs[j].0 {
                        continue;
                    }
                    if drvs[i].1.overlaps(&drvs[j].1) && reported.insert(sid) {
                        let sig = &self.signals[sid.0 as usize];
                        let span = if drvs[j].2 != Span::DUMMY {
                            drvs[j].2
                        } else {
                            sig.span
                        };
                        // NVC 1.23: "unresolved signal X has multiple sources"
                        let ident = if sig.display_name.is_empty() {
                            sig.path.rsplit('.').next().unwrap_or("?").to_owned()
                        } else {
                            sig.display_name.clone()
                        };
                        self.diags.error(
                            "E_MULTI_DRIVER_UNRESOLVED",
                            span,
                            format!(
                                "unresolved signal {} has multiple sources",
                                ident.to_ascii_uppercase()
                            ),
                        );
                        break 'outer;
                    }
                }
            }
        }
    }

    /// Elaborate `S'delayed(T)`, `S'stable(T)`, `S'quiet(T)`, and `S'transaction` as
    /// real implicit signals, deduped per prefix + kind + delay, and add them to the
    /// sensitivity of processes that read them.
    fn create_implicit_attrs(&mut self) {
        let mut found: Vec<(InstId, usize, ExprId)> = Vec::new();
        let nprocs = self.processes.len();
        for pi in 0..nprocs {
            let inst = self.processes[pi].inst;
            let fidx = self.processes[pi].file_idx;
            let exprs = self.collect_proc_exprs(pi);
            for e in exprs {
                found.push((inst, fidx, e));
            }
        }
        for (inst, fidx, expr) in found {
            self.ensure_implicit_attrs_in_expr(inst, fidx, expr);
        }
        // Extend only inferred sensitivity lists when the body reads an implicit
        // attribute signal (`'delayed` / `'stable` / `'quiet` / `'transaction`).
        // Concurrent assigns, selected assigns, port maps, and concurrent asserts
        // (lowered as Sequential { decls: empty, body: one Assert }) re-evaluate
        // when that signal updates. A user process with an explicit list
        // (Sequential with decls or any statement other than a lone Assert) is
        // left unchanged: IEEE 1076 resumes it only on events of the listed signals.
        let nprocs = self.processes.len();
        for pi in 0..nprocs {
            let inst = self.processes[pi].inst;
            let fidx = self.processes[pi].file_idx;
            let exprs = self.collect_proc_exprs(pi);
            let mut extra: Vec<SigId> = Vec::new();
            for e in exprs {
                self.collect_implicit_reads(inst, fidx, e, &mut extra);
            }
            if extra.is_empty() {
                continue;
            }
            let patch_list = match &self.processes[pi].kind {
                ElabProcKind::Sequential { decls, body } => {
                    decls.is_empty() && matches!(body.as_slice(), [SeqStmt::Assert { .. }])
                }
                ElabProcKind::ConcSigAssign { .. }
                | ElabProcKind::ConcSelectedAssign { .. }
                | ElabProcKind::PortAssign { .. } => true,
            };
            if !patch_list {
                continue;
            }
            if let ElabSensitivity::Signals(ref mut sigs) = self.processes[pi].sensitivity {
                for sid in extra {
                    if !sigs.contains(&sid) {
                        sigs.push(sid);
                    }
                }
            }
        }
    }

    fn collect_proc_exprs(&self, pi: usize) -> Vec<ExprId> {
        let mut out = Vec::new();
        match &self.processes[pi].kind {
            ElabProcKind::Sequential { decls, body } => {
                self.walk_decls_exprs(decls, &mut out);
                self.walk_stmts_exprs(body, &mut out);
            }
            ElabProcKind::ConcSigAssign { target, waveforms } => {
                out.push(*target);
                for wf in waveforms {
                    self.walk_cond_waveform(wf, &mut out);
                }
            }
            ElabProcKind::ConcSelectedAssign {
                selector,
                target,
                alts,
            } => {
                out.push(*selector);
                out.push(*target);
                for a in alts {
                    if let Some(v) = a.value {
                        out.push(v);
                    }
                }
            }
            ElabProcKind::PortAssign { src_expr, .. } => out.push(*src_expr),
        }
        out
    }

    fn walk_cond_waveform(&self, wf: &CondWaveform, out: &mut Vec<ExprId>) {
        if let Some(v) = wf.value {
            out.push(v);
        }
        if let Some(a) = wf.after {
            out.push(a);
        }
        if let Some(c) = wf.cond {
            out.push(c);
        }
        for (v, after) in &wf.extra_elems {
            out.push(*v);
            if let Some(a) = after {
                out.push(*a);
            }
        }
        if let DelayMode::RejectInertial(e) = wf.delay_mode {
            out.push(e);
        }
    }

    fn walk_range_exprs(&self, range: &RangeHir, out: &mut Vec<ExprId>) {
        match range {
            RangeHir::Bounds { lhs, rhs, .. } => {
                out.push(*lhs);
                out.push(*rhs);
            }
            RangeHir::Attr { expr, .. } => out.push(*expr),
            RangeHir::Unconstrained { .. } => {}
        }
    }

    fn walk_decls_exprs(&self, decls: &[Decl], out: &mut Vec<ExprId>) {
        for d in decls {
            match d {
                Decl::Signal { init, .. }
                | Decl::Constant { init, .. }
                | Decl::Variable { init, .. } => {
                    if let Some(e) = init {
                        out.push(*e);
                    }
                }
                Decl::File {
                    open_mode,
                    open_path,
                    ..
                } => {
                    if let Some(e) = open_mode {
                        out.push(*e);
                    }
                    if let Some(e) = open_path {
                        out.push(*e);
                    }
                }
                Decl::Alias { target, .. } => out.push(*target),
                Decl::AttributeSpec { expr, .. } => out.push(*expr),
                Decl::Subprogram { decls, body, .. } => {
                    self.walk_decls_exprs(decls, out);
                    if let Some(body) = body {
                        self.walk_stmts_exprs(body, out);
                    }
                }
                _ => {}
            }
        }
    }

    fn walk_stmts_exprs(&self, stmts: &[SeqStmt], out: &mut Vec<ExprId>) {
        for st in stmts {
            self.walk_stmt_exprs(st, out);
        }
    }

    fn walk_stmt_exprs(&self, st: &SeqStmt, out: &mut Vec<ExprId>) {
        use SeqStmt::*;
        match st {
            SigAssign {
                target, waveforms, ..
            } => {
                out.push(*target);
                for wf in waveforms {
                    self.walk_cond_waveform(wf, out);
                }
            }
            VarAssign {
                target,
                value,
                cond_else,
                ..
            } => {
                out.push(*target);
                out.push(*value);
                for (c, v) in cond_else {
                    out.push(*c);
                    out.push(*v);
                }
            }
            Force { target, value, .. } => {
                out.push(*target);
                out.push(*value);
            }
            Release { target, .. } => out.push(*target),
            If {
                cond,
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                out.push(*cond);
                self.walk_stmts_exprs(then_stmts, out);
                for (c, sts) in elsifs {
                    out.push(*c);
                    self.walk_stmts_exprs(sts, out);
                }
                self.walk_stmts_exprs(else_stmts, out);
            }
            Case {
                selector, alts, ..
            } => {
                out.push(*selector);
                for (choices, sts) in alts {
                    for ch in choices {
                        self.walk_choice_exprs(ch, out);
                    }
                    self.walk_stmts_exprs(sts, out);
                }
            }
            Loop { kind, body, .. } => {
                match kind {
                    LoopKind::Infinite => {}
                    LoopKind::While(e) => out.push(*e),
                    LoopKind::For { range, .. } => self.walk_range_exprs(range, out),
                }
                self.walk_stmts_exprs(body, out);
            }
            Wait {
                on, until, for_expr, ..
            } => {
                out.extend(on.iter().copied());
                if let Some(e) = until {
                    out.push(*e);
                }
                if let Some(e) = for_expr {
                    out.push(*e);
                }
            }
            Assert {
                cond,
                report,
                severity,
                ..
            } => {
                out.push(*cond);
                if let Some(e) = report {
                    out.push(*e);
                }
                if let Some(e) = severity {
                    out.push(*e);
                }
            }
            Report { msg, severity, .. } => {
                out.push(*msg);
                if let Some(e) = severity {
                    out.push(*e);
                }
            }
            Call { expr, .. } => out.push(*expr),
            Return { expr, .. } => {
                if let Some(e) = expr {
                    out.push(*e);
                }
            }
            Next { when, .. } | Exit { when, .. } => {
                if let Some(e) = when {
                    out.push(*e);
                }
            }
            Null { .. } => {}
        }
    }

    fn walk_choice_exprs(&self, ch: &Choice, out: &mut Vec<ExprId>) {
        match ch {
            Choice::Expr(e) => out.push(*e),
            Choice::Range(r) => self.walk_range_exprs(r, out),
            Choice::Others => {}
        }
    }

    fn ensure_implicit_attrs_in_expr(&mut self, inst: InstId, fidx: usize, expr: ExprId) {
        if fidx >= self.ws.files.len()
            || (expr.0 as usize) >= self.ws.files[fidx].exprs.len()
        {
            return;
        }
        let kind = self.ws.files[fidx].expr(expr).kind.clone();
        match kind {
            Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } => {
                self.ensure_implicit_attrs_in_expr(inst, fidx, inner);
            }
            Expr::Unary { rhs, .. } => self.ensure_implicit_attrs_in_expr(inst, fidx, rhs),
            Expr::Binary { lhs, rhs, .. } => {
                self.ensure_implicit_attrs_in_expr(inst, fidx, lhs);
                self.ensure_implicit_attrs_in_expr(inst, fidx, rhs);
            }
            Expr::Selected { prefix, .. } => {
                self.ensure_implicit_attrs_in_expr(inst, fidx, prefix);
            }
            Expr::Slice { prefix, range } => {
                self.ensure_implicit_attrs_in_expr(inst, fidx, prefix);
                match range {
                    RangeHir::Bounds { lhs, rhs, .. } => {
                        self.ensure_implicit_attrs_in_expr(inst, fidx, lhs);
                        self.ensure_implicit_attrs_in_expr(inst, fidx, rhs);
                    }
                    RangeHir::Attr { expr, .. } => {
                        self.ensure_implicit_attrs_in_expr(inst, fidx, expr);
                    }
                    RangeHir::Unconstrained { .. } => {}
                }
            }
            Expr::IndexedOrCall { prefix, args } => {
                self.ensure_implicit_attrs_in_expr(inst, fidx, prefix);
                for a in args {
                    if let Some(act) = a.actual {
                        self.ensure_implicit_attrs_in_expr(inst, fidx, act);
                    }
                }
            }
            Expr::Aggregate(elems) => {
                for e in elems {
                    self.ensure_implicit_attrs_in_expr(inst, fidx, e.value);
                }
            }
            Expr::Attr { prefix, attr, arg } => {
                self.ensure_implicit_attrs_in_expr(inst, fidx, prefix);
                if let Some(a) = arg {
                    self.ensure_implicit_attrs_in_expr(inst, fidx, a);
                }
                let aname = self.ws.interner.resolve(attr);
                if let Some(kind) = crate::ImplicitAttrKind::from_name(aname)
                    && kind != crate::ImplicitAttrKind::Transaction
                {
                    self.ensure_one_implicit_attr(inst, fidx, prefix, kind, arg);
                }
            }
            _ => {}
        }
    }

    fn collect_implicit_reads(
        &self,
        inst: InstId,
        fidx: usize,
        expr: ExprId,
        out: &mut Vec<SigId>,
    ) {
        if fidx >= self.ws.files.len()
            || (expr.0 as usize) >= self.ws.files[fidx].exprs.len()
        {
            return;
        }
        let kind = &self.ws.files[fidx].expr(expr).kind;
        match kind {
            Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } => {
                self.collect_implicit_reads(inst, fidx, *inner, out);
            }
            Expr::Unary { rhs, .. } => self.collect_implicit_reads(inst, fidx, *rhs, out),
            Expr::Binary { lhs, rhs, .. } => {
                self.collect_implicit_reads(inst, fidx, *lhs, out);
                self.collect_implicit_reads(inst, fidx, *rhs, out);
            }
            Expr::Selected { prefix, .. } => {
                self.collect_implicit_reads(inst, fidx, *prefix, out);
            }
            Expr::Slice { prefix, range } => {
                self.collect_implicit_reads(inst, fidx, *prefix, out);
                match range {
                    RangeHir::Bounds { lhs, rhs, .. } => {
                        self.collect_implicit_reads(inst, fidx, *lhs, out);
                        self.collect_implicit_reads(inst, fidx, *rhs, out);
                    }
                    RangeHir::Attr { expr, .. } => {
                        self.collect_implicit_reads(inst, fidx, *expr, out);
                    }
                    RangeHir::Unconstrained { .. } => {}
                }
            }
            Expr::IndexedOrCall { prefix, args } => {
                self.collect_implicit_reads(inst, fidx, *prefix, out);
                for a in args {
                    if let Some(act) = a.actual {
                        self.collect_implicit_reads(inst, fidx, act, out);
                    }
                }
            }
            Expr::Aggregate(elems) => {
                for e in elems {
                    self.collect_implicit_reads(inst, fidx, e.value, out);
                }
            }
            Expr::Attr { prefix, attr, arg } => {
                self.collect_implicit_reads(inst, fidx, *prefix, out);
                if let Some(a) = arg {
                    self.collect_implicit_reads(inst, fidx, *a, out);
                }
                let aname = self.ws.interner.resolve(*attr);
                if let Some(kind) = crate::ImplicitAttrKind::from_name(aname)
                    && let Some(dst) = self.lookup_implicit_at(inst, fidx, *prefix, kind, *arg)
                    && !out.contains(&dst)
                {
                    out.push(dst);
                }
            }
            _ => {}
        }
    }

    fn lookup_implicit_at(
        &self,
        inst: InstId,
        fidx: usize,
        prefix: ExprId,
        kind: crate::ImplicitAttrKind,
        arg: Option<ExprId>,
    ) -> Option<SigId> {
        let (psig, off, len) = self.resolve_attr_prefix(inst, fidx, prefix)?;
        let delay_fs = self.eval_static_delay_fs(inst, fidx, arg).unwrap_or(0);
        self.implicit_attrs.iter().find(|a| {
            a.prefix == psig && a.sub_off == off && a.sub_len == len && a.kind == kind && a.delay_fs == delay_fs
        }).map(|a| a.dst)
    }

    fn ensure_one_implicit_attr(
        &mut self,
        inst: InstId,
        fidx: usize,
        prefix: ExprId,
        kind: crate::ImplicitAttrKind,
        arg: Option<ExprId>,
    ) {
        let Some((psig, off, len)) = self.resolve_attr_prefix(inst, fidx, prefix) else {
            return;
        };
        let delay_fs = self.eval_static_delay_fs(inst, fidx, arg).unwrap_or(0);
        if self.implicit_attrs.iter().any(|a| {
            a.prefix == psig && a.sub_off == off && a.sub_len == len && a.kind == kind && a.delay_fs == delay_fs
        }) {
            return;
        }
        let dst = self.alloc_implicit_attr_signal(inst, psig, off, len, kind, delay_fs);
        self.implicit_attrs.push(crate::ImplicitAttr {
            kind,
            prefix: psig,
            sub_off: off,
            sub_len: len,
            delay_fs,
            dst,
        });
    }

    fn resolve_attr_prefix(
        &self,
        inst: InstId,
        fidx: usize,
        prefix: ExprId,
    ) -> Option<(SigId, u32, u32)> {
        let hir = self.ws.files.get(fidx)?;
        if (prefix.0 as usize) >= hir.exprs.len() {
            return None;
        }
        // Nested implicit attribute prefix: `s'stable` already has a dest signal.
        if let Expr::Attr { prefix: inner, attr, arg } = &hir.expr(prefix).kind {
            let aname = self.ws.interner.resolve(*attr);
            if let Some(kind) = crate::ImplicitAttrKind::from_name(aname) {
                let delay_fs = self.eval_static_delay_fs(inst, fidx, *arg).unwrap_or(0);
                let (psig, off, len) = self.resolve_attr_prefix(inst, fidx, *inner)?;
                let dst = self.implicit_attrs.iter().find(|a| {
                    a.prefix == psig
                        && a.sub_off == off
                        && a.sub_len == len
                        && a.kind == kind
                        && a.delay_fs == delay_fs
                }).map(|a| a.dst)?;
                return Some((dst, 0, 0));
            }
        }
        let mut cenv = ConstEnv { values: Default::default(), use_values: Default::default(), array_bounds: Default::default() };
        if (inst.0 as usize) < self.instances.len() {
            for (&k, v) in &self.instances[inst.0 as usize].local_consts {
                cenv.insert(k, v.clone());
            }
        }
        let (sid, sub) = self.resolve_static_subtarget(inst, hir, prefix, Some(&cenv))?;
        match sub {
            None => Some((sid, 0, 0)),
            Some((off, lay)) => Some((sid, off as u32, lay.byte_size().max(1) as u32)),
        }
    }

    fn eval_static_delay_fs(
        &self,
        inst: InstId,
        fidx: usize,
        arg: Option<ExprId>,
    ) -> Option<u64> {
        let Some(ae) = arg else {
            return Some(0);
        };
        let hir = self.ws.files.get(fidx)?;
        let mut cenv = ConstEnv { values: Default::default(), use_values: Default::default(), array_bounds: Default::default() };
        if (inst.0 as usize) < self.instances.len() {
            for (&k, v) in &self.instances[inst.0 as usize].local_consts {
                cenv.insert(k, v.clone());
            }
        }
        let funcs = self.ws.collect_all_const_funcs();
        let val = eval_const_expr(hir, ae, &cenv, &self.ws.types, &self.ws.interner, &funcs, 0)?;
        match val {
            ConstVal::TimeFs(t) => Some(t.max(0) as u64),
            ConstVal::Int(n) => Some(n.max(0) as u64),
            _ => Some(0),
        }
    }

    fn alloc_implicit_attr_signal(
        &mut self,
        inst: InstId,
        prefix: SigId,
        off: u32,
        len: u32,
        kind: crate::ImplicitAttrKind,
        delay_fs: u64,
    ) -> SigId {
        use crate::ImplicitAttrKind::*;
        let pref = &self.signals[prefix.0 as usize];
        let inst_path = if (inst.0 as usize) < self.instances.len() {
            self.instances[inst.0 as usize].path.clone()
        } else {
            pref.path.clone()
        };
        let (ty, layout, is_boolean) = match kind {
            Delayed => (pref.ty, pref.layout.clone(), pref.is_boolean),
            Stable | Quiet => (
                self.ws.builtins.boolean,
                self.build_layout(self.ws.builtins.boolean, 0),
                true,
            ),
            Transaction => (
                self.ws.builtins.bit,
                self.build_layout(self.ws.builtins.bit, 0),
                false,
            ),
        };
        let layout = if kind == Delayed && len > 0 {
            if let Some(sub) = layout_at(&pref.layout, off, len) {
                sub
            } else {
                layout
            }
        } else {
            layout
        };
        let local = format!(
            "__implicit_{}_{}_{}_{}_{}",
            match kind {
                Delayed => "delayed",
                Stable => "stable",
                Quiet => "quiet",
                Transaction => "transaction",
            },
            prefix.0,
            off,
            len,
            delay_fs
        );
        let display_name = local.clone();
        let path = format!("{inst_path}.{local}");
        let state_bytes = layout.byte_size().max(1);
        let state_offset = self.next_state_offset;
        self.next_state_offset += state_bytes;
        let id = SigId(self.signals.len() as u32);
        let span = pref.span;
        let is_signed = if kind == Delayed { pref.is_signed } else { false };
        let is_unsigned = if kind == Delayed { pref.is_unsigned } else { false };
        self.signals.push(SignalInfo {
            id,
            inst,
            path: path.clone(),
            display_name,
            ty,
            type_name: None,
            is_port: false,
            port_mode: None,
            is_signed,
            is_unsigned,
            is_boolean,
            is_resolved: false,
            resolution_fn: None,
            elem_resolvers: Vec::new(),
            scalar_range: if kind == Delayed { pref.scalar_range } else { None },
            width: None,
            state_offset,
            state_bytes,
            layout,
            init_expr: None,
            span,
            guarded_kind: None,
            resolver: None,
        });
        self.path_to_sig.insert(path, id);
        if (inst.0 as usize) < self.instances.len() {
            self.instances[inst.0 as usize].signals.push(id);
        }
        id
    }

    // collect_proc_exprs / walk helpers live above
}

fn layout_at(layout: &ValueLayout, off: u32, len: u32) -> Option<ValueLayout> {
    fn rec(layout: &ValueLayout, off: u32, len: u32, base: u32) -> Option<ValueLayout> {
        if base == off && layout.byte_size() as u32 == len {
            return Some(layout.clone());
        }
        match layout {
            ValueLayout::Array { elem, elem_bytes, left, dir, right, .. } => {
                let n = match dir {
                    Dir::To => (*right - *left + 1).max(0) as u32,
                    Dir::Downto => (*left - *right + 1).max(0) as u32,
                };
                let eb = *elem_bytes as u32;
                for i in 0..n {
                    let eoff = base + i * eb;
                    if off >= eoff && off < eoff + eb {
                        return rec(elem, off, len, eoff);
                    }
                    if off == eoff && len == eb {
                        return Some((**elem).clone());
                    }
                }
                None
            }
            ValueLayout::Record { fields } => {
                for (_, foff, fl) in fields {
                    let fo = base + *foff as u32;
                    let fs = fl.byte_size().max(1) as u32;
                    if off == fo && len == fs {
                        return Some(fl.clone());
                    }
                    if off >= fo && off < fo + fs {
                        return rec(fl, off, len, fo);
                    }
                }
                None
            }
            _ => None,
        }
    }
    rec(layout, off, len, 0)
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum DriverSubTarget {
    Whole,
    ByteRange(usize, usize),
    Dynamic,
}

impl DriverSubTarget {
    fn overlaps(&self, other: &Self) -> bool {
        use DriverSubTarget::*;
        match (self, other) {
            (Whole, _) | (_, Whole) => true,
            (ByteRange(l1, h1), ByteRange(l2, h2)) => l1 <= h2 && l2 <= h1,
            (Dynamic, Dynamic) => false,
            _ => false,
        }
    }
}

struct DriverWalkCtx<'a> {
    inst_id: InstId,
    inst_path: &'a str,
    proc_name: &'a str,
    proc: ProcId,
    file_idx: usize,
    seq: bool,
    clk: Option<String>,
    edge: Option<String>,
    areset: Option<String>,
    conds: Vec<String>,
    case_alts: Vec<String>,
}


fn collect_elem_resolvers(
    types: &forkline_sema::TypeArena,
    ty: forkline_sema::TypeId,
    layout: &ValueLayout,
    base_off: usize,
    out: &mut Vec<(u32, u32, forkline_base::Symbol, ValueLayout)>,
) {
    if let Some(fn_sym) = types.resolution_fn(ty) {
        let len = layout.byte_size().max(1) as u32;
        out.push((base_off as u32, len, fn_sym, layout.clone()));
        return;
    }
    match layout {
        ValueLayout::Record { fields } => {
            if let Some(tf) = types.record_fields(ty) {
                for ((_, foff, fl), &(_, fty)) in fields.iter().zip(tf.iter()) {
                    collect_elem_resolvers(types, fty, fl, base_off + *foff, out);
                }
            }
        }
        ValueLayout::Array {
            left,
            dir,
            right,
            elem_bytes,
            elem,
        } => {
            if let Some(ety) = types.array_elem(ty) {
                let n: i128 = match dir {
                    forkline_hir::Dir::To => *right as i128 - *left as i128 + 1,
                    forkline_hir::Dir::Downto => *left as i128 - *right as i128 + 1,
                };
                let n = n.max(0) as usize;
                for i in 0..n {
                    collect_elem_resolvers(types, ety, elem, base_off + i * *elem_bytes, out);
                }
            }
        }
        _ => {}
    }
}

fn is_builtin_fn_or_lit(name: &str) -> bool {
    matches!(
        name,
        "true"
            | "false"
            | "rising_edge"
            | "falling_edge"
            | "to_unsigned"
            | "to_signed"
            | "to_integer"
            | "unsigned"
            | "signed"
            | "std_logic_vector"
            | "std_ulogic_vector"
            | "std_logic"
            | "std_ulogic"
            | "resize"
            | "shift_left"
            | "shift_right"
            | "rotate_left"
            | "rotate_right"
            | "to_01"
            | "to_x01"
            | "is_x"
            | "integer"
            | "natural"
            | "positive"
            | "boolean"
            | "bit"
            | "bit_vector"
            | "string"
            | "character"
            | "real"
            | "time"
            | "now"
            | "minimum"
            | "maximum"
            | "to_string"
            | "to_hstring"
            | "others"
    )
}

fn expr_to_type_mark(hir: &FileHir, expr: ExprId) -> Option<Vec<Symbol>> {
    match &hir.expr(expr).kind {
        Expr::Name(s) => Some(vec![*s]),
        Expr::Selected { prefix, field } => {
            let mut mark = expr_to_type_mark(hir, *prefix)?;
            mark.push(*field);
            Some(mark)
        }
        Expr::Slice { prefix, .. } | Expr::IndexedOrCall { prefix, .. } => {
            expr_to_type_mark(hir, *prefix)
        }
        _ => None,
    }
}

fn collect_pkg_inst_pkg_args(
    ws: &SemaWorkspace,
    file_idx: usize,
    pi: &forkline_hir::PackageInstHir,
) -> HashMap<Symbol, Symbol> {
    let mut out = HashMap::default();
    let Some(&uninst) = pi.uninst_pkg.last() else {
        return out;
    };
    let lib = ws.file_libs[file_idx];
    let pkg_lib = if pi.uninst_pkg.len() >= 2 {
        ws.resolve_lib_sym(lib, pi.uninst_pkg[0])
    } else {
        lib
    };
    let Some(&gen_ref) = ws.pkg_units.get(&(pkg_lib, uninst)) else {
        return out;
    };
    let UnitKind::Package(p) = &ws.files[gen_ref.file_idx].units[gen_ref.unit_idx].unit else {
        return out;
    };
    let mut formals: Vec<(Symbol, bool)> = Vec::new();
    for g in &p.generics {
        let is_pkg = matches!(g.iface_kind, forkline_hir::InterfaceKind::Package { .. });
        for &n in &g.names {
            formals.push((n, is_pkg));
        }
    }
    let hir = &ws.files[file_idx];
    for (pos, assoc) in pi.generic_map.iter().enumerate() {
        let fsym = assoc
            .formal
            .and_then(|f| match hir.expr(f).kind {
                Expr::Name(s) => Some(s),
                _ => None,
            })
            .or_else(|| formals.get(pos).map(|(n, _)| *n));
        if let (Some(fsym), Some(act)) = (fsym, assoc.actual)
            && formals.iter().any(|&(n, is_pkg)| n == fsym && is_pkg)
            && let Some(act_pkg) = match &hir.expr(act).kind {
                Expr::Name(s) => Some(*s),
                Expr::Selected { field, .. } => Some(*field),
                _ => None,
            }
        {
            out.insert(fsym, act_pkg);
        }
    }
    out
}

fn collect_pkg_inst_subprog_args(
    ws: &SemaWorkspace,
    file_idx: usize,
    pi: &forkline_hir::PackageInstHir,
) -> HashMap<Symbol, Symbol> {
    let mut out = HashMap::default();
    let Some(&uninst) = pi.uninst_pkg.last() else {
        return out;
    };
    let lib = ws.file_libs[file_idx];
    let pkg_lib = if pi.uninst_pkg.len() >= 2 {
        ws.resolve_lib_sym(lib, pi.uninst_pkg[0])
    } else {
        lib
    };
    let Some(&gen_ref) = ws.pkg_units.get(&(pkg_lib, uninst)) else {
        return out;
    };
    let UnitKind::Package(p) = &ws.files[gen_ref.file_idx].units[gen_ref.unit_idx].unit else {
        return out;
    };
    let mut formals: Vec<(Symbol, bool)> = Vec::new();
    for g in &p.generics {
        let is_sub = matches!(g.iface_kind, forkline_hir::InterfaceKind::Subprogram { .. });
        for &n in &g.names {
            formals.push((n, is_sub));
        }
    }
    let hir = &ws.files[file_idx];
    for (pos, assoc) in pi.generic_map.iter().enumerate() {
        let fsym = assoc
            .formal
            .and_then(|f| match hir.expr(f).kind {
                Expr::Name(s) => Some(s),
                _ => None,
            })
            .or_else(|| formals.get(pos).map(|(n, _)| *n));
        if let (Some(fsym), Some(act)) = (fsym, assoc.actual)
            && formals.iter().any(|&(n, is_sub)| n == fsym && is_sub)
        {
            let act_sub = match &hir.expr(act).kind {
                Expr::Name(s) => Some(*s),
                Expr::Selected { field, .. } => Some(*field),
                Expr::StringLit(st) => {
                    ws.interner.lookup_vhdl(&format!("\"{}\"", st.to_ascii_lowercase()))
                }
                _ => None,
            };
            if let Some(asub) = act_sub {
                out.insert(fsym, asub);
            }
        }
    }
    out
}

fn type_first_index_bounds(types: &forkline_sema::TypeArena, mut id: TypeId) -> Option<(i64, Dir, i64)> {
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

fn assemble_subelement_generic(
    types: &forkline_sema::TypeArena,
    gty: Option<TypeId>,
    mut pairs: Vec<(i64, ConstVal)>,
) -> Option<ConstVal> {
    if pairs.is_empty() {
        return None;
    }
    pairs.sort_by_key(|(idx, _)| *idx);
    let (left, dir, right) = if let Some(ty) = gty {
        type_first_index_bounds(types, ty).unwrap_or((pairs[0].0, Dir::To, pairs[pairs.len() - 1].0))
    } else {
        (pairs[0].0, Dir::To, pairs[pairs.len() - 1].0)
    };
    let len_i = match dir {
        Dir::To => (right as i128) - (left as i128) + 1,
        Dir::Downto => (left as i128) - (right as i128) + 1,
    };
    if len_i <= 0 {
        return None;
    }
    let len = usize::try_from(len_i).ok()?;
    let mut elems: Vec<Option<ConstVal>> = vec![None; len];
    for (idx, val) in pairs {
        let pos = match dir {
            Dir::To => idx as i128 - left as i128,
            Dir::Downto => left as i128 - idx as i128,
        };
        if let Ok(p) = usize::try_from(pos)
            && let Some(slot) = elems.get_mut(p)
        {
            *slot = Some(val);
        }
    }
    if elems.iter().any(|e| e.is_none()) {
        return None;
    }
    let elems: Vec<ConstVal> = elems.into_iter().map(|e| e.unwrap()).collect();
    let val = ConstVal::Array {
        elems,
        left,
        dir,
        right,
    };
    Some(if let Some(ty) = gty {
        coerce_const_to_type(val, ty, types)
    } else {
        val
    })
}

fn lookup_type_in_arena(types: &forkline_sema::TypeArena, name: Symbol) -> Option<TypeId> {
    let mut found = None;
    for i in 0..types.len() {
        let tid = TypeId(i as u32);
        let matches = match types.get(tid) {
            TypeKind::Subtype { name: n, .. }
            | TypeKind::Record { name: n, .. }
            | TypeKind::Enum { name: n, .. }
            | TypeKind::Array { name: n, .. } => *n == name,
            _ => false,
        };
        if matches {
            found = Some(tid);
        }
    }
    found
}

fn restore_component_generics(cenv: &mut ConstEnv, saved: Vec<(Symbol, Option<ConstVal>)>) {
    for (n, prev) in saved.into_iter().rev() {
        match prev {
            Some(v) => {
                cenv.values.insert(n, v);
            }
            None => {
                cenv.values.remove(&n);
            }
        }
    }
}

fn component_generics_in_file(hir: &FileHir, name: Symbol) -> Option<&[InterfaceDecl]> {
    for u in &hir.units {
        let decls: &[Decl] = match &u.unit {
            UnitKind::Arch(a) => &a.decls,
            UnitKind::Entity(e) => &e.decls,
            UnitKind::Package(p) => &p.decls,
            UnitKind::PackageBody(p) => &p.decls,
            _ => continue,
        };
        for d in decls {
            if let Decl::Component {
                name: n, generics, ..
            } = d
                && *n == name
            {
                return Some(generics.as_slice());
            }
        }
        if let UnitKind::Arch(a) = &u.unit
            && let Some(g) = component_generics_in_blocks(&a.stmts, name)
        {
            return Some(g);
        }
    }
    None
}

fn component_generics_in_blocks(stmts: &[ConcStmt], name: Symbol) -> Option<&[InterfaceDecl]> {
    for st in stmts {
        if let ConcStmt::Block { decls, stmts, .. } = st {
            for d in decls {
                if let Decl::Component { name: n, generics, .. } = d
                    && *n == name
                {
                    return Some(generics.as_slice());
                }
            }
            if let Some(g) = component_generics_in_blocks(stmts, name) {
                return Some(g);
            }
        }
    }
    None
}

fn component_port_names(ws: &SemaWorkspace, hir: &FileHir, comp: Symbol) -> Vec<Symbol> {
    fn ports_of(decls: &[Decl], comp: Symbol) -> Option<Vec<Symbol>> {
        for d in decls {
            if let Decl::Component { name, ports, .. } = d
                && *name == comp
            {
                return Some(ports.iter().flat_map(|p| p.names.iter().copied()).collect());
            }
        }
        None
    }
    let units_of = |f: &FileHir| -> Option<Vec<Symbol>> {
        for u in &f.units {
            let decls: Option<&[Decl]> = match &u.unit {
                UnitKind::Arch(a) => Some(&a.decls),
                UnitKind::Entity(e) => Some(&e.decls),
                UnitKind::Package(p) => Some(&p.decls),
                UnitKind::PackageBody(pb) => Some(&pb.decls),
                _ => None,
            };
            if let Some(d) = decls
                && let Some(n) = ports_of(d, comp)
            {
                return Some(n);
            }
        }
        None
    };
    if let Some(n) = units_of(hir) {
        return n;
    }
    for f in &ws.files {
        if let Some(n) = units_of(f) {
            return n;
        }
    }
    Vec::new()
}

/// Compose a configuration binding port map (`entity_formal => component_formal`)
/// with the instance's port map (`component_formal => actual`) into entity-formal
/// → actual bindings used to wire the elaborated entity.
fn compose_config_port_map(
    inst_hir: &FileHir,
    inst_port_map: &[Assoc],
    comp_ports: &[Symbol],
    cfg_hir: &FileHir,
    cfg_port_map: &[Assoc],
    interner: &forkline_base::SymbolInterner,
) -> Option<Vec<(String, ExprId)>> {
    if cfg_port_map.is_empty() {
        return None;
    }
    let mut comp_actuals: HashMap<String, ExprId> = HashMap::default();
    for (pos, assoc) in inst_port_map.iter().enumerate() {
        let cname = assoc
            .formal
            .and_then(|f| match inst_hir.expr(f).kind {
                Expr::Name(s) => Some(interner.resolve(s).to_owned()),
                _ => None,
            })
            .or_else(|| {
                comp_ports
                    .get(pos)
                    .map(|s| interner.resolve(*s).to_owned())
            });
        if let (Some(n), Some(act)) = (cname, assoc.actual) {
            comp_actuals.insert(n, act);
        }
    }
    let mut out = Vec::new();
    for assoc in cfg_port_map {
        let fname = assoc.formal.and_then(|f| match cfg_hir.expr(f).kind {
            Expr::Name(s) => Some(interner.resolve(s).to_owned()),
            _ => None,
        })?;
        let Some(act) = assoc.actual else {
            continue;
        };
        let actual = match &cfg_hir.expr(act).kind {
            Expr::Name(s) => {
                let n = interner.resolve(*s).to_owned();
                if let Some(&e) = comp_actuals.get(&n) {
                    e
                } else {
                    // Same-file configuration: the RHS may already be a parent actual.
                    act
                }
            }
            _ => act,
        };
        out.push((fname, actual));
    }
    Some(out)
}

fn port_actual_for(
    ports: &[forkline_hir::InterfaceDecl],
    port_map: &[forkline_hir::Assoc],
    hir: &forkline_hir::FileHir,
    psym: forkline_base::Symbol,
) -> Option<forkline_hir::ExprId> {
    let mut formal_pos = None;
    let mut i = 0usize;
    for p in ports {
        for &n in &p.names {
            if n == psym {
                formal_pos = Some(i);
            }
            i += 1;
        }
    }
    for (pos, assoc) in port_map.iter().enumerate() {
        if let Some(f) = assoc.formal {
            if let forkline_hir::Expr::Name(fs) = hir.expr(f).kind
                && fs == psym
            {
                return assoc.actual;
            }
        } else if formal_pos == Some(pos) {
            return assoc.actual;
        }
    }
    None
}


#[cfg(test)]
mod tests {
    use super::*;
    use forkline_sema::SemaWorkspace;

    #[test]
    fn assign_sites_capture_line_col_and_reads() {
        let src = "\
library ieee;
use ieee.std_logic_1164.all;

entity dut is
  port (
    i_clk : in std_logic;
    i_d   : in std_logic
  );
end entity dut;

architecture rtl of dut is
  signal r_q : std_logic;
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_q <= i_d;
    end if;
  end process;
end architecture rtl;
";
        let assign_line = src
            .lines()
            .position(|l| l.contains("r_q <= i_d"))
            .expect("assignment present") as u32
            + 1;

        let mut db = SourceDb::new();
        let fid = db.add_file("dut.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags);

        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();

        let design = elaborate(&mut ws, &db, "dut", &ElabOptions::new()).expect("elab");
        assert!(!design.assign_sites.is_empty());

        let site = design
            .assign_sites
            .iter()
            .find(|s| design.signal(s.target_sig).path.ends_with(".r_q"))
            .expect("r_q assign site");
        let (_path, lc) = db.location(site.span).expect("span location");
        assert_eq!(lc.line, assign_line);
        assert!(lc.col > 0);
        assert!(site.is_clocked);

        let i_d = design
            .signals
            .iter()
            .find(|s| s.path.ends_with(".i_d"))
            .expect("i_d")
            .id;
        assert!(site.read_sigs.contains(&i_d));
        assert_eq!(design.assign_site(site.id).map(|s| s.id), Some(site.id));
    }
}
