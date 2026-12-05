use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use forkline_base::{DiagBag, FileId, Span, Symbol, SymbolInterner};
use forkline_hir::*;

use crate::const_eval::{
    ConstEnv, ConstFuncRef, ConstVal, apply_declared_const_type, eval_array_bound, eval_const_expr,
    eval_range, eval_range_typed, fold_record_const,
};
use crate::overload::{ExpectedType, MAX_SEMA_DEPTH, OverloadResolver, ResolvedExpr, ScopeStack};
use crate::stdlib::{BuiltinTypes, NestedPkgRef, ObjectKind, PackageScope, seed_stdlib};
use crate::types::{ArrayBound, ParamSig, SubprogId, SubprogSig, TypeArena, TypeId, TypeKind};

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct UnitRef {
    pub file_idx: usize,
    pub unit_idx: usize,
}

/// Where a sequential statement is being checked.
///
/// `ret_ty` is `Some` only for functions, and it is also `None` for procedures,
/// so the flags are required to tell a process, a procedure, and a function apart.
struct SeqCheckCtx {
    ret_ty: Option<TypeId>,
    in_subprogram: bool,
    in_function: bool,
    in_sensitive_process: bool,
}

/// Analyzed multi-file VHDL workspace ready for elaboration (`forkline-elab`).
pub struct SemaWorkspace {
    /// Set around `check_decl_inits` for a package declaration (deferred constants allowed).
    pkg_decl_ctx: bool,
    pub interner: SymbolInterner,
    pub types: TypeArena,
    pub subprogs: Vec<SubprogSig>,
    pub builtins: BuiltinTypes,
    pub files: Vec<Arc<FileHir>>,
    pub file_libs: Vec<Symbol>,
    /// Pre-indexed `(file_idx, unit_idx, decl_idx)` of package/package-body functions for O(1) const-eval lookup.
    const_func_sites: Vec<(usize, usize, usize)>,
    /// Compiled package symbol tables keyed by `(lib, pkg_name)`.
    pub packages: HashMap<(Symbol, Symbol), PackageScope>,
    /// Compiled package constant values keyed by `(lib, pkg_name)`.
    pub package_consts: HashMap<(Symbol, Symbol), ConstEnv>,
    /// User-defined context declarations keyed by `(lib, ctx_name)`.
    pub contexts: HashMap<(Symbol, Symbol), ContextClauseHir>,
    /// Entity index keyed by `(lib, entity_name)` (plus bare entity name fallback).
    pub entities: HashMap<(Symbol, Symbol), UnitRef>,
    /// Type/object tables for entities, keyed by `(lib, entity_name)`.
    entity_scopes: HashMap<(Symbol, Symbol), PackageScope>,
    /// Architecture-local re-registration of the entity being checked.
    /// Enum literals are collected from this scope, so expanded names such as
    /// `ent.primary` must resolve to these TypeIds rather than the earlier
    /// `entity_scopes` copies.
    current_entity_scope: Option<(Symbol, PackageScope)>,
    /// Architectures keyed by `(lib, entity_name)` -> list of `(arch_name, UnitRef)`.
    pub architectures: HashMap<(Symbol, Symbol), Vec<(Symbol, UnitRef)>>,
    /// Configurations keyed by `(lib, config_name)`.
    pub configs: HashMap<(Symbol, Symbol), UnitRef>,
    /// Uninstantiated / regular package declarations keyed by `(lib, pkg_name)`.
    pub pkg_units: HashMap<(Symbol, Symbol), UnitRef>,
    /// All package & package-instantiation declaration sites keyed by `(lib, pkg_name)`.
    pkg_decl_units: HashMap<(Symbol, Symbol), UnitRef>,
    /// Package bodies keyed by `(lib, pkg_name)`.
    pub pkg_body_units: HashMap<(Symbol, Symbol), UnitRef>,
    pub work_lib: Symbol,
    /// Library of the unit currently being analyzed or checked; `work` in a selected name resolves to this.
    analysis_lib: Symbol,
    pub std_lib: Symbol,
    pub ieee_lib: Symbol,
    /// Enable strict IEEE 1076-2008 static semantic checks (default: `true`).
    pub strict_sema: bool,
    /// IEEE 1076 year (default 2008). Use-clause type/subtype suffixes import
    /// enumeration literals and same-region operators only in 2008 and later
    /// (IEEE 1076-2008 §12.4; 1993/2002 10.4 do not).
    pub vhdl_std: u16,
    /// Internal flag: only emit type/decl errors during Pass C to avoid Pass B convergence duplicates.
    emit_sema_errors: bool,
    /// Recursion depth guard for deeply nested adversarial ASTs.
    sema_depth: usize,
    pub diags: DiagBag,
}

impl SemaWorkspace {
    pub fn new() -> Self {
        let mut interner = SymbolInterner::new();
        let mut types = TypeArena::new();
        let mut subprogs = Vec::new();
        let (builtins, packages) = seed_stdlib(&mut types, &mut subprogs, &mut interner);
        let work_lib = interner.intern_vhdl("work");
        let std_lib = interner.intern_vhdl("std");
        let ieee_lib = interner.intern_vhdl("ieee");
        Self {
            interner,
            types,
            subprogs,
            builtins,
            files: Vec::new(),
            file_libs: Vec::new(),
            const_func_sites: Vec::new(),
            packages,
            package_consts: HashMap::new(),
            contexts: HashMap::new(),
            entities: HashMap::new(),
            entity_scopes: HashMap::new(),
            current_entity_scope: None,
            architectures: HashMap::new(),
            configs: HashMap::new(),
            pkg_units: HashMap::new(),
            pkg_decl_units: HashMap::new(),
            pkg_body_units: HashMap::new(),
            work_lib,
            analysis_lib: work_lib,
            std_lib,
            ieee_lib,
            strict_sema: true,
            vhdl_std: 2008,
            emit_sema_errors: false,
            sema_depth: 0,
            pkg_decl_ctx: false,
            diags: DiagBag::new(),
        }
    }

    pub fn add_parsed_file(
        &mut self,
        lib_name: &str,
        tree: &forkline_syntax::SyntaxTree,
        src: &str,
    ) -> usize {
        let lib = self.interner.intern_vhdl(lib_name);
        let hir = forkline_hir::lower_file(tree, src, &mut self.interner);
        let idx = self.files.len();
        for (uidx, du) in hir.units.iter().enumerate() {
            let fdecls: &[Decl] = match &du.unit {
                UnitKind::Package(p) => &p.decls,
                UnitKind::PackageBody(p) => &p.decls,
                _ => &[],
            };
            for (didx, d) in fdecls.iter().enumerate() {
                if matches!(
                    d,
                    Decl::Subprogram {
                        kind: SubprogKind::Function,
                        body: Some(_),
                        ..
                    }
                ) {
                    self.const_func_sites.push((idx, uidx, didx));
                }
            }
        }
        self.files.push(Arc::new(hir));
        self.file_libs.push(lib);
        idx
    }

    /// Analyze all loaded files in dependency order:
    /// 1. Context declarations
    /// 2. Packages & Package bodies (multi-pass for cross-package dependencies)
    /// 3. Entities & Architectures (including bidirectional expression/call checking)
    pub fn analyze_all(&mut self) {
        // Pass A: Index context declarations, entities, architectures
        let mut pkg_refs = Vec::new();
        let mut pkg_body_refs = Vec::new();
        let mut pkg_inst_refs = Vec::new();
        let mut entity_refs = Vec::new();
        let mut arch_refs = Vec::new();
        let mut config_refs = Vec::new();

        for (fidx, fhir) in self.files.iter().enumerate() {
            let lib = self.file_libs[fidx];
            for (uidx, du) in fhir.units.iter().enumerate() {
                let uref = UnitRef {
                    file_idx: fidx,
                    unit_idx: uidx,
                };
                match &du.unit {
                    UnitKind::Context(c) => {
                        self.contexts.insert((lib, c.name), c.clause.clone());
                    }
                    UnitKind::Package(p) => {
                        self.pkg_units.insert((lib, p.name), uref);
                        self.pkg_decl_units.insert((lib, p.name), uref);
                        pkg_refs.push((lib, uref));
                    }
                    UnitKind::PackageBody(pb) => {
                        self.pkg_body_units.insert((lib, pb.name), uref);
                        pkg_body_refs.push((lib, uref));
                    }
                    UnitKind::PackageInst(pi) => {
                        self.pkg_decl_units.insert((lib, pi.name), uref);
                        pkg_inst_refs.push((lib, uref));
                    }
                    UnitKind::Entity(e) => {
                        self.entities.insert((lib, e.name), uref);
                        entity_refs.push((lib, uref));
                    }
                    UnitKind::Arch(a) => {
                        if let Some(&ename) = a.entity.last() {
                            self.architectures
                                .entry((lib, ename))
                                .or_default()
                                .push((a.name, uref));
                        }
                        arch_refs.push((lib, uref));
                    }
                    UnitKind::Config(c) => {
                        self.configs.insert((lib, c.name), uref);
                        config_refs.push((lib, uref));
                    }
                }
            }
        }

        // Pass B: Topologically sort packages & generic package instantiations by `use`/`context`
        // dependencies so arbitrarily deep out-of-order package chains resolve cleanly!
        let ordered_pkgs = self.topo_sort_packages(&pkg_refs);
        for &(lib, uref) in &ordered_pkgs {
            self.analyze_package(lib, uref);
        }
        let mut body_added_consts = false;
        for &(lib, uref) in &pkg_body_refs {
            if self.analyze_package_body(lib, uref) {
                body_added_consts = true;
            }
        }
        let ordered_insts = self.topo_sort_packages(&pkg_inst_refs);
        for &(lib, uref) in &ordered_insts {
            self.analyze_package_inst(lib, uref);
        }
        // Convergence pass only when package bodies resolved new deferred constants or generic
        // package instantiations exist (pure package-body functions are already pre-indexed!).
        if body_added_consts || !pkg_inst_refs.is_empty() {
            for &(lib, uref) in &ordered_pkgs {
                self.analyze_package(lib, uref);
            }
            for &(lib, uref) in &ordered_insts {
                self.analyze_package_inst(lib, uref);
            }
        }

        // Pass C: Strict semantic check of packages, package bodies, entities & architectures
        self.emit_sema_errors = self.strict_sema;
        for &(lib, uref) in &ordered_pkgs {
            self.check_package_decls(lib, uref);
        }
        for &(lib, uref) in &ordered_insts {
            let clause = self.files[uref.file_idx].units[uref.unit_idx]
                .context
                .clone();
            let _ = self.build_context_scope_at(lib, &clause, Some(uref));
        }
        for &(lib, uref) in &pkg_body_refs {
            self.check_package_body(lib, uref);
        }
        for &(lib, uref) in &entity_refs {
            self.check_entity(lib, uref);
        }
        for &(lib, uref) in &arch_refs {
            self.check_arch(lib, uref);
        }
        for &(lib, uref) in &config_refs {
            self.check_config(lib, uref);
        }
        self.emit_sema_errors = false;
    }

    fn is_intra_file_forward_pkg(
        &self,
        from: Option<UnitRef>,
        target_lib: Symbol,
        pkg_name: Symbol,
    ) -> bool {
        let Some(u) = from else {
            return false;
        };
        let Some(&target) = self.pkg_decl_units.get(&(target_lib, pkg_name)) else {
            return false;
        };
        self.files[u.file_idx].file == self.files[target.file_idx].file
            && u.unit_idx < target.unit_idx
    }

    fn intern_qualified_pkg_consts(&mut self, lib: Symbol, pkg_name: Symbol, cenv: &ConstEnv) {
        let lib_str = self.interner.resolve(lib).to_owned();
        let pkg_str = self.interner.resolve(pkg_name).to_owned();
        let keys: Vec<Symbol> = cenv.values.keys().copied().collect();
        for k in keys {
            let k_str = self.interner.resolve(k).to_owned();
            if k_str.contains('.') {
                continue;
            }
            self.interner.intern_vhdl(&format!("{pkg_str}.{k_str}"));
            self.interner
                .intern_vhdl(&format!("{lib_str}.{pkg_str}.{k_str}"));
            self.interner.intern_vhdl(&format!("work.{pkg_str}.{k_str}"));
        }
    }

    pub fn build_context_scope(
        &self,
        current_lib: Symbol,
        clause: &ContextClauseHir,
    ) -> (ScopeStack, ConstEnv) {
        self.build_context_scope_inner(current_lib, clause, None, None, None)
    }

    fn build_context_scope_at(
        &mut self,
        current_lib: Symbol,
        clause: &ContextClauseHir,
        current_unit: Option<UnitRef>,
    ) -> (ScopeStack, ConstEnv) {
        let mut forward_errs: Vec<(Span, Symbol)> = Vec::new();
        let mut non_pkg_uses: Vec<Span> = Vec::new();
        let res = self.build_context_scope_inner(
            current_lib,
            clause,
            current_unit,
            Some(&mut forward_errs),
            Some(&mut non_pkg_uses),
        );
        if self.emit_sema_errors {
            for (sp, pkg_name) in forward_errs {
                self.diags.error(
                    "E_UNDECLARED_PACKAGE",
                    sp,
                    format!(
                        "package `{}` is used before its declaration in the same file (IEEE 1076-2008 §13.1)",
                        self.interner.display(pkg_name)
                    ),
                );
            }
            for sp in non_pkg_uses {
                self.err_expanded_name(sp);
            }
        }
        res
    }

    fn build_context_scope_inner(
        &self,
        current_lib: Symbol,
        clause: &ContextClauseHir,
        current_unit: Option<UnitRef>,
        mut forward_errs: Option<&mut Vec<(Span, Symbol)>>,
        mut non_pkg_uses: Option<&mut Vec<Span>>,
    ) -> (ScopeStack, ConstEnv) {
        let mut scopes = ScopeStack::default();
        let mut cenv = ConstEnv::default();

        // Implicit `std.standard.all`
        let standard_sym = self.interner.lookup_vhdl("standard");
        if let Some(ss) = standard_sym
            && let Some(pkg) = self.packages.get(&(self.std_lib, ss)) {
                scopes.push_scope(pkg.clone());
            }

        // Transitively expand context references (e.g. `context vunit_lib.vunit_context;`)
        let mut all_uses = clause.uses.clone();
        let mut ctx_queue: std::collections::VecDeque<(Symbol, Vec<Symbol>)> = clause
            .contexts
            .iter()
            .cloned()
            .map(|p| (current_lib, p))
            .collect();
        let mut visited_ctx: std::collections::HashSet<(Symbol, Symbol)> =
            std::collections::HashSet::new();
        while let Some((base_lib, ctx_path)) = ctx_queue.pop_front() {
            if ctx_path.len() >= 2 {
                let clib = self.resolve_lib_sym(base_lib, ctx_path[0]);
                let cname = ctx_path[1];
                if !visited_ctx.insert((clib, cname)) {
                    continue;
                }
                if let Some(cclause) = self.contexts.get(&(clib, cname)) {
                    all_uses.extend(cclause.uses.clone());
                    for nested in &cclause.contexts {
                        ctx_queue.push_back((clib, nested.clone()));
                    }
                }
            }
        }

        // Expose compiled packages in `current_lib` and declared `library` clauses via
        // `scopes.named_packages` (excluding packages declared later in the same file!).
        let mut visible_libs = vec![current_lib, self.std_lib, self.ieee_lib];
        for &l in &clause.libraries {
            let rl = self.resolve_lib_sym(current_lib, l);
            if !visible_libs.contains(&rl) {
                visible_libs.push(rl);
            }
        }
        for (&(plib, pname), pkg) in &self.packages {
            if visible_libs.contains(&plib)
                && !self.is_intra_file_forward_pkg(current_unit, plib, pname)
            {
                scopes.named_packages.entry(pname).or_insert_with(|| pkg.clone());
                if let Some(pc) = self.package_consts.get(&(plib, pname)) {
                    let lib_s = self.interner.resolve(plib);
                    let pkg_s = self.interner.resolve(pname);
                    for (&k, v) in &pc.values {
                        let k_s = self.interner.resolve(k);
                        for q in [
                            format!("{pkg_s}.{k_s}"),
                            format!("{lib_s}.{pkg_s}.{k_s}"),
                            format!("work.{pkg_s}.{k_s}"),
                        ] {
                            if let Some(qsym) = self.interner.lookup_vhdl(&q) {
                                cenv.insert_use(qsym, v.clone());
                            }
                        }
                    }
                }
            }
        }

        // Apply `use` clauses
        let mut imported = PackageScope::default();
        for u in &all_uses {
            if u.path.len() >= 2 {
                let lib = self.resolve_lib_sym(current_lib, u.path[0]);
                let pkg_name = u.path[1];
                if self.is_intra_file_forward_pkg(current_unit, lib, pkg_name) {
                    if let Some(ref mut errs) = forward_errs {
                        errs.push((u.span, pkg_name));
                    }
                    continue;
                }
                if let Some(pkg) = self.packages.get(&(lib, pkg_name)) {
                    scopes.named_packages.insert(pkg_name, pkg.clone());
                    if u.all {
                        merge_scope_from(&mut imported, pkg, Some((lib, pkg_name)));
                        if let Some(pc) = self.package_consts.get(&(lib, pkg_name)) {
                            for (&k, v) in &pc.values {
                                if imported.ambiguous_objects.contains(&k) {
                                    cenv.remove_use(k);
                                } else {
                                    cenv.insert_use(k, v.clone());
                                }
                            }
                            for (&k, &b) in &pc.array_bounds {
                                cenv.array_bounds.entry(k).or_insert(b);
                            }
                        }
                    } else if let Some(&item) = u.path.get(2) {
                        import_single_item(&mut imported, pkg, item, &self.types, &self.subprogs, self.vhdl_std >= 2008);
                        if let Some(pc) = self.package_consts.get(&(lib, pkg_name))
                            && let Some(v) = pc.values.get(&item) {
                                cenv.insert_use(item, v.clone());
                            }
                    }
                } else if self.names_non_package_unit(lib, pkg_name) {
                    if let Some(ref mut errs) = non_pkg_uses {
                        errs.push(u.span);
                    }
                }
            }
        }
        scopes.push_scope(imported);
        // Push local declarative scope
        scopes.push_scope(PackageScope::default());
        (scopes, cenv)
    }

    pub fn resolve_lib_sym(&self, current_lib: Symbol, lib_ref: Symbol) -> Symbol {
        if lib_ref == self.work_lib {
            current_lib
        } else {
            lib_ref
        }
    }

    fn resolve_analysis_lib(&self, lib_ref: Symbol) -> Symbol {
        self.resolve_lib_sym(self.analysis_lib, lib_ref)
    }

    /// Deterministically sort package / package-instantiation units in dependency order (Kahn's algorithm).
    /// Any cyclic nodes are appended in their original source order.
    fn topo_sort_packages(&self, refs: &[(Symbol, UnitRef)]) -> Vec<(Symbol, UnitRef)> {
        let n = refs.len();
        if n <= 1 {
            return refs.to_vec();
        }
        let mut key_to_idx: HashMap<(Symbol, Symbol), usize> = HashMap::with_capacity(n);
        for (idx, &(lib, uref)) in refs.iter().enumerate() {
            let name = match &self.files[uref.file_idx].units[uref.unit_idx].unit {
                UnitKind::Package(p) => Some(p.name),
                UnitKind::PackageInst(pi) => Some(pi.name),
                _ => None,
            };
            if let Some(pname) = name {
                key_to_idx.insert((lib, pname), idx);
            }
        }

        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut indeg: Vec<usize> = vec![0; n];
        for (idx, &(lib, uref)) in refs.iter().enumerate() {
            let du = &self.files[uref.file_idx].units[uref.unit_idx];
            let mut deps: Vec<(Symbol, Symbol)> = Vec::new();
            for u in &du.context.uses {
                if u.path.len() >= 2 {
                    let dep_lib = self.resolve_lib_sym(lib, u.path[0]);
                    deps.push((dep_lib, u.path[1]));
                }
            }
            for ctx_path in &du.context.contexts {
                if ctx_path.len() >= 2 {
                    let clib = self.resolve_lib_sym(lib, ctx_path[0]);
                    if let Some(cclause) = self.contexts.get(&(clib, ctx_path[1])) {
                        for u in &cclause.uses {
                            if u.path.len() >= 2 {
                                let dep_lib = self.resolve_lib_sym(clib, u.path[0]);
                                deps.push((dep_lib, u.path[1]));
                            }
                        }
                    }
                }
            }
            if let UnitKind::Package(p) = &du.unit {
                for d in &p.decls {
                    if let Decl::Use(items) = d {
                        for u in items {
                            if u.path.len() >= 2 {
                                let dep_lib = self.resolve_lib_sym(lib, u.path[0]);
                                deps.push((dep_lib, u.path[1]));
                            }
                        }
                    }
                }
            }
            if let UnitKind::PackageInst(pi) = &du.unit {
                if pi.uninst_pkg.len() >= 2 {
                    let dep_lib = self.resolve_lib_sym(lib, pi.uninst_pkg[0]);
                    deps.push((dep_lib, pi.uninst_pkg[1]));
                } else if let Some(&pname) = pi.uninst_pkg.first() {
                    deps.push((lib, pname));
                }
            }
            let mut seen_dep = std::collections::HashSet::new();
            for dep_key in deps {
                if let Some(&dep_idx) = key_to_idx.get(&dep_key) {
                    let dep_uref = refs[dep_idx].1;
                    // IEEE 1076-2008 §13.1: within a single file, forward package `use` is illegal;
                    // only allow topological reordering across distinct files (or bottom-up within one file).
                    let intra_file_forward =
                        self.files[uref.file_idx].file == self.files[dep_uref.file_idx].file
                            && uref.unit_idx < dep_uref.unit_idx;
                    if !intra_file_forward && dep_idx != idx && seen_dep.insert(dep_idx) {
                        adj[dep_idx].push(idx);
                        indeg[idx] += 1;
                    }
                }
            }
        }

        // Deterministic min-heap (by original index) Kahn's topological sort
        let mut ready: std::collections::BinaryHeap<std::cmp::Reverse<usize>> =
            std::collections::BinaryHeap::new();
        for (i, &deg) in indeg.iter().enumerate() {
            if deg == 0 {
                ready.push(std::cmp::Reverse(i));
            }
        }
        let mut order = Vec::with_capacity(n);
        let mut visited = vec![false; n];
        while let Some(std::cmp::Reverse(u)) = ready.pop() {
            visited[u] = true;
            order.push(refs[u]);
            for &v in &adj[u] {
                indeg[v] -= 1;
                if indeg[v] == 0 {
                    ready.push(std::cmp::Reverse(v));
                }
            }
        }
        // Append any remaining cyclic nodes deterministically
        for (i, &v) in visited.iter().enumerate() {
            if !v {
                order.push(refs[i]);
            }
        }
        order
    }

    fn analyze_package(&mut self, lib: Symbol, uref: UnitRef) {
        let fhir = Arc::clone(&self.files[uref.file_idx]);
        let du = &fhir.units[uref.unit_idx];
        let UnitKind::Package(p) = &du.unit else {
            return;
        };
        let prev_lib = self.analysis_lib;
        self.analysis_lib = lib;
        let (mut scopes, mut cenv) = self.build_context_scope_at(lib, &du.context, Some(uref));
        if !p.generics.is_empty() {
            self.register_interfaces(&fhir, &p.generics, &mut scopes, &mut cenv, true);
        }
        self.register_decls_at(&fhir, &p.decls, &mut scopes, &mut cenv, lib, Some(uref));
        let local_scope = scopes.scopes.pop().unwrap_or_default();
        let local_consts: std::collections::HashSet<Symbol> = local_scope
            .objects
            .keys()
            .copied()
            .chain(p.generics.iter().flat_map(|g| g.names.iter().copied()))
            .collect();
        let local_types: std::collections::HashSet<Symbol> =
            local_scope.types.keys().copied().collect();
        self.packages.insert((lib, p.name), local_scope);
        let mut clean_cenv = ConstEnv {
            values: cenv
                .values
                .into_iter()
                .filter(|(k, _)| local_consts.contains(k))
                .collect(),
            use_values: Default::default(),
            array_bounds: cenv
                .array_bounds
                .into_iter()
                .filter(|(k, _)| local_types.contains(k))
                .collect(),
        };
        self.intern_qualified_pkg_consts(lib, p.name, &clean_cenv);
        if let Some(prev) = self.package_consts.get(&(lib, p.name)) {
            for (&k, v) in &prev.values {
                clean_cenv.values.entry(k).or_insert_with(|| v.clone());
            }
        }
        self.package_consts.insert((lib, p.name), clean_cenv);
        self.analysis_lib = prev_lib;
    }

    fn analyze_package_inst(&mut self, lib: Symbol, uref: UnitRef) {
        let inst_fhir = Arc::clone(&self.files[uref.file_idx]);
        let du = &inst_fhir.units[uref.unit_idx];
        let UnitKind::PackageInst(pi) = &du.unit else {
            return;
        };
        let prev_lib = self.analysis_lib;
        self.analysis_lib = lib;
        let (inst_scopes, inst_cenv) =
            self.build_context_scope_at(lib, &du.context, Some(uref));
        let (pkg_scope, mut pkg_cenv) =
            self.instantiate_package_hir(lib, pi, &inst_fhir, &inst_scopes, &inst_cenv);
        pkg_cenv
            .values
            .retain(|k, _| !self.interner.resolve(*k).contains('.'));
        self.intern_qualified_pkg_consts(lib, pi.name, &pkg_cenv);
        self.packages.insert((lib, pi.name), pkg_scope);
        self.package_consts.insert((lib, pi.name), pkg_cenv);
        self.analysis_lib = prev_lib;
    }

    pub fn lookup_pkg_unit(&self, lib: Symbol, path: &[Symbol]) -> Option<(Symbol, UnitRef)> {
        let pkg_name = *path.last()?;
        let target_lib = if path.len() >= 2 {
            self.resolve_lib_sym(lib, path[0])
        } else {
            lib
        };
        if let Some(&r) = self.pkg_units.get(&(target_lib, pkg_name)) {
            return Some((target_lib, r));
        }
        self.pkg_units
            .iter()
            .find(|((_, pname), _)| *pname == pkg_name)
            .map(|((l, _), &r)| (*l, r))
    }

    pub fn resolve_uninst_package(
        &self,
        lib: Symbol,
        uninst: &[Symbol],
        scopes: &ScopeStack,
    ) -> Option<(Symbol, Arc<FileHir>, PackageHir, ContextClauseHir)> {
        if let Some((gen_lib, gen_ref)) = self.lookup_pkg_unit(lib, uninst) {
            let gen_fhir = Arc::clone(&self.files[gen_ref.file_idx]);
            if let UnitKind::Package(p) = &gen_fhir.units[gen_ref.unit_idx].unit {
                let pkg = p.clone();
                let ctx = gen_fhir.units[gen_ref.unit_idx].context.clone();
                return Some((gen_lib, gen_fhir, pkg, ctx));
            }
        }
        let name = *uninst.last()?;
        let take = |nr: &NestedPkgRef| -> (Symbol, Arc<FileHir>, PackageHir, ContextClauseHir) {
            let fhir = Arc::clone(&self.files[nr.file_idx]);
            (lib, fhir, nr.pkg.clone(), ContextClauseHir::default())
        };
        if uninst.len() <= 1 {
            for s in scopes.scopes.iter().rev() {
                if let Some(nr) = s.nested_pkgs.get(&name) {
                    return Some(take(nr));
                }
            }
            for pkg in scopes.named_packages.values() {
                if let Some(nr) = pkg.nested_pkgs.get(&name) {
                    return Some(take(nr));
                }
            }
        }
        if uninst.len() >= 2 {
            let parent = uninst[uninst.len() - 2];
            if let Some(ps) = scopes.named_packages.get(&parent) {
                if let Some(nr) = ps.nested_pkgs.get(&name) {
                    return Some(take(nr));
                }
            }
            let plib = if uninst.len() >= 3 {
                self.resolve_lib_sym(lib, uninst[0])
            } else {
                lib
            };
            if let Some(ps) = self.packages.get(&(plib, parent)) {
                if let Some(nr) = ps.nested_pkgs.get(&name) {
                    return Some(take(nr));
                }
            }
        }
        None
    }

    pub fn instantiate_package_hir(
        &mut self,
        lib: Symbol,
        pi: &PackageInstHir,
        inst_fhir: &FileHir,
        inst_scopes: &ScopeStack,
        inst_cenv: &ConstEnv,
    ) -> (PackageScope, ConstEnv) {
        let prev_lib = self.analysis_lib;
        self.analysis_lib = lib;
        let Some((gen_lib, gen_fhir, p, gen_ctx)) =
            self.resolve_uninst_package(lib, &pi.uninst_pkg, inst_scopes)
        else {
            self.analysis_lib = prev_lib;
            return (PackageScope::default(), ConstEnv::default());
        };
        let (mut scopes, mut pkg_cenv) = self.build_context_scope(gen_lib, &gen_ctx);
        self.register_interfaces(&gen_fhir, &p.generics, &mut scopes, &mut pkg_cenv, true);

        // Build ordered generic formal table with kinds for positional/named generic map substitution
        let mut generic_formals: Vec<(Symbol, InterfaceKind)> = Vec::new();
        for g in &p.generics {
            for &n in &g.names {
                generic_formals.push((n, g.iface_kind.clone()));
            }
        }
        let generic_names: Vec<Symbol> = generic_formals.iter().map(|(n, _)| *n).collect();
        for (pos, assoc) in pi.generic_map.iter().enumerate() {
            let formal = assoc
                .formal
                .and_then(|f| match inst_fhir.expr(f).kind {
                    Expr::Name(sym) => Some(sym),
                    _ => None,
                })
                .or_else(|| generic_names.get(pos).copied());
            let Some((fsym, act)) = formal.zip(assoc.actual) else {
                continue;
            };
            let fkind = generic_formals
                .iter()
                .find(|(n, _)| *n == fsym)
                .map(|(_, k)| k);
            match fkind {
                Some(InterfaceKind::Type) => {
                    if let Some(act_ty) = self
                        .resolve_generic_type_actual_constrained(inst_fhir, act, inst_scopes, inst_cenv)
                    {
                        scopes.current_mut().types.insert(fsym, act_ty);
                    }
                }
                Some(InterfaceKind::Package { .. }) => {
                    let pkg_leaf_lib = match &inst_fhir.expr(act).kind {
                        Expr::Name(s) => Some((None, *s)),
                        Expr::Selected { prefix, field } => {
                            let plib = expr_root_symbol(inst_fhir, *prefix)
                                .map(|ls| self.resolve_lib_sym(lib, ls));
                            Some((plib, *field))
                        }
                        _ => None,
                    };
                    if let Some((plib_opt, psym)) = pkg_leaf_lib {
                        let pscope = inst_scopes
                            .named_packages
                            .get(&psym)
                            .cloned()
                            .or_else(|| {
                                plib_opt.and_then(|pl| self.packages.get(&(pl, psym)).cloned())
                            })
                            .or_else(|| self.packages.get(&(lib, psym)).cloned())
                            .or_else(|| self.packages.get(&(self.work_lib, psym)).cloned())
                            .or_else(|| {
                                self.packages
                                    .iter()
                                    .find(|((_, pn), _)| *pn == psym)
                                    .map(|(_, ps)| ps.clone())
                            });
                        if let Some(ps) = pscope {
                            scopes.named_packages.insert(fsym, ps);
                        }
                    }
                }
                Some(InterfaceKind::Subprogram { .. }) => {
                    let ssym_opt = match &inst_fhir.expr(act).kind {
                        Expr::StringLit(s) => {
                            Some(self.interner.intern_vhdl(&format!("\"{}\"", s.to_ascii_lowercase())))
                        }
                        _ => expr_root_symbol(inst_fhir, act),
                    };
                    if let Some(ssym) = ssym_opt {
                        let sids = inst_scopes.lookup_subprogs(ssym);
                        if !sids.is_empty() {
                            let entry = scopes.current_mut().subprogs.entry(fsym).or_default();
                            for sid in sids {
                                if !entry.contains(&sid) {
                                    entry.push(sid);
                                }
                            }
                        }
                    }
                    // Re-resolve the interface subprogram signature against the instantiated types
                    // so implicit operators (e.g. `cmp_fn => "="` on `integer`) also match cleanly!
                    if let Some(InterfaceKind::Subprogram {
                        kind: skind,
                        params: sparams,
                        ret: sret,
                    }) = fkind.cloned()
                    {
                        let mut p_sigs = Vec::new();
                        let empty_funcs = HashMap::new();
                        for sp in &sparams {
                            let pty = self.resolve_subtype_ind(
                                &gen_fhir,
                                &sp.subtype,
                                &scopes,
                                &pkg_cenv,
                                &empty_funcs,
                            );
                            for &pn in &sp.names {
                                p_sigs.push(ParamSig {
                                    name: pn,
                                    ty: pty,
                                    has_default: sp.default.is_some(),
                                });
                            }
                        }
                        let ret_ty = sret.as_ref().map(|tm| self.lookup_type_mark(tm, &scopes));
                        let sid = SubprogId(self.subprogs.len() as u32);
                        self.subprogs.push(SubprogSig {
                            id: sid,
                            kind: skind,
                            name: fsym,
                            params: p_sigs,
                            ret: ret_ty,
                            span: pi.span,
                            is_builtin: false,
                        });
                        scopes.current_mut().subprogs.insert(fsym, vec![sid]);
                    }
                }
                _ => {
                    let funcs = self.collect_all_const_funcs();
                    if let Some(val) = eval_const_expr(
                        inst_fhir,
                        act,
                        inst_cenv,
                        &self.types,
                        &self.interner,
                        &funcs,
                        0,
                    ) {
                        pkg_cenv.insert(fsym, val);
                    }
                }
            }
        }
        self.register_decls(&gen_fhir, &p.decls, &mut scopes, &mut pkg_cenv);
        // A package instantiation is a copy of the uninstantiated package *and its body*
        // (IEEE 1076-2008 §4.9), so deferred constants and body subprograms are included.
        if let Some(&body_ref) = self.pkg_body_units.get(&(gen_lib, p.name)) {
            let body_fhir = Arc::clone(&self.files[body_ref.file_idx]);
            if let UnitKind::PackageBody(pb) = &body_fhir.units[body_ref.unit_idx].unit {
                self.register_decls_at(
                    &body_fhir,
                    &pb.decls,
                    &mut scopes,
                    &mut pkg_cenv,
                    gen_lib,
                    Some(body_ref),
                );
            }
        }
        let local_scope = scopes.scopes.pop().unwrap_or_default();
        let allowed_consts: std::collections::HashSet<Symbol> = local_scope
            .objects
            .keys()
            .copied()
            .chain(generic_names.iter().copied())
            .collect();
        let allowed_types: std::collections::HashSet<Symbol> =
            local_scope.types.keys().copied().collect();
        pkg_cenv.values.retain(|k, _| allowed_consts.contains(k));
        pkg_cenv.array_bounds.retain(|k, _| allowed_types.contains(k));
        self.analysis_lib = prev_lib;
        (local_scope, pkg_cenv)
    }

    fn expr_to_type_mark(hir: &FileHir, expr: ExprId) -> Option<Vec<Symbol>> {
        match &hir.expr(expr).kind {
            Expr::Name(s) => Some(vec![*s]),
            Expr::Selected { prefix, field } => {
                let mut mark = Self::expr_to_type_mark(hir, *prefix)?;
                mark.push(*field);
                Some(mark)
            }
            Expr::IndexedOrCall { prefix, .. } | Expr::Slice { prefix, .. } => {
                Self::expr_to_type_mark(hir, *prefix)
            }
            _ => None,
        }
    }

    pub fn resolve_generic_type_actual(
        &self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
    ) -> Option<TypeId> {
        // `ieee.numeric_std.unsigned` is a selected name of length 3. Looking up
        // only the last component would collapse numeric_std/numeric_bit `unsigned`.
        if let Some(mark) = Self::expr_to_type_mark(hir, expr) {
            let t = self.lookup_type_mark(&mark, scopes);
            if t != self.builtins.error {
                return Some(t);
            }
            if let Some(&last) = mark.last() {
                return scopes.lookup_type(last);
            }
        }
        None
    }

    pub fn resolve_generic_type_actual_constrained(
        &mut self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) -> Option<TypeId> {
        match &hir.expr(expr).kind {
            Expr::Slice { prefix, range } => {
                let base_ty = self.resolve_generic_type_actual(hir, *prefix, scopes)?;
                if let RangeHir::Bounds { lhs, dir, rhs, .. } = range {
                    let funcs = self.collect_all_const_funcs();
                    let lv = eval_const_expr(
                        hir,
                        *lhs,
                        cenv,
                        &self.types,
                        &self.interner,
                        &funcs,
                        0,
                    )
                    .and_then(|v| v.as_int());
                    let rv = eval_const_expr(
                        hir,
                        *rhs,
                        cenv,
                        &self.types,
                        &self.interner,
                        &funcs,
                        0,
                    )
                    .and_then(|v| v.as_int());
                    if let (Some(left), Some(right)) = (lv, rv) {
                        let sub_name = self.interner.intern_vhdl("<generic_subtype>");
                        let is_res = self.types.is_resolved(base_ty);
                        return Some(self.types.alloc(TypeKind::Subtype {
                            name: sub_name,
                            base: base_ty,
                            range: None,
                            index_bounds: vec![ArrayBound::Constrained {
                                left,
                                dir: *dir,
                                right,
                            }],
                            elem_subtype: None,
                                                        resolved: is_res,
                        }));
                    }
                }
                Some(base_ty)
            }
            _ => self.resolve_generic_type_actual(hir, expr, scopes),
        }
    }

    fn lookup_prefix_package(
        &self,
        hir: &FileHir,
        prefix: ExprId,
        scopes: &ScopeStack,
        current_lib: Symbol,
    ) -> Option<PackageScope> {
        match &hir.expr(prefix).kind {
            Expr::Name(ps) => scopes
                .named_packages
                .get(ps)
                .cloned()
                .or_else(|| self.packages.get(&(current_lib, *ps)).cloned())
                .or_else(|| {
                    let lib = self.resolve_lib_sym(current_lib, *ps);
                    self.packages.get(&(lib, *ps)).cloned()
                }),
            Expr::Selected { prefix: p, field } => {
                let lib = match &hir.expr(*p).kind {
                    Expr::Name(ls) => self.resolve_lib_sym(current_lib, *ls),
                    Expr::Selected { field: ls, .. } => self.resolve_lib_sym(current_lib, *ls),
                    _ => current_lib,
                };
                self.packages
                    .get(&(lib, *field))
                    .cloned()
                    .or_else(|| scopes.named_packages.get(field).cloned())
            }
            Expr::Paren(inner) => self.lookup_prefix_package(hir, *inner, scopes, current_lib),
            _ => None,
        }
    }

    fn bind_subprogram_alias_from_signature(
        &mut self,
        name: Symbol,
        signature: &AliasSignatureHir,
        span: Span,
        scopes: &mut ScopeStack,
    ) {
        let pname = self.interner.intern_vhdl("p");
        let mut params = Vec::with_capacity(signature.params.len());
        for tm in &signature.params {
            params.push(ParamSig {
                name: pname,
                ty: self.lookup_type_mark(tm, scopes),
                has_default: false,
            });
        }
        let ret = signature
            .ret
            .as_ref()
            .map(|tm| self.lookup_type_mark(tm, scopes));
        let kind = if ret.is_some() {
            SubprogKind::Function
        } else {
            SubprogKind::Procedure
        };
        let id = SubprogId(self.subprogs.len() as u32);
        self.subprogs.push(SubprogSig {
            id,
            kind,
            name,
            params,
            ret,
            span,
            is_builtin: false,
        });
        scopes.current_mut().subprogs.entry(name).or_default().push(id);
    }

    fn infer_alias_target_type(
        &self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
    ) -> Option<TypeId> {
        match &hir.expr(expr).kind {
            Expr::Name(s) => scopes.lookup_object(*s),
            Expr::Paren(inner) => self.infer_alias_target_type(hir, *inner, scopes),
            Expr::ExternalName { subtype, .. } => {
                Some(self.lookup_type_mark(&subtype.type_mark, scopes))
            }
            Expr::Slice { prefix, .. } => {
                // Return unconstrained base array type so `alias x_low is x(3 downto 0)` doesn't inherit `x`'s full static width!
                self.infer_alias_target_type(hir, *prefix, scopes)
                    .map(|pty| self.types.base_of(pty))
            }
            Expr::IndexedOrCall { prefix, args } => {
                let pty = self.infer_alias_target_type(hir, *prefix, scopes)?;
                // Check if single argument is a range attribute or discrete subtype slice (`x(sub_t)`)
                if args.len() == 1
                    && let Some(ae) = args[0].actual
                {
                    let is_rng = match &hir.expr(ae).kind {
                        Expr::Attr { attr, .. } => {
                            matches!(self.interner.resolve(*attr), "range" | "reverse_range")
                        }
                        Expr::Name(rsym) => scopes.lookup_type(*rsym).is_some(),
                        _ => false,
                    };
                    if is_rng {
                        return Some(pty);
                    }
                }
                match self.types.get(self.types.base_of(pty)) {
                    TypeKind::Array { elem, dims, .. } => {
                        if args.len() >= dims.len() {
                            Some(self.types.array_elem(pty).unwrap_or(*elem))
                        } else {
                            Some(pty)
                        }
                    }
                    _ => Some(pty),
                }
            }
            Expr::Selected { prefix, field } => {
                if let Some(pty) = self.infer_alias_target_type(hir, *prefix, scopes)
                    && let TypeKind::Record { fields, .. } =
                        self.types.get(self.types.base_of(pty))
                {
                    return fields
                        .iter()
                        .find(|(fnm, _)| fnm == field)
                        .map(|(_, fty)| *fty);
                }
                None
            }
            _ => None,
        }
    }

    fn analyze_package_body(&mut self, lib: Symbol, uref: UnitRef) -> bool {
        let fhir = Arc::clone(&self.files[uref.file_idx]);
        let du = &fhir.units[uref.unit_idx];
        let UnitKind::PackageBody(p) = &du.unit else {
            return false;
        };
        let prev_lib = self.analysis_lib;
        self.analysis_lib = lib;
        let (mut scopes, mut cenv) = self.build_context_scope_at(lib, &du.context, Some(uref));
        // IEEE 1076-2008 §12.1: a package body inherits the context clause of its package declaration.
        if let Some(&spec_ref) = self.pkg_units.get(&(lib, p.name)) {
            let sfhir = Arc::clone(&self.files[spec_ref.file_idx]);
            let s_du = &sfhir.units[spec_ref.unit_idx];
            let (s_scopes, s_cenv) =
                self.build_context_scope_at(lib, &s_du.context, Some(spec_ref));
            for s in s_scopes.scopes {
                scopes.push_scope(s);
            }
            for (k, v) in s_scopes.named_packages {
                scopes.named_packages.insert(k, v);
            }
            cenv.import_from(&s_cenv);
            if let UnitKind::Package(sp) = &s_du.unit
                && !sp.generics.is_empty()
            {
                self.register_interfaces(&sfhir, &sp.generics, &mut scopes, &mut cenv, true);
            }
        }
        if let Some(spec) = self.packages.get(&(lib, p.name)) {
            scopes.push_scope(spec.clone());
        }
        if let Some(pc) = self.package_consts.get(&(lib, p.name)) {
            for (&k, v) in &pc.values {
                cenv.insert(k, v.clone());
            }
        }
        scopes.push_scope(PackageScope::default());
        self.register_decls_at(&fhir, &p.decls, &mut scopes, &mut cenv, lib, Some(uref));
        // Merge deferred constant values declared in the package spec and completed in the package body
        let spec_objects: Option<std::collections::HashSet<Symbol>> = self
            .packages
            .get(&(lib, p.name))
            .map(|spec| spec.objects.keys().copied().collect());
        let mut added = false;
        let mut new_vals = Vec::new();
        for (k, v) in cenv.values {
            let in_spec = spec_objects
                .as_ref()
                .is_none_or(|objs| objs.contains(&k));
            if in_spec && !self.interner.resolve(k).contains('.') {
                new_vals.push((k, v));
            }
        }
        {
            let entry = self.package_consts.entry((lib, p.name)).or_default();
            for (k, v) in new_vals {
                if entry.values.get(&k) != Some(&v) {
                    entry.values.insert(k, v);
                    added = true;
                }
            }
        }
        if let Some(pc) = self.package_consts.get(&(lib, p.name)).cloned() {
            self.intern_qualified_pkg_consts(lib, p.name, &pc);
        }
        self.analysis_lib = prev_lib;
        added
    }

    fn check_package_decls(&mut self, lib: Symbol, uref: UnitRef) {
        let fhir = Arc::clone(&self.files[uref.file_idx]);
        let du = &fhir.units[uref.unit_idx];
        let UnitKind::Package(p) = &du.unit else {
            return;
        };
        let prev_lib = self.analysis_lib;
        self.analysis_lib = lib;
        let (mut scopes, mut cenv) = self.build_context_scope_at(lib, &du.context, Some(uref));
        let mut generic_syms = HashSet::new();
        for g in &p.generics {
            for &n in &g.names {
                generic_syms.insert(n);
            }
        }
        self.register_interfaces(&fhir, &p.generics, &mut scopes, &mut cenv, true);
        scopes.push_scope(PackageScope::default());
        self.register_decls_at(&fhir, &p.decls, &mut scopes, &mut cenv, lib, Some(uref));
        if self.emit_sema_errors {
            self.pkg_decl_ctx = true;
            self.check_decl_inits(&fhir, &p.decls, &mut scopes, &cenv, &generic_syms);
        }
        self.analysis_lib = prev_lib;
    }

    fn check_package_body(&mut self, lib: Symbol, uref: UnitRef) {
        let fhir = Arc::clone(&self.files[uref.file_idx]);
        let du = &fhir.units[uref.unit_idx];
        let UnitKind::PackageBody(p) = &du.unit else {
            return;
        };
        let prev_lib = self.analysis_lib;
        self.analysis_lib = lib;
        let (mut scopes, mut cenv) = self.build_context_scope_at(lib, &du.context, Some(uref));
        let mut generic_syms = HashSet::new();
        // IEEE 1076-2008 §12.1: a package body inherits the context clause & generics of its package declaration.
        if let Some(&spec_ref) = self.pkg_units.get(&(lib, p.name)) {
            let sfhir = Arc::clone(&self.files[spec_ref.file_idx]);
            let s_du = &sfhir.units[spec_ref.unit_idx];
            let prev = self.emit_sema_errors;
            self.emit_sema_errors = false;
            let (s_scopes, s_cenv) =
                self.build_context_scope_at(lib, &s_du.context, Some(spec_ref));
            self.emit_sema_errors = prev;
            for s in s_scopes.scopes {
                scopes.push_scope(s);
            }
            for (k, v) in s_scopes.named_packages {
                scopes.named_packages.insert(k, v);
            }
            cenv.import_from(&s_cenv);
            if let UnitKind::Package(sp) = &s_du.unit {
                for g in &sp.generics {
                    for &n in &g.names {
                        generic_syms.insert(n);
                    }
                }
                let prev = self.emit_sema_errors;
                self.emit_sema_errors = false;
                self.register_interfaces(&sfhir, &sp.generics, &mut scopes, &mut cenv, true);
                self.emit_sema_errors = prev;
            }
        }
        if let Some(spec) = self.packages.get(&(lib, p.name)) {
            scopes.push_scope(spec.clone());
        }
        if let Some(pc) = self.package_consts.get(&(lib, p.name)) {
            for (&k, v) in &pc.values {
                cenv.insert(k, v.clone());
            }
            for (&k, &b) in &pc.array_bounds {
                cenv.array_bounds.insert(k, b);
            }
        }
        scopes.push_scope(PackageScope::default());
        self.register_decls_at(&fhir, &p.decls, &mut scopes, &mut cenv, lib, Some(uref));
        if self.emit_sema_errors {
            if p.end_name.is_some() && p.end_name != Some(p.name) {
                self.err_pkg_body_name(p.span);
            }
            if self.package_spec_for_body(lib, p.name, uref.file_idx).is_none() {
                self.err_pkg_body_name(p.span);
            } else {
                self.check_deferred_constants(lib, p.name, uref.file_idx, &fhir, &p.decls);
            }
            self.check_decl_inits(&fhir, &p.decls, &mut scopes, &cenv, &generic_syms);
            self.check_subprog_bodies(&fhir, &p.decls, &mut scopes, &cenv, &generic_syms);
            if let Some(spec_ref) = self.package_spec_for_body(lib, p.name, uref.file_idx) {
                let sfhir = Arc::clone(&self.files[spec_ref.file_idx]);
                if let UnitKind::Package(sp) = &sfhir.units[spec_ref.unit_idx].unit {
                    self.check_subprogram_body_presence(&sp.decls, &p.decls);
                }
            }
        }
        self.analysis_lib = prev_lib;
    }

    fn check_entity(&mut self, lib: Symbol, uref: UnitRef) {
        let fhir = Arc::clone(&self.files[uref.file_idx]);
        let du = &fhir.units[uref.unit_idx];
        let UnitKind::Entity(entity) = &du.unit else {
            return;
        };
        let prev_lib = self.analysis_lib;
        self.analysis_lib = lib;
        let (mut scopes, mut cenv) = self.build_context_scope_at(lib, &du.context, Some(uref));
        let mut generic_syms = HashSet::new();
        for g in &entity.generics {
            for &n in &g.names {
                generic_syms.insert(n);
            }
        }
        if self.emit_sema_errors {
            let mut seen_ifaces: HashSet<Symbol> = HashSet::new();
            for iface in entity.generics.iter().chain(entity.ports.iter()) {
                for &n in &iface.names {
                    if !seen_ifaces.insert(n) {
                        self.diags.error(
                            "E_DUPLICATE_DECL",
                            iface.span,
                            format!(
                                "duplicate interface declaration `{}` in entity `{}`",
                                self.interner.display(n),
                                self.interner.display(entity.name)
                            ),
                        );
                    }
                }
            }
            // IEEE 1076 §4.3.2: generic constants only; ports are signals only.
            for (list, is_port) in [(&entity.generics, false), (&entity.ports, true)] {
                for iface in list {
                    if !matches!(iface.iface_kind, InterfaceKind::Object) {
                        continue;
                    }
                    let bad = if is_port {
                        matches!(
                            iface.class,
                            ObjectClass::Constant | ObjectClass::Variable | ObjectClass::File
                        )
                    } else {
                        matches!(
                            iface.class,
                            ObjectClass::Signal | ObjectClass::Variable | ObjectClass::File
                        )
                    };
                    let tmark = self.lookup_type_mark(&iface.subtype.type_mark, &scopes);
                    if self.is_file_or_access(tmark) {
                        self.diags.error(
                            "E_BAD_OBJECT_TYPE",
                            iface.span,
                            "an interface constant or signal cannot have a file or access type"
                                .to_owned(),
                        );
                    }
                    if bad {
                        self.diags.error(
                            "E_BAD_INTERFACE_CLASS",
                            iface.span,
                            format!(
                                "entity {} may only declare {} objects",
                                if is_port { "ports" } else { "generics" },
                                if is_port { "signal" } else { "constant" }
                            ),
                        );
                    }
                }
            }
        }
        self.register_interfaces(&fhir, &entity.generics, &mut scopes, &mut cenv, true);
        self.register_interfaces(&fhir, &entity.ports, &mut scopes, &mut cenv, false);
        self.register_decls_at(&fhir, &entity.decls, &mut scopes, &mut cenv, lib, Some(uref));
        if let Some(scope) = scopes.scopes.last() {
            self.entity_scopes.insert((lib, entity.name), scope.clone());
        }
        if self.emit_sema_errors {
            self.check_decl_inits(&fhir, &entity.decls, &mut scopes, &cenv, &generic_syms);
            self.check_subprog_bodies(&fhir, &entity.decls, &mut scopes, &cenv, &generic_syms);
        }
        self.analysis_lib = prev_lib;
    }

    fn check_arch(&mut self, lib: Symbol, uref: UnitRef) {
        let fhir = Arc::clone(&self.files[uref.file_idx]);
        let du = &fhir.units[uref.unit_idx];
        let UnitKind::Arch(arch) = &du.unit else {
            return;
        };
        let prev_entity_scope = self.current_entity_scope.take();
        let prev_lib = self.analysis_lib;
        self.analysis_lib = lib;
        let (mut scopes, mut cenv) = self.build_context_scope_at(lib, &du.context, Some(uref));
        let mut generic_syms: HashSet<Symbol> = HashSet::new();
        let mut generic_dep_objs: HashSet<Symbol> = HashSet::new();

        // Pull in entity's context, generics, ports, and declarations (without duplicating entity errors)
        if let Some(&ename) = arch.entity.last() {
            if let Some(&eref) = self.lookup_entity(lib, ename) {
                let efhir = Arc::clone(&self.files[eref.file_idx]);
                let e_du = &efhir.units[eref.unit_idx];
                let prev_emit = self.emit_sema_errors;
                self.emit_sema_errors = false;
                let (e_scopes, e_cenv) =
                    self.build_context_scope_at(lib, &e_du.context, Some(eref));
                for s in e_scopes.scopes {
                    scopes.push_scope(s);
                }
                for (k, v) in e_scopes.named_packages {
                    scopes.named_packages.insert(k, v);
                }
                cenv.import_from(&e_cenv);
                scopes.push_scope(PackageScope::default());
                if let UnitKind::Entity(e) = &e_du.unit {
                    for g in &e.generics {
                        for &n in &g.names {
                            generic_syms.insert(n);
                        }
                    }
                    for p in &e.ports {
                        if subtype_uses_any_sym(&efhir, &p.subtype, &generic_syms) {
                            for &n in &p.names {
                                generic_dep_objs.insert(n);
                            }
                        }
                    }
                    self.register_interfaces(&efhir, &e.generics, &mut scopes, &mut cenv, true);
                    self.register_interfaces(&efhir, &e.ports, &mut scopes, &mut cenv, false);
                    self.register_decls_at(
                        &efhir,
                        &e.decls,
                        &mut scopes,
                        &mut cenv,
                        lib,
                        Some(eref),
                    );
                    if let Some(scope) = scopes.scopes.last() {
                        self.current_entity_scope = Some((ename, scope.clone()));
                    }
                }
                self.emit_sema_errors = prev_emit;
            } else if self.emit_sema_errors {
                self.diags.error(
                    "E_UNDECLARED_ENTITY",
                    arch.span,
                    format!(
                        "architecture `{}` references undeclared entity `{}`",
                        self.interner.display(arch.name),
                        self.interner.display(ename)
                    ),
                );
            }
        }

        for d in &arch.decls {
            collect_generic_dep_decl(&fhir, d, &generic_syms, &mut generic_dep_objs);
        }
        self.register_decls_at(&fhir, &arch.decls, &mut scopes, &mut cenv, lib, Some(uref));

        if self.emit_sema_errors {
            self.check_decl_inits(&fhir, &arch.decls, &mut scopes, &cenv, &generic_dep_objs);
            self.check_subprog_bodies(&fhir, &arch.decls, &mut scopes, &cenv, &generic_dep_objs);
        }

        // Run bidirectional type/overload/mode/width check over concurrent statements & processes
        for stmt in &arch.stmts {
            self.check_conc_stmt(
                lib,
                &fhir,
                stmt,
                &mut scopes,
                &mut cenv,
                &generic_syms,
                &generic_dep_objs,
            );
        }

        if self.emit_sema_errors {
            for cc in &arch.config_specs {
                self.check_binding_indication(lib, cc);
            }
        }
        self.current_entity_scope = prev_entity_scope;
        self.analysis_lib = prev_lib;
    }

    fn check_config(&mut self, lib: Symbol, uref: UnitRef) {
        if !self.emit_sema_errors {
            return;
        }
        let fhir = Arc::clone(&self.files[uref.file_idx]);
        let UnitKind::Config(cfg) = &fhir.units[uref.unit_idx].unit else {
            return;
        };
        let prev_lib = self.analysis_lib;
        self.analysis_lib = lib;
        let Some(&ename) = cfg.entity.last() else {
            self.analysis_lib = prev_lib;
            return;
        };
        let elib = if cfg.entity.len() >= 2 {
            self.resolve_lib_sym(lib, cfg.entity[0])
        } else {
            lib
        };
        // A configuration-only fragment (Ashenden book excerpts, etc.) may
        // name an entity declared in another file that is not in this
        // compilation. Skip further checks rather than reject a partial unit.
        if self.lookup_entity(elib, ename).is_none() {
            self.analysis_lib = prev_lib;
            return;
        }
        let Some(block) = &cfg.block else {
            self.analysis_lib = prev_lib;
            return;
        };
        let Some(&spec) = block.arch_or_label.last() else {
            self.analysis_lib = prev_lib;
            return;
        };
        let archs = self
            .lookup_archs(elib, ename)
            .map(|v| v.to_vec())
            .unwrap_or_default();
        let Some((_, aref)) = archs.iter().find(|(n, _)| *n == spec) else {
            self.diags.error(
                "E_CONFIG_BLOCK_SPEC",
                block.span,
                format!(
                    "block configuration `{}` is not an architecture of entity `{}`",
                    self.interner.display(spec),
                    self.interner.display(ename)
                ),
            );
            self.analysis_lib = prev_lib;
            return;
        };
        let aref = *aref;
        let afhir = Arc::clone(&self.files[aref.file_idx]);
        let UnitKind::Arch(arch) = &afhir.units[aref.unit_idx].unit else {
            self.analysis_lib = prev_lib;
            return;
        };
        let stmts = arch.stmts.clone();
        self.check_block_config_region(elib, block, &stmts);
        self.analysis_lib = prev_lib;
    }

    fn check_block_config_region(
        &mut self,
        lib: Symbol,
        block: &BlockConfigHir,
        stmts: &[ConcStmt],
    ) {
        for cc in &block.comp_configs {
            self.check_binding_indication(lib, cc);
        }
        for sub in &block.sub_blocks {
            let Some(&spec) = sub.arch_or_label.last() else {
                continue;
            };
            match region_body_stmts(stmts, spec) {
                Some(inner) => self.check_block_config_region(lib, sub, &inner),
                None => {
                    self.diags.error(
                        "E_CONFIG_BLOCK_SPEC",
                        sub.span,
                        format!(
                            "`{}` is not a block or generate label in this declarative region",
                            self.interner.display(spec)
                        ),
                    );
                }
            }
        }
    }

    fn check_binding_indication(&mut self, lib: Symbol, cc: &CompConfigHir) {
        if cc.uses_configuration {
            let Some(&cname) = cc.target_entity.last() else {
                return;
            };
            let clib = if cc.target_entity.len() >= 2 {
                self.resolve_lib_sym(lib, cc.target_entity[0])
            } else {
                lib
            };
            if self.lookup_config(clib, cname).is_none() {
                self.diags.error(
                    "E_UNDECLARED_CONFIGURATION",
                    cc.span,
                    format!(
                        "undeclared configuration `{}`",
                        self.interner.display(cname)
                    ),
                );
            }
            return;
        }
        let Some(&ename) = cc.target_entity.last() else {
            // `use open` or default binding
            return;
        };
        let elib = if cc.target_entity.len() >= 2 {
            self.resolve_lib_sym(lib, cc.target_entity[0])
        } else {
            lib
        };
        // Same partial-unit rule as check_config: a binding may name an
        // entity that lives in another file of a multi-file design.
        if self.lookup_entity(elib, ename).is_none() {
            return;
        }
        if let Some(arch) = cc.target_arch {
            let found = self
                .lookup_archs(elib, ename)
                .is_some_and(|v| v.iter().any(|(n, _)| *n == arch));
            if !found {
                self.diags.error(
                    "E_UNDECLARED_ARCHITECTURE",
                    cc.span,
                    format!(
                        "entity `{}` has no architecture named `{}`",
                        self.interner.display(ename),
                        self.interner.display(arch)
                    ),
                );
            }
        }
        if let Some(nested) = &cc.block {
            // A block configuration inside a component configuration starts at
            // the bound architecture, or at a block/generate of that architecture.
            let Some(&spec) = nested.arch_or_label.last() else {
                return;
            };
            let archs = self
                .lookup_archs(elib, ename)
                .map(|v| v.to_vec())
                .unwrap_or_default();
            if let Some((_, aref)) = archs.iter().find(|(n, _)| *n == spec) {
                let afhir = Arc::clone(&self.files[aref.file_idx]);
                if let UnitKind::Arch(arch) = &afhir.units[aref.unit_idx].unit {
                    let stmts = arch.stmts.clone();
                    self.check_block_config_region(elib, nested, &stmts);
                }
                return;
            }
            let aref = if let Some(ta) = cc.target_arch {
                archs.iter().find(|(n, _)| *n == ta).map(|(_, r)| *r)
            } else {
                archs.first().map(|(_, r)| *r)
            };
            if let Some(aref) = aref {
                let afhir = Arc::clone(&self.files[aref.file_idx]);
                if let UnitKind::Arch(arch) = &afhir.units[aref.unit_idx].unit
                    && let Some(inner) = region_body_stmts(&arch.stmts, spec)
                {
                    self.check_block_config_region(elib, nested, &inner);
                    return;
                }
            }
            self.diags.error(
                "E_CONFIG_BLOCK_SPEC",
                nested.span,
                format!(
                    "block configuration `{}` does not name the bound architecture or a block/generate of it",
                    self.interner.display(spec)
                ),
            );
        }
    }

    fn check_component_generic_map(
        &mut self,
        hir: &FileHir,
        scopes: &ScopeStack,
        cname: Symbol,
        generic_map: &[Assoc],
        inst_span: Span,
    ) {
        let Some(generics) = component_generics_of(scopes, cname) else {
            return;
        };
        if generics.is_empty() {
            return;
        }
        let mut bound = vec![false; generics.len()];
        for (pos, assoc) in generic_map.iter().enumerate() {
            let idx = if let Some(f) = assoc.formal {
                if let Some(fsym) = expr_root_symbol(hir, f) {
                    generics.iter().position(|(n, _, _)| *n == fsym)
                } else {
                    None
                }
            } else if pos < generics.len() {
                Some(pos)
            } else {
                None
            };
            if let Some(idx) = idx
                && assoc.actual.is_some()
            {
                bound[idx] = true;
            }
        }
        for (i, &(gname, is_type, has_default)) in generics.iter().enumerate() {
            if is_type && !has_default && !bound[i] {
                self.diags.error(
                    "E_UNMAPPED_TYPE_GENERIC",
                    inst_span,
                    format!(
                        "unassociated type generic `{}` of component `{}` has no default",
                        self.interner.display(gname),
                        self.interner.display(cname)
                    ),
                );
            }
        }
    }

    pub fn lookup_entity(&self, lib: Symbol, name: Symbol) -> Option<&UnitRef> {
        if let Some(r) = self.entities.get(&(lib, name)) {
            return Some(r);
        }
        // Fallback across all loaded libraries when library was auto-inferred
        self.entities
            .iter()
            .find(|((_, ename), _)| *ename == name)
            .map(|(_, r)| r)
    }

    pub fn lookup_archs(&self, lib: Symbol, name: Symbol) -> Option<&[(Symbol, UnitRef)]> {
        if let Some(v) = self.architectures.get(&(lib, name)) {
            return Some(v.as_slice());
        }
        self.architectures
            .iter()
            .find(|((_, ename), _)| *ename == name)
            .map(|(_, v)| v.as_slice())
    }

    pub fn lookup_config(&self, lib: Symbol, name: Symbol) -> Option<&UnitRef> {
        if let Some(r) = self.configs.get(&(lib, name)) {
            return Some(r);
        }
        self.configs
            .iter()
            .find(|((_, cname), _)| *cname == name)
            .map(|(_, r)| r)
    }

    /// Leading synthesized block generics (and the implicit GUARD signal)
    /// live at the front of `decls`. Ports must be registered after that
    /// prefix and before the remaining declarations, so a port subtype can
    /// mention a generic and a later decl can mention a port `'subtype`.
    pub fn block_generic_prefix_len(&self, decls: &[Decl]) -> usize {
        let mut i = 0;
        if let Some(Decl::Signal { names, .. }) = decls.first() {
            if names.len() == 1 && self.interner.resolve(names[0]) == "guard" {
                i = 1;
            }
        }
        while i < decls.len() {
            match &decls[i] {
                Decl::Subtype { .. } | Decl::Constant { .. } => i += 1,
                _ => break,
            }
        }
        i
    }

    pub fn register_interfaces(
        &mut self,
        hir: &FileHir,
        ifaces: &[InterfaceDecl],
        scopes: &mut ScopeStack,
        cenv: &mut ConstEnv,
        eval_defaults: bool,
    ) {
        let file_arcs: Vec<Arc<FileHir>> = self.files.iter().map(Arc::clone).collect();
        let mut funcs: HashMap<Symbol, Vec<ConstFuncRef<'_>>> =
            HashMap::with_capacity(self.const_func_sites.len());
        for &(fidx, uidx, didx) in &self.const_func_sites {
            let f = &file_arcs[fidx];
            let fdecls: &[Decl] = match &f.units[uidx].unit {
                UnitKind::Package(p) => &p.decls,
                UnitKind::PackageBody(p) => &p.decls,
                _ => &[],
            };
            if let Some(Decl::Subprogram {
                kind: SubprogKind::Function,
                name,
                params,
                decls: ldecls,
                body: Some(stmts),
                ..
            }) = fdecls.get(didx)
            {
                let mut pnames = Vec::new();
                let mut ptypes = Vec::new();
                for p in params {
                    let pt = p.subtype.type_mark.last().copied();
                    for &n in &p.names {
                        pnames.push(n);
                        ptypes.push(pt);
                    }
                }
                funcs.entry(*name).or_default().push(ConstFuncRef {
                    hir: f.as_ref(),
                    params: pnames,
                    param_types: ptypes,
                    decls: ldecls.as_slice(),
                    body: stmts.as_slice(),
                });
            }
        }
        for iface in ifaces {
            match &iface.iface_kind {
                InterfaceKind::Type => {
                    let eq_sym = self.interner.intern_vhdl("\"=\"");
                    let neq_sym = self.interner.intern_vhdl("\"/=\"");
                    let p_l = self.interner.intern_vhdl("l");
                    let p_r = self.interner.intern_vhdl("r");
                    for &name in &iface.names {
                        let ty = self.types.alloc(TypeKind::GenericType { name });
                        scopes.current_mut().types.insert(name, ty);
                        for op_sym in [eq_sym, neq_sym] {
                            let id = SubprogId(self.subprogs.len() as u32);
                            self.subprogs.push(SubprogSig {
                                id,
                                kind: SubprogKind::Function,
                                name: op_sym,
                                params: vec![
                                    ParamSig { name: p_l, ty, has_default: false },
                                    ParamSig { name: p_r, ty, has_default: false },
                                ],
                                ret: Some(self.builtins.boolean),
                                span: iface.span,
                                is_builtin: true,
                            });
                            scopes.current_mut().subprogs.entry(op_sym).or_default().push(id);
                        }
                    }
                    continue;
                }
                InterfaceKind::Package { uninst_pkg } => {
                    let pkg_scope = if uninst_pkg.len() >= 2 {
                        let plib = self.resolve_analysis_lib(uninst_pkg[0]);
                        self.packages.get(&(plib, uninst_pkg[1])).cloned()
                    } else if let Some(&pname) = uninst_pkg.first() {
                        self.packages
                            .get(&(self.analysis_lib, pname))
                            .cloned()
                            .or_else(|| scopes.named_packages.get(&pname).cloned())
                    } else {
                        None
                    };
                    if let Some(ps) = pkg_scope {
                        for &name in &iface.names {
                            scopes.named_packages.insert(name, ps.clone());
                        }
                    }
                    continue;
                }
                InterfaceKind::Subprogram { kind, params, ret } => {
                    let mut p_sigs = Vec::new();
                    for p in params {
                        let pty = self.resolve_subtype_ind(hir, &p.subtype, scopes, cenv, &funcs);
                        for &pn in &p.names {
                            p_sigs.push(ParamSig {
                                name: pn,
                                ty: pty,
                                has_default: p.default.is_some(),
                            });
                        }
                    }
                    let ret_ty = ret.as_ref().map(|tm| self.lookup_type_mark(tm, scopes));
                    for &name in &iface.names {
                        let id = SubprogId(self.subprogs.len() as u32);
                        self.subprogs.push(SubprogSig {
                            id,
                            kind: *kind,
                            name,
                            params: p_sigs.clone(),
                            ret: ret_ty,
                            span: iface.span,
                            is_builtin: false,
                        });
                        scopes.current_mut().subprogs.entry(name).or_default().push(id);
                    }
                    continue;
                }
                InterfaceKind::Object => {}
            }
            let ty = self.resolve_subtype_ind(hir, &iface.subtype, scopes, cenv, &funcs);
            let bound = self.extract_first_bound(ty);
            let kind = if eval_defaults {
                ObjectKind::Generic
            } else {
                ObjectKind::Port(iface.mode.unwrap_or(PortMode::In))
            };
            for &name in &iface.names {
                scopes.current_mut().objects.insert(name, ty);
                scopes.current_mut().object_kinds.insert(name, kind);
                if let Some(b) = bound {
                    cenv.array_bounds.insert(name, b);
                }
                if eval_defaults
                    && let Some(def_e) = iface.default
                        && let Some(val) = eval_const_expr(
                            hir,
                            def_e,
                            cenv,
                            &self.types,
                            &self.interner,
                            &funcs,
                            0,
                        )
                        .or_else(|| {
                            crate::const_eval::enum_lit_from_expr(
                                hir, def_e, &self.types, &self.interner, ty,
                            )
                        }) {
                            let base_tid = self.types.base_of(ty);
                            let is_non_string_array = self.types.array_elem(base_tid).is_some()
                                && base_tid != self.types.base_of(self.builtins.string);
                            let val = match (is_non_string_array, val) {
                                (true, ConstVal::Str(s)) => ConstVal::Bits(s),
                                (_, other) => other,
                            };
                            let val = fold_record_const(
                                &self.types,
                                ty,
                                apply_declared_const_type(val, ty, &self.types, &self.interner),
                            );
                            cenv.insert(name, val);
                        }
            }
            if self.emit_sema_errors && ty != self.builtins.error
                && let Some(def_e) = iface.default {
                    self.resolve_expr_in(hir, scopes, def_e, ExpectedType::Exact(ty));
                }
        }
    }

    pub fn collect_all_const_funcs(&self) -> HashMap<Symbol, Vec<ConstFuncRef<'_>>> {
        let mut funcs: HashMap<Symbol, Vec<ConstFuncRef<'_>>> = HashMap::new();
        for fhir in &self.files {
            for du in &fhir.units {
                let decls: &[Decl] = match &du.unit {
                    UnitKind::Package(p) => &p.decls,
                    UnitKind::PackageBody(p) => &p.decls,
                    UnitKind::Entity(e) => &e.decls,
                    UnitKind::Arch(a) => &a.decls,
                    _ => &[],
                };
                for d in decls {
                    if let Decl::Subprogram {
                        kind: SubprogKind::Function,
                        name,
                        params,
                        decls: fdecls,
                        body: Some(stmts),
                        ..
                    } = d
                    {
                        let mut pnames = Vec::new();
                        let mut ptypes = Vec::new();
                        for p in params {
                            let pt = p.subtype.type_mark.last().copied();
                            for &n in &p.names {
                                pnames.push(n);
                                ptypes.push(pt);
                            }
                        }
                        funcs.entry(*name).or_default().push(ConstFuncRef {
                            hir: fhir,
                            params: pnames,
                            param_types: ptypes,
                            decls: fdecls.as_slice(),
                            body: stmts.as_slice(),
                        });
                    }
                }
            }
        }
        funcs
    }

    pub fn register_decls(
        &mut self,
        hir: &FileHir,
        decls: &[Decl],
        scopes: &mut ScopeStack,
        cenv: &mut ConstEnv,
    ) {
        let lib = self.analysis_lib;
        self.register_decls_at(hir, decls, scopes, cenv, lib, None);
    }

    fn register_decls_at(
        &mut self,
        hir: &FileHir,
        decls: &[Decl],
        scopes: &mut ScopeStack,
        cenv: &mut ConstEnv,
        current_lib: Symbol,
        current_unit: Option<UnitRef>,
    ) {
        let prev_lib = self.analysis_lib;
        self.analysis_lib = current_lib;
        // O(1) Arc handle snapshot of loaded files (zero deep AST clones!).
        let file_arcs: Vec<Arc<FileHir>> = self.files.iter().map(Arc::clone).collect();
        let mut funcs: HashMap<Symbol, Vec<ConstFuncRef<'_>>> =
            HashMap::with_capacity(self.const_func_sites.len() + 8);
        for &(fidx, uidx, didx) in &self.const_func_sites {
            let f = &file_arcs[fidx];
            let fdecls: &[Decl] = match &f.units[uidx].unit {
                UnitKind::Package(p) => &p.decls,
                UnitKind::PackageBody(p) => &p.decls,
                _ => &[],
            };
            if let Some(Decl::Subprogram {
                kind: SubprogKind::Function,
                name,
                params,
                decls: ldecls,
                body: Some(stmts),
                ..
            }) = fdecls.get(didx)
            {
                let mut pnames = Vec::new();
                let mut ptypes = Vec::new();
                for p in params {
                    let pt = p.subtype.type_mark.last().copied();
                    for &n in &p.names {
                        pnames.push(n);
                        ptypes.push(pt);
                    }
                }
                funcs.entry(*name).or_default().push(ConstFuncRef {
                    hir: f.as_ref(),
                    params: pnames,
                    param_types: ptypes,
                    decls: ldecls.as_slice(),
                    body: stmts.as_slice(),
                });
            }
        }
        for d in decls {
            if let Decl::Subprogram {
                kind: SubprogKind::Function,
                name,
                params,
                decls: ldecls,
                body: Some(stmts),
                ..
            } = d
            {
                let mut pnames = Vec::new();
                let mut ptypes = Vec::new();
                for p in params {
                    let pt = p.subtype.type_mark.last().copied();
                    for &n in &p.names {
                        pnames.push(n);
                        ptypes.push(pt);
                    }
                }
                funcs.entry(*name).or_default().push(ConstFuncRef {
                    hir,
                    params: pnames,
                    param_types: ptypes,
                    decls: ldecls.as_slice(),
                    body: stmts.as_slice(),
                });
            }
        }

        for d in decls {
            match d {
                Decl::Use(items) => {
                    for u in items {
                        if u.path.len() == 1 {
                            let pkg_name = u.path[0];
                            let pkg_opt = scopes
                                .named_packages
                                .get(&pkg_name)
                                .cloned()
                                .or_else(|| self.packages.get(&(current_lib, pkg_name)).cloned())
                                .or_else(|| self.packages.get(&(self.work_lib, pkg_name)).cloned());
                            if let Some(pkg) = pkg_opt {
                                scopes.named_packages.insert(pkg_name, pkg.clone());
                                if u.all {
                                    merge_scope(scopes.current_mut(), &pkg);
                                    if let Some(pc) = self
                                        .package_consts
                                        .get(&(current_lib, pkg_name))
                                        .or_else(|| self.package_consts.get(&(self.work_lib, pkg_name)))
                                    {
                                        for (&k, v) in &pc.values {
                                            cenv.insert_use(k, v.clone());
                                        }
                                        for (&k, &b) in &pc.array_bounds {
                                            cenv.array_bounds.entry(k).or_insert(b);
                                        }
                                    }
                                }
                            }
                        } else if u.path.len() == 2 && scopes.named_packages.contains_key(&u.path[0]) {
                            let pkg_name = u.path[0];
                            let item = u.path[1];
                            if let Some(pkg) = scopes.named_packages.get(&pkg_name).cloned() {
                                import_single_item(
                                    scopes.current_mut(),
                                    &pkg,
                                    item,
                                    &self.types,
                                    &self.subprogs,
                                    self.vhdl_std >= 2008,
                                );
                                if let Some(pc) = self
                                    .package_consts
                                    .get(&(current_lib, pkg_name))
                                    .or_else(|| self.package_consts.get(&(self.work_lib, pkg_name)))
                                    && let Some(v) = pc.values.get(&item)
                                {
                                    cenv.insert_use(item, v.clone());
                                }
                            }
                        } else if u.path.len() >= 2 {
                            let lib = self.resolve_lib_sym(current_lib, u.path[0]);
                            let pkg_name = u.path[1];
                            if self.is_intra_file_forward_pkg(current_unit, lib, pkg_name) {
                                if self.emit_sema_errors {
                                    self.diags.error(
                                        "E_UNDECLARED_PACKAGE",
                                        u.span,
                                        format!(
                                            "package `{}` is used before its declaration in the same file (IEEE 1076-2008 §13.1)",
                                            self.interner.display(pkg_name)
                                        ),
                                    );
                                }
                                continue;
                            }
                            if let Some(pkg) = self.packages.get(&(lib, pkg_name)).cloned() {
                                scopes.named_packages.insert(pkg_name, pkg.clone());
                                if u.all {
                                    merge_scope_from(scopes.current_mut(), &pkg, Some((lib, pkg_name)));
                                    if let Some(pc) = self.package_consts.get(&(lib, pkg_name)) {
                                        for (&k, v) in &pc.values {
                                            if scopes.current_mut().ambiguous_objects.contains(&k) {
                                                cenv.remove_use(k);
                                            } else {
                                                cenv.insert_use(k, v.clone());
                                            }
                                        }
                                        for (&k, &b) in &pc.array_bounds {
                                            cenv.array_bounds.entry(k).or_insert(b);
                                        }
                                    }
                                } else if let Some(&item) = u.path.get(2) {
                                    import_single_item(
                                        scopes.current_mut(),
                                        &pkg,
                                        item,
                                        &self.types,
                                        &self.subprogs,
                                        self.vhdl_std >= 2008,
                                    );
                                    if let Some(pc) = self.package_consts.get(&(lib, pkg_name))
                                        && let Some(v) = pc.values.get(&item) {
                                            cenv.insert_use(item, v.clone());
                                        }
                                }
                            } else if self.emit_sema_errors && self.names_non_package_unit(lib, pkg_name)
                            {
                                self.err_expanded_name(u.span);
                            }
                        }
                    }
                }
                Decl::Type { name, def, .. } => {
                    let tid = match def {
                        Some(TypeDef::Enum(lits)) => {
                            let tid = self.types.alloc(TypeKind::Enum {
                                name: *name,
                                lits: lits.clone(),
                            });
                            for l in lits {
                                match l {
                                    EnumLit::Ident { sym, .. } => {
                                        scopes
                                            .current_mut()
                                            .enum_lits
                                            .entry(*sym)
                                            .or_default()
                                            .push(tid);
                                    }
                                    EnumLit::Char(c) => {
                                        scopes
                                            .current_mut()
                                            .char_lits
                                            .entry(*c)
                                            .or_default()
                                            .push(tid);
                                    }
                                }
                            }
                            tid
                        }
                        Some(TypeDef::Range(r))
                            if matches!(r, RangeHir::Bounds { .. })
                                && real_range_bounds(
                                    hir, r, cenv, &self.types, &self.interner, &funcs,
                                )
                                .is_some() =>
                        {
                            let (lo, hi) = real_range_bounds(
                                hir, r, cenv, &self.types, &self.interner, &funcs,
                            )
                            .unwrap_or((f64::MIN, f64::MAX));
                            self.types.alloc(TypeKind::Real { lo, hi })
                        }
                        Some(TypeDef::Range(r)) => {
                            let (lo, hi) = eval_range(
                                hir,
                                r,
                                cenv,
                                &self.types,
                                &self.interner,
                                &funcs,
                                0,
                            )
                            .map(|(l, _, r)| (l.min(r), l.max(r)))
                            .unwrap_or((i32::MIN as i64, i32::MAX as i64));
                            self.types.alloc(TypeKind::Integer { lo, hi })
                        }
                        Some(TypeDef::Physical {
                            base_unit, units, ..
                        }) => {
                            let mut unit_mults = std::collections::HashMap::new();
                            unit_mults.insert(*base_unit, 1i64);
                            cenv.insert(*base_unit, ConstVal::TimeFs(1));
                            let mut unit_list = vec![(*base_unit, 1i64)];
                            for &(usym, expr) in units {
                                let mult = eval_phys_unit_mult(
                                    hir,
                                    expr,
                                    &unit_mults,
                                    cenv,
                                    &self.interner,
                                )
                                .unwrap_or(1);
                                unit_mults.insert(usym, mult);
                                unit_list.push((usym, mult));
                                cenv.insert(usym, ConstVal::TimeFs(mult));
                            }
                            let phys_tid = self.types.alloc(TypeKind::Physical {
                                base_unit: *base_unit,
                                units: unit_list,
                            });
                            scopes.current_mut().objects.insert(*base_unit, phys_tid);
                            scopes.current_mut().object_kinds.insert(*base_unit, ObjectKind::Constant);
                            for &(usym, _) in units {
                                scopes.current_mut().objects.insert(usym, phys_tid);
                                scopes.current_mut().object_kinds.insert(usym, ObjectKind::Constant);
                            }
                            phys_tid
                        }
                        Some(TypeDef::Array { indices, elem }) => {
                            let elem_ty =
                                self.resolve_subtype_ind(hir, elem, scopes, cenv, &funcs);
                            let mut index_tys = Vec::new();
                            let dims = indices
                                .iter()
                                .map(|r| {
                                    let idx_ty = self.range_index_type(hir, r, scopes, cenv);
                                    index_tys.push(idx_ty);
                                    eval_array_bound(
                                        hir,
                                        r,
                                        cenv,
                                        &self.types,
                                        &self.interner,
                                        &funcs,
                                        idx_ty,
                                    )
                                })
                                .collect();
                            let tid = self.types.alloc(TypeKind::Array {
                                name: *name,
                                elem: elem_ty,
                                dims,
                            });
                            self.types.set_array_index_types(tid, index_tys);
                            tid
                        }
                        Some(TypeDef::Record(fields)) => {
                            let mut rfields = Vec::new();
                            for f in fields {
                                let fty = self.resolve_subtype_ind(
                                    hir, &f.subtype, scopes, cenv, &funcs,
                                );
                                for &fnm in &f.names {
                                    rfields.push((fnm, fty));
                                }
                            }
                            self.types.alloc(TypeKind::Record {
                                name: *name,
                                fields: rfields,
                            })
                        }
                        Some(TypeDef::Access(sub)) => {
                            let t = self.resolve_subtype_ind(hir, sub, scopes, cenv, &funcs);
                            let acc_tid = self.types.alloc(TypeKind::Access { target: t });
                            // IEEE 1076-2008 §4.2: every access type implicitly declares `procedure deallocate(p : inout T)`.
                            let dealloc_sym = self.interner.intern_vhdl("deallocate");
                            let p_sym = self.interner.intern_vhdl("p");
                            let sid = SubprogId(self.subprogs.len() as u32);
                            self.subprogs.push(SubprogSig {
                                id: sid,
                                kind: SubprogKind::Procedure,
                                name: dealloc_sym,
                                params: vec![ParamSig {
                                    name: p_sym,
                                    ty: acc_tid,
                                    has_default: false,
                                }],
                                ret: None,
                                span: Span::DUMMY,
                                is_builtin: true,
                            });
                            scopes
                                .current_mut()
                                .subprogs
                                .entry(dealloc_sym)
                                .or_default()
                                .push(sid);
                            acc_tid
                        }
                        Some(TypeDef::FileOf(tm)) => {
                            let elem_ty = tm
                                .last()
                                .and_then(|s| scopes.lookup_type(*s))
                                .unwrap_or(self.builtins.string);
                            let file_tid = self.types.alloc(TypeKind::File { elem: elem_ty });
                            // IEEE 1076-2008 §5.5.2: every `type F is file of T` implicitly declares
                            // `file_open`, `file_close`, `read`, `write`, `flush`, and `endfile`.
                            let string_ty = self.builtins.string;
                            let fok_ty = self.builtins.file_open_kind;
                            let fos_ty = self.builtins.file_open_status;
                            let bool_ty = self.builtins.boolean;
                            let nat_ty = self.builtins.natural;
                            let mut add_implicit_proc =
                                |pname: &str, req: &[(&str, TypeId)], opt: &[(&str, TypeId)]| {
                                    let psym = self.interner.intern_vhdl(pname);
                                    let mut params = Vec::with_capacity(req.len() + opt.len());
                                    for &(nm, ty) in req {
                                        params.push(ParamSig {
                                            name: self.interner.intern_vhdl(nm),
                                            ty,
                                            has_default: false,
                                        });
                                    }
                                    for &(nm, ty) in opt {
                                        params.push(ParamSig {
                                            name: self.interner.intern_vhdl(nm),
                                            ty,
                                            has_default: true,
                                        });
                                    }
                                    let sid = SubprogId(self.subprogs.len() as u32);
                                    self.subprogs.push(SubprogSig {
                                        id: sid,
                                        kind: SubprogKind::Procedure,
                                        name: psym,
                                        params,
                                        ret: None,
                                        span: Span::DUMMY,
                                        is_builtin: true,
                                    });
                                    scopes.current_mut().subprogs.entry(psym).or_default().push(sid);
                                };
                            add_implicit_proc(
                                "file_open",
                                &[("f", file_tid), ("external_name", string_ty)],
                                &[("open_kind", fok_ty)],
                            );
                            add_implicit_proc(
                                "file_open",
                                &[
                                    ("status", fos_ty),
                                    ("f", file_tid),
                                    ("external_name", string_ty),
                                ],
                                &[("open_kind", fok_ty)],
                            );
                            add_implicit_proc("file_close", &[("f", file_tid)], &[]);
                            add_implicit_proc("flush", &[("f", file_tid)], &[]);
                            add_implicit_proc("write", &[("f", file_tid), ("value", elem_ty)], &[]);
                            add_implicit_proc(
                                "read",
                                &[("f", file_tid), ("value", elem_ty)],
                                &[("length", nat_ty)],
                            );
                            let ef_sym = self.interner.intern_vhdl("endfile");
                            let f_sym = self.interner.intern_vhdl("f");
                            let sid = SubprogId(self.subprogs.len() as u32);
                            self.subprogs.push(SubprogSig {
                                id: sid,
                                kind: SubprogKind::Function,
                                name: ef_sym,
                                params: vec![ParamSig {
                                    name: f_sym,
                                    ty: file_tid,
                                    has_default: false,
                                }],
                                ret: Some(bool_ty),
                                span: Span::DUMMY,
                                is_builtin: true,
                            });
                            scopes.current_mut().subprogs.entry(ef_sym).or_default().push(sid);
                            file_tid
                        }
                        Some(TypeDef::ProtectedDecl(_) | TypeDef::ProtectedBody(_)) => {
                            self.types.alloc(TypeKind::Protected { name: *name })
                        }
                        None => self.types.alloc(TypeKind::Protected { name: *name }),
                    };
                    scopes.current_mut().types.insert(*name, tid);
                    self.add_implicit_predefs_for_type(scopes, tid);
                }
                Decl::Subtype { name, ind, .. } => {
                    let tid = self.resolve_subtype_ind(hir, ind, scopes, cenv, &funcs);
                    scopes.current_mut().types.insert(*name, tid);
                }
                Decl::Signal { names, subtype, .. } => {
                    let tid = self.resolve_subtype_ind(hir, subtype, scopes, cenv, &funcs);
                    let bound = self.extract_first_bound(tid);
                    for &n in names {
                        scopes.current_mut().objects.insert(n, tid);
                        scopes.current_mut().object_kinds.insert(n, ObjectKind::Signal);
                        if let Some(b) = bound {
                            cenv.array_bounds.insert(n, b);
                        }
                    }
                }
                Decl::Variable { names, subtype, .. } => {
                    let tid = self.resolve_subtype_ind(hir, subtype, scopes, cenv, &funcs);
                    let bound = self.extract_first_bound(tid);
                    for &n in names {
                        scopes.current_mut().objects.insert(n, tid);
                        scopes.current_mut().object_kinds.insert(n, ObjectKind::Variable);
                        if let Some(b) = bound {
                            cenv.array_bounds.insert(n, b);
                        }
                    }
                }
                Decl::Constant {
                    names,
                    subtype,
                    init,
                    ..
                } => {
                    let tid = self.resolve_subtype_ind(hir, subtype, scopes, cenv, &funcs);
                    let bound = self.extract_first_bound(tid);
                    let base_tid = self.types.base_of(tid);
                    let is_non_string_array = self.types.array_elem(base_tid).is_some()
                        && base_tid != self.types.base_of(self.builtins.string);
                    let val = init
                        .and_then(|e| {
                            crate::const_eval::reset_const_fuel_flag();
                            let r = eval_const_expr(
                                hir, e, cenv, &self.types, &self.interner, &funcs, 0,
                            ).or_else(|| {
                                crate::const_eval::enum_lit_from_expr(
                                    hir, e, &self.types, &self.interner, tid,
                                )
                            });
                            if r.is_none() && crate::const_eval::take_const_fuel_exhausted() {
                                self.diags.push(forkline_base::Diagnostic::error(
                                    "E_CONST_FUEL",
                                    hir.expr(e).span,
                                    "constant evaluation exceeded step budget (possible infinite loop)",
                                ));
                            }
                            r
                        })
                        .and_then(|v| match (is_non_string_array, v) {
                            (true, ConstVal::Bits(b)) => Some(ConstVal::Bits(b)),
                            (true, ConstVal::Str(s)) => Some(ConstVal::Bits(s)),
                            (
                                true,
                                ConstVal::Array {
                                    elems,
                                    ..
                                },
                            ) if bound.is_some()
                                && elems.iter().all(|e| {
                                    matches!(
                                        e,
                                        ConstVal::Int(_) | ConstVal::Real(_) | ConstVal::Bool(_)
                                    )
                                }) =>
                            {
                                let (l, d, r) = bound.unwrap();
                                Some(ConstVal::Array {
                                    elems,
                                    left: l,
                                    dir: d,
                                    right: r,
                                })
                            }
                            (true, _) => None,
                            (false, other) => Some(apply_declared_const_type(
                                other, tid, &self.types, &self.interner,
                            )),
                        });
                    let val = val.map(|v| fold_record_const(&self.types, tid, v));
                    for &n in names {
                        scopes.current_mut().objects.insert(n, tid);
                        scopes.current_mut().object_kinds.insert(n, ObjectKind::Constant);
                        if let Some(b) = bound {
                            cenv.array_bounds.insert(n, b);
                        }
                        if let Some(ref v) = val {
                            cenv.insert(n, v.clone());
                        }
                    }
                }
                Decl::File { names, subtype, .. } => {
                    let tid = self.resolve_subtype_ind(hir, subtype, scopes, cenv, &funcs);
                    for &n in names {
                        scopes.current_mut().objects.insert(n, tid);
                        scopes.current_mut().object_kinds.insert(n, ObjectKind::File);
                    }
                }
                Decl::Alias {
                    name,
                    subtype,
                    target,
                    signature,
                    span,
                    ..
                } => {
                    // Helper closure to check whether a SubprogId matches an optional alias signature `[T1, T2 return R]`.
                    let sig_matches = |sid: SubprogId,
                                       sig_opt: &Option<forkline_hir::AliasSignatureHir>,
                                       s: &Self,
                                       sc: &ScopeStack|
                     -> bool {
                        let Some(asig) = sig_opt else {
                            return true;
                        };
                        let sp = &s.subprogs[sid.0 as usize];
                        if sp.params.len() != asig.params.len() {
                            return false;
                        }
                        if sp.ret.is_some() != asig.ret.is_some() {
                            return false;
                        }
                        for (p, want_tm) in sp.params.iter().zip(&asig.params) {
                            let want_ty = s.lookup_type_mark(want_tm, sc);
                            if want_ty != s.builtins.error
                                && s.types.base_of(p.ty) != s.types.base_of(want_ty)
                            {
                                return false;
                            }
                        }
                        if let (Some(rty), Some(want_rtm)) = (sp.ret, &asig.ret) {
                            let want_r = s.lookup_type_mark(want_rtm, sc);
                            if want_r != s.builtins.error
                                && s.types.base_of(rty) != s.types.base_of(want_r)
                            {
                                return false;
                            }
                        }
                        true
                    };

                    // 1. Subprogram or enum-literal alias (`alias bit_to_i is to_i [bit return integer];`)
                    if subtype.is_none() {
                        let direct_sym = match &hir.expr(*target).kind {
                            Expr::Name(s) => Some(*s),
                            Expr::StringLit(st) => {
                                Some(self.interner.intern_vhdl(&format!("\"{}\"", st.to_ascii_lowercase())))
                            }
                            _ => None,
                        };
                        if let Some(tsym) = direct_sym
                            && (signature.is_some() || scopes.lookup_object(tsym).is_none())
                        {
                            let sids: Vec<SubprogId> = scopes
                                .lookup_subprogs(tsym)
                                .into_iter()
                                .filter(|&sid| sig_matches(sid, signature, self, scopes))
                                .collect();
                            if !sids.is_empty() {
                                let entry = scopes
                                    .current_mut()
                                    .subprogs
                                    .entry(*name)
                                    .or_default();
                                for sid in sids {
                                    if !entry.contains(&sid) {
                                        entry.push(sid);
                                    }
                                }
                                continue;
                            }
                            if let Some(asig) = signature
                                && asig.params.is_empty()
                                && let Some(ref want_rtm) = asig.ret
                            {
                                let want_r = self.lookup_type_mark(want_rtm, scopes);
                                let elits: Vec<TypeId> = scopes
                                    .lookup_enum_lits(tsym)
                                    .into_iter()
                                    .filter(|&et| {
                                        want_r == self.builtins.error
                                            || self.types.base_of(et) == self.types.base_of(want_r)
                                    })
                                    .collect();
                                if !elits.is_empty() {
                                    scopes
                                        .current_mut()
                                        .enum_lits
                                        .entry(*name)
                                        .or_default()
                                        .extend(elits);
                                    continue;
                                }
                            }
                        }
                    }

                    // 2. Check package-qualified alias targets (`alias X is pkg.X` or `lib.pkg.X`).
                    if subtype.is_none()
                        && let Expr::Selected { prefix, field } = &hir.expr(*target).kind
                    {
                        if let Some(pkg) =
                            self.lookup_prefix_package(hir, *prefix, scopes, current_lib)
                        {
                            let mut handled = false;
                            if signature.is_none()
                                && let Some(&ty) = pkg.types.get(field)
                            {
                                scopes.current_mut().types.insert(*name, ty);
                                handled = true;
                            }
                            if let Some(elits) = pkg.enum_lits.get(field) {
                                let filtered: Vec<TypeId> = if let Some(asig) = signature {
                                    if asig.params.is_empty()
                                        && let Some(ref want_rtm) = asig.ret
                                    {
                                        let want_r = self.lookup_type_mark(want_rtm, scopes);
                                        elits
                                            .iter()
                                            .copied()
                                            .filter(|&et| {
                                                want_r == self.builtins.error
                                                    || self.types.base_of(et)
                                                        == self.types.base_of(want_r)
                                            })
                                            .collect()
                                    } else {
                                        Vec::new()
                                    }
                                } else {
                                    elits.clone()
                                };
                                if !filtered.is_empty() {
                                    let entry = scopes
                                        .current_mut()
                                        .enum_lits
                                        .entry(*name)
                                        .or_default();
                                    for t in filtered {
                                        if !entry.contains(&t) {
                                            entry.push(t);
                                        }
                                    }
                                    handled = true;
                                }
                            }
                            if let Some(sids) = pkg.subprogs.get(field) {
                                let filtered: Vec<SubprogId> = sids
                                    .iter()
                                    .copied()
                                    .filter(|&sid| sig_matches(sid, signature, self, scopes))
                                    .collect();
                                if !filtered.is_empty() {
                                    let entry = scopes
                                        .current_mut()
                                        .subprogs
                                        .entry(*name)
                                        .or_default();
                                    for sid in filtered {
                                        if !entry.contains(&sid) {
                                            entry.push(sid);
                                        }
                                    }
                                    handled = true;
                                }
                            }
                            if signature.is_none()
                                && let Some(&oty) = pkg.objects.get(field)
                            {
                                let okind = pkg
                                    .object_kinds
                                    .get(field)
                                    .copied()
                                    .unwrap_or(ObjectKind::Alias);
                                scopes.current_mut().objects.insert(*name, oty);
                                scopes.current_mut().object_kinds.insert(*name, okind);
                                handled = true;
                            }
                            if handled {
                                continue;
                            }
                        }
                    }
                    // 3. Signature alias whose target was not visible (e.g. lib.pkg.fn when
                    // the library is not compiled into this check). Bind a subprogram from
                    // the signature so a later call is not treated as an indexed name.
                    if subtype.is_none()
                        && let Some(sig) = signature
                    {
                        self.bind_subprogram_alias_from_signature(*name, sig, *span, scopes);
                        continue;
                    }
                    let (tid, akind) = if let Some(sub) = subtype {
                        let t = self.resolve_subtype_ind(hir, sub, scopes, cenv, &funcs);
                        let k = expr_root_symbol(hir, *target)
                            .and_then(|s| scopes.lookup_object_kind(s))
                            .unwrap_or(ObjectKind::Alias);
                        (t, k)
                    } else if let Expr::ExternalName {
                        class,
                        subtype: sub,
                        ..
                    } = &hir.expr(*target).kind
                    {
                        let t = self.resolve_subtype_ind(hir, sub, scopes, cenv, &funcs);
                        let k = match class {
                            ObjectClass::Constant => ObjectKind::Constant,
                            ObjectClass::Variable => ObjectKind::Variable,
                            _ => ObjectKind::Signal,
                        };
                        (t, k)
                    } else if let Some(root) = expr_root_symbol(hir, *target) {
                        if let Some(ty) = scopes.lookup_type(root) {
                            scopes.current_mut().types.insert(*name, ty);
                            continue;
                        }
                        let elits = scopes.lookup_enum_lits(root);
                        if !elits.is_empty() && scopes.lookup_object(root).is_none() {
                            scopes
                                .current_mut()
                                .enum_lits
                                .entry(*name)
                                .or_default()
                                .extend(elits);
                            continue;
                        }
                        // Infer indexed/sliced/selected object alias type (`alias x_top is x(7);` -> `bit`!)
                        let inferred_ty = self.infer_alias_target_type(hir, *target, scopes);
                        let t = inferred_ty
                            .or_else(|| scopes.lookup_object(root))
                            .unwrap_or(self.builtins.std_logic);
                        let k = scopes
                            .lookup_object_kind(root)
                            .unwrap_or(ObjectKind::Alias);
                        (t, k)
                    } else {
                        (
                            self.infer_alias_target_type(hir, *target, scopes)
                                .unwrap_or(self.builtins.std_logic),
                            ObjectKind::Alias,
                        )
                    };
                    if let Some(val) =
                        eval_const_expr(hir, *target, cenv, &self.types, &self.interner, &funcs, 0)
                    {
                        cenv.insert(*name, val);
                    }
                    scopes.current_mut().objects.insert(*name, tid);
                    scopes.current_mut().object_kinds.insert(*name, akind);
                    if let Some(root) = expr_root_symbol(hir, *target)
                        && scopes.lookup_signal_param(root)
                    {
                        scopes.current_mut().signal_params.insert(*name);
                    }
                }
                Decl::Subprogram {
                    kind,
                    name,
                    generics,
                    params,
                    ret,
                    span,
                    ..
                } => {
                    let pushed_gen = !generics.is_empty();
                    if pushed_gen {
                        scopes.push_scope(PackageScope::default());
                        self.register_interfaces(hir, generics, scopes, cenv, true);
                    }
                    let mut p_sigs = Vec::new();
                    for p in params {
                        let pty =
                            self.resolve_subtype_ind(hir, &p.subtype, scopes, cenv, &funcs);
                        for &pn in &p.names {
                            p_sigs.push(ParamSig {
                                name: pn,
                                ty: pty,
                                has_default: p.default.is_some(),
                            });
                        }
                        if self.emit_sema_errors && pty != self.builtins.error
                            && let Some(def_e) = p.default
                        {
                            self.resolve_expr_in(hir, scopes, def_e, ExpectedType::Exact(pty));
                        }
                    }
                    let ret_ty = ret.as_ref().map(|tm| {
                        let t = self.lookup_type_mark(tm, scopes);
                        if self.emit_sema_errors && t == self.builtins.error && !tm.is_empty() {
                            let last = *tm.last().unwrap();
                            self.diags.error(
                                "E_UNDECLARED_TYPE",
                                *span,
                                format!(
                                    "undeclared return type `{}`",
                                    self.interner.display(last)
                                ),
                            );
                        }
                        t
                    });
                    if pushed_gen {
                        scopes.pop_scope();
                    }
                    let id = SubprogId(self.subprogs.len() as u32);
                    self.subprogs.push(SubprogSig {
                        id,
                        kind: *kind,
                        name: *name,
                        params: p_sigs,
                        ret: ret_ty,
                        span: *span,
                        is_builtin: false,
                    });
                    scopes
                        .current_mut()
                        .subprogs
                        .entry(*name)
                        .or_default()
                        .push(id);
                }
                Decl::SubprogInst {
                    kind,
                    name,
                    uninst,
                    generic_map,
                    span,
                } => {
                    let src_sids = if uninst.len() >= 2 {
                        let ps = uninst[uninst.len() - 2];
                        let fnm = uninst[uninst.len() - 1];
                        let list = scopes.lookup_package_subprogs(ps, fnm);
                        if !list.is_empty() {
                            list
                        } else {
                            scopes.lookup_subprogs(fnm)
                        }
                    } else if let Some(&fnm) = uninst.first() {
                        scopes.lookup_subprogs(fnm)
                    } else {
                        Vec::new()
                    };
                    // Collect any type actuals from `generic_map` to substitute `GenericType` placeholders
                    let mut type_subst: HashMap<Symbol, TypeId> = HashMap::new();
                    let mut pos_types: Vec<TypeId> = Vec::new();
                    for assoc in generic_map {
                        if let Some(act) = assoc.actual
                            && let Some(act_ty) =
                                self.resolve_generic_type_actual_constrained(hir, act, scopes, cenv)
                        {
                            if let Some(f) = assoc.formal
                                && let Expr::Name(fsym) = hir.expr(f).kind
                            {
                                type_subst.insert(fsym, act_ty);
                            } else {
                                pos_types.push(act_ty);
                            }
                        }
                    }
                    let subst_ty = |t: TypeId, types: &TypeArena| -> TypeId {
                        if let TypeKind::GenericType { name: gnm } = types.get(t) {
                            if let Some(&mapped) = type_subst.get(gnm) {
                                return mapped;
                            }
                            if let Some(&first_pos) = pos_types.first() {
                                return first_pos;
                            }
                        }
                        t
                    };
                    for sid in src_sids {
                        let orig = self.subprogs[sid.0 as usize].clone();
                        if orig.kind != *kind {
                            continue;
                        }
                        let new_params: Vec<ParamSig> = orig
                            .params
                            .iter()
                            .map(|p| ParamSig {
                                name: p.name,
                                ty: subst_ty(p.ty, &self.types),
                                has_default: p.has_default,
                            })
                            .collect();
                        let new_ret = orig.ret.map(|rt| subst_ty(rt, &self.types));
                        let new_id = SubprogId(self.subprogs.len() as u32);
                        self.subprogs.push(SubprogSig {
                            id: new_id,
                            kind: *kind,
                            name: *name,
                            params: new_params,
                            ret: new_ret,
                            span: *span,
                            is_builtin: false,
                        });
                        scopes
                            .current_mut()
                            .subprogs
                            .entry(*name)
                            .or_default()
                            .push(new_id);
                    }
                }
                Decl::Package(np) => {
                    let file_idx = current_unit
                        .map(|u| u.file_idx)
                        .or_else(|| self.files.iter().position(|f| f.file == hir.file))
                        .unwrap_or(0);
                    scopes
                        .current_mut()
                        .nested_pkgs
                        .insert(np.name, NestedPkgRef { file_idx, pkg: np.clone() });
                }
                Decl::PackageInst(pi) => {
                    let (pkg_scope, mut pkg_cenv) =
                        self.instantiate_package_hir(current_lib, pi, hir, scopes, cenv);
                    pkg_cenv
                        .values
                        .retain(|k, _| !self.interner.resolve(*k).contains('.'));
                    self.intern_qualified_pkg_consts(current_lib, pi.name, &pkg_cenv);
                    scopes.named_packages.insert(pi.name, pkg_scope.clone());
                    self.packages.insert((current_lib, pi.name), pkg_scope.clone());
                    self.package_consts
                        .insert((current_lib, pi.name), pkg_cenv.clone());
                    if current_lib != self.work_lib {
                        self.packages.insert((self.work_lib, pi.name), pkg_scope);
                        self.package_consts.insert((self.work_lib, pi.name), pkg_cenv);
                    }
                }
                Decl::AttributeDecl {
                    name, type_mark, ..
                } => {
                    let ty = self.lookup_type_mark(type_mark, scopes);
                    if ty != self.builtins.error {
                        scopes.current_mut().attrs.insert(*name, ty);
                    }
                }
                Decl::AttributeSpec {
                    targets,
                    entity_class,
                    span,
                    ..
                } => {
                    // Must run here (declaration order): check_decl_rules sees
                    // later objects already registered in the same list.
                    if self.emit_sema_errors && self.strict_sema {
                        let class = self.interner.resolve(*entity_class);
                        // IEEE 1076-1993/2002 §5.1: an attribute specification must
                        // appear in the same declarative part as the named entity.
                        // A port is declared in the entity, so a spec in the
                        // architecture is illegal (gna issue525, GHDL --std=93).
                        // 2008 default stays accepting (GHDL only warns).
                        let in_arch = current_unit.is_some_and(|u| {
                            matches!(
                                self.files[u.file_idx].units[u.unit_idx].unit,
                                UnitKind::Arch(_)
                            )
                        });
                        for t in targets {
                            if in_arch
                                && self.vhdl_std <= 2002
                                && matches!(class, "signal" | "variable" | "constant")
                                && matches!(
                                    scopes.lookup_object_kind(*t),
                                    Some(ObjectKind::Port(_))
                                )
                            {
                                self.diags.error(
                                    "E_ATTR_SPEC",
                                    *span,
                                    format!(
                                        "attribute specification for port `{}` must appear in the same declarative region as the port",
                                        self.interner.display(*t)
                                    ),
                                );
                            }
                            let tname = self.interner.resolve(*t);
                            if matches!(tname, "all" | "others") {
                                continue;
                            }
                            let found = match class {
                                "signal" | "variable" | "constant" | "file" => {
                                    scopes.lookup_object(*t).is_some()
                                }
                                "type" | "subtype" => scopes.lookup_type(*t).is_some(),
                                "function" | "procedure" => {
                                    !scopes.lookup_subprogs(*t).is_empty()
                                }
                                _ => true,
                            };
                            if !found {
                                self.diags.error(
                                    "E_ATTR_SPEC",
                                    *span,
                                    format!(
                                        "attribute specification entity `{}` does not exist",
                                        self.interner.display(*t)
                                    ),
                                );
                            }
                        }
                    }
                }
                Decl::Component { name, generics, ports, .. } => {
                    // Package/type generic formals must be visible while resolving
                    // port subtypes (`p.t`, bare type formal `t`). named_packages
                    // lives on the stack, so save/restore it around this.
                    let saved_pkgs = scopes.named_packages.clone();
                    scopes.push_scope(PackageScope::default());
                    let mut tmp_cenv = cenv.clone();
                    self.register_interfaces(hir, generics, scopes, &mut tmp_cenv, false);
                    let mut plist = Vec::new();
                    for iface in ports {
                        let mode = iface.mode.unwrap_or(forkline_hir::PortMode::In);
                        let has_default = iface.default.is_some();
                        let ty = self.resolve_subtype_ind(
                            hir,
                            &iface.subtype,
                            scopes,
                            &tmp_cenv,
                            &funcs,
                        );
                        for &n in &iface.names {
                            plist.push((n, ty, mode, has_default));
                        }
                    }
                    if self.emit_sema_errors {
                        for iface in generics.iter().chain(ports.iter()) {
                            self.note_expanded_type_mark(
                                &iface.subtype.type_mark,
                                scopes,
                                iface.span,
                            );
                        }
                    }
                    scopes.pop_scope();
                    scopes.named_packages = saved_pkgs;
                    let mut glist = Vec::new();
                    for iface in generics {
                        let is_type = matches!(iface.iface_kind, InterfaceKind::Type);
                        let has_default = iface.default.is_some();
                        for &n in &iface.names {
                            glist.push((n, is_type, has_default));
                        }
                    }
                    scopes.current_mut().components.insert(*name, plist);
                    scopes.current_mut().component_generics.insert(*name, glist);
                }
            }
        }
        self.analysis_lib = prev_lib;
    }

    pub fn resolve_subtype_ind(
        &mut self,
        hir: &FileHir,
        ind: &SubtypeInd,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    ) -> TypeId {
        let mut base = self.lookup_type_mark(&ind.type_mark, scopes);
        if let Some(attr) = ind.type_attr {
            let attr_name = self.interner.resolve(attr);
            if !matches!(attr_name, "subtype" | "base" | "element") {
                if self.emit_sema_errors {
                    self.diags.error(
                        "E_UNDECLARED_TYPE",
                        ind.span,
                        format!("undeclared type `{}`", self.interner.display(attr)),
                    );
                }
                return self.builtins.error;
            }
            if let Some(resolved) = self.resolve_type_mark_attr(ind, scopes, attr) {
                base = resolved;
            }
            // `'subtype` of an unconstrained interface object is constrained
            // by the actual at elab. Wrap it so analyze can allow `others`
            // (gna issue1857 / issue2651) without accepting `others` on a
            // truly unconstrained target (gna issue2179).
            if attr_name == "subtype"
                && self.types.is_unconstrained_array(base)
                && ind
                    .type_mark
                    .last()
                    .copied()
                    .and_then(|sym| scopes.lookup_object(sym))
                    .is_some()
            {
                let wrap_name = ind
                    .type_mark
                    .last()
                    .copied()
                    .unwrap_or_else(|| self.interner.intern_vhdl("<subtype>"));
                let wrapper = self.types.alloc(TypeKind::Subtype {
                    name: wrap_name,
                    base,
                    range: None,
                    index_bounds: vec![],
                    elem_subtype: None,
                    resolved: false,
                });
                self.types.mark_deferred_constraint(wrapper);
                base = wrapper;
            }
            // `sig'subtype(0 to 3)` is illegal when `sig'subtype` is already constrained.
            if !ind.index_constraints.is_empty()
                && self.types.effective_index_bounds(base).is_some()
            {
                if self.emit_sema_errors {
                    self.diags.error(
                        "E_TYPE_MISMATCH",
                        ind.span,
                        "index constraint cannot be applied to an already constrained subtype",
                    );
                }
                return self.builtins.error;
            }
        }
        if self.emit_sema_errors && base == self.builtins.error && !ind.type_mark.is_empty() {
            let last = *ind.type_mark.last().unwrap();
            self.diags.error(
                "E_UNDECLARED_TYPE",
                ind.span,
                format!("undeclared type `{}`", self.interner.display(last)),
            );
        }
        let range = ind.range.as_ref().and_then(|r| {
            eval_range_typed(
                hir,
                r,
                cenv,
                &self.types,
                &self.interner,
                funcs,
                0,
                Some(base),
            )
        });
        let name = ind
            .type_mark
            .last()
            .copied()
            .unwrap_or_else(|| self.interner.intern_vhdl("<subtype>"));
        let mut index_bounds = Vec::new();
        let mut elem_subtype = None;
        if ind.index_constraints.len() >= 2
            && let Some(orig_elem) = self.types.array_elem(base)
        {
            let prev_bounds = self.types.effective_index_bounds(base);
            for (dim_i, r) in ind.index_constraints[0].iter().enumerate() {
                let b = eval_array_bound(
                    hir,
                    r,
                    cenv,
                    &self.types,
                    &self.interner,
                    funcs,
                    self.builtins.natural,
                );
                if matches!(b, ArrayBound::Unconstrained(_) | ArrayBound::Dynamic(_))
                    && let Some(pb) = prev_bounds.as_ref().and_then(|v| v.get(dim_i))
                {
                    index_bounds.push(pb.clone());
                } else {
                    index_bounds.push(b);
                }
            }
            if index_bounds
                .iter()
                .all(|b| matches!(b, ArrayBound::Unconstrained(_)))
            {
                index_bounds.clear();
            }
            let mut cur_elem = orig_elem;
            // For multi-level element constraints (e.g. `(open)(0 to 1)(7 downto 0)`), walk down to innermost element and rebuild outward.
            let mut elem_chain = vec![orig_elem];
            for _ in 2..ind.index_constraints.len() {
                if let Some(ne) = self.types.array_elem(cur_elem) {
                    elem_chain.push(ne);
                    cur_elem = ne;
                } else {
                    break;
                }
            }
            let mut built_elem: Option<TypeId> = None;
            for (lvl_idx, dim_list) in ind.index_constraints[1..].iter().enumerate().rev() {
                let target_elem_base = elem_chain
                    .get(lvl_idx)
                    .copied()
                    .unwrap_or(orig_elem);
                let prev_eb = self.types.effective_index_bounds(target_elem_base);
                let mut lvl_bounds = Vec::new();
                for (dim_i, r) in dim_list.iter().enumerate() {
                    let b = eval_array_bound(
                        hir,
                        r,
                        cenv,
                        &self.types,
                        &self.interner,
                        funcs,
                        self.builtins.natural,
                    );
                    if matches!(b, ArrayBound::Unconstrained(_) | ArrayBound::Dynamic(_))
                        && let Some(pb) = prev_eb.as_ref().and_then(|v| v.get(dim_i))
                    {
                        lvl_bounds.push(pb.clone());
                    } else {
                        lvl_bounds.push(b);
                    }
                }
                if lvl_bounds
                    .iter()
                    .all(|b| matches!(b, ArrayBound::Unconstrained(_)))
                {
                    lvl_bounds.clear();
                }
                built_elem = Some(self.types.alloc(TypeKind::Subtype {
                    name,
                    base: target_elem_base,
                    range: None,
                    index_bounds: lvl_bounds,
                    elem_subtype: built_elem,
                                        resolved: false,
                }));
            }
            elem_subtype = built_elem;
        } else {
            let index_tys = self.types.array_index_types(base);
            for dim_list in &ind.index_constraints {
                for (dim_i, r) in dim_list.iter().enumerate() {
                    let idx_ty = index_tys.get(dim_i).copied();
                    index_bounds.push(self.eval_index_constraint_bound(
                        hir, r, scopes, cenv, funcs, idx_ty,
                    ));
                }
            }
        }
        let mut record_constraints = ind.record_constraints.clone();
        // Constraints such as `arr_t(0 to n)(payload(7 downto 0))` apply the
        // record element constraint to the array element type, not the array.
        if !record_constraints.is_empty()
            && self.types.is_array(base)
            && !self.types.is_record(base)
            && let Some(elem0) = elem_subtype.or_else(|| self.types.array_elem(base))
        {
            let eind = SubtypeInd {
                resolution: None,
                type_mark: Vec::new(),
                type_attr: None,
                range: None,
                index_constraints: Vec::new(),
                record_constraints: std::mem::take(&mut record_constraints),
                span: ind.span,
            };
            elem_subtype = Some(self.resolve_subtype_from_base(
                elem0, hir, &eind, scopes, cenv, funcs,
            ));
        }
        let resolved = ind.resolution.is_some();
        if range.is_none()
            && index_bounds.is_empty()
            && elem_subtype.is_none()
            && !resolved
            && record_constraints.is_empty()
        {
            return base;
        }
        let id = self.types.alloc(TypeKind::Subtype {
            name,
            base,
            range,
            index_bounds,
            elem_subtype,
            resolved,
        });
        if let Some(names) = &ind.resolution
            && let Some(&sym) = names.last()
        {
            self.types.set_resolution_fn(id, sym);
        }
        if !record_constraints.is_empty() {
            self.apply_record_element_constraints(
                id,
                hir,
                &record_constraints,
                scopes,
                cenv,
                funcs,
            );
        }
        id
    }

    /// Apply VHDL-2008 record element constraints to `rec_ty`.
    fn apply_record_element_constraints(
        &mut self,
        rec_ty: TypeId,
        hir: &FileHir,
        constraints: &[(Symbol, SubtypeInd)],
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    ) {
        let mut overrides = Vec::new();
        for (field, sub) in constraints {
            let Some(fty) = self.types.field_type(rec_ty, *field) else {
                if self.emit_sema_errors {
                    self.diags.error(
                        "E_UNKNOWN_FIELD",
                        sub.span,
                        format!(
                            "unknown record field `{}` in element constraint",
                            self.interner.display(*field)
                        ),
                    );
                }
                continue;
            };
            overrides.push((
                *field,
                self.resolve_subtype_from_base(fty, hir, sub, scopes, cenv, funcs),
            ));
        }
        self.types.set_record_field_types(rec_ty, overrides);
    }

    fn resolve_subtype_from_base(
        &mut self,
        base: TypeId,
        hir: &FileHir,
        ind: &SubtypeInd,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    ) -> TypeId {
        let mut copy = ind.clone();
        if !copy.type_mark.is_empty() {
            return self.resolve_subtype_ind(hir, &copy, scopes, cenv, funcs);
        }
        let name = self.interner.intern_vhdl("<elem>");
        let mut index_bounds = Vec::new();
        let mut elem_subtype = None;
        for dim_list in &copy.index_constraints {
            for r in dim_list {
                index_bounds.push(eval_array_bound(
                    hir,
                    r,
                    cenv,
                    &self.types,
                    &self.interner,
                    funcs,
                    self.builtins.natural,
                ));
            }
        }
        if index_bounds
            .iter()
            .all(|b| matches!(b, ArrayBound::Unconstrained(_)))
        {
            index_bounds.clear();
        }
        // Multi-level: `(n-1 downto 0)(w-1 downto 0)` on an array of arrays / unconstrained elem.
        if copy.index_constraints.len() >= 2
            && let Some(orig_elem) = self.types.array_elem(base)
        {
            // Reinterpret: first list constrains this array, the rest constrain the element.
            index_bounds.clear();
            for r in &copy.index_constraints[0] {
                index_bounds.push(eval_array_bound(
                    hir,
                    r,
                    cenv,
                    &self.types,
                    &self.interner,
                    funcs,
                    self.builtins.natural,
                ));
            }
            let elem_ind = SubtypeInd {
                resolution: None,
                type_mark: Vec::new(),
                type_attr: None,
                range: None,
                index_constraints: copy.index_constraints[1..].to_vec(),
                record_constraints: copy.record_constraints.clone(),
                span: copy.span,
            };
            elem_subtype = Some(self.resolve_subtype_from_base(
                orig_elem,
                hir,
                &elem_ind,
                scopes,
                cenv,
                funcs,
            ));
            copy.record_constraints.clear();
        }
        if !copy.record_constraints.is_empty()
            && self.types.is_array(base)
            && !self.types.is_record(base)
            && let Some(elem0) = elem_subtype.or_else(|| self.types.array_elem(base))
        {
            let eind = SubtypeInd {
                resolution: None,
                type_mark: Vec::new(),
                type_attr: None,
                range: None,
                index_constraints: Vec::new(),
                record_constraints: std::mem::take(&mut copy.record_constraints),
                span: copy.span,
            };
            elem_subtype = Some(self.resolve_subtype_from_base(
                elem0, hir, &eind, scopes, cenv, funcs,
            ));
        }
        if index_bounds.is_empty() && elem_subtype.is_none() && copy.record_constraints.is_empty()
        {
            return base;
        }
        let id = self.types.alloc(TypeKind::Subtype {
            name,
            base,
            range: None,
            index_bounds,
            elem_subtype,
            resolved: false,
        });
        if !copy.record_constraints.is_empty() {
            self.apply_record_element_constraints(
                id,
                hir,
                &copy.record_constraints,
                scopes,
                cenv,
                funcs,
            );
        }
        id
    }

    fn resolve_type_mark_attr(
        &self,
        ind: &SubtypeInd,
        scopes: &ScopeStack,
        attr: Symbol,
    ) -> Option<TypeId> {
        let attr_name = self.interner.resolve(attr);
        let prefix_ty = if let Some(&sym) = ind.type_mark.last() {
            scopes
                .lookup_object(sym)
                .or_else(|| scopes.lookup_type(sym))
                .or_else(|| {
                    let t = self.lookup_type_mark(&ind.type_mark, scopes);
                    (t != self.builtins.error).then_some(t)
                })
        } else {
            None
        }?;
        match attr_name {
            "subtype" => Some(prefix_ty),
            "base" => Some(self.types.base_of(prefix_ty)),
            "element" => self.types.array_elem(prefix_ty),
            _ => None,
        }
    }

    fn lookup_type_mark(&self, mark: &[Symbol], scopes: &ScopeStack) -> TypeId {
        if mark.len() <= 1 {
            if let Some(&last) = mark.last()
                && let Some(t) = scopes.lookup_type(last)
            {
                return t;
            }
            return self.builtins.error;
        }
        // Multi-part marks resolve only in the named package. Do not fall
        // back to the trailing simple name in the current scope, and do not
        // search every package that happens to share that package name.
        let ty_sym = mark[mark.len() - 1];
        if mark.len() == 2 {
            let pkg_sym = mark[0];
            if let Some(pkg) = scopes.named_packages.get(&pkg_sym)
                && let Some(&t) = pkg.types.get(&ty_sym)
            {
                return t;
            }
            if let Some((ename, es)) = &self.current_entity_scope
                && *ename == pkg_sym
                && let Some(&t) = es.types.get(&ty_sym)
            {
                return t;
            }
            for ((_, ename), es) in &self.entity_scopes {
                if *ename == pkg_sym
                    && let Some(&t) = es.types.get(&ty_sym)
                {
                    return t;
                }
            }
            return self.builtins.error;
        }
        if mark.len() == 3 {
            let lib = self.resolve_analysis_lib(mark[0]);
            let pkg_sym = mark[1];
            if let Some(pkg) = self.packages.get(&(lib, pkg_sym))
                && let Some(&t) = pkg.types.get(&ty_sym)
            {
                return t;
            }
        }
        self.builtins.error
    }

    /// `true` when `name` in `lib` denotes an architecture (illegal in a use clause).
    /// Entities and packages are legal prefixes and must not be reported here.
    fn names_non_package_unit(&self, lib: Symbol, name: Symbol) -> bool {
        if self.packages.contains_key(&(lib, name)) || self.entities.contains_key(&(lib, name)) {
            return false;
        }
        self.architectures.iter().any(|((alib, _), arches)| {
            *alib == lib && arches.iter().any(|(aname, _)| *aname == name)
        })
    }

    fn extract_first_bound(&self, ty: TypeId) -> Option<(i64, Dir, i64)> {
        match self.types.get(ty) {
            TypeKind::Subtype { index_bounds, base, .. } => {
                if let Some(ArrayBound::Constrained { left, dir, right }) = index_bounds.first() {
                    return Some((*left, *dir, *right));
                }
                self.extract_first_bound(*base)
            }
            TypeKind::Array { dims, .. } => {
                if let Some(ArrayBound::Constrained { left, dir, right }) = dims.first() {
                    return Some((*left, *dir, *right));
                }
                None
            }
            _ => None,
        }
    }

    pub fn file_id_for_unit(&self, uref: UnitRef) -> FileId {
        self.files[uref.file_idx].file
    }

    pub fn entity_span(&self, uref: UnitRef) -> Span {
        self.files[uref.file_idx].units[uref.unit_idx].span
    }

    #[inline(never)]
    fn resolve_expr_in(
        &mut self,
        hir: &FileHir,
        scopes: &ScopeStack,
        expr: ExprId,
        expected: ExpectedType,
    ) -> ResolvedExpr {
        if self.strict_sema {
            self.check_slice_rules(hir, expr, scopes, 0);
        }
        let mut resolver = OverloadResolver {
            hir,
            types: &self.types,
            subprogs: &self.subprogs,
            builtins: self.builtins,
            scopes,
            interner: &self.interner,
            diags: &mut self.diags,
            strict_sema: self.strict_sema,
            depth: 0,
            analysis_lib: self.analysis_lib,
            work_lib: self.work_lib,
            packages: &self.packages,
        };
        resolver.resolve_expr(expr, expected)
    }

    #[inline(never)]
    fn call_expr_is_visible_component(
        &self,
        hir: &FileHir,
        scopes: &ScopeStack,
        expr: ExprId,
    ) -> bool {
        let Some(path) = hir.as_selected_name(expr) else {
            return false;
        };
        let Some(&cname) = path.last() else {
            return false;
        };
        if scopes.lookup_component(cname).is_some() {
            return true;
        }
        if path.len() >= 2 {
            let pkg = path[path.len() - 2];
            if let Some(ps) = scopes.named_packages.get(&pkg)
                && ps.components.contains_key(&cname)
            {
                return true;
            }
        }
        if path.len() >= 3 {
            let lib = self.resolve_analysis_lib(path[0]);
            let pkg = path[path.len() - 2];
            if let Some(ps) = self.packages.get(&(lib, pkg))
                && ps.components.contains_key(&cname)
            {
                return true;
            }
        }
        false
    }

    fn resolve_proc_call_in(&mut self, hir: &FileHir, scopes: &ScopeStack, expr: ExprId) {
        let mut resolver = OverloadResolver {
            hir,
            types: &self.types,
            subprogs: &self.subprogs,
            builtins: self.builtins,
            scopes,
            interner: &self.interner,
            diags: &mut self.diags,
            strict_sema: self.strict_sema,
            depth: 0,
            analysis_lib: self.analysis_lib,
            work_lib: self.work_lib,
            packages: &self.packages,
        };
        resolver.resolve_proc_call(expr);
    }

    /// IEEE 1076 §4.3.2: generic constants only; ports are signals only; no file/access types.
    fn check_interface_classes(
        &mut self,
        list: &[InterfaceDecl],
        is_port: bool,
        scopes: &ScopeStack,
    ) {
        for iface in list {
            if !matches!(iface.iface_kind, InterfaceKind::Object) {
                continue;
            }
            let bad = if is_port {
                matches!(
                    iface.class,
                    ObjectClass::Constant | ObjectClass::Variable | ObjectClass::File
                )
            } else {
                matches!(
                    iface.class,
                    ObjectClass::Signal | ObjectClass::Variable | ObjectClass::File
                )
            };
            if bad {
                self.diags.error(
                    "E_BAD_INTERFACE_CLASS",
                    iface.span,
                    format!(
                        "{} may only declare {} objects",
                        if is_port { "ports" } else { "generics" },
                        if is_port { "signal" } else { "constant" }
                    ),
                );
            }
            let t = self.lookup_type_mark(&iface.subtype.type_mark, scopes);
            if self.is_file_or_access(t) {
                self.diags.error(
                    "E_BAD_OBJECT_TYPE",
                    iface.span,
                    "an interface constant or signal cannot have a file or access type".to_owned(),
                );
            }
        }
    }

    fn expr_has_unique_discrete_type(
        &self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
    ) -> bool {
        match &hir.expr(expr).kind {
            Expr::Name(sym) => {
                let n_enum = scopes.lookup_enum_lits(*sym).len();
                let is_obj = scopes.lookup_object(*sym).is_some();
                // Overloaded enumeration literals are not unique (VESTS tc1551).
                is_obj || n_enum == 1
            }
            Expr::Attr { prefix, .. } => matches!(hir.expr(*prefix).kind, Expr::Name(_)),
            Expr::IntLit(_) | Expr::CharLit(_) => true,
            _ => false,
        }
    }

    fn is_file_or_access(&self, t: TypeId) -> bool {
        matches!(
            self.types.get(self.types.base_of(t)),
            TypeKind::File { .. } | TypeKind::Access { .. }
        )
    }

    /// Declaration-level legality rules (VESTS 04.03): deferred constants only in packages,
    /// no file/access constants or signals, interface constants cannot have mode out.
    fn check_decl_rules(
        &mut self,
        hir: &FileHir,
        decls: &[Decl],
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        allow_deferred: bool,
    ) {
        if self.emit_sema_errors {
            self.note_type_marks_in_decls(decls, scopes);
        }
        for d in decls {
            match d {
                Decl::Constant {
                    names,
                    subtype,
                    init,
                    span,
                } => {
                    self.check_subtype_index_constraints(hir, subtype, scopes, cenv, *span);
                    if init.is_none() && !allow_deferred {
                        self.diags.error(
                            "E_CONSTANT_NO_VALUE",
                            *span,
                            "constant declaration needs a value outside a package declaration"
                                .to_owned(),
                        );
                    }
                    let t = self.lookup_type_mark(&subtype.type_mark, scopes);
                    if self.is_file_or_access(t) {
                        self.diags.error(
                            "E_BAD_OBJECT_TYPE",
                            *span,
                            format!(
                                "constant `{}` cannot have a file or access type",
                                names.first().map_or("?", |n| self.interner.display(*n))
                            ),
                        );
                    }
                }
                Decl::Signal {
                    names,
                    subtype,
                    span,
                    ..
                } => {
                    self.check_subtype_index_constraints(hir, subtype, scopes, cenv, *span);
                    let t = self.lookup_type_mark(&subtype.type_mark, scopes);
                    if self.is_file_or_access(t) {
                        self.diags.error(
                            "E_BAD_OBJECT_TYPE",
                            *span,
                            format!(
                                "signal `{}` cannot have a file or access type",
                                names.first().map_or("?", |n| self.interner.display(*n))
                            ),
                        );
                    }
                    if self.subtype_is_unconstrained_array(subtype, scopes) {
                        self.diags.error(
                            "E_UNCONSTRAINED_OBJECT",
                            *span,
                            format!(
                                "signal `{}` must have a constrained array subtype",
                                names.first().map_or("?", |n| self.interner.display(*n))
                            ),
                        );
                    }
                }
                Decl::Variable {
                    names,
                    subtype,
                    span,
                    ..
                } => {
                    self.check_subtype_index_constraints(hir, subtype, scopes, cenv, *span);
                    if self.subtype_is_unconstrained_array(subtype, scopes) {
                        self.diags.error(
                            "E_UNCONSTRAINED_OBJECT",
                            *span,
                            format!(
                                "variable `{}` must have a constrained array subtype",
                                names.first().map_or("?", |n| self.interner.display(*n))
                            ),
                        );
                    }
                }
                Decl::Alias {
                    subtype: Some(ind),
                    target,
                    span,
                    signature: None,
                    ..
                } => {
                    if let Expr::Name(sym) = hir.expr(*target).kind {
                        if let Some(ot) = scopes.lookup_object(sym) {
                            let at = self.lookup_type_mark(&ind.type_mark, scopes);
                            let (ab, ob) = (self.types.base_of(at), self.types.base_of(ot));
                            let known = |t: TypeId| {
                                !matches!(
                                    self.types.get(t),
                                    TypeKind::Error
                                        | TypeKind::UniversalInt
                                        | TypeKind::UniversalReal
                                )
                            };
                            if ab != ob && known(ab) && known(ob) {
                                self.diags.error(
                                    "E_ALIAS_TYPE",
                                    *span,
                                    "alias subtype indication does not match the base type of the aliased object"
                                        .to_owned(),
                                );
                            }
                        } else if scopes.lookup_type(sym).is_some() {
                            self.diags.error(
                                "E_ALIAS_TARGET",
                                *span,
                                "object alias name must denote a static object, not a type".to_owned(),
                            );
                        }
                    }
                }
                Decl::AttributeDecl { type_mark, span, .. } => {
                    let ty = self.lookup_type_mark(type_mark, scopes);
                    if ty != self.builtins.error && self.is_file_or_access(ty) {
                        self.diags.error(
                            "E_ATTR_TYPE",
                            *span,
                            "an attribute type mark cannot denote an access type or a file type"
                                .to_owned(),
                        );
                    }
                }

                Decl::Component {
                    generics, ports, ..
                } => {
                    self.check_interface_classes(generics, false, scopes);
                    self.check_interface_classes(ports, true, scopes);
                }
                Decl::Subprogram { kind, params, .. } => {
                    for p in params {
                        if !matches!(p.iface_kind, InterfaceKind::Object) {
                            continue;
                        }
                        if *kind == SubprogKind::Function
                            && matches!(
                                p.mode,
                                Some(
                                    PortMode::Out
                                        | PortMode::InOut
                                        | PortMode::Buffer
                                        | PortMode::Linkage
                                )
                            )
                        {
                            self.err_function_param_mode(p.span);
                        }
                        if p.class == ObjectClass::Constant
                            && matches!(
                                p.mode,
                                Some(PortMode::Out | PortMode::InOut | PortMode::Buffer)
                            )
                        {
                            self.diags.error(
                                "E_BAD_INTERFACE_MODE",
                                p.span,
                                "an interface constant must have mode `in`".to_owned(),
                            );
                        }
                        if matches!(p.class, ObjectClass::Constant | ObjectClass::Signal) {
                            let t = self.lookup_type_mark(&p.subtype.type_mark, scopes);
                            if self.is_file_or_access(t) {
                                self.diags.error(
                                    "E_BAD_OBJECT_TYPE",
                                    p.span,
                                    "an interface constant or signal cannot have a file or access type"
                                        .to_owned(),
                                );
                            }
                        }
                    }
                }
                Decl::Type { def, span, .. } => {
                    self.check_type_def_legality(hir, def.as_ref(), scopes, cenv, *span);
                }
                Decl::Subtype { ind, span, .. } => {
                    self.check_subtype_range_bounds(hir, ind, scopes, cenv, *span);
                }
                _ => {}
            }
        }
    }

    fn check_decl_inits(
        &mut self,
        hir: &FileHir,
        decls: &[Decl],
        scopes: &mut ScopeStack,
        cenv: &ConstEnv,
        generic_dep_objs: &HashSet<Symbol>,
    ) {
        let allow_deferred = std::mem::take(&mut self.pkg_decl_ctx);
        self.check_decl_rules(hir, decls, scopes, cenv, allow_deferred);
        for d in decls {
            match d {
                Decl::Signal {
                    names,
                    init: Some(init_e),
                    span,
                    ..
                }
                | Decl::Variable {
                    names,
                    init: Some(init_e),
                    span,
                    ..
                }
                | Decl::Constant {
                    names,
                    init: Some(init_e),
                    span,
                    ..
                } => {
                    let Some(&first) = names.first() else {
                        continue;
                    };
                    let Some(ty) = scopes.lookup_object(first) else {
                        continue;
                    };
                    if ty == self.builtins.error {
                        continue;
                    }
                    self.resolve_expr_in(hir, scopes, *init_e, ExpectedType::Exact(ty));
                    if !generic_dep_objs.contains(&first)
                        && let Some(lhs_len) = self.types.static_1d_array_len(ty)
                            && let Some(rhs_len) = self.static_expr_vec_len(
                                hir,
                                *init_e,
                                scopes,
                                cenv,
                                generic_dep_objs,
                                0,
                            )
                                && lhs_len != rhs_len {
                                    self.diags.error(
                                        "E_WIDTH_MISMATCH",
                                        *span,
                                        format!(
                                            "initializer width mismatch for `{}`: target has length {lhs_len}, expression has length {rhs_len}",
                                            self.interner.display(first)
                                        ),
                                    );
                                }
                }
                _ => {}
            }
        }
    }

    fn check_subprog_bodies(
        &mut self,
        hir: &FileHir,
        decls: &[Decl],
        scopes: &mut ScopeStack,
        cenv: &ConstEnv,
        generic_dep_objs: &HashSet<Symbol>,
    ) {
        if self.sema_depth >= MAX_SEMA_DEPTH {
            return;
        }
        self.sema_depth += 1;
        if self.emit_sema_errors {
            self.check_subprogram_body_presence(decls, decls);
        }
        for d in decls {
            if let Decl::Subprogram {
                kind,
                name: sub_name,
                generics,
                params,
                ret,
                decls: ldecls,
                body: Some(stmts),
                span: sub_span,
                ..
            } = d
            {
                let empty_funcs = HashMap::new();
                scopes.push_scope(PackageScope::default());
                let mut local_cenv = cenv.clone();
                let mut local_gdep = generic_dep_objs.clone();
                if !generics.is_empty() {
                    self.register_interfaces(hir, generics, scopes, &mut local_cenv, true);
                    for g in generics {
                        for &gn in &g.names {
                            local_gdep.insert(gn);
                        }
                    }
                }
                let ret_ty = ret.as_ref().map(|tm| self.lookup_type_mark(tm, scopes));
                let mut self_p_sigs = Vec::new();
                for p in params {
                    let pty =
                        self.resolve_subtype_ind(hir, &p.subtype, scopes, &local_cenv, &empty_funcs);
                    let bound = self.extract_first_bound(pty);
                    let pkind = match p.class {
                        ObjectClass::Signal => {
                            if p.mode == Some(PortMode::In) {
                                ObjectKind::Port(PortMode::In)
                            } else {
                                ObjectKind::Signal
                            }
                        }
                        ObjectClass::Constant => ObjectKind::Constant,
                        ObjectClass::File => ObjectKind::File,
                        ObjectClass::Variable => {
                            if p.mode == Some(PortMode::In) {
                                ObjectKind::Constant
                            } else {
                                ObjectKind::Variable
                            }
                        }
                        ObjectClass::Default => {
                            if *kind == SubprogKind::Function
                                || p.mode.is_none()
                                || p.mode == Some(PortMode::In)
                            {
                                ObjectKind::Constant
                            } else {
                                ObjectKind::Variable
                            }
                        }
                    };
                    for &pn in &p.names {
                        scopes.current_mut().objects.insert(pn, pty);
                        scopes.current_mut().object_kinds.insert(pn, pkind);
                        if p.class == ObjectClass::Signal {
                            scopes.current_mut().signal_params.insert(pn);
                        }
                        local_gdep.insert(pn);
                        if let Some(b) = bound {
                            local_cenv.array_bounds.insert(pn, b);
                        }
                        self_p_sigs.push(ParamSig {
                            name: pn,
                            ty: pty,
                            has_default: p.default.is_some(),
                        });
                    }
                    if self.emit_sema_errors && pty != self.builtins.error
                        && let Some(def_e) = p.default
                    {
                        self.resolve_expr_in(hir, scopes, def_e, ExpectedType::Exact(pty));
                    }
                }
                if self.emit_sema_errors {
                    for g in generics {
                        self.note_expanded_type_mark(&g.subtype.type_mark, scopes, g.span);
                    }
                    for p in params {
                        self.note_expanded_type_mark(&p.subtype.type_mark, scopes, p.span);
                    }
                    if let Some(tm) = ret {
                        self.note_expanded_type_mark(tm, scopes, *sub_span);
                    }
                }
                if !generics.is_empty() {
                    let sid = SubprogId(self.subprogs.len() as u32);
                    self.subprogs.push(SubprogSig {
                        id: sid,
                        kind: *kind,
                        name: *sub_name,
                        params: self_p_sigs,
                        ret: ret_ty,
                        span: *sub_span,
                        is_builtin: false,
                    });
                    scopes
                        .current_mut()
                        .subprogs
                        .entry(*sub_name)
                        .or_default()
                        .push(sid);
                }
                for ld in ldecls {
                    collect_generic_dep_decl(hir, ld, &HashSet::new(), &mut local_gdep);
                }
                self.register_decls(hir, ldecls, scopes, &mut local_cenv);
                self.check_decl_inits(hir, ldecls, scopes, &local_cenv, &local_gdep);
                self.check_subprog_bodies(hir, ldecls, scopes, &local_cenv, &local_gdep);
                let ctx = SeqCheckCtx {
                    ret_ty,
                    in_subprogram: true,
                    in_function: ret_ty.is_some(),
                    in_sensitive_process: false,
                };
                let mut loops = Vec::new();
                for s in stmts {
                    self.check_seq_stmt(hir, s, scopes, &local_cenv, &local_gdep, &ctx, &mut loops);
                }
                scopes.pop_scope();
            }
        }
        self.sema_depth -= 1;
    }

    #[allow(clippy::too_many_arguments)]
    fn check_conc_stmt(
        &mut self,
        lib: Symbol,
        hir: &FileHir,
        stmt: &ConcStmt,
        scopes: &mut ScopeStack,
        cenv: &mut ConstEnv,
        generic_syms: &HashSet<Symbol>,
        generic_dep_objs: &HashSet<Symbol>,
    ) {
        if self.sema_depth >= MAX_SEMA_DEPTH {
            return;
        }
        self.sema_depth += 1;
        match stmt {
            ConcStmt::Process {
                label,
                end_label,
                sensitivity,
                decls,
                body,
                span,
                ..
            } => {
                if self.strict_sema && end_label.is_some() && end_label != label {
                    self.err_process_end_label(*span);
                }
                if let Sensitivity::List(list) = sensitivity {
                    if list.is_empty() && self.strict_sema {
                        self.err_empty_sensitivity(*span);
                    }
                    for &se in list {
                        if self.strict_sema {
                            self.check_static_signal_name(hir, se, scopes);
                        }
                        self.resolve_expr_in(hir, scopes, se, ExpectedType::Any);
                    }
                }
                scopes.push_scope(PackageScope::default());
                let mut proc_cenv = cenv.clone();
                let mut proc_gdep = generic_dep_objs.clone();
                for d in decls {
                    collect_generic_dep_decl(hir, d, generic_syms, &mut proc_gdep);
                }
                self.register_decls(hir, decls, scopes, &mut proc_cenv);
                if self.emit_sema_errors {
                    self.check_decl_inits(hir, decls, scopes, &proc_cenv, &proc_gdep);
                    self.check_subprog_bodies(hir, decls, scopes, &proc_cenv, &proc_gdep);
                }
                let ctx = SeqCheckCtx {
                    ret_ty: None,
                    in_subprogram: false,
                    in_function: false,
                    in_sensitive_process: matches!(
                        sensitivity,
                        Sensitivity::List(_) | Sensitivity::All
                    ),
                };
                let mut loops = Vec::new();
                for s in body {
                    self.check_seq_stmt(
                        hir,
                        s,
                        scopes,
                        &proc_cenv,
                        &proc_gdep,
                        &ctx,
                        &mut loops,
                    );
                }
                scopes.pop_scope();
            }
            ConcStmt::SigAssign {
                target,
                waveforms,
                span,
                ..
            } => {
                self.check_assign_target(hir, *target, *span, scopes, true, 0);
                let t = self.resolve_expr_in(hir, scopes, *target, ExpectedType::Any);
                for wf in waveforms {
                    // `null` waveform element: a null transaction, not a typed value.
                    if let Some(v) = wf.value
                        && !matches!(hir.expr(v).kind, Expr::Null)
                        && t.ty != self.builtins.error {
                            let exp = self.exact_assign_expected(hir, *target, t.ty, scopes);

                            self.resolve_expr_in(hir, scopes, v, exp);
                            self.check_assign_width(
                                hir,
                                *target,
                                t.ty,
                                v,
                                *span,
                                scopes,
                                cenv,
                                generic_dep_objs,
                            );
                        }
                    for &(ev, ea) in &wf.extra_elems {
                        if t.ty != self.builtins.error && !matches!(hir.expr(ev).kind, Expr::Null) {
                            let exp = self.exact_assign_expected(hir, *target, t.ty, scopes);

                            self.resolve_expr_in(hir, scopes, ev, exp);
                        }
                        if let Some(ae) = ea {
                            self.resolve_expr_in(
                                hir,
                                scopes,
                                ae,
                                ExpectedType::Exact(self.builtins.time),
                            );
                        }
                    }
                    if let Some(ae) = wf.after {
                        self.resolve_expr_in(
                            hir,
                            scopes,
                            ae,
                            ExpectedType::Exact(self.builtins.time),
                        );
                    }
                    if let DelayMode::RejectInertial(re) = wf.delay_mode {
                        self.resolve_expr_in(
                            hir,
                            scopes,
                            re,
                            ExpectedType::Exact(self.builtins.time),
                        );
                    }
                    if let Some(c) = wf.cond {
                        self.resolve_expr_in(hir, scopes, c, ExpectedType::Boolean);
                    }
                }
            }
            ConcStmt::SelectedAssign {
                selector,
                target,
                alts,
                span,
                ..
            } => {
                self.check_assign_target(hir, *target, *span, scopes, true, 0);
                self.resolve_expr_in(hir, scopes, *selector, ExpectedType::Any);
                let t = self.resolve_expr_in(hir, scopes, *target, ExpectedType::Any);
                for alt in alts {
                    if let Some(v) = alt.value
                        && t.ty != self.builtins.error {
                            let exp = self.exact_assign_expected(hir, *target, t.ty, scopes);

                            self.resolve_expr_in(hir, scopes, v, exp);
                            self.check_assign_width(
                                hir,
                                *target,
                                t.ty,
                                v,
                                *span,
                                scopes,
                                cenv,
                                generic_dep_objs,
                            );
                        }
                }
            }
            ConcStmt::Inst {
                kind,
                target,
                generic_map,
                port_map,
                span,
                ..
            } => {
                for g in generic_map {
                    if let Some(a) = g.actual {
                        let is_non_obj_actual = self.resolve_generic_type_actual(hir, a, scopes).is_some()
                            || match &hir.expr(a).kind {
                                Expr::Name(sym) => {
                                    scopes.named_packages.contains_key(sym)
                                        || self.packages.contains_key(&(lib, *sym))
                                        || self.packages.contains_key(&(self.work_lib, *sym))
                                        || !scopes.lookup_subprogs(*sym).is_empty()
                                }
                                // `work.pkg` / `lib.pkg` as a package generic actual
                                // (NVC issue881, issue1685).
                                Expr::Selected { prefix, field } => {
                                    if let Expr::Name(lib_sym) = hir.expr(*prefix).kind {
                                        let plib = self.resolve_lib_sym(lib, lib_sym);
                                        self.packages.contains_key(&(plib, *field))
                                            || self.packages.contains_key(&(self.work_lib, *field))
                                            || scopes.named_packages.contains_key(field)
                                    } else {
                                        false
                                    }
                                }
                                Expr::StringLit(s) => {
                                    let low = s.to_ascii_lowercase();
                                    matches!(
                                        low.as_str(),
                                        "=" | "/="
                                            | "<"
                                            | "<="
                                            | ">"
                                            | ">="
                                            | "+"
                                            | "-"
                                            | "*"
                                            | "/"
                                            | "mod"
                                            | "rem"
                                            | "**"
                                            | "abs"
                                            | "not"
                                            | "and"
                                            | "or"
                                            | "nand"
                                            | "nor"
                                            | "xor"
                                            | "xnor"
                                            | "&"
                                            | "sll"
                                            | "srl"
                                            | "sla"
                                            | "sra"
                                            | "rol"
                                            | "ror"
                                            | "?="
                                            | "?/="
                                            | "?<"
                                            | "?<="
                                            | "?>"
                                            | "?>="
                                            | "??"
                                    ) || {
                                        let op_name = format!("\"{low}\"");
                                        self.interner
                                            .lookup_vhdl(&op_name)
                                            .is_some_and(|op_sym| !scopes.lookup_subprogs(op_sym).is_empty())
                                    }
                                }
                                _ => false,
                            };
                        if !is_non_obj_actual {
                            self.resolve_expr_in(hir, scopes, a, ExpectedType::Any);
                        }
                    }
                }
                for p in port_map {
                    if let Some(a) = p.actual {
                        self.resolve_expr_in(hir, scopes, a, ExpectedType::Any);
                    }
                }
                if self.strict_sema && *kind == InstKind::Entity
                    && let Some(&ename) = target.last() {
                        let target_lib = if target.len() >= 2 {
                            self.resolve_lib_sym(lib, target[0])
                        } else {
                            lib
                        };
                        if let Some(&eref) = self.lookup_entity(target_lib, ename) {
                            self.check_inst_port_map(hir, eref, port_map, scopes, *span);
                        } else {
                            self.diags.error(
                                "E_UNDECLARED_ENTITY",
                                *span,
                                format!(
                                    "instantiation of undeclared entity `{}`",
                                    self.interner.display(ename)
                                ),
                            );
                        }
                    }
                if self.strict_sema && *kind == InstKind::Component
                    && let Some(&cname) = target.last()
                {
                    if let Some(ports) = scopes.lookup_component(cname).map(|p| p.to_vec()) {
                        self.check_component_port_map(hir, cname, &ports, port_map, scopes, *span);
                    }
                    self.check_component_generic_map(hir, scopes, cname, generic_map, *span);
                }
            }
            ConcStmt::Call { expr, span, .. } => {
                // IEEE 1076 §11.2 / §11.7: `label : name;` is a component
                // instantiation when `name` denotes a visible component, and a
                // concurrent procedure call otherwise. The parser cannot tell
                // these apart without maps or an argument list.
                if self.call_expr_is_visible_component(hir, scopes, *expr) {
                    if self.strict_sema
                        && let Some(path) = hir.as_selected_name(*expr)
                        && let Some(&cname) = path.last()
                    {
                        self.check_component_generic_map(hir, scopes, cname, &[], *span);
                    }
                } else {
                    self.resolve_proc_call_in(hir, scopes, *expr);
                }
            }
            ConcStmt::Assert { cond, .. } => {
                self.resolve_expr_in(hir, scopes, *cond, ExpectedType::Boolean);
            }
            ConcStmt::ForGenerate {
                var, range, body, ..
            } => {
                self.check_range_exprs(hir, range, scopes);
                scopes.push_scope(PackageScope::default());
                scopes.current_mut().objects.insert(*var, self.builtins.integer);
                scopes
                    .current_mut()
                    .object_kinds
                    .insert(*var, ObjectKind::LoopParam);
                let mut gen_cenv = cenv.clone();
                let mut gen_gdep = generic_dep_objs.clone();
                for d in &body.decls {
                    collect_generic_dep_decl(hir, d, generic_syms, &mut gen_gdep);
                }
                self.register_decls(hir, &body.decls, scopes, &mut gen_cenv);
                if self.emit_sema_errors {
                    self.check_decl_inits(hir, &body.decls, scopes, &gen_cenv, &gen_gdep);
                    self.check_subprog_bodies(hir, &body.decls, scopes, &gen_cenv, &gen_gdep);
                }
                for s in &body.stmts {
                    self.check_conc_stmt(
                        lib,
                        hir,
                        s,
                        scopes,
                        &mut gen_cenv,
                        generic_syms,
                        &gen_gdep,
                    );
                }
                scopes.pop_scope();
            }
            ConcStmt::IfGenerate {
                branches,
                else_branch,
                ..
            } => {
                for b in branches {
                    self.resolve_expr_in(hir, scopes, b.cond, ExpectedType::Boolean);
                    scopes.push_scope(PackageScope::default());
                    let mut gen_cenv = cenv.clone();
                    let mut gen_gdep = generic_dep_objs.clone();
                    for d in &b.body.decls {
                        collect_generic_dep_decl(hir, d, generic_syms, &mut gen_gdep);
                    }
                    self.register_decls(hir, &b.body.decls, scopes, &mut gen_cenv);
                    if self.emit_sema_errors {
                        self.check_decl_inits(hir, &b.body.decls, scopes, &gen_cenv, &gen_gdep);
                        self.check_subprog_bodies(hir, &b.body.decls, scopes, &gen_cenv, &gen_gdep);
                    }
                    for s in &b.body.stmts {
                        self.check_conc_stmt(
                            lib,
                            hir,
                            s,
                            scopes,
                            &mut gen_cenv,
                            generic_syms,
                            &gen_gdep,
                        );
                    }
                    scopes.pop_scope();
                }
                if let Some(eb) = else_branch {
                    scopes.push_scope(PackageScope::default());
                    let mut gen_cenv = cenv.clone();
                    let mut gen_gdep = generic_dep_objs.clone();
                    for d in &eb.decls {
                        collect_generic_dep_decl(hir, d, generic_syms, &mut gen_gdep);
                    }
                    self.register_decls(hir, &eb.decls, scopes, &mut gen_cenv);
                    if self.emit_sema_errors {
                        self.check_decl_inits(hir, &eb.decls, scopes, &gen_cenv, &gen_gdep);
                        self.check_subprog_bodies(hir, &eb.decls, scopes, &gen_cenv, &gen_gdep);
                    }
                    for s in &eb.stmts {
                        self.check_conc_stmt(
                            lib,
                            hir,
                            s,
                            scopes,
                            &mut gen_cenv,
                            generic_syms,
                            &gen_gdep,
                        );
                    }
                    scopes.pop_scope();
                }
            }
            ConcStmt::CaseGenerate {
                selector, branches, ..
            } => {
                self.resolve_expr_in(hir, scopes, *selector, ExpectedType::Any);
                for b in branches {
                    scopes.push_scope(PackageScope::default());
                    let mut gen_cenv = cenv.clone();
                    let mut gen_gdep = generic_dep_objs.clone();
                    for d in &b.body.decls {
                        collect_generic_dep_decl(hir, d, generic_syms, &mut gen_gdep);
                    }
                    self.register_decls(hir, &b.body.decls, scopes, &mut gen_cenv);
                    if self.emit_sema_errors {
                        self.check_decl_inits(hir, &b.body.decls, scopes, &gen_cenv, &gen_gdep);
                        self.check_subprog_bodies(hir, &b.body.decls, scopes, &gen_cenv, &gen_gdep);
                    }
                    for s in &b.body.stmts {
                        self.check_conc_stmt(
                            lib,
                            hir,
                            s,
                            scopes,
                            &mut gen_cenv,
                            generic_syms,
                            &gen_gdep,
                        );
                    }
                    scopes.pop_scope();
                }
            }
            ConcStmt::Block {
                guard, ports, decls, stmts, ..
            } => {
                scopes.push_scope(PackageScope::default());
                let mut blk_cenv = cenv.clone();
                let mut blk_gdep = generic_dep_objs.clone();
                for d in decls {
                    collect_generic_dep_decl(hir, d, generic_syms, &mut blk_gdep);
                }
                // Synthesized generics (and implicit GUARD) sit at the front of
                // `decls`. Register that prefix first so a port subtype can
                // mention a generic, then the ports, then the remaining decls
                // so a later signal or type can mention a port `'subtype`.
                let prefix = self.block_generic_prefix_len(decls);
                self.register_decls(hir, &decls[..prefix], scopes, &mut blk_cenv);
                self.register_interfaces(hir, ports, scopes, &mut blk_cenv, false);
                self.register_decls(hir, &decls[prefix..], scopes, &mut blk_cenv);
                if let Some(gexpr) = *guard {
                    let gsym = self.interner.intern_vhdl("guard");
                    scopes.current_mut().implicit_guards.insert(gsym);
                    if self.emit_sema_errors {
                        self.resolve_expr_in(hir, scopes, gexpr, ExpectedType::Boolean);
                    }
                }
                if self.emit_sema_errors {
                    self.check_decl_inits(hir, decls, scopes, &blk_cenv, &blk_gdep);
                    self.check_subprog_bodies(hir, decls, scopes, &blk_cenv, &blk_gdep);
                }
                for s in stmts {
                    self.check_conc_stmt(
                        lib,
                        hir,
                        s,
                        scopes,
                        &mut blk_cenv,
                        generic_syms,
                        &blk_gdep,
                    );
                }
                scopes.pop_scope();
            }
        }
        self.sema_depth -= 1;
    }

    fn check_component_port_map(
        &mut self,
        hir: &FileHir,
        cname: forkline_base::Symbol,
        ports: &[(forkline_base::Symbol, crate::types::TypeId, forkline_hir::PortMode, bool)],
        port_map: &[forkline_hir::Assoc],
        scopes: &ScopeStack,
        inst_span: Span,
    ) {
        let mut bound = vec![false; ports.len()];
        for (pos, assoc) in port_map.iter().enumerate() {
            let formal_is_simple_name = assoc
                .formal
                .is_some_and(|f| matches!(hir.expr(f).kind, Expr::Name(_)));
            let port_idx = if let Some(f) = assoc.formal {
                let root = expr_root_symbol(hir, f);
                let conv_inner = match &hir.expr(f).kind {
                    Expr::IndexedOrCall { args, .. } if args.len() == 1 => {
                        args[0].actual.and_then(|ae| expr_root_symbol(hir, ae))
                    }
                    _ => None,
                };
                let fsym = if let Some(r) = root
                    && ports.iter().any(|(pn, _, _, _)| *pn == r)
                {
                    Some(r)
                } else {
                    conv_inner
                };
                if let Some(fsym) = fsym {
                    match ports.iter().position(|(pn, _, _, _)| *pn == fsym) {
                        Some(idx) => Some(idx),
                        None if formal_is_simple_name => {
                            self.diags.error(
                                "E_UNKNOWN_PORT",
                                assoc.span,
                                format!(
                                    "component `{}` has no port named `{}`",
                                    self.interner.display(cname),
                                    self.interner.display(fsym)
                                ),
                            );
                            None
                        }
                        None => None,
                    }
                } else {
                    None
                }
            } else if pos < ports.len() {
                Some(pos)
            } else {
                self.diags.error(
                    "E_UNKNOWN_PORT",
                    assoc.span,
                    format!(
                        "too many positional port map associations for component `{}`",
                        self.interner.display(cname)
                    ),
                );
                None
            };
            if let Some(idx) = port_idx {
                if assoc.actual.is_some() {
                    bound[idx] = true;
                }
                // Only type-check a whole-port association. Subelements (`d(0)`) and
                // conversion formals (`conv(f) => a`) have a different type than the port.
                if (formal_is_simple_name || assoc.formal.is_none())
                    && let Some(ae) = assoc.actual
                {
                    let fty = ports[idx].1;
                    // String and bit-string literals are legal actuals for 1-D array ports
                    // (NVC vhpi10, gna ticket29 / issue30).
                    if matches!(
                        hir.expr(ae).kind,
                        Expr::StringLit(_) | Expr::BitStringLit(_)
                    ) && self.types.is_array(fty)
                    {
                        continue;
                    }
                    let at = self.resolve_expr_in(hir, scopes, ae, ExpectedType::Any);
                    // A generic type formal (`p.t`, bare `t`) is not a concrete
                    // type at analysis (genpack17/18, gentype9).
                    let generic_formal = matches!(
                        self.types.get(self.types.base_of(fty)),
                        TypeKind::GenericType { .. }
                    );
                    if !generic_formal
                        && fty != self.builtins.error
                        && at.ty != self.builtins.error
                        && !self.types.is_assignable(at.ty, fty)
                        && !self.types.is_assignable(fty, at.ty)
                    {
                        self.diags.error(
                            "E_TYPE_MISMATCH",
                            assoc.span,
                            format!(
                                "type of actual does not match formal port `{}` of component `{}`",
                                self.interner.display(ports[idx].0),
                                self.interner.display(cname)
                            ),
                        );
                    }
                }
            }
        }
        for (idx, &(_, _, mode, has_default)) in ports.iter().enumerate() {
            if mode == forkline_hir::PortMode::In && !has_default && !bound[idx] {
                self.diags.error(
                    "E_UNMAPPED_IN_PORT",
                    inst_span,
                    format!(
                        "unassociated `in` port `{}` of component `{}` has no default",
                        self.interner.display(ports[idx].0),
                        self.interner.display(cname)
                    ),
                );
            }
        }
    }

    fn check_inst_port_map(
        &mut self,
        hir: &FileHir,
        eref: UnitRef,
        port_map: &[Assoc],
        scopes: &ScopeStack,
        inst_span: Span,
    ) {
        let efhir = Arc::clone(&self.files[eref.file_idx]);
        let UnitKind::Entity(entity) = &efhir.units[eref.unit_idx].unit else {
            return;
        };
        let mut ports: Vec<(Symbol, PortMode, bool)> = Vec::new();
        for iface in &entity.ports {
            let mode = iface.mode.unwrap_or(PortMode::In);
            let has_default = iface.default.is_some();
            for &name in &iface.names {
                ports.push((name, mode, has_default));
            }
        }
        let mut bound = vec![false; ports.len()];
        for (pos, assoc) in port_map.iter().enumerate() {
            let port_idx = if let Some(f) = assoc.formal {
                let fname = expr_root_symbol(hir, f);
                if let Some(fsym) = fname {
                    match ports.iter().position(|(pn, _, _)| *pn == fsym) {
                        Some(idx) => Some(idx),
                        None => {
                            // IEEE 1076-2008 §6.5.7.1: formal port conversion `conv_fn(port)` or `type_mark(port)`
                            let conv_inner = match &hir.expr(f).kind {
                                Expr::IndexedOrCall { args, .. } if args.len() == 1 => {
                                    args[0].actual.and_then(|ae| expr_root_symbol(hir, ae))
                                }
                                _ => None,
                            };
                            if let Some(isym) = conv_inner
                                && let Some(idx) = ports.iter().position(|(pn, _, _)| *pn == isym)
                            {
                                Some(idx)
                            } else {
                                self.diags.error(
                                    "E_UNKNOWN_PORT",
                                    assoc.span,
                                    format!(
                                        "entity `{}` has no port named `{}`",
                                        self.interner.display(entity.name),
                                        self.interner.display(fsym)
                                    ),
                                );
                                None
                            }
                        }
                    }
                } else {
                    None
                }
            } else if pos < ports.len() {
                Some(pos)
            } else {
                self.diags.error(
                    "E_UNKNOWN_PORT",
                    assoc.span,
                    format!(
                        "too many positional port map associations for entity `{}`",
                        self.interner.display(entity.name)
                    ),
                );
                None
            };

            if let Some(idx) = port_idx {
                let (pname, mode, _) = ports[idx];
                if assoc.actual.is_some() {
                    bound[idx] = true;
                }
                // Check actual writability when connected to child `out`, `inout`, or `buffer` port.
                if matches!(mode, PortMode::Out | PortMode::InOut | PortMode::Buffer)
                    && let Some(actual_e) = assoc.actual {
                        match &hir.expr(actual_e).kind {
                            Expr::IntLit(_)
                            | Expr::RealLit(_)
                            | Expr::CharLit(_)
                            | Expr::StringLit(_)
                            | Expr::BitStringLit(_)
                            | Expr::PhysicalLit { .. } => {
                                self.diags.error(
                                    "E_WRITE_CONSTANT",
                                    assoc.span,
                                    format!(
                                        "cannot associate literal with {} port `{}`",
                                        mode.as_str(),
                                        self.interner.display(pname)
                                    ),
                                );
                            }
                            _ => {
                                if let Some(root) = expr_root_symbol(hir, actual_e) {
                                    match scopes.lookup_object_kind(root) {
                                        Some(ObjectKind::Port(PortMode::In)) => {
                                            self.diags.error(
                                                "E_WRITE_IN_PORT",
                                                assoc.span,
                                                format!(
                                                    "cannot connect `in` port `{}` to {} port `{}`",
                                                    self.interner.display(root),
                                                    mode.as_str(),
                                                    self.interner.display(pname)
                                                ),
                                            );
                                        }
                                        Some(
                                            ObjectKind::Constant
                                            | ObjectKind::Generic
                                            | ObjectKind::LoopParam,
                                        ) => {
                                            self.diags.error(
                                                "E_WRITE_CONSTANT",
                                                assoc.span,
                                                format!(
                                                    "cannot connect constant `{}` to {} port `{}`",
                                                    self.interner.display(root),
                                                    mode.as_str(),
                                                    self.interner.display(pname)
                                                ),
                                            );
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                    }
            }
        }
        for (idx, &(pname, mode, has_default)) in ports.iter().enumerate() {
            if mode == PortMode::In && !has_default && !bound[idx] {
                self.diags.error(
                    "E_UNMAPPED_IN_PORT",
                    inst_span,
                    format!(
                        "unconnected `in` port `{}` of entity `{}` has no default value",
                        self.interner.display(pname),
                        self.interner.display(entity.name)
                    ),
                );
            }
        }
    }

    fn check_seq_stmt(
        &mut self,
        hir: &FileHir,
        stmt: &SeqStmt,
        scopes: &mut ScopeStack,
        cenv: &ConstEnv,
        generic_dep_objs: &HashSet<Symbol>,
        ctx: &SeqCheckCtx,
        loops: &mut Vec<Option<Symbol>>,
    ) {
        if self.sema_depth >= MAX_SEMA_DEPTH {
            return;
        }
        self.sema_depth += 1;
        match stmt {
            SeqStmt::SigAssign {
                target,
                waveforms,
                span,
            } => {
                self.check_assign_target(hir, *target, *span, scopes, true, 0);
                let t = self.resolve_expr_in(hir, scopes, *target, ExpectedType::Any);
                for wf in waveforms {
                    // `null` waveform element: a null transaction, not a typed value.
                    if let Some(v) = wf.value
                        && !matches!(hir.expr(v).kind, Expr::Null)
                        && t.ty != self.builtins.error {
                            let exp = self.exact_assign_expected(hir, *target, t.ty, scopes);

                            self.resolve_expr_in(hir, scopes, v, exp);
                            self.check_assign_width(
                                hir,
                                *target,
                                t.ty,
                                v,
                                *span,
                                scopes,
                                cenv,
                                generic_dep_objs,
                            );
                        }
                    for &(ev, ea) in &wf.extra_elems {
                        if t.ty != self.builtins.error && !matches!(hir.expr(ev).kind, Expr::Null) {
                            let exp = self.exact_assign_expected(hir, *target, t.ty, scopes);

                            self.resolve_expr_in(hir, scopes, ev, exp);
                        }
                        if let Some(ae) = ea {
                            self.resolve_expr_in(
                                hir,
                                scopes,
                                ae,
                                ExpectedType::Exact(self.builtins.time),
                            );
                        }
                    }
                    if let Some(ae) = wf.after {
                        self.resolve_expr_in(
                            hir,
                            scopes,
                            ae,
                            ExpectedType::Exact(self.builtins.time),
                        );
                    }
                    if let DelayMode::RejectInertial(re) = wf.delay_mode {
                        self.resolve_expr_in(
                            hir,
                            scopes,
                            re,
                            ExpectedType::Exact(self.builtins.time),
                        );
                    }
                    if let Some(c) = wf.cond {
                        self.resolve_expr_in(hir, scopes, c, ExpectedType::Boolean);
                    }
                }
            }
            SeqStmt::VarAssign {
                target,
                value,
                cond_else,
                span,
            } => {
                self.check_assign_target(hir, *target, *span, scopes, false, 0);
                let t = self.resolve_expr_in(hir, scopes, *target, ExpectedType::Any);
                if t.ty != self.builtins.error {
                    let exp = self.exact_assign_expected(hir, *target, t.ty, scopes);

                    self.resolve_expr_in(hir, scopes, *value, exp);
                    self.check_assign_width(
                        hir,
                        *target,
                        t.ty,
                        *value,
                        *span,
                        scopes,
                        cenv,
                        generic_dep_objs,
                    );
                    for &(ce, ve) in cond_else {
                        self.resolve_expr_in(hir, scopes, ce, ExpectedType::Boolean);
                        self.resolve_expr_in(hir, scopes, ve, ExpectedType::Exact(t.ty));
                    }
                }
            }
            SeqStmt::Force { target, value, .. } => {
                let t = self.resolve_expr_in(hir, scopes, *target, ExpectedType::Any);
                if t.ty != self.builtins.error {
                    let exp = self.exact_assign_expected(hir, *target, t.ty, scopes);

                    self.resolve_expr_in(hir, scopes, *value, exp);
                }
            }
            SeqStmt::Release { target, .. } => {
                self.resolve_expr_in(hir, scopes, *target, ExpectedType::Any);
            }
            SeqStmt::Call { expr, .. } => {
                self.resolve_proc_call_in(hir, scopes, *expr);
            }
            SeqStmt::If {
                cond,
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                self.resolve_expr_in(hir, scopes, *cond, ExpectedType::Boolean);
                for s in then_stmts {
                    self.check_seq_stmt(hir, s, scopes, cenv, generic_dep_objs, ctx, loops);
                }
                for (ec, eb) in elsifs {
                    self.resolve_expr_in(hir, scopes, *ec, ExpectedType::Boolean);
                    for s in eb {
                        self.check_seq_stmt(hir, s, scopes, cenv, generic_dep_objs, ctx, loops);
                    }
                }
                for s in else_stmts {
                    self.check_seq_stmt(hir, s, scopes, cenv, generic_dep_objs, ctx, loops);
                }
            }
            SeqStmt::Case {
                selector,
                alts,
                matching,
                span,
            } => {
                let sel = self.resolve_expr_in(hir, scopes, *selector, ExpectedType::Any);
                if self.strict_sema {
                    self.check_case_choices(hir, sel.ty, alts, *matching, *span, scopes, cenv);
                }
                for (_, stmts) in alts {
                    for s in stmts {
                        self.check_seq_stmt(hir, s, scopes, cenv, generic_dep_objs, ctx, loops);
                    }
                }
            }
            SeqStmt::Loop {
                label,
                end_label,
                kind,
                body,
                span,
            } => {
                if self.strict_sema && end_label.is_some() && end_label != label {
                    self.err_loop_end_label(*span);
                }
                loops.push(*label);
                match kind {
                    LoopKind::Infinite => {
                        for s in body {
                            self.check_seq_stmt(hir, s, scopes, cenv, generic_dep_objs, ctx, loops);
                        }
                    }
                    LoopKind::While(cond) => {
                        self.resolve_expr_in(hir, scopes, *cond, ExpectedType::Boolean);
                        for s in body {
                            self.check_seq_stmt(hir, s, scopes, cenv, generic_dep_objs, ctx, loops);
                        }
                    }
                    LoopKind::For { var, range } => {
                        self.check_range_exprs(hir, range, scopes);
                        let var_ty = self.infer_range_elem_type(hir, range, scopes);
                        scopes.push_scope(PackageScope::default());
                        scopes.current_mut().objects.insert(*var, var_ty);
                        scopes
                            .current_mut()
                            .object_kinds
                            .insert(*var, ObjectKind::LoopParam);
                        for s in body {
                            self.check_seq_stmt(hir, s, scopes, cenv, generic_dep_objs, ctx, loops);
                        }
                        scopes.pop_scope();
                    }
                }
                loops.pop();
            }
            SeqStmt::Wait {
                on,
                until,
                for_expr,
                span,
            } => {
                if self.strict_sema && ctx.in_function {
                    self.err_wait_in_function(*span);
                } else if self.strict_sema && ctx.in_sensitive_process && !ctx.in_subprogram {
                    self.err_wait_in_sensitive_process(*span);
                }
                for &s in on {
                    if self.strict_sema {
                        self.check_static_signal_name(hir, s, scopes);
                    }
                    self.resolve_expr_in(hir, scopes, s, ExpectedType::Any);
                }
                if let Some(u) = until {
                    self.resolve_expr_in(hir, scopes, *u, ExpectedType::Boolean);
                }
                if let Some(f) = for_expr {
                    self.resolve_expr_in(hir, scopes, *f, ExpectedType::Exact(self.builtins.time));
                }
            }
            SeqStmt::Assert {
                cond,
                report,
                severity,
                ..
            } => {
                self.resolve_expr_in(hir, scopes, *cond, ExpectedType::Boolean);
                if let Some(r) = report {
                    self.resolve_expr_in(
                        hir,
                        scopes,
                        *r,
                        ExpectedType::Exact(self.builtins.string),
                    );
                }
                if let Some(sv) = severity {
                    self.resolve_expr_in(
                        hir,
                        scopes,
                        *sv,
                        ExpectedType::Exact(self.builtins.severity_level),
                    );
                }
            }
            SeqStmt::Report { msg, severity, .. } => {
                self.resolve_expr_in(hir, scopes, *msg, ExpectedType::Exact(self.builtins.string));
                if let Some(sv) = severity {
                    self.resolve_expr_in(
                        hir,
                        scopes,
                        *sv,
                        ExpectedType::Exact(self.builtins.severity_level),
                    );
                }
            }
            SeqStmt::Return { expr, span } => {
                if self.strict_sema {
                    if !ctx.in_subprogram {
                        self.err_return(*span);
                    } else if expr.is_some() && !ctx.in_function {
                        self.err_return(*span);
                    } else if expr.is_none() && ctx.in_function {
                        self.err_return(*span);
                    }
                }
                if let Some(e) = expr {
                    if let Some(rty) = ctx.ret_ty
                        && rty != self.builtins.error
                    {
                        self.resolve_expr_in(hir, scopes, *e, ExpectedType::Exact(rty));
                        self.sema_depth -= 1;
                        return;
                    }
                    self.resolve_expr_in(hir, scopes, *e, ExpectedType::Any);
                }
            }
            SeqStmt::Next { label, when, span } => {
                if self.strict_sema {
                    self.check_exit_next_label(*label, *span, loops);
                }
                if let Some(w) = when {
                    self.resolve_expr_in(hir, scopes, *w, ExpectedType::Boolean);
                }
            }
            SeqStmt::Exit { label, when, span } => {
                if self.strict_sema {
                    self.check_exit_next_label(*label, *span, loops);
                }
                if let Some(w) = when {
                    self.resolve_expr_in(hir, scopes, *w, ExpectedType::Boolean);
                }
            }
            SeqStmt::Null { .. } => {}
        }
        self.sema_depth -= 1;
    }

    fn check_range_exprs(&mut self, hir: &FileHir, range: &RangeHir, scopes: &ScopeStack) {
        match range {
            RangeHir::Bounds { lhs, rhs, .. } => {
                let lt = self.resolve_expr_in(hir, scopes, *lhs, ExpectedType::Any);
                let rt = self.resolve_expr_in(hir, scopes, *rhs, ExpectedType::Any);
                if self.strict_sema
                    && self.expr_has_unique_discrete_type(hir, *lhs, scopes)
                    && self.expr_has_unique_discrete_type(hir, *rhs, scopes)
                {
                    let (lb, rb) = (self.types.base_of(lt.ty), self.types.base_of(rt.ty));
                    let is_univ = |t: TypeId| {
                        matches!(
                            self.types.get(t),
                            TypeKind::Error
                                | TypeKind::UniversalInt
                                | TypeKind::UniversalReal
                        )
                    };
                    if lb != rb
                        && !is_univ(lb)
                        && !is_univ(rb)
                        && self.types.is_discrete(lb)
                        && self.types.is_discrete(rb)
                    {
                        self.diags.error(
                            "E_RANGE_BOUND",
                            hir.expr(*lhs).span,
                            "the bounds of a discrete range must be of the same discrete type"
                                .to_owned(),
                        );
                    }
                }
            }
            RangeHir::Attr { expr, .. } => {
                // IEEE 1076 §10.10: `for x in myint loop` / `bit_vector(myRange)` may name a discrete type/subtype
                if let Expr::Name(sym) = hir.expr(*expr).kind
                    && scopes.lookup_type(sym).is_some() {
                        return;
                    }
                self.resolve_expr_in(hir, scopes, *expr, ExpectedType::Any);
            }
            RangeHir::Unconstrained { .. } => {}
        }
    }

    fn infer_range_elem_type(
        &self,
        hir: &FileHir,
        range: &RangeHir,
        scopes: &ScopeStack,
    ) -> TypeId {
        match range {
            RangeHir::Unconstrained { type_mark, .. } => {
                let t = self.lookup_type_mark(type_mark, scopes);
                if t != self.builtins.error {
                    return t;
                }
            }
            RangeHir::Bounds { lhs, .. } => {
                if let Expr::Name(sym) = hir.expr(*lhs).kind {
                    let elits = scopes.lookup_enum_lits(sym);
                    if elits.len() == 1 {
                        return elits[0];
                    }
                }
                if let Expr::Attr { prefix, .. } = hir.expr(*lhs).kind
                    && let Expr::Name(sym) = hir.expr(prefix).kind
                        && let Some(t) = scopes.lookup_type(sym) {
                            return t;
                        }
            }
            RangeHir::Attr { expr, .. } => {
                if let Expr::Name(sym) = hir.expr(*expr).kind
                    && let Some(t) = scopes.lookup_type(sym)
                        && !self.types.is_array(t) {
                            return t;
                        }
                if let Expr::Attr { prefix, .. } = hir.expr(*expr).kind
                    && let Expr::Name(sym) = hir.expr(prefix).kind
                        && let Some(t) = scopes.lookup_type(sym)
                            && !self.types.is_array(t) {
                                return t;
                            }
            }
        }
        self.builtins.integer
    }


    /// A selected record field of an unconstrained array (including a port
    /// formal field) is wrapped so `others` is legal, matching issue1191 /
    /// pre-bac4c59. A whole unconstrained entity port is also wrapped.
    fn constrain_selected_unconstrained(
        &mut self,
        hir: &FileHir,
        target: ExprId,
        ty: TypeId,
        scopes: &ScopeStack,
    ) -> TypeId {
        if !self.types.is_unconstrained_array(ty) {
            return ty;
        }
        let allow = self.expr_selects_record_field(hir, target)
            || self.expr_is_entity_port(hir, target, scopes);
        if !allow {
            return ty;
        }
        self.types.alloc(TypeKind::Subtype {
            name: self.interner.intern_vhdl("<obj>"),
            base: ty,
            range: None,
            index_bounds: vec![ArrayBound::Dynamic(self.builtins.natural)],
            elem_subtype: None,
            resolved: false,
        })
    }

    fn exact_assign_expected(
        &mut self,
        hir: &FileHir,
        target: ExprId,
        ty: TypeId,
        scopes: &ScopeStack,
    ) -> ExpectedType {
        ExpectedType::Exact(self.constrain_selected_unconstrained(hir, target, ty, scopes))
    }

    fn expr_selects_record_field(&self, hir: &FileHir, mut expr: ExprId) -> bool {
        for _ in 0..32 {
            match &hir.expr(expr).kind {
                Expr::Selected { .. } => return true,
                Expr::Paren(inner)
                | Expr::IndexedOrCall { prefix: inner, .. }
                | Expr::Slice { prefix: inner, .. } => {
                    expr = *inner;
                }
                _ => return false,
            }
        }
        false
    }

    fn expr_is_entity_port(&self, hir: &FileHir, mut expr: ExprId, scopes: &ScopeStack) -> bool {
        for _ in 0..8 {
            match &hir.expr(expr).kind {
                Expr::Name(sym) => {
                    return matches!(scopes.lookup_object_kind(*sym), Some(ObjectKind::Port(_)));
                }
                Expr::Paren(inner) => expr = *inner,
                _ => return false,
            }
        }
        false
    }

    fn check_assign_target(
        &mut self,
        hir: &FileHir,
        target: ExprId,
        stmt_span: Span,
        scopes: &ScopeStack,
        is_sig: bool,
        depth: usize,
    ) {
        if !self.strict_sema || depth >= MAX_SEMA_DEPTH {
            return;
        }
        if let Expr::Aggregate(elems) = &hir.expr(target).kind {
            for el in elems {
                self.check_assign_target(hir, el.value, stmt_span, scopes, is_sig, depth + 1);
            }
            return;
        }
        let Some(root) = expr_root_symbol(hir, target) else {
            return;
        };
        let Some(kind) = scopes.lookup_object_kind(root) else {
            return;
        };
        let name = self.interner.display(root);
        if is_sig && scopes.lookup_implicit_guard(root) {
            self.diags.error(
                "E_WRITE_GUARD",
                stmt_span,
                format!("cannot assign to implicit signal `{name}`"),
            );
            return;
        }
        match (is_sig, kind) {
            (_, ObjectKind::Port(PortMode::In)) => {
                self.diags.error(
                    "E_WRITE_IN_PORT",
                    stmt_span,
                    format!("cannot assign to `in` port `{name}`"),
                );
            }
            (_, ObjectKind::Constant | ObjectKind::Generic | ObjectKind::LoopParam) => {
                self.diags.error(
                    "E_WRITE_CONSTANT",
                    stmt_span,
                    format!("cannot assign to constant or loop parameter `{name}`"),
                );
            }
            (true, ObjectKind::Variable) => {
                self.diags.error(
                    "E_SIG_VS_VAR_ASSIGN",
                    stmt_span,
                    format!("signal assignment (`<=`) cannot target variable `{name}`; use `:=`"),
                );
            }
            (false, ObjectKind::Signal | ObjectKind::Port(_)) => {
                self.diags.error(
                    "E_SIG_VS_VAR_ASSIGN",
                    stmt_span,
                    format!("variable assignment (`:=`) cannot target signal/port `{name}`; use `<=`"),
                );
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_assign_width(
        &mut self,
        hir: &FileHir,
        target: ExprId,
        target_ty: TypeId,
        rhs: ExprId,
        span: Span,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        generic_dep_objs: &HashSet<Symbol>,
    ) {
        if !self.strict_sema {
            return;
        }
        let base_ty = self.types.base_of(target_ty);
        // Skip unconstrained `string` targets and IEEE 1076.3/fixed_pkg/float_pkg types whose
        // `+`, `-`, `abs`, unary `-` widen by +1 bit rather than preserving operand width!
        if base_ty == self.types.base_of(self.builtins.string)
            && self.types.static_1d_array_len(target_ty).is_none()
        {
            return;
        }
        if let TypeKind::Array { name: arr_nm, .. } = self.types.get(base_ty) {
            let nm = self.interner.resolve(*arr_nm);
            if matches!(
                nm,
                "ufixed"
                    | "sfixed"
                    | "u_ufixed"
                    | "u_sfixed"
                    | "unresolved_ufixed"
                    | "unresolved_sfixed"
                    | "float"
                    | "u_float"
                    | "unresolved_float"
            ) {
                return;
            }
        }
        let Some(lhs_len) =
            self.static_expr_vec_len(hir, target, scopes, cenv, generic_dep_objs, 0)
        else {
            return;
        };
        let Some(rhs_len) = self.static_expr_vec_len(hir, rhs, scopes, cenv, generic_dep_objs, 0)
        else {
            return;
        };
        if lhs_len != rhs_len {
            self.diags.error(
                "E_WIDTH_MISMATCH",
                span,
                format!(
                    "vector assignment width mismatch: target has length {lhs_len}, expression has length {rhs_len}"
                ),
            );
        }
    }

    fn static_expr_vec_len(
        &self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        generic_dep_objs: &HashSet<Symbol>,
        depth: usize,
    ) -> Option<usize> {
        if depth >= MAX_SEMA_DEPTH {
            return None;
        }
        let empty_funcs = HashMap::new();
        match &hir.expr(expr).kind {
            Expr::Paren(inner) => {
                self.static_expr_vec_len(hir, *inner, scopes, cenv, generic_dep_objs, depth + 1)
            }
            Expr::StringLit(s) => Some(s.len()),
            Expr::BitStringLit(raw) => parse_bit_string_len(raw),
            Expr::Name(sym) => {
                if generic_dep_objs.contains(sym) {
                    return None;
                }
                let ty = scopes.lookup_object(*sym)?;
                self.types.static_1d_array_len(ty)
            }
            Expr::Slice { prefix, range } => {
                let RangeHir::Bounds { lhs, dir, rhs, .. } = range else {
                    return None;
                };
                if expr_uses_any_sym(hir, *lhs, generic_dep_objs)
                    || expr_uses_any_sym(hir, *rhs, generic_dep_objs)
                {
                    return None;
                }
                if let Some(pdir) = self
                    .infer_alias_target_type(hir, *prefix, scopes)
                    .and_then(|ty| self.types.array_index_dir(ty))
                    && pdir != *dir
                {
                    // IEEE 1076-1993 §6.5: a discrete range whose direction differs
                    // from the prefix index range denotes a null slice.
                    return Some(0);
                }
                let lv = self.static_bound_int(hir, *lhs, scopes, cenv, &empty_funcs)?;
                let rv = self.static_bound_int(hir, *rhs, scopes, cenv, &empty_funcs)?;
                let n: i128 = match dir {
                    Dir::To => (rv as i128) - (lv as i128) + 1,
                    Dir::Downto => (lv as i128) - (rv as i128) + 1,
                };
                if n <= 0 {
                    Some(0)
                } else {
                    usize::try_from(n).ok()
                }
            }
            Expr::Unary {
                op: UnaryOp::Not | UnaryOp::Minus | UnaryOp::Plus | UnaryOp::Abs,
                rhs,
            } => self.static_expr_vec_len(hir, *rhs, scopes, cenv, generic_dep_objs, depth + 1),
            Expr::Binary {
                op: BinaryOp::Concat,
                lhs,
                rhs,
            } => {
                let l = self
                    .static_expr_vec_len(hir, *lhs, scopes, cenv, generic_dep_objs, depth + 1)
                    .or_else(|| self.is_scalar_logic_or_char(hir, *lhs, scopes).then_some(1))?;
                let r = self
                    .static_expr_vec_len(hir, *rhs, scopes, cenv, generic_dep_objs, depth + 1)
                    .or_else(|| self.is_scalar_logic_or_char(hir, *rhs, scopes).then_some(1))?;
                l.checked_add(r)
            }
            Expr::Binary {
                op:
                    BinaryOp::And
                    | BinaryOp::Or
                    | BinaryOp::Nand
                    | BinaryOp::Nor
                    | BinaryOp::Xor
                    | BinaryOp::Xnor
                    | BinaryOp::Add
                    | BinaryOp::Sub,
                lhs,
                rhs,
            } => {
                let l =
                    self.static_expr_vec_len(hir, *lhs, scopes, cenv, generic_dep_objs, depth + 1);
                let r =
                    self.static_expr_vec_len(hir, *rhs, scopes, cenv, generic_dep_objs, depth + 1);
                match (l, r) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    (Some(a), None) => Some(a),
                    (None, Some(b)) => Some(b),
                    (None, None) => None,
                }
            }
            Expr::IndexedOrCall { prefix, args } => {
                if let Expr::Name(sym) = hir.expr(*prefix).kind {
                    let lname = self.interner.resolve(sym);
                    // Type conversion `std_logic_vector(x)` / `unsigned(x)` / `signed(x)` preserves length
                    if args.len() == 1
                        && args[0].formal.is_none()
                        && scopes.lookup_type(sym).is_some()
                        && let Some(a) = args[0].actual {
                            return self.static_expr_vec_len(
                                hir,
                                a,
                                scopes,
                                cenv,
                                generic_dep_objs,
                                depth + 1,
                            );
                        }
                    // `to_unsigned(v, N)`, `to_signed(v, N)`, `resize(v, N)`
                    if matches!(lname, "to_unsigned" | "to_signed" | "resize") && args.len() == 2
                        && let Some(len_e) = args[1].actual
                            && !expr_uses_any_sym(hir, len_e, generic_dep_objs)
                                && let Some(n) = eval_const_expr(
                                    hir,
                                    len_e,
                                    cenv,
                                    &self.types,
                                    &self.interner,
                                    &empty_funcs,
                                    0,
                                )
                                .and_then(|v| v.as_int())
                                    && n >= 0 {
                                        return Some(n as usize);
                                    }
                    // Array element indexing: if `arr` is an array of constrained 1D vectors (e.g.
                    // `array of std_logic_vector(7 downto 0)`), `arr(i)` has the element's vector length!
                    if let Some(obj_ty) = scopes.lookup_object(sym) {
                        let eff_ty = match self.types.get(self.types.base_of(obj_ty)) {
                            TypeKind::Access { target } => *target,
                            _ => obj_ty,
                        };
                        if let Some(elem_ty) = self.types.array_elem(eff_ty) {
                            return self.types.static_1d_array_len(elem_ty);
                        }
                    }
                }
                None
            }
            Expr::Qualified { expr, .. } => {
                self.static_expr_vec_len(hir, *expr, scopes, cenv, generic_dep_objs, depth + 1)
            }
            _ => None,
        }
    }

    fn is_scalar_logic_or_char(&self, hir: &FileHir, expr: ExprId, scopes: &ScopeStack) -> bool {
        let is_scalar_el = |ty: TypeId| {
            let b = self.types.base_of(ty);
            b == self.types.base_of(self.builtins.std_ulogic)
                || b == self.types.base_of(self.builtins.bit)
                || b == self.types.base_of(self.builtins.character)
        };
        match &hir.expr(expr).kind {
            Expr::CharLit(_) => true,
            Expr::Name(sym) => scopes.lookup_object(*sym).is_some_and(is_scalar_el),
            Expr::IndexedOrCall { prefix, .. } => {
                if let Expr::Name(sym) = hir.expr(*prefix).kind {
                    scopes
                        .lookup_object(sym)
                        .and_then(|t| self.types.array_elem(t))
                        .is_some_and(is_scalar_el)
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_case_choices(
        &mut self,
        hir: &FileHir,
        sel_ty: TypeId,
        alts: &[(Vec<Choice>, Vec<SeqStmt>)],
        matching: bool,
        span: Span,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) {
        if sel_ty == self.builtins.error {
            return;
        }
        let mut has_others = false;
        let mut seen_keys: HashSet<String> = HashSet::new();
        let mut covered_enums: HashSet<Symbol> = HashSet::new();
        let mut covered_chars: HashSet<char> = HashSet::new();
        let empty_funcs = HashMap::new();

        for (alt_idx, (choices, _)) in alts.iter().enumerate() {
            for ch in choices {
                match ch {
                    Choice::Others => {
                        if has_others {
                            self.diags.error(
                                "E_CASE_DUPLICATE",
                                span,
                                "duplicate `others` choice in `case` statement".to_owned(),
                            );
                        }
                        if alt_idx + 1 != alts.len() || choices.len() > 1 {
                            self.diags.error(
                                "E_CASE_OTHERS_NOT_LAST",
                                span,
                                "`others` choice must appear alone in the last `case` alternative"
                                    .to_owned(),
                            );
                        }
                        has_others = true;
                    }
                    Choice::Expr(e) => {
                        let key = match &hir.expr(*e).kind {
                            Expr::Name(sym) => {
                                covered_enums.insert(*sym);
                                if let Some(val) = cenv.get(*sym).and_then(|v| v.as_int()) {
                                    Some(format!("I:{val}"))
                                } else {
                                    Some(format!("N:{}", self.interner.resolve(*sym)))
                                }
                            }
                            Expr::CharLit(c) => {
                                covered_chars.insert(*c);
                                Some(format!("C:{c}"))
                            }
                            Expr::StringLit(s) => Some(format!("S:{}", s.to_ascii_uppercase())),
                            Expr::BitStringLit(s) => Some(format!("B:{}", s.to_ascii_uppercase())),
                            _ => eval_const_expr(
                                hir,
                                *e,
                                cenv,
                                &self.types,
                                &self.interner,
                                &empty_funcs,
                                0,
                            )
                            .and_then(|v| v.as_int())
                            .map(|n| format!("I:{n}")),
                        };
                        if let Some(k) = key
                            && !seen_keys.insert(k) {
                                self.diags.error(
                                    "E_CASE_DUPLICATE",
                                    hir.expr(*e).span,
                                    "duplicate choice in `case` statement".to_owned(),
                                );
                            }
                    }
                    Choice::Range(RangeHir::Bounds { lhs, dir, rhs, .. }) => {
                        let lv = eval_const_expr(
                            hir,
                            *lhs,
                            cenv,
                            &self.types,
                            &self.interner,
                            &empty_funcs,
                            0,
                        )
                        .and_then(|v| v.as_int());
                        let rv = eval_const_expr(
                            hir,
                            *rhs,
                            cenv,
                            &self.types,
                            &self.interner,
                            &empty_funcs,
                            0,
                        )
                        .and_then(|v| v.as_int());
                        if let (Some(l), Some(r)) = (lv, rv) {
                            let (lo, hi) = match dir {
                                Dir::To => (l, r),
                                Dir::Downto => (r, l),
                            };
                            let diff = (hi as i128) - (lo as i128);
                            if (0..=1024).contains(&diff) {
                                for step in 0..=(diff as i64) {
                                    let n = lo + step;
                                    if !seen_keys.insert(format!("I:{n}")) {
                                        self.diags.error(
                                            "E_CASE_DUPLICATE",
                                            span,
                                            format!("overlapping choice value `{n}` in `case` statement"),
                                        );
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    Choice::Range(_) => {}
                }
            }
        }

        if has_others {
            return;
        }
        // Check exhaustiveness when `others` is absent.
        let base = self.types.base_of(sel_ty);
        match self.types.get(base) {
            TypeKind::Enum { lits, .. } => {
                // Only check exhaustiveness when no range choice was used on the enum.
                let has_range = alts
                    .iter()
                    .any(|(cs, _)| cs.iter().any(|c| matches!(c, Choice::Range(_))));
                if !has_range {
                    let all_covered = lits.iter().all(|lit| match lit {
                        EnumLit::Ident { sym, .. } => covered_enums.contains(sym),
                        EnumLit::Char(c) => covered_chars.contains(c),
                    });
                    if !all_covered {
                        self.diags.error(
                            "E_CASE_NON_EXHAUSTIVE",
                            span,
                            "non-exhaustive `case` statement over enumeration type (missing choices or `when others =>`)"
                                .to_owned(),
                        );
                    }
                }
            }
            TypeKind::Array { elem, .. } => {
                // `std_logic_vector` / `unsigned` / `signed` have 9^N states (`U`,`X`,`0`,`1`,`Z`,`W`,`L`,`H`,`-`),
                // so a non-matching `case` over a `std_ulogic`-element vector without `when others` is always incomplete!
                if !matching && self.types.base_of(*elem) == self.types.base_of(self.builtins.std_ulogic) {
                    self.diags.error(
                        "E_CASE_NON_EXHAUSTIVE",
                        span,
                        "non-exhaustive `case` over std_ulogic vector (missing `when others =>` for metalogical values)"
                            .to_owned(),
                    );
                }
            }
            TypeKind::Integer { lo, hi } => {
                let (rlo, rhi) = match self.types.get(sel_ty) {
                    TypeKind::Subtype {
                        range: Some((l, dir, r)),
                        ..
                    } => match dir {
                        Dir::To => (*l, *r),
                        Dir::Downto => (*r, *l),
                    },
                    _ => (*lo, *hi),
                };
                let diff = (rhi as i128) - (rlo as i128);
                if diff > 1024
                    || (diff >= 0 && !(rlo..=rhi).all(|n| seen_keys.contains(&format!("I:{n}"))))
                {
                    let _ = scopes;
                    self.diags.error(
                        "E_CASE_NON_EXHAUSTIVE",
                        span,
                        "non-exhaustive `case` statement over integer type (missing choices or `when others =>`)"
                            .to_owned(),
                    );
                }
            }
            _ => {}
        }
    }

    fn check_type_def_legality(
        &mut self,
        hir: &FileHir,
        def: Option<&TypeDef>,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        span: Span,
    ) {
        match def {
            Some(TypeDef::Enum(lits)) => {
                if lits.is_empty() {
                    self.diags.error(
                        "E_EMPTY_ENUM",
                        span,
                        "an enumeration type must declare at least one literal".to_owned(),
                    );
                    return;
                }
                let mut seen_idents = HashSet::new();
                let mut seen_chars = HashSet::new();
                for lit in lits {
                    let dup = match lit {
                        EnumLit::Ident { sym, .. } => !seen_idents.insert(*sym),
                        EnumLit::Char(c) => !seen_chars.insert(*c),
                    };
                    if dup {
                        self.diags.error(
                            "E_DUPLICATE_ENUM",
                            span,
                            "duplicate literal in enumeration type definition".to_owned(),
                        );
                        break;
                    }
                }
            }
            Some(TypeDef::Range(range)) => {
                self.check_scalar_type_range(hir, range, scopes, cenv, span, false);
            }
            Some(TypeDef::Physical {
                range,
                base_unit,
                units,
            }) => {
                self.check_scalar_type_range(hir, range, scopes, cenv, span, true);
                self.check_physical_units(hir, *base_unit, units, range, cenv, span);
            }
            Some(TypeDef::Array { indices, elem }) => {
                self.check_array_type_def(hir, indices, elem, scopes, cenv, span);
            }
            Some(TypeDef::Record(fields)) => {
                self.check_record_type_def(fields, scopes, span);
            }
            _ => {}
        }
    }

    fn is_file_type(&self, t: TypeId) -> bool {
        matches!(self.types.get(self.types.base_of(t)), TypeKind::File { .. })
    }

    fn access_target(&self, t: TypeId) -> Option<TypeId> {
        match self.types.get(self.types.base_of(t)) {
            TypeKind::Access { target } => Some(*target),
            _ => None,
        }
    }

    fn array_ndim(&self, mut t: TypeId) -> Option<usize> {
        for _ in 0..32 {
            match self.types.get(t) {
                TypeKind::Access { target } => t = *target,
                TypeKind::Subtype { base, index_bounds, .. } => {
                    if !index_bounds.is_empty() {
                        return Some(index_bounds.len());
                    }
                    t = *base;
                }
                TypeKind::Array { dims, .. } => return Some(dims.len()),
                _ => return None,
            }
        }
        None
    }

    fn subtype_is_unconstrained_array(&self, ind: &SubtypeInd, scopes: &ScopeStack) -> bool {
        if !ind.index_constraints.is_empty() {
            return false;
        }
        let t = self.lookup_type_mark(&ind.type_mark, scopes);
        self.types.is_unconstrained_array(t)
    }

    fn check_array_type_def(
        &mut self,
        hir: &FileHir,
        indices: &[RangeHir],
        elem: &SubtypeInd,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        span: Span,
    ) {
        let et = self.lookup_type_mark(&elem.type_mark, scopes);
        if self.is_file_type(et) {
            self.diags.error(
                "E_FILE_ELEMENT",
                span,
                "a file type cannot be the element type of an array".to_owned(),
            );
        }
        let mut any_uncon = false;
        let mut any_con = false;
        for idx in indices {
            match idx {
                RangeHir::Unconstrained { .. } => any_uncon = true,
                _ => any_con = true,
            }
            self.check_array_index_spec(hir, idx, scopes, cenv, span);
        }
        if any_uncon && any_con {
            self.diags.error(
                "E_INDEX_MIXED",
                span,
                "constrained and unconstrained index ranges cannot be mixed in one array type".to_owned(),
            );
        }
    }

    fn check_array_index_spec(
        &mut self,
        hir: &FileHir,
        idx: &RangeHir,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        span: Span,
    ) {
        match idx {
            RangeHir::Unconstrained { type_mark, .. } => {
                let t = self.lookup_type_mark(type_mark, scopes);
                if t != self.builtins.error && !self.types.is_discrete(t) {
                    self.diags.error(
                        "E_INDEX_BOUND",
                        span,
                        "an array index type mark must denote a discrete type".to_owned(),
                    );
                }
            }
            RangeHir::Bounds { lhs, rhs, .. } => {
                self.resolve_expr_in(hir, scopes, *lhs, ExpectedType::Discrete);
                self.resolve_expr_in(hir, scopes, *rhs, ExpectedType::Discrete);
                if !self.same_discrete_index_bounds(hir, *lhs, *rhs, scopes, cenv) {
                    self.diags.error(
                        "E_INDEX_BOUND",
                        span,
                        "the bounds of an array index range must be of the same discrete type"
                            .to_owned(),
                    );
                }
            }
            RangeHir::Attr { expr, .. } => {
                if !self.attr_is_discrete_index(hir, *expr, scopes) {
                    self.diags.error(
                        "E_INDEX_BOUND",
                        span,
                        "an array index must be a discrete range or a discrete subtype indication"
                            .to_owned(),
                    );
                }
            }
        }
    }

    fn attr_is_discrete_index(&self, hir: &FileHir, expr: ExprId, scopes: &ScopeStack) -> bool {
        match &hir.expr(expr).kind {
            Expr::Name(sym) => scopes
                .lookup_type(*sym)
                .is_some_and(|t| self.types.is_discrete(t)),
            Expr::Attr { prefix, attr, .. } => {
                let an = self.interner.resolve(*attr);
                if !matches!(
                    an,
                    "range" | "reverse_range" | "low" | "high" | "left" | "right"
                ) {
                    return false;
                }
                match &hir.expr(*prefix).kind {
                    Expr::Name(sym) => scopes
                        .lookup_type(*sym)
                        .is_some_and(|t| self.types.is_discrete(t))
                        || scopes
                            .lookup_object(*sym)
                            .is_some_and(|t| self.types.is_discrete(t) || self.types.is_array(t)),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    fn same_discrete_index_bounds(
        &self,
        hir: &FileHir,
        lhs: ExprId,
        rhs: ExprId,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) -> bool {
        let l = self.index_bound_class(hir, lhs, scopes, cenv);
        let r = self.index_bound_class(hir, rhs, scopes, cenv);
        match (l, r) {
            (IndexBoundClass::Unknown, _) | (_, IndexBoundClass::Unknown) => true,
            (IndexBoundClass::Integer, IndexBoundClass::Integer) => true,
            (IndexBoundClass::Char, IndexBoundClass::Char) => true,
            (IndexBoundClass::Enums(a), IndexBoundClass::Enums(b)) => {
                let common: Vec<_> = a.into_iter().filter(|t| b.contains(t)).collect();
                // Identifier enum literals that belong to more than one common type are ambiguous
                // (VESTS tc354/tc356). Character literals are handled by `Char`.
                common.len() == 1
            }
            _ => false,
        }
    }

    fn index_bound_class(
        &self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) -> IndexBoundClass {
        match &hir.expr(expr).kind {
            Expr::IntLit(_) => IndexBoundClass::Integer,
            Expr::RealLit(_) => IndexBoundClass::Other,
            Expr::CharLit(_) => IndexBoundClass::Char,
            Expr::StringLit(_) | Expr::BitStringLit(_) | Expr::PhysicalLit { .. } | Expr::Null => {
                IndexBoundClass::Other
            }
            Expr::Paren(inner) => self.index_bound_class(hir, *inner, scopes, cenv),
            Expr::Unary { rhs, .. } => self.index_bound_class(hir, *rhs, scopes, cenv),
            Expr::Qualified { type_mark, .. } => {
                let t = self.types.base_of(self.lookup_type_mark(type_mark, scopes));
                self.class_of_type(t)
            }
            Expr::Binary { op, lhs, rhs, .. } => {
                use BinaryOp::*;
                match op {
                    Add | Sub | Mul | Div | Mod | Rem | Pow => {
                        let l = self.index_bound_class(hir, *lhs, scopes, cenv);
                        let r = self.index_bound_class(hir, *rhs, scopes, cenv);
                        match (l, r) {
                            (IndexBoundClass::Integer, IndexBoundClass::Integer) => {
                                IndexBoundClass::Integer
                            }
                            (IndexBoundClass::Unknown, x) | (x, IndexBoundClass::Unknown) => x,
                            _ => IndexBoundClass::Other,
                        }
                    }
                    _ => IndexBoundClass::Other,
                }
            }
            Expr::Name(sym) => {
                let text = self.interner.resolve(*sym);
                if text == "true" || text == "false" {
                    return IndexBoundClass::Enums(vec![self.builtins.boolean]);
                }
                if let Some(ty) = scopes.lookup_object(*sym) {
                    return self.class_of_type(self.types.base_of(ty));
                }
                if let Some(v) = cenv.get(*sym) {
                    return class_of_index_const(v);
                }
                if scopes.lookup_type(*sym).is_some() {
                    // A type mark used as a bound (e.g. `positive to 7`) is not a value.
                    return IndexBoundClass::Other;
                }
                let enums = scopes.lookup_enum_lits(*sym);
                if !enums.is_empty() {
                    return IndexBoundClass::Enums(enums);
                }
                IndexBoundClass::Unknown
            }
            Expr::Attr { prefix, attr, .. } => {
                let an = self.interner.resolve(*attr);
                // 'length and 'pos always yield an integer; do not use the prefix object type
                // (an array signal's type is not discrete — VESTS ashenden ch_18_fg_18_01/03).
                if matches!(an, "length" | "pos") {
                    return IndexBoundClass::Integer;
                }
                if let Expr::Name(sym) = hir.expr(*prefix).kind
                    && let Some(t) = scopes
                        .lookup_object(sym)
                        .or_else(|| scopes.lookup_type(sym))
                {
                    let b = self.types.base_of(t);
                    if self.types.is_array(b)
                        && matches!(an, "left" | "right" | "low" | "high")
                    {
                        return IndexBoundClass::Integer;
                    }
                    if matches!(
                        an,
                        "left" | "right" | "low" | "high" | "succ" | "pred" | "val"
                            | "leftof" | "rightof"
                    ) {
                        return self.class_of_type(b);
                    }
                }
                let empty: HashMap<Symbol, Vec<ConstFuncRef<'_>>> = HashMap::new();
                match eval_const_expr(hir, expr, cenv, &self.types, &self.interner, &empty, 0) {
                    Some(v) => class_of_index_const(&v),
                    None => IndexBoundClass::Unknown,
                }
            }
            _ => IndexBoundClass::Unknown,
        }
    }

    fn class_of_type(&self, t: TypeId) -> IndexBoundClass {
        if t == self.builtins.error {
            IndexBoundClass::Unknown
        } else if self.types.is_integer(t) {
            IndexBoundClass::Integer
        } else if self.types.is_real(t) {
            IndexBoundClass::Other
        } else if matches!(self.types.get(t), TypeKind::Enum { .. }) {
            if t == self.types.base_of(self.builtins.character) {
                IndexBoundClass::Char
            } else {
                IndexBoundClass::Enums(vec![t])
            }
        } else {
            IndexBoundClass::Other
        }
    }

    fn check_record_type_def(
        &mut self,
        fields: &[RecordFieldHir],
        scopes: &ScopeStack,
        span: Span,
    ) {
        if fields.is_empty() || fields.iter().all(|f| f.names.is_empty()) {
            self.diags.error(
                "E_EMPTY_RECORD",
                span,
                "a record type must declare at least one element".to_owned(),
            );
            return;
        }
        let mut seen = HashSet::new();
        for f in fields {
            let t = self.lookup_type_mark(&f.subtype.type_mark, scopes);
            if self.is_file_type(t) {
                self.diags.error(
                    "E_FILE_ELEMENT",
                    span,
                    "a file type cannot be an element of a record".to_owned(),
                );
            }
            for &n in &f.names {
                if !seen.insert(n) {
                    self.diags.error(
                        "E_DUPLICATE_FIELD",
                        span,
                        format!(
                            "duplicate element name `{}` in record type",
                            self.interner.display(n)
                        ),
                    );
                }
            }
        }
    }

    fn constrained_from_type_mark_range(
        &self,
        hir: &FileHir,
        range: &RangeHir,
        scopes: &ScopeStack,
    ) -> Option<ArrayBound> {
        let RangeHir::Attr { expr, .. } = range else {
            return None;
        };
        let Expr::Name(sym) = hir.expr(*expr).kind else {
            return None;
        };
        let t = scopes.lookup_type(sym)?;
        if let TypeKind::Subtype {
            range: Some((lo, dir, hi)),
            ..
        } = self.types.get(t)
        {
            return Some(ArrayBound::Constrained {
                left: *lo,
                dir: *dir,
                right: *hi,
            });
        }
        match self.types.get(self.types.base_of(t)) {
            TypeKind::Enum { lits, .. } if !lits.is_empty() => Some(ArrayBound::Constrained {
                left: 0,
                dir: Dir::To,
                right: (lits.len() - 1) as i64,
            }),
            TypeKind::Integer { .. } => {
                let (lo, hi) = self.types.scalar_range(t)?;
                Some(ArrayBound::Constrained {
                    left: lo,
                    dir: Dir::To,
                    right: hi,
                })
            }
            _ => None,
        }
    }

    fn enum_lit_pos(&self, hir: &FileHir, expr: ExprId, scopes: &ScopeStack) -> Option<i64> {
        let Expr::Name(sym) = hir.expr(expr).kind else {
            return None;
        };
        if scopes.lookup_object(sym).is_some() {
            return None;
        }
        let tys = scopes.lookup_enum_lits(sym);
        let t = if tys.len() == 1 {
            tys[0]
        } else {
            return None;
        };
        let TypeKind::Enum { lits, .. } = self.types.get(t) else {
            return None;
        };
        lits.iter().position(|lit| match lit {
            EnumLit::Ident { sym: s, .. } => *s == sym,
            _ => false,
        }).map(|i| i as i64)
    }

    fn static_bound_int(
        &self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
    ) -> Option<i64> {
        if let Some(v) = eval_const_expr(hir, expr, cenv, &self.types, &self.interner, funcs, 0) {
            return v.as_int();
        }
        self.enum_lit_pos(hir, expr, scopes)
    }

    fn eval_index_constraint_bound(
        &self,
        hir: &FileHir,
        range: &RangeHir,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
        index_ty: Option<TypeId>,
    ) -> ArrayBound {
        let fallback = index_ty.unwrap_or_else(|| self.range_index_type(hir, range, scopes, cenv));
        let b = eval_array_bound(hir, range, cenv, &self.types, &self.interner, funcs, fallback);
        if matches!(b, ArrayBound::Dynamic(_)) {
            if let Some(c) = self.constrained_from_type_mark_range(hir, range, scopes) {
                return c;
            }
            if let RangeHir::Bounds { lhs, dir, rhs, .. } = range
                && let (Some(l), Some(r)) = (
                    self.enum_lit_pos(hir, *lhs, scopes),
                    self.enum_lit_pos(hir, *rhs, scopes),
                )
            {
                return ArrayBound::Constrained {
                    left: l,
                    dir: *dir,
                    right: r,
                };
            }
        }
        b
    }

    fn range_index_type(
        &self,
        hir: &FileHir,
        range: &RangeHir,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) -> TypeId {
        match range {
            RangeHir::Unconstrained { type_mark, .. } => self.lookup_type_mark(type_mark, scopes),
            RangeHir::Attr { expr, .. } => {
                if let Expr::Name(sym) = hir.expr(*expr).kind
                    && let Some(t) = scopes.lookup_type(sym)
                {
                    return t;
                }
                if let Expr::Attr { prefix, attr, .. } = hir.expr(*expr).kind
                    && matches!(self.interner.resolve(attr), "range" | "reverse_range")
                    && let Some(pty) = self.infer_alias_target_type(hir, prefix, scopes)
                    && let Some(it) = self.types.array_index_type(pty)
                {
                    return it;
                }
                self.builtins.natural
            }
            RangeHir::Bounds { lhs, .. } => self
                .expr_discrete_type(hir, *lhs, scopes, cenv)
                .unwrap_or(self.builtins.natural),
        }
    }

    fn expr_discrete_type(
        &self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) -> Option<TypeId> {
        match &hir.expr(expr).kind {
            Expr::IntLit(_) => Some(self.builtins.universal_int),
            Expr::RealLit(_) => Some(self.builtins.universal_real),
            Expr::CharLit(_) => Some(self.types.base_of(self.builtins.character)),
            Expr::Paren(inner) => self.expr_discrete_type(hir, *inner, scopes, cenv),
            Expr::Unary { rhs, .. } => self.expr_discrete_type(hir, *rhs, scopes, cenv),
            Expr::Qualified { type_mark, .. } => {
                let t = self.lookup_type_mark(type_mark, scopes);
                (t != self.builtins.error).then_some(self.types.base_of(t))
            }
            Expr::Binary { op, lhs, rhs } => {
                use BinaryOp::*;
                if matches!(op, Add | Sub | Mul | Div | Mod | Rem | Pow) {
                    let l = self.expr_discrete_type(hir, *lhs, scopes, cenv);
                    let r = self.expr_discrete_type(hir, *rhs, scopes, cenv);
                    match (l, r) {
                        (Some(a), Some(b))
                            if self.types.is_integer(a) && self.types.is_integer(b) =>
                        {
                            Some(self.builtins.universal_int)
                        }
                        _ => None,
                    }
                } else {
                    None
                }
            }
            Expr::Name(sym) => {
                let text = self.interner.resolve(*sym);
                if text == "true" || text == "false" {
                    return Some(self.types.base_of(self.builtins.boolean));
                }
                if let Some(ty) = scopes.lookup_object(*sym) {
                    return Some(self.types.base_of(ty));
                }
                if let Some(v) = cenv.get(*sym) {
                    return match class_of_index_const(v) {
                        IndexBoundClass::Integer => Some(self.builtins.universal_int),
                        IndexBoundClass::Char => Some(self.types.base_of(self.builtins.character)),
                        IndexBoundClass::Enums(ts) if ts.len() == 1 => Some(ts[0]),
                        _ => None,
                    };
                }
                let enums = scopes.lookup_enum_lits(*sym);
                if enums.len() == 1 {
                    return Some(enums[0]);
                }
                None
            }
            Expr::Attr { prefix, attr, .. } => {
                let an = self.interner.resolve(*attr);
                if matches!(an, "length" | "pos") {
                    return Some(self.builtins.universal_int);
                }
                if let Expr::Name(sym) = hir.expr(*prefix).kind
                    && let Some(t) = scopes
                        .lookup_object(sym)
                        .or_else(|| scopes.lookup_type(sym))
                {
                    let b = self.types.base_of(t);
                    if self.types.is_array(b)
                        && matches!(an, "left" | "right" | "low" | "high")
                    {
                        return self.types.array_index_type(t).or(Some(self.builtins.universal_int));
                    }
                    if matches!(
                        an,
                        "left" | "right" | "low" | "high" | "succ" | "pred" | "val"
                            | "leftof" | "rightof"
                    ) {
                        return Some(b);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn char_lit_compatible_with(&self, ch: char, expected: TypeId) -> bool {
        let exp = self.types.base_of(expected);
        if exp == self.types.base_of(self.builtins.character) {
            return true;
        }
        matches!(
            self.types.get(exp),
            TypeKind::Enum { lits, .. } if lits.iter().any(|l| matches!(l, EnumLit::Char(c) if *c == ch))
        )
    }

    fn bound_compatible_with_index(
        &self,
        hir: &FileHir,
        expr: ExprId,
        index_ty: TypeId,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) -> bool {
        if index_ty == self.builtins.error {
            return true;
        }
        if let Expr::CharLit(ch) = hir.expr(expr).kind {
            return self.char_lit_compatible_with(ch, index_ty);
        }
        if let Expr::Name(sym) = hir.expr(expr).kind {
            let enums = scopes.lookup_enum_lits(sym);
            if !enums.is_empty() && scopes.lookup_object(sym).is_none() {
                return enums.iter().any(|&t| self.types.is_assignable(t, index_ty));
            }
        }
        if let Some(t) = self.expr_discrete_type(hir, expr, scopes, cenv) {
            return self.types.is_assignable(t, index_ty);
        }
        // Be conservative for unresolved / non-static bounds.
        true
    }

    fn bounds_are_same_type(
        &self,
        hir: &FileHir,
        lhs: ExprId,
        rhs: ExprId,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) -> bool {
        match (
            self.expr_discrete_type(hir, lhs, scopes, cenv),
            self.expr_discrete_type(hir, rhs, scopes, cenv),
        ) {
            (Some(a), Some(b)) => {
                self.types.is_assignable(a, b) || self.types.is_assignable(b, a)
            }
            _ => self.same_discrete_index_bounds(hir, lhs, rhs, scopes, cenv),
        }
    }

    fn discrete_range_matches_index_dim(
        &self,
        hir: &FileHir,
        range: &RangeHir,
        array_ty: TypeId,
        index_ty: Option<TypeId>,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) -> bool {
        let index_ty = index_ty.or_else(|| self.types.array_index_type(array_ty));
        match range {
            RangeHir::Bounds { lhs, rhs, .. } => {
                if !self.bounds_are_same_type(hir, *lhs, *rhs, scopes, cenv) {
                    return false;
                }
                if let Some(it) = index_ty {
                    self.bound_compatible_with_index(hir, *lhs, it, scopes, cenv)
                        && self.bound_compatible_with_index(hir, *rhs, it, scopes, cenv)
                } else {
                    true
                }
            }
            RangeHir::Attr { expr, .. } => {
                let Some(it) = index_ty else {
                    return true;
                };
                if let Expr::Name(sym) = hir.expr(*expr).kind
                    && let Some(t) = scopes.lookup_type(sym)
                {
                    return self.types.is_assignable(t, it) || self.types.is_assignable(it, t);
                }
                true
            }
            RangeHir::Unconstrained { .. } => true,
        }
    }

    fn discrete_range_matches_index(
        &self,
        hir: &FileHir,
        range: &RangeHir,
        array_ty: TypeId,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) -> bool {
        self.discrete_range_matches_index_dim(hir, range, array_ty, None, scopes, cenv)
    }

    fn expr_is_aggregate_prefix(&self, hir: &FileHir, mut expr: ExprId) -> bool {
        for _ in 0..16 {
            match &hir.expr(expr).kind {
                Expr::Aggregate(_) => return true,
                Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } => expr = *inner,
                _ => return false,
            }
        }
        false
    }

    fn expr_is_type_mark(&self, hir: &FileHir, expr: ExprId, scopes: &ScopeStack) -> bool {
        match &hir.expr(expr).kind {
            Expr::Name(sym) => {
                scopes.lookup_type(*sym).is_some() && scopes.lookup_object(*sym).is_none()
            }
            Expr::Selected { field, prefix } => {
                self.selected_prefix_has_type(hir, *prefix, *field, scopes)
            }
            Expr::Paren(inner) => self.expr_is_type_mark(hir, *inner, scopes),
            _ => false,
        }
    }

    fn is_range_or_subtype_slice(
        &self,
        hir: &FileHir,
        prefix: ExprId,
        args: &[Assoc],
        scopes: &ScopeStack,
    ) -> bool {
        if args.len() != 1 || args[0].formal.is_some() {
            return false;
        }
        let Some(arg) = args[0].actual else {
            return false;
        };
        let is_range_attr = matches!(
            hir.expr(arg).kind,
            Expr::Attr { attr, .. }
                if matches!(self.interner.resolve(attr), "range" | "reverse_range")
        );
        let is_subtype = matches!(
            hir.expr(arg).kind,
            Expr::Name(tsym)
                if scopes.lookup_object(tsym).is_none() && scopes.lookup_type(tsym).is_some()
        );
        if !is_range_attr && !is_subtype {
            return false;
        }
        // `natural(x)` is a type conversion, not a slice.
        !self.expr_is_type_mark(hir, prefix, scopes)
    }

    fn selected_prefix_has_type(
        &self,
        hir: &FileHir,
        prefix: ExprId,
        field: Symbol,
        scopes: &ScopeStack,
    ) -> bool {
        match &hir.expr(prefix).kind {
            Expr::Name(ps) => scopes
                .named_packages
                .get(ps)
                .is_some_and(|pkg| pkg.types.contains_key(&field)),
            Expr::Selected { prefix: lib_expr, field: pkg } => {
                let Expr::Name(lib_sym) = hir.expr(*lib_expr).kind else {
                    return false;
                };
                let lib = self.resolve_analysis_lib(lib_sym);
                self.packages
                    .get(&(lib, *pkg))
                    .is_some_and(|p| p.types.contains_key(&field))
            }
            _ => false,
        }
    }

    fn return_allows_selected(&self, ty: TypeId, field: Symbol) -> bool {
        let base = self.types.base_of(ty);
        if self.interner.resolve(field) == "all" {
            return matches!(self.types.get(base), TypeKind::Access { .. });
        }
        if self.types.field_type(base, field).is_some() {
            return true;
        }
        if let TypeKind::Access { target } = self.types.get(base) {
            return self.types.field_type(*target, field).is_some();
        }
        false
    }

    fn prefix_denotes_function(
        &self,
        hir: &FileHir,
        expr: ExprId,
        field: Symbol,
        scopes: &ScopeStack,
    ) -> bool {
        match &hir.expr(expr).kind {
            Expr::Paren(inner) => self.prefix_denotes_function(hir, *inner, field, scopes),
            // Parameterless `f.field` is a legal selected name when `f` returns a
            // record (or access value `.all`). It is an illegal expanded name
            // when `f` is only a function whose result has no such element (tc990).
            Expr::Name(sym) => {
                if scopes.lookup_object(*sym).is_some() {
                    return false;
                }
                let fns: Vec<_> = scopes
                    .lookup_subprogs(*sym)
                    .iter()
                    .copied()
                    .filter(|sid| self.subprogs[sid.0 as usize].kind == SubprogKind::Function)
                    .collect();
                if fns.is_empty() {
                    return false;
                }
                let allows = fns.iter().any(|sid| {
                    self.subprogs[sid.0 as usize]
                        .ret
                        .is_some_and(|ty| self.return_allows_selected(ty, field))
                });
                !allows
            }
            _ => false,
        }
    }

    fn note_type_marks_in_decls(&mut self, decls: &[Decl], scopes: &ScopeStack) {
        for d in decls {
            match d {
                Decl::Signal { subtype, span, .. }
                | Decl::Constant { subtype, span, .. }
                | Decl::Variable { subtype, span, .. }
                | Decl::File { subtype, span, .. } => {
                    self.note_expanded_type_mark(&subtype.type_mark, scopes, *span);
                }
                Decl::Subtype { ind, span, .. } => {
                    self.note_expanded_type_mark(&ind.type_mark, scopes, *span);
                }
                Decl::Alias {
                    subtype: Some(ind),
                    span,
                    ..
                } => {
                    self.note_expanded_type_mark(&ind.type_mark, scopes, *span);
                }
                Decl::AttributeDecl { type_mark, span, .. } => {
                    self.note_expanded_type_mark(type_mark, scopes, *span);
                }
                Decl::Type { def: Some(def), span, .. } => {
                    self.note_type_def_marks(def, scopes, *span);
                }
                _ => {}
            }
        }
    }

    fn note_type_def_marks(&mut self, def: &TypeDef, scopes: &ScopeStack, span: Span) {
        match def {
            TypeDef::Array { elem, .. } => {
                self.note_expanded_type_mark(&elem.type_mark, scopes, span);
            }
            TypeDef::Record(fields) => {
                for f in fields {
                    self.note_expanded_type_mark(&f.subtype.type_mark, scopes, f.span);
                }
            }
            TypeDef::Access(ind) => {
                self.note_expanded_type_mark(&ind.type_mark, scopes, span);
            }
            TypeDef::FileOf(mark) => {
                self.note_expanded_type_mark(mark, scopes, span);
            }
            _ => {}
        }
    }

    fn note_expanded_type_mark(&mut self, mark: &[Symbol], scopes: &ScopeStack, span: Span) {
        if mark.len() < 2 {
            return;
        }
        if self.lookup_type_mark(mark, scopes) == self.builtins.error {
            self.err_expanded_name(span);
        }
    }

    fn subtype_marks_conform(&self, a: &SubtypeInd, b: &SubtypeInd) -> bool {
        if a.type_mark != b.type_mark {
            return false;
        }
        let constrained = |s: &SubtypeInd| s.range.is_some() || !s.index_constraints.is_empty();
        constrained(a) == constrained(b)
    }

    fn check_deferred_constants(
        &mut self,
        lib: Symbol,
        name: Symbol,
        body_file_idx: usize,
        body_hir: &FileHir,
        body_decls: &[Decl],
    ) {
        let Some(spec_ref) = self.package_spec_for_body(lib, name, body_file_idx) else {
            return;
        };
        let sfhir = Arc::clone(&self.files[spec_ref.file_idx]);
        let UnitKind::Package(sp) = &sfhir.units[spec_ref.unit_idx].unit else {
            return;
        };
        let mut pending: Vec<(Symbol, SubtypeInd, Span)> = Vec::new();
        for d in &sp.decls {
            if let Decl::Constant {
                names,
                subtype,
                init: None,
                span,
            } = d
            {
                for &n in names {
                    pending.push((n, subtype.clone(), *span));
                }
            }
        }
        if pending.is_empty() {
            return;
        }
        let mut still: HashSet<Symbol> = pending.iter().map(|(n, _, _)| *n).collect();
        let mut completions: Vec<(Symbol, SubtypeInd, Span)> = Vec::new();
        for d in body_decls {
            let Decl::Constant {
                names,
                subtype,
                init,
                span,
            } = d
            else {
                continue;
            };
            let completes = names.iter().any(|n| still.contains(n));
            if completes && let Some(init_e) = init && expr_uses_any_sym(body_hir, *init_e, &still)
            {
                self.err_deferred_constant(*span);
            }
            if init.is_some() {
                for &n in names {
                    if still.remove(&n) {
                        completions.push((n, subtype.clone(), *span));
                    }
                }
            }
        }
        for (n, spec_sub, spec_span) in &pending {
            match completions.iter().find(|(cn, _, _)| cn == n) {
                None => self.err_deferred_constant(*spec_span),
                Some((_, body_sub, body_span)) => {
                    if !self.subtype_marks_conform(spec_sub, body_sub) {
                        self.err_deferred_constant(*body_span);
                    }
                }
            }
        }
    }

    fn check_static_signal_name(&mut self, hir: &FileHir, expr: ExprId, scopes: &ScopeStack) {
        let _ = self.static_signal_name_ok(hir, expr, scopes);
    }

    fn static_signal_name_ok(&mut self, hir: &FileHir, expr: ExprId, scopes: &ScopeStack) -> bool {
        match &hir.expr(expr).kind {
            Expr::Paren(inner) => self.static_signal_name_ok(hir, *inner, scopes),
            Expr::Name(sym) => {
                let sym = *sym;
                let span = hir.expr(expr).span;
                match scopes.lookup_object_kind(sym) {
                    Some(
                        ObjectKind::Variable
                        | ObjectKind::Constant
                        | ObjectKind::Generic
                        | ObjectKind::LoopParam
                        | ObjectKind::File,
                    ) => {
                        self.err_invalid_sensitivity(span, sym);
                        false
                    }
                    _ => true,
                }
            }
            Expr::IndexedOrCall { prefix, args } => {
                let prefix = *prefix;
                let args = args.clone();
                let mut ok = self.static_signal_name_ok(hir, prefix, scopes);
                for a in &args {
                    if let Some(actual) = a.actual
                        && !self.expr_is_locally_static(hir, actual, scopes)
                    {
                        self.err_invalid_sensitivity_expr(hir.expr(expr).span);
                        ok = false;
                    }
                }
                ok
            }
            Expr::Slice { prefix, range } => {
                let prefix = *prefix;
                let range = range.clone();
                let mut ok = self.static_signal_name_ok(hir, prefix, scopes);
                if !self.range_is_locally_static(hir, &range, scopes) {
                    self.err_invalid_sensitivity_expr(hir.expr(expr).span);
                    ok = false;
                }
                ok
            }
            _ => true,
        }
    }

    /// Conservative locally-static test. Unknown forms are treated as static.
    fn expr_is_locally_static(&self, hir: &FileHir, expr: ExprId, scopes: &ScopeStack) -> bool {
        match &hir.expr(expr).kind {
            Expr::IntLit(_)
            | Expr::RealLit(_)
            | Expr::CharLit(_)
            | Expr::StringLit(_)
            | Expr::BitStringLit(_)
            | Expr::PhysicalLit { .. }
            | Expr::Null => true,
            Expr::Paren(inner) => self.expr_is_locally_static(hir, *inner, scopes),
            Expr::Unary { rhs, .. } => self.expr_is_locally_static(hir, *rhs, scopes),
            Expr::Binary { lhs, rhs, .. } => {
                self.expr_is_locally_static(hir, *lhs, scopes)
                    && self.expr_is_locally_static(hir, *rhs, scopes)
            }
            Expr::Name(sym) => match scopes.lookup_object_kind(*sym) {
                Some(ObjectKind::Constant | ObjectKind::Generic) => true,
                Some(
                    ObjectKind::Variable
                    | ObjectKind::Signal
                    | ObjectKind::Port(_)
                    | ObjectKind::File
                    | ObjectKind::LoopParam,
                ) => false,
                _ => true,
            },
            _ => true,
        }
    }

    fn range_is_locally_static(&self, hir: &FileHir, range: &RangeHir, scopes: &ScopeStack) -> bool {
        match range {
            RangeHir::Bounds { lhs, rhs, .. } => {
                self.expr_is_locally_static(hir, *lhs, scopes)
                    && self.expr_is_locally_static(hir, *rhs, scopes)
            }
            RangeHir::Attr { .. } | RangeHir::Unconstrained { .. } => true,
        }
    }

    fn check_exit_next_label(&mut self, label: Option<Symbol>, span: Span, loops: &[Option<Symbol>]) {
        if loops.is_empty() {
            self.err_exit_next(span);
            return;
        }
        if let Some(lab) = label
            && !loops.iter().any(|l| *l == Some(lab))
        {
            self.err_exit_next(span);
        }
    }

    #[cold]
    #[inline(never)]
    fn err_empty_sensitivity(&mut self, span: Span) {
        self.diags.error(
            "E_EMPTY_SENSITIVITY",
            span,
            "a process sensitivity list must name at least one signal".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_invalid_sensitivity(&mut self, span: Span, name: Symbol) {
        self.diags.error(
            "E_INVALID_SENSITIVITY",
            span,
            format!(
                "`{}` is not a legal static signal name in a sensitivity list or wait statement",
                self.interner.display(name)
            ),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_invalid_sensitivity_expr(&mut self, span: Span) {
        self.diags.error(
            "E_INVALID_SENSITIVITY",
            span,
            "a sensitivity name must be a static signal name with locally static indices"
                .to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_wait_in_function(&mut self, span: Span) {
        self.diags.error(
            "E_WAIT_IN_FUNCTION",
            span,
            "a wait statement is not allowed in a function".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_wait_in_sensitive_process(&mut self, span: Span) {
        self.diags.error(
            "E_WAIT_IN_SENSITIVE_PROCESS",
            span,
            "a wait statement is not allowed in a process that has a sensitivity list".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_exit_next(&mut self, span: Span) {
        self.diags.error(
            "E_EXIT_NEXT",
            span,
            "exit or next must name an enclosing loop".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_loop_end_label(&mut self, span: Span) {
        self.diags.error(
            "E_LOOP_END_LABEL",
            span,
            "the end label of a loop does not match the loop label".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_process_end_label(&mut self, span: Span) {
        self.diags.error(
            "E_PROCESS_END_LABEL",
            span,
            "the end label of a process does not match the process label".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_return(&mut self, span: Span) {
        self.diags.error(
            "E_RETURN",
            span,
            "this return statement is not allowed in this context".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_expanded_name(&mut self, span: Span) {
        self.diags.error(
            "E_EXPANDED_NAME",
            span,
            "illegal expanded name".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_pkg_body_name(&mut self, span: Span) {
        self.diags.error(
            "E_PKG_BODY_NAME",
            span,
            "package body name does not match a package declaration".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_deferred_constant(&mut self, span: Span) {
        self.diags.error(
            "E_DEFERRED_CONSTANT",
            span,
            "deferred constant is missing a conforming completion or is used before it is completed"
                .to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_function_param_mode(&mut self, span: Span) {
        self.diags.error(
            "E_BAD_INTERFACE_MODE",
            span,
            "a function formal parameter must have mode `in`".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_missing_subprogram_body(&mut self, span: Span, name: Symbol) {
        self.diags.error(
            "E_MISSING_SUBPROGRAM_BODY",
            span,
            format!(
                "subprogram `{}` does not have a corresponding body in this declarative region",
                self.interner.display(name)
            ),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_indexed_prefix_aggregate(&mut self, span: Span) {
        self.diags.error(
            "E_INDEXED_PREFIX",
            span,
            "the prefix of an indexed name cannot be an aggregate".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_indexed_prefix_not_array(&mut self, span: Span) {
        self.diags.error(
            "E_INDEXED_PREFIX",
            span,
            "the prefix of an indexed name must denote an array".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_index_dims(&mut self, span: Span) {
        self.diags.error(
            "E_INDEX_DIMS",
            span,
            "the number of indices does not match the dimensionality of the array".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_selected_prefix_aggregate(&mut self, span: Span) {
        self.diags.error(
            "E_SELECTED_PREFIX",
            span,
            "the prefix of a selected name cannot be an aggregate".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_attr_prefix_aggregate(&mut self, span: Span) {
        self.diags.error(
            "E_ATTR_PREFIX",
            span,
            "the prefix of an attribute name cannot be an aggregate".to_owned(),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_formal_signal_attr(&mut self, span: Span, attr: &str) {
        self.diags.error(
            "E_FORMAL_SIGNAL_ATTR",
            span,
            format!(
                "attribute `{attr}` of a formal signal parameter cannot be read"
            ),
        );
    }

    fn subprog_has_foreign(decls: &[Decl], body_region: &[Decl], name: Symbol, interner: &SymbolInterner) -> bool {
        let is_foreign = |d: &Decl| match d {
            Decl::AttributeSpec { attr, targets, .. } => {
                targets.contains(&name) && interner.resolve(*attr) == "foreign"
            }
            _ => false,
        };
        decls.iter().any(is_foreign) || body_region.iter().any(is_foreign)
    }

    /// Prefer a package declaration in the same file as the body. `pkg_units`
    /// keeps only the last unit of a given `(lib, name)`, so a multi-file
    /// check of same-named packages (e.g. gna bug029) must not pair a body
    /// with a different file's specification.
    fn package_spec_for_body(&self, lib: Symbol, name: Symbol, body_file_idx: usize) -> Option<UnitRef> {
        let fhir = &self.files[body_file_idx];
        for (uidx, du) in fhir.units.iter().enumerate() {
            if let UnitKind::Package(p) = &du.unit {
                if p.name == name {
                    return Some(UnitRef {
                        file_idx: body_file_idx,
                        unit_idx: uidx,
                    });
                }
            }
        }
        self.pkg_units.get(&(lib, name)).copied()
    }

    fn type_mark_is_unresolved(&self, mark: &[Symbol]) -> bool {
        let Some(&last) = mark.last() else {
            return true;
        };
        // Only treat a mark as unresolved when it is empty or already bound
        // to the error type. A locally declared type will not appear in
        // `packages`, and must still participate in the missing-body check.
        for pkg in self.packages.values() {
            if let Some(&ty) = pkg.types.get(&last) {
                if ty == self.builtins.error {
                    return true;
                }
            }
        }
        false
    }

    fn profile_is_unresolved(&self, params: &[InterfaceDecl], ret: &Option<Vec<Symbol>>) -> bool {
        if let Some(r) = ret {
            if self.type_mark_is_unresolved(r) {
                return true;
            }
        }
        params
            .iter()
            .any(|p| self.type_mark_is_unresolved(&p.subtype.type_mark))
    }

    fn type_marks_lenient_eq(a: &[Symbol], b: &[Symbol]) -> bool {
        match (a.last(), b.last()) {
            (None, _) | (_, None) => true,
            (Some(x), Some(y)) => x == y,
        }
    }

    fn formal_class_compatible(a: ObjectClass, b: ObjectClass) -> bool {
        a == b || a == ObjectClass::Default || b == ObjectClass::Default
    }

    fn formal_profile(params: &[InterfaceDecl]) -> Vec<(Symbol, ObjectClass, Vec<Symbol>)> {
        let mut out = Vec::new();
        for p in params {
            for &n in &p.names {
                out.push((n, p.class, p.subtype.type_mark.clone()));
            }
        }
        out
    }

    fn subprog_specs_match(
        &self,
        kind: SubprogKind,
        name: Symbol,
        params: &[InterfaceDecl],
        ret: &Option<Vec<Symbol>>,
        body: &Decl,
    ) -> bool {
        let Decl::Subprogram {
            kind: bk,
            name: bn,
            params: bp,
            ret: br,
            body: Some(_),
            ..
        } = body
        else {
            return false;
        };
        if *bk != kind || *bn != name {
            return false;
        }
        match (ret.as_ref(), br.as_ref()) {
            (None, None) => {}
            (Some(a), Some(b)) => {
                if !Self::type_marks_lenient_eq(a, b) {
                    return false;
                }
            }
            _ => return false,
        }
        let fa = Self::formal_profile(params);
        let fb = Self::formal_profile(bp);
        if fa.len() != fb.len() {
            return false;
        }
        for ((an, ac, at), (bn, bc, bt)) in fa.iter().zip(fb.iter()) {
            if *an != *bn {
                return false;
            }
            if !Self::formal_class_compatible(*ac, *bc) {
                return false;
            }
            if !Self::type_marks_lenient_eq(at, bt) {
                return false;
            }
        }
        true
    }

    fn check_subprogram_body_presence(&mut self, decls: &[Decl], body_region: &[Decl]) {
        for d in decls {
            let Decl::Subprogram {
                kind,
                name,
                params,
                ret,
                body: None,
                span,
                ..
            } = d
            else {
                continue;
            };
            if Self::subprog_has_foreign(decls, body_region, *name, &self.interner) {
                continue;
            }
            // Cannot reliably decide body presence when a type mark failed to
            // resolve (or is an error type). Stay quiet rather than false-positive.
            if self.profile_is_unresolved(params, ret) {
                continue;
            }
            let has_body = body_region.iter().any(|b| {
                self.subprog_specs_match(*kind, *name, params, ret, b)
            });
            if has_body {
                continue;
            }
            let same_name_unresolved = body_region.iter().any(|b| match b {
                Decl::Subprogram {
                    name: bn,
                    params: bp,
                    ret: br,
                    body: Some(_),
                    ..
                } if *bn == *name => self.profile_is_unresolved(bp, br),
                _ => false,
            });
            if same_name_unresolved {
                continue;
            }
            self.err_missing_subprogram_body(*span, *name);
        }
    }

    fn prefix_subprog_ids(
        &self,
        hir: &FileHir,
        prefix: ExprId,
        scopes: &ScopeStack,
    ) -> Vec<SubprogId> {
        match &hir.expr(prefix).kind {
            Expr::Name(s) => scopes.lookup_subprogs(*s),
            Expr::Paren(inner) => self.prefix_subprog_ids(hir, *inner, scopes),
            Expr::Selected { prefix: p, field } => match &hir.expr(*p).kind {
                // A selected prefix contributes subprograms only when it names
                // a package that declares them. Do not ignore a bad prefix and
                // reuse the suffix in the current scope.
                Expr::Name(ps) => scopes.lookup_package_subprogs(*ps, *field),
                Expr::Selected { prefix: lib_expr, field: pkg } => {
                    let ids = scopes.lookup_package_subprogs(*pkg, *field);
                    if !ids.is_empty() {
                        ids
                    } else if let Expr::Name(lib_sym) = hir.expr(*lib_expr).kind {
                        self.packages
                            .get(&(self.resolve_analysis_lib(lib_sym), *pkg))
                            .and_then(|ps| ps.subprogs.get(field).cloned())
                            .unwrap_or_default()
                    } else {
                        Vec::new()
                    }
                }
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    fn prefix_function_arity_matches(
        &self,
        hir: &FileHir,
        prefix: ExprId,
        nargs: usize,
        scopes: &ScopeStack,
    ) -> bool {
        self.prefix_subprog_ids(hir, prefix, scopes)
            .iter()
            .any(|sid| {
                let sig = &self.subprogs[sid.0 as usize];
                sig.kind == SubprogKind::Function && sig.params.len() == nargs
            })
    }

    fn expr_root_object_sym(&self, hir: &FileHir, mut expr: ExprId) -> Option<Symbol> {
        for _ in 0..16 {
            match &hir.expr(expr).kind {
                Expr::Name(sym) => return Some(*sym),
                Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } => expr = *inner,
                Expr::Selected { prefix, .. }
                | Expr::IndexedOrCall { prefix, .. }
                | Expr::Slice { prefix, .. }
                | Expr::Attr { prefix, .. } => expr = *prefix,
                _ => return None,
            }
        }
        None
    }

    fn check_indexed_name(
        &mut self,
        hir: &FileHir,
        prefix: ExprId,
        args: &[Assoc],
        span: Span,
        scopes: &ScopeStack,
    ) {
        if self.is_range_or_subtype_slice(hir, prefix, args, scopes) {
            return;
        }
        if self.expr_is_aggregate_prefix(hir, prefix) {
            self.err_indexed_prefix_aggregate(span);
            return;
        }
        if self.expr_is_type_mark(hir, prefix, scopes) {
            return;
        }
        let prefix_is_object_name = match &hir.expr(prefix).kind {
            Expr::Name(sym) => scopes.lookup_object(*sym).is_some(),
            Expr::Paren(inner) => match &hir.expr(*inner).kind {
                Expr::Name(sym) => scopes.lookup_object(*sym).is_some(),
                _ => false,
            },
            _ => false,
        };
        if !prefix_is_object_name {
            let sids = self.prefix_subprog_ids(hir, prefix, scopes);
            if sids.iter().any(|sid| {
                self.subprogs[sid.0 as usize].kind == SubprogKind::Function
            }) {
                return;
            }
        }
        if self.prefix_function_arity_matches(hir, prefix, args.len(), scopes) {
            return;
        }
        let Some(pty) = self.infer_alias_target_type(hir, prefix, scopes) else {
            return;
        };
        let pty = self.access_target(pty).unwrap_or(pty);
        if let Some(n) = self.array_ndim(pty) {
            if n != args.len() {
                self.err_index_dims(span);
            }
        } else if pty != self.builtins.error {
            self.err_indexed_prefix_not_array(span);
        }
    }

    fn check_selected_name_prefix(
        &mut self,
        hir: &FileHir,
        prefix: ExprId,
        field: Symbol,
        span: Span,
        scopes: &ScopeStack,
    ) {
        if self.expr_is_aggregate_prefix(hir, prefix) {
            self.err_selected_prefix_aggregate(span);
        }
        if self.strict_sema && self.prefix_denotes_function(hir, prefix, field, scopes) {
            self.err_expanded_name(span);
        }
    }

    fn check_attr_name_prefix(
        &mut self,
        hir: &FileHir,
        prefix: ExprId,
        attr: Symbol,
        span: Span,
        scopes: &ScopeStack,
    ) {
        if self.expr_is_aggregate_prefix(hir, prefix) {
            self.err_attr_prefix_aggregate(span);
        }
        let aname = self.interner.resolve(attr);
        if !matches!(aname, "delayed" | "stable" | "quiet" | "transaction") {
            return;
        }
        if let Some(sym) = self.expr_root_object_sym(hir, prefix) {
            if scopes.lookup_signal_param(sym) {
                let aname = aname.to_owned();
                self.err_formal_signal_attr(span, &aname);
            }
        }
    }

    fn check_slice_prefix(
        &mut self,
        hir: &FileHir,
        prefix: ExprId,
        span: Span,
        scopes: &ScopeStack,
    ) {
        if self.expr_is_aggregate_prefix(hir, prefix) {
            self.diags.error(
                "E_SLICE_PREFIX",
                span,
                "the prefix of a slice name cannot be an aggregate".to_owned(),
            );
            return;
        }
        let Some(pty) = self.infer_alias_target_type(hir, prefix, scopes) else {
            return;
        };
        let pty = self.access_target(pty).unwrap_or(pty);
        if let Some(n) = self.array_ndim(pty) {
            if n != 1 {
                self.diags.error(
                    "E_SLICE_PREFIX",
                    span,
                    "the prefix of a slice name must be appropriate for a one-dimensional array"
                        .to_owned(),
                );
            }
            return;
        }
        if pty != self.builtins.error {
            self.diags.error(
                "E_SLICE_PREFIX",
                span,
                "the prefix of a slice name must be appropriate for a one-dimensional array"
                    .to_owned(),
            );
        }
    }

    fn check_slice_range(
        &mut self,
        hir: &FileHir,
        prefix: ExprId,
        range: &RangeHir,
        span: Span,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) {
        let Some(pty) = self.infer_alias_target_type(hir, prefix, scopes) else {
            return;
        };
        if !self.discrete_range_matches_index(hir, range, pty, scopes, cenv) {
            self.diags.error(
                "E_SLICE_BOUND",
                span,
                "the discrete range of a slice must have bounds of the array index type"
                    .to_owned(),
            );
        }
        if let RangeHir::Bounds { dir, .. } = range
            && let Some(pdir) = self.types.array_index_dir(pty)
            && pdir != *dir
        {
            self.diags.error(
                "E_SLICE_DIR",
                span,
                "the direction of a slice discrete range must match the prefix index range"
                    .to_owned(),
            );
        }
    }

    fn check_one_slice(
        &mut self,
        hir: &FileHir,
        prefix: ExprId,
        range: Option<&RangeHir>,
        span: Span,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) {
        self.check_slice_prefix(hir, prefix, span, scopes);
        if let Some(range) = range {
            self.check_slice_range(hir, prefix, range, span, scopes, cenv);
        }
    }

    fn check_slice_rules(&mut self, hir: &FileHir, expr: ExprId, scopes: &ScopeStack, depth: usize) {
        if depth >= MAX_SEMA_DEPTH {
            return;
        }
        let span = hir.expr(expr).span;
        // Empty ConstEnv is sufficient: object types come from scopes.
        let empty = ConstEnv::default();
        match &hir.expr(expr).kind {
            Expr::Slice { prefix, range } => {
                let prefix = *prefix;
                let range = range.clone();
                self.check_one_slice(hir, prefix, Some(&range), span, scopes, &empty);
                self.check_slice_rules(hir, prefix, scopes, depth + 1);
                if let RangeHir::Bounds { lhs, rhs, .. } = range {
                    self.check_slice_rules(hir, lhs, scopes, depth + 1);
                    self.check_slice_rules(hir, rhs, scopes, depth + 1);
                }
            }
            Expr::IndexedOrCall { prefix, args } => {
                let prefix = *prefix;
                let args = args.clone();
                if self.is_range_or_subtype_slice(hir, prefix, &args, scopes) {
                    let range = args[0].actual.map(|a| RangeHir::Attr {
                        expr: a,
                        span: hir.expr(a).span,
                    });
                    self.check_one_slice(hir, prefix, range.as_ref(), span, scopes, &empty);
                } else {
                    self.check_indexed_name(hir, prefix, &args, span, scopes);
                }
                self.check_slice_rules(hir, prefix, scopes, depth + 1);
                for a in args {
                    if let Some(e) = a.actual {
                        self.check_slice_rules(hir, e, scopes, depth + 1);
                    }
                    if let Some(f) = a.formal {
                        self.check_slice_rules(hir, f, scopes, depth + 1);
                    }
                }
            }
            Expr::Paren(inner)
            | Expr::Unary { rhs: inner, .. }
            | Expr::Qualified { expr: inner, .. }
            | Expr::Allocator(inner) => {
                self.check_slice_rules(hir, *inner, scopes, depth + 1);
            }
            Expr::Selected { prefix, field } => {
                let (prefix, field) = (*prefix, *field);
                self.check_selected_name_prefix(hir, prefix, field, span, scopes);
                self.check_slice_rules(hir, prefix, scopes, depth + 1);
            }
            Expr::Attr { prefix, attr, arg, .. } => {
                let (prefix, attr, arg) = (*prefix, *attr, *arg);
                self.check_attr_name_prefix(hir, prefix, attr, span, scopes);
                self.check_slice_rules(hir, prefix, scopes, depth + 1);
                if let Some(a) = arg {
                    self.check_slice_rules(hir, a, scopes, depth + 1);
                }
            }
            Expr::Binary { lhs, rhs, .. } => {
                let (lhs, rhs) = (*lhs, *rhs);
                self.check_slice_rules(hir, lhs, scopes, depth + 1);
                self.check_slice_rules(hir, rhs, scopes, depth + 1);
            }
            Expr::Aggregate(elems) => {
                let elems = elems.clone();
                for el in elems {
                    self.check_slice_rules(hir, el.value, scopes, depth + 1);
                    for ch in el.choices {
                        if let Choice::Expr(e) | Choice::Range(RangeHir::Bounds { lhs: e, .. })
                        | Choice::Range(RangeHir::Attr { expr: e, .. }) = ch
                        {
                            self.check_slice_rules(hir, e, scopes, depth + 1);
                        }
                        if let Choice::Range(RangeHir::Bounds { rhs, .. }) = ch {
                            self.check_slice_rules(hir, rhs, scopes, depth + 1);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn check_subtype_index_constraints(
        &mut self,
        hir: &FileHir,
        ind: &SubtypeInd,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        span: Span,
    ) {
        let Some(first) = ind.index_constraints.first() else {
            return;
        };
        if first.is_empty() {
            return;
        }
        let base = self.lookup_type_mark(&ind.type_mark, scopes);
        if base == self.builtins.error {
            return;
        }
        let array_ty = self.access_target(base).unwrap_or(base);
        if !self.types.is_array(array_ty) {
            return;
        }
        // VHDL-2008 allows `already_constrained(open)(elem_bounds)` to constrain
        // an unconstrained element of a constrained array (NVC issue874/issue1057).
        let first_only_open = first
            .iter()
            .all(|r| matches!(r, RangeHir::Unconstrained { .. }));
        // `(open)(name(1 to 4))` stores `(open)` in `index_constraints` and the
        // element constraint in `record_constraints` (VHDL-2008 / gna issue2477).
        let elem_constraint = first_only_open
            && (ind.index_constraints.len() >= 2 || !ind.record_constraints.is_empty());
        if !self.types.is_unconstrained_array(array_ty) && !elem_constraint {
            self.diags.error(
                "E_INDEX_CONSTRAINED",
                span,
                "an index constraint cannot be applied to a type that is already constrained"
                    .to_owned(),
            );
            return;
        }
        if !elem_constraint {
            if let Some(n) = self.array_ndim(array_ty)
                && n != first.len()
            {
                self.diags.error(
                    "E_INDEX_DIMS",
                    span,
                    format!("index constraint has {len} dimension(s) but the array type has {n}", len = first.len()),
                );
            }
            let index_tys = self.types.array_index_types(array_ty);
            for (i, idx) in first.iter().enumerate() {
                let dim_ty = index_tys.get(i).copied();
                if !self.discrete_range_matches_index_dim(hir, idx, array_ty, dim_ty, scopes, cenv) {
                    self.diags.error(
                        "E_INDEX_BOUND",
                        span,
                        "the bounds of an index constraint must be of the type of the array index"
                            .to_owned(),
                    );
                }
            }
        }
    }

    fn check_scalar_type_range(
        &mut self,
        hir: &FileHir,
        range: &RangeHir,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        span: Span,
        physical: bool,
    ) {
        // `type T is range typemark` (no `to`/`downto`) is not a legal range constraint.
        if let RangeHir::Attr { expr, .. } = range
            && let Expr::Name(sym) = hir.expr(*expr).kind
            && scopes.lookup_type(sym).is_some()
            && scopes.lookup_object(sym).is_none()
        {
            self.diags.error(
                "E_RANGE_BOUND",
                span,
                "a type definition range must be a simple range or a range attribute, not a type mark"
                    .to_owned(),
            );
            return;
        }
        let RangeHir::Bounds { lhs, rhs, .. } = range else {
            return;
        };
        let l = self.type_def_bound_class(hir, *lhs, scopes, cenv);
        let r = self.type_def_bound_class(hir, *rhs, scopes, cenv);
        if l == TypeDefBound::NotStatic || r == TypeDefBound::NotStatic {
            self.diags.error(
                "E_NOT_STATIC",
                span,
                "bounds of an integer, floating, or physical type definition must be locally static"
                    .to_owned(),
            );
            return;
        }
        if l == TypeDefBound::Unknown || r == TypeDefBound::Unknown {
            let RangeHir::Bounds { lhs, rhs, .. } = range else {
                return;
            };
            if self.expr_has_undeclared_primary(hir, *lhs, scopes)
                || self.expr_has_undeclared_primary(hir, *rhs, scopes)
            {
                self.diags.error(
                    "E_RANGE_BOUND",
                    span,
                    "type definition range bounds do not belong to the required type class"
                        .to_owned(),
                );
            }
            return;
        }
        if l == TypeDefBound::Other || r == TypeDefBound::Other {
            self.diags.error(
                "E_RANGE_BOUND",
                span,
                "type definition range bounds do not belong to the required type class".to_owned(),
            );
            return;
        }
        if physical {
            if l != TypeDefBound::UnivInt || r != TypeDefBound::UnivInt {
                self.diags.error(
                    "E_RANGE_BOUND",
                    span,
                    "physical type range bounds must be locally static expressions of type universal_integer"
                        .to_owned(),
                );
            }
            return;
        }
        if l != r {
            self.diags.error(
                "E_RANGE_BOUND",
                span,
                "the two bounds of a range type definition must both be universal_integer or both be universal_real"
                    .to_owned(),
            );
        }
    }

    fn check_physical_units(
        &mut self,
        hir: &FileHir,
        base_unit: Symbol,
        units: &[(Symbol, ExprId)],
        range: &RangeHir,
        cenv: &ConstEnv,
        span: Span,
    ) {
        let mut known = HashSet::new();
        known.insert(base_unit);
        // Position of each unit in base units. The primary unit is 1.
        let mut position_of: HashMap<Symbol, i64> = HashMap::new();
        position_of.insert(base_unit, 1);
        let bounds = eval_range(
            hir,
            range,
            cenv,
            &self.types,
            &self.interner,
            &HashMap::new(),
            0,
        )
        .map(|(lo, _dir, hi)| if lo <= hi { (lo, hi) } else { (hi, lo) });
        for &(usym, expr) in units {
            let (ok, position) = match &hir.expr(expr).kind {
                Expr::PhysicalLit {
                    is_int,
                    unit,
                    int_val,
                    ..
                } => {
                    if *is_int && known.contains(unit) {
                        let p = position_of.get(unit).and_then(|u| int_val.checked_mul(*u));
                        (true, p)
                    } else {
                        (false, None)
                    }
                }
                Expr::Name(sym) => {
                    if known.contains(sym) {
                        (true, position_of.get(sym).copied())
                    } else {
                        (false, None)
                    }
                }
                _ => (false, None),
            };
            if !ok {
                self.diags.error(
                    "E_PHYSICAL_UNIT",
                    span,
                    format!(
                        "secondary unit `{}` must be an integer multiple of a previously declared unit of this type",
                        self.interner.display(usym)
                    ),
                );
            } else if let Some((_, max)) = bounds
                && let Some(p) = position
                && p > max
            {
                self.diags.error(
                    "E_PHYSICAL_UNIT",
                    span,
                    format!(
                        "secondary unit `{}` has a position outside the range of the physical type",
                        self.interner.display(usym)
                    ),
                );
            }
            known.insert(usym);
            if let Some(p) = position {
                position_of.insert(usym, p);
            }
        }
    }

    fn check_subtype_range_bounds(
        &mut self,
        hir: &FileHir,
        ind: &SubtypeInd,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
        span: Span,
    ) {
        self.check_subtype_index_constraints(hir, ind, scopes, cenv, span);
        let Some(RangeHir::Bounds { lhs, rhs, .. }) = ind.range.as_ref() else {
            return;
        };
        let base = self.types.base_of(self.lookup_type_mark(&ind.type_mark, scopes));
        if base == self.builtins.error {
            return;
        }
        let want_int = self.types.is_integer(base);
        let want_real = self.types.is_real(base);
        if want_int || want_real {
            self.resolve_expr_in(hir, scopes, *lhs, ExpectedType::Exact(base));
            self.resolve_expr_in(hir, scopes, *rhs, ExpectedType::Exact(base));
        }
        if !want_int && !want_real {
            return;
        }
        for eid in [*lhs, *rhs] {
            let c = self.type_def_bound_class(hir, eid, scopes, cenv);
            // Subtype ranges may be globally static (e.g. a generic bound).
            if c == TypeDefBound::Unknown || c == TypeDefBound::NotStatic {
                continue;
            }
            if want_int && c != TypeDefBound::UnivInt {
                self.diags.error(
                    "E_RANGE_BOUND",
                    span,
                    "subtype range bounds must be of the same type as the type mark".to_owned(),
                );
                return;
            }
            if want_real && c != TypeDefBound::UnivReal {
                self.diags.error(
                    "E_RANGE_BOUND",
                    span,
                    "subtype range bounds must be of the same type as the type mark".to_owned(),
                );
                return;
            }
        }
    }

    fn type_def_bound_class(
        &self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) -> TypeDefBound {
        if self.expr_has_nonstatic_primary(hir, expr, scopes) {
            return TypeDefBound::NotStatic;
        }
        self.classify_bound_value(hir, expr, scopes, cenv)
    }

    fn expr_has_nonstatic_primary(
        &self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
    ) -> bool {
        match &hir.expr(expr).kind {
            Expr::Name(sym) => {
                matches!(
                    scopes.lookup_object_kind(*sym),
                    Some(
                        ObjectKind::Generic
                            | ObjectKind::Port(_)
                            | ObjectKind::Signal
                            | ObjectKind::Variable
                            | ObjectKind::LoopParam
                            | ObjectKind::File
                    )
                ) || (!scopes.lookup_subprogs(*sym).is_empty()
                    && scopes.lookup_object(*sym).is_none()
                    && scopes.lookup_type(*sym).is_none())
            }
            Expr::Unary { rhs, .. } | Expr::Paren(rhs) | Expr::Qualified { expr: rhs, .. } => {
                self.expr_has_nonstatic_primary(hir, *rhs, scopes)
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.expr_has_nonstatic_primary(hir, *lhs, scopes)
                    || self.expr_has_nonstatic_primary(hir, *rhs, scopes)
            }
            Expr::Attr { prefix, .. } => self.expr_has_nonstatic_primary(hir, *prefix, scopes),
            Expr::Selected { prefix, .. }
            | Expr::IndexedOrCall { prefix, .. }
            | Expr::Slice { prefix, .. } => self.expr_has_nonstatic_primary(hir, *prefix, scopes),
            _ => false,
        }
    }

    fn expr_has_undeclared_primary(
        &self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
    ) -> bool {
        match &hir.expr(expr).kind {
            Expr::Name(sym) => {
                let text = self.interner.resolve(*sym);
                if text == "true" || text == "false" {
                    return false;
                }
                scopes.lookup_object(*sym).is_none()
                    && scopes.lookup_type(*sym).is_none()
                    && scopes.lookup_enum_lits(*sym).is_empty()
                    && scopes.lookup_subprogs(*sym).is_empty()
            }
            Expr::Unary { rhs, .. } | Expr::Paren(rhs) | Expr::Qualified { expr: rhs, .. } => {
                self.expr_has_undeclared_primary(hir, *rhs, scopes)
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.expr_has_undeclared_primary(hir, *lhs, scopes)
                    || self.expr_has_undeclared_primary(hir, *rhs, scopes)
            }
            Expr::Attr { prefix, .. }
            | Expr::Selected { prefix, .. }
            | Expr::IndexedOrCall { prefix, .. }
            | Expr::Slice { prefix, .. } => self.expr_has_undeclared_primary(hir, *prefix, scopes),
            _ => false,
        }
    }

    fn classify_bound_value(
        &self,
        hir: &FileHir,
        expr: ExprId,
        scopes: &ScopeStack,
        cenv: &ConstEnv,
    ) -> TypeDefBound {
        match &hir.expr(expr).kind {
            Expr::IntLit(_) => TypeDefBound::UnivInt,
            Expr::RealLit(_) => TypeDefBound::UnivReal,
            Expr::StringLit(_)
            | Expr::BitStringLit(_)
            | Expr::CharLit(_)
            | Expr::PhysicalLit { .. }
            | Expr::Null => TypeDefBound::Other,
            Expr::Paren(inner) => self.classify_bound_value(hir, *inner, scopes, cenv),
            Expr::Unary { rhs, .. } => self.classify_bound_value(hir, *rhs, scopes, cenv),
            Expr::Qualified { type_mark, .. } => {
                let t = self.types.base_of(self.lookup_type_mark(type_mark, scopes));
                if self.types.is_integer(t) {
                    TypeDefBound::UnivInt
                } else if self.types.is_real(t) {
                    TypeDefBound::UnivReal
                } else if t != self.builtins.error {
                    TypeDefBound::Other
                } else {
                    TypeDefBound::Unknown
                }
            }
            Expr::Binary { op, lhs, rhs, .. } => {
                use BinaryOp::*;
                match op {
                    Eq | Neq | Lt | Le | Gt | Ge | QEq | QNeq | QLt | QLe | QGt | QGe | And | Or
                    | Xor | Nand | Nor | Xnor => TypeDefBound::Other,
                    _ => combine_bound_class(
                        self.classify_bound_value(hir, *lhs, scopes, cenv),
                        self.classify_bound_value(hir, *rhs, scopes, cenv),
                    ),
                }
            }
            Expr::Name(sym) => {
                let text = self.interner.resolve(*sym);
                if text == "true" || text == "false" {
                    return TypeDefBound::Other;
                }
                if let Some(v) = cenv.get(*sym) {
                    return class_of_const(v);
                }
                if let Some(ty) = scopes.lookup_object(*sym) {
                    let base = self.types.base_of(ty);
                    if self.types.is_integer(base) {
                        return TypeDefBound::Unknown;
                    }
                    if self.types.is_real(base) {
                        return TypeDefBound::Unknown;
                    }
                    return TypeDefBound::Other;
                }
                if !scopes.lookup_enum_lits(*sym).is_empty() {
                    return TypeDefBound::Other;
                }
                if scopes.lookup_type(*sym).is_some() {
                    return TypeDefBound::Other;
                }
                TypeDefBound::Unknown
            }
            _ => {
                let empty: HashMap<Symbol, Vec<ConstFuncRef<'_>>> = HashMap::new();
                match eval_const_expr(hir, expr, cenv, &self.types, &self.interner, &empty, 0) {
                    Some(ConstVal::Int(_)) => TypeDefBound::UnivInt,
                    Some(ConstVal::Real(_)) => TypeDefBound::UnivReal,
                    Some(_) => TypeDefBound::Other,
                    None => TypeDefBound::Unknown,
                }
            }
        }
    }

    /// IEEE 1076-2008 implicit `minimum` / `maximum` / `to_string` declared
    /// immediately after a scalar type or a 1-D array of a scalar.
    fn add_implicit_predefs_for_type(&mut self, scopes: &mut ScopeStack, tid: TypeId) {
        let string_ty = self.builtins.string;
        if self.types.is_scalar(tid) {
            self.add_implicit_fn(scopes, "minimum", &[("l", tid), ("r", tid)], tid);
            self.add_implicit_fn(scopes, "maximum", &[("l", tid), ("r", tid)], tid);
            self.add_implicit_fn(scopes, "to_string", &[("value", tid)], string_ty);
            return;
        }
        if self.types.array_rank(tid) == Some(1)
            && let Some(elem) = self.types.array_elem(tid)
            && self.types.is_scalar(elem)
        {
            self.add_implicit_fn(scopes, "minimum", &[("l", tid), ("r", tid)], tid);
            self.add_implicit_fn(scopes, "maximum", &[("l", tid), ("r", tid)], tid);
            self.add_implicit_fn(scopes, "minimum", &[("l", tid)], elem);
            self.add_implicit_fn(scopes, "maximum", &[("l", tid)], elem);
            if self.types.is_string_like_array(tid) {
                self.add_implicit_fn(scopes, "to_string", &[("value", tid)], string_ty);
            }
        }
    }

    fn add_implicit_fn(
        &mut self,
        scopes: &mut ScopeStack,
        name: &str,
        params: &[(&str, TypeId)],
        ret: TypeId,
    ) {
        let psym = self.interner.intern_vhdl(name);
        let params = params
            .iter()
            .map(|&(nm, ty)| ParamSig {
                name: self.interner.intern_vhdl(nm),
                ty,
                has_default: false,
            })
            .collect();
        let sid = SubprogId(self.subprogs.len() as u32);
        self.subprogs.push(SubprogSig {
            id: sid,
            kind: SubprogKind::Function,
            name: psym,
            params,
            ret: Some(ret),
            span: Span::DUMMY,
            is_builtin: true,
        });
        scopes.current_mut().subprogs.entry(psym).or_default().push(sid);
    }
}

impl Default for SemaWorkspace {
    fn default() -> Self {
        Self::new()
    }
}

fn component_generics_of(
    scopes: &ScopeStack,
    cname: Symbol,
) -> Option<Vec<(Symbol, bool, bool)>> {
    for s in scopes.scopes.iter().rev() {
        if let Some(g) = s.component_generics.get(&cname) {
            return Some(g.clone());
        }
    }
    for pkg in scopes.named_packages.values() {
        if let Some(g) = pkg.component_generics.get(&cname) {
            return Some(g.clone());
        }
    }
    None
}

fn region_body_stmts(stmts: &[ConcStmt], label: Symbol) -> Option<Vec<ConcStmt>> {
    for s in stmts {
        match s {
            ConcStmt::Block {
                label: Some(l),
                stmts: body,
                ..
            } if *l == label => return Some(body.clone()),
            ConcStmt::ForGenerate {
                label: Some(l),
                body,
                ..
            } if *l == label => return Some(body.stmts.clone()),
            ConcStmt::IfGenerate {
                label: Some(l),
                branches,
                else_branch,
                ..
            } if *l == label => {
                let mut v = Vec::new();
                for b in branches {
                    v.extend(b.body.stmts.iter().cloned());
                }
                if let Some(eb) = else_branch {
                    v.extend(eb.stmts.iter().cloned());
                }
                return Some(v);
            }
            ConcStmt::CaseGenerate {
                label: Some(l),
                branches,
                ..
            } if *l == label => {
                let mut v = Vec::new();
                for b in branches {
                    v.extend(b.body.stmts.iter().cloned());
                }
                return Some(v);
            }
            _ => {}
        }
    }
    None
}

fn expr_root_symbol(hir: &FileHir, mut expr: ExprId) -> Option<Symbol> {
    for _ in 0..32 {
        match &hir.expr(expr).kind {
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

fn expr_uses_any_sym(hir: &FileHir, expr: ExprId, syms: &HashSet<Symbol>) -> bool {
    expr_uses_any_sym_d(hir, expr, syms, 0)
}

fn expr_uses_any_sym_d(
    hir: &FileHir,
    expr: ExprId,
    syms: &HashSet<Symbol>,
    depth: usize,
) -> bool {
    if syms.is_empty() || depth >= MAX_SEMA_DEPTH {
        return false;
    }
    let next = depth + 1;
    match &hir.expr(expr).kind {
        Expr::Name(s) => syms.contains(s),
        Expr::Paren(e) | Expr::Unary { rhs: e, .. } | Expr::Qualified { expr: e, .. } => {
            expr_uses_any_sym_d(hir, *e, syms, next)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_uses_any_sym_d(hir, *lhs, syms, next) || expr_uses_any_sym_d(hir, *rhs, syms, next)
        }
        Expr::Selected { prefix, .. } => expr_uses_any_sym_d(hir, *prefix, syms, next),
        Expr::Attr { prefix, arg, .. } => {
            expr_uses_any_sym_d(hir, *prefix, syms, next)
                || arg.is_some_and(|a| expr_uses_any_sym_d(hir, a, syms, next))
        }
        Expr::Slice { prefix, range } => {
            expr_uses_any_sym_d(hir, *prefix, syms, next)
                || range_uses_any_sym_d(hir, range, syms, next)
        }
        Expr::IndexedOrCall { prefix, args } => {
            expr_uses_any_sym_d(hir, *prefix, syms, next)
                || args
                    .iter()
                    .any(|a| a.actual.is_some_and(|e| expr_uses_any_sym_d(hir, e, syms, next)))
        }
        _ => false,
    }
}

fn range_uses_any_sym_d(
    hir: &FileHir,
    range: &RangeHir,
    syms: &HashSet<Symbol>,
    depth: usize,
) -> bool {
    if depth >= MAX_SEMA_DEPTH {
        return false;
    }
    match range {
        RangeHir::Bounds { lhs, rhs, .. } => {
            expr_uses_any_sym_d(hir, *lhs, syms, depth + 1)
                || expr_uses_any_sym_d(hir, *rhs, syms, depth + 1)
        }
        RangeHir::Attr { expr, .. } => expr_uses_any_sym_d(hir, *expr, syms, depth + 1),
        RangeHir::Unconstrained { .. } => false,
    }
}

fn range_uses_any_sym(hir: &FileHir, range: &RangeHir, syms: &HashSet<Symbol>) -> bool {
    range_uses_any_sym_d(hir, range, syms, 0)
}

fn subtype_uses_any_sym(hir: &FileHir, sub: &SubtypeInd, syms: &HashSet<Symbol>) -> bool {
    if syms.is_empty() {
        return false;
    }
    if sub
        .range
        .as_ref()
        .is_some_and(|r| range_uses_any_sym(hir, r, syms))
    {
        return true;
    }
    if sub.index_constraints
        .iter()
        .any(|dim| dim.iter().any(|r| range_uses_any_sym(hir, r, syms)))
    {
        return true;
    }
    sub.record_constraints
        .iter()
        .any(|(_, sub2)| subtype_uses_any_sym(hir, sub2, syms))
}

fn collect_generic_dep_decl(
    hir: &FileHir,
    decl: &Decl,
    generic_syms: &HashSet<Symbol>,
    generic_dep_objs: &mut HashSet<Symbol>,
) {
    let mut all_syms = generic_syms.clone();
    all_syms.extend(generic_dep_objs.iter().copied());
    match decl {
        Decl::Signal { names, subtype, .. } | Decl::Variable { names, subtype, .. } => {
            if subtype_uses_any_sym(hir, subtype, &all_syms) {
                for &n in names {
                    generic_dep_objs.insert(n);
                }
            }
        }
        Decl::Constant {
            names,
            subtype,
            init,
            ..
        } if subtype_uses_any_sym(hir, subtype, &all_syms)
            || init.is_some_and(|e| expr_uses_any_sym(hir, e, &all_syms)) =>
        {
            for &n in names {
                generic_dep_objs.insert(n);
            }
        }
        _ => {}
    }
}

fn parse_bit_string_len(raw: &str) -> Option<usize> {
    let q_start = raw.find('"')?;
    let q_end = raw.rfind('"')?;
    if q_end <= q_start {
        return None;
    }
    let prefix = raw[..q_start].trim();
    let digits = &raw[q_start + 1..q_end];
    // Optional explicit width prefix before base specifier (e.g., `8x"F"`, `12ux"AB"`).
    let num_end = prefix
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(prefix.len());
    if num_end > 0
        && let Ok(explicit_len) = prefix[..num_end].parse::<usize>() {
            return Some(explicit_len);
        }
    let base_spec = prefix[num_end..].to_ascii_lowercase();
    let bpc = match base_spec.as_str() {
        "b" | "ub" | "sb" => 1,
        "o" | "uo" | "so" => 3,
        "x" | "ux" | "sx" => 4,
        _ => return None,
    };
    let n_digits = digits.chars().filter(|&c| c != '_').count();
    Some(n_digits * bpc)
}

fn merge_scope(dst: &mut PackageScope, src: &PackageScope) {
    merge_scope_from(dst, src, None);
}

fn merge_scope_from(
    dst: &mut PackageScope,
    src: &PackageScope,
    origin: Option<(Symbol, Symbol)>,
) {
    for (&k, &v) in &src.types {
        if dst.ambiguous_types.contains(&k) {
            continue;
        }
        if let Some(&existing) = dst.types.get(&k)
            && existing != v
        {
            dst.types.remove(&k);
            dst.ambiguous_types.insert(k);
        } else {
            dst.types.insert(k, v);
        }
    }
    for (&k, &v) in &src.objects {
        if dst.ambiguous_objects.contains(&k) {
            continue;
        }
        if let Some(orig) = origin
            && let Some(&prev_orig) = dst.object_origins.get(&k)
            && prev_orig != orig
        {
            dst.objects.remove(&k);
            dst.object_kinds.remove(&k);
            dst.ambiguous_objects.insert(k);
            continue;
        }
        dst.objects.insert(k, v);
        if let Some(orig) = origin {
            dst.object_origins.insert(k, orig);
        }
    }
    for (&k, &v) in &src.object_kinds {
        if !dst.ambiguous_objects.contains(&k) {
            dst.object_kinds.insert(k, v);
        }
    }
    for (&k, list) in &src.components {
        dst.components.entry(k).or_insert_with(|| list.clone());
    }
    for (&k, list) in &src.component_generics {
        dst.component_generics.entry(k).or_insert_with(|| list.clone());
    }
    for &k in &src.implicit_guards {
        dst.implicit_guards.insert(k);
    }
    for (&k, list) in &src.subprogs {
        let entry = dst.subprogs.entry(k).or_default();
        for &id in list {
            if !entry.contains(&id) {
                entry.push(id);
            }
        }
    }
    for (&k, list) in &src.enum_lits {
        let entry = dst.enum_lits.entry(k).or_default();
        for &id in list {
            if !entry.contains(&id) {
                entry.push(id);
            }
        }
    }
    for (&k, list) in &src.char_lits {
        let entry = dst.char_lits.entry(k).or_default();
        for &id in list {
            if !entry.contains(&id) {
                entry.push(id);
            }
        }
    }
    for (&k, &v) in &src.attrs {
        dst.attrs.insert(k, v);
    }
    for (&k, v) in &src.nested_pkgs {
        dst.nested_pkgs.entry(k).or_insert_with(|| v.clone());
    }
}

fn import_single_item(
    dst: &mut PackageScope,
    src: &PackageScope,
    item: Symbol,
    types: &TypeArena,
    subprogs: &[SubprogSig],
    import_type_extras: bool,
) {
    if let Some(&t) = src.types.get(&item) {
        dst.types.insert(item, t);
        // IEEE 1076-2008 §12.4: a use-clause suffix that denotes a type or subtype
        // also makes the enumeration literals of the base type, and the implicit
        // and explicit operators declared immediately in the same region, potentially visible.
        // Pre-2008 (IEEE 1076-1993/2002 §10.4) makes only the named type/subtype visible
        // (gna issue586 under --std=02, issue72 under --std=93).
        if import_type_extras {
            import_type_literals_and_operators(dst, src, t, types, subprogs);
        }
    }
    if let Some(&o) = src.objects.get(&item) {
        dst.objects.insert(item, o);
    }
    if let Some(&k) = src.object_kinds.get(&item) {
        dst.object_kinds.insert(item, k);
    }
    if let Some(list) = src.subprogs.get(&item) {
        dst.subprogs.entry(item).or_default().extend(list.iter().copied());
    }
    if let Some(list) = src.enum_lits.get(&item) {
        dst.enum_lits.entry(item).or_default().extend(list.iter().copied());
    }
    if let Some(np) = src.nested_pkgs.get(&item) {
        dst.nested_pkgs.insert(item, np.clone());
    }
}

fn lit_type_belongs(id: TypeId, tid: TypeId, base: TypeId, types: &TypeArena) -> bool {
    id == tid || id == base || types.base_of(id) == base
}

fn import_type_literals_and_operators(
    dst: &mut PackageScope,
    src: &PackageScope,
    tid: TypeId,
    types: &TypeArena,
    subprogs: &[SubprogSig],
) {
    let base = types.base_of(tid);
    if let TypeKind::Enum { lits, .. } = types.get(base) {
        for lit in lits {
            match lit {
                EnumLit::Ident { sym, .. } => {
                    if let Some(list) = src.enum_lits.get(sym) {
                        let entry = dst.enum_lits.entry(*sym).or_default();
                        for &id in list {
                            if lit_type_belongs(id, tid, base, types) && !entry.contains(&id) {
                                entry.push(id);
                            }
                        }
                    }
                }
                EnumLit::Char(c) => {
                    if let Some(list) = src.char_lits.get(c) {
                        let entry = dst.char_lits.entry(*c).or_default();
                        for &id in list {
                            if lit_type_belongs(id, tid, base, types) && !entry.contains(&id) {
                                entry.push(id);
                            }
                        }
                    }
                }
            }
        }
    }
    for (name, ids) in &src.subprogs {
        for &id in ids {
            let Some(sig) = subprogs.get(id.0 as usize) else {
                continue;
            };
            let mentions = sig
                .params
                .iter()
                .any(|p| types.base_of(p.ty) == base)
                || sig.ret.is_some_and(|r| types.base_of(r) == base);
            if !mentions {
                continue;
            }
            let entry = dst.subprogs.entry(*name).or_default();
            if !entry.contains(&id) {
                entry.push(id);
            }
        }
    }
}


#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum TypeDefBound {
    UnivInt,
    UnivReal,
    Other,
    NotStatic,
    Unknown,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum IndexBoundClass {
    Integer,
    Char,
    Enums(Vec<TypeId>),
    Other,
    Unknown,
}

fn class_of_index_const(v: &ConstVal) -> IndexBoundClass {
    match v {
        ConstVal::Int(_) => IndexBoundClass::Integer,
        ConstVal::Enum { ty, .. } => IndexBoundClass::Enums(vec![*ty]),
        ConstVal::Bool(_) => IndexBoundClass::Other, // boolean handled via object type when possible
        _ => IndexBoundClass::Other,
    }
}

fn class_of_const(v: &ConstVal) -> TypeDefBound {
    match v {
        ConstVal::Int(_) => TypeDefBound::UnivInt,
        ConstVal::Real(_) => TypeDefBound::UnivReal,
        _ => TypeDefBound::Other,
    }
}

fn combine_bound_class(l: TypeDefBound, r: TypeDefBound) -> TypeDefBound {
    use TypeDefBound::*;
    if l == NotStatic || r == NotStatic {
        NotStatic
    } else if l == Other || r == Other {
        Other
    } else if l == Unknown || r == Unknown {
        Unknown
    } else if l == r {
        l
    } else {
        Other
    }
}

/// Bounds of a `type t is range <real> to <real>` declaration, when both bounds are real-valued.
fn real_range_bounds(
    hir: &FileHir,
    range: &RangeHir,
    env: &ConstEnv,
    types: &TypeArena,
    interner: &SymbolInterner,
    funcs: &HashMap<Symbol, Vec<ConstFuncRef<'_>>>,
) -> Option<(f64, f64)> {
    let RangeHir::Bounds { lhs, rhs, .. } = range else {
        return None;
    };
    let l = eval_const_expr(hir, *lhs, env, types, interner, funcs, 0)?;
    let r = eval_const_expr(hir, *rhs, env, types, interner, funcs, 0)?;
    match (l, r) {
        (ConstVal::Real(a), ConstVal::Real(b)) => Some((a.min(b), a.max(b))),
        _ => None,
    }
}

/// Multiplier of a physical secondary unit in base units (`kHz = 1000 Hz` → 1000).
fn eval_phys_unit_mult(
    hir: &FileHir,
    expr: ExprId,
    units: &HashMap<Symbol, i64>,
    cenv: &ConstEnv,
    interner: &SymbolInterner,
) -> Option<i64> {
    match &hir.expr(expr).kind {
        Expr::IntLit(n) => Some(*n),
        Expr::Name(s) => units
            .get(s)
            .copied()
            .or_else(|| cenv.get(*s).and_then(|v| match v {
                ConstVal::Int(n) => Some(*n),
                ConstVal::TimeFs(n) => Some(*n),
                _ => None,
            })),
        Expr::PhysicalLit {
            int_val,
            real_val,
            is_int,
            unit,
        } => {
            let u = units.get(unit).copied().or_else(|| crate::const_eval::time_unit_fs(interner.resolve(*unit)))?;
            if *is_int {
                int_val.checked_mul(u)
            } else {
                Some((*real_val * u as f64) as i64)
            }
        }
        Expr::Binary {
            op: BinaryOp::Mul,
            lhs,
            rhs,
            ..
        } => {
            let a = eval_phys_unit_mult(hir, *lhs, units, cenv, interner)?;
            let b = eval_phys_unit_mult(hir, *rhs, units, cenv, interner)?;
            a.checked_mul(b)
        }
        Expr::Paren(inner) => eval_phys_unit_mult(hir, *inner, units, cenv, interner),
        _ => None,
    }
}
