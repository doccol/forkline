use forkline_base::{Span, Symbol, SymbolInterner};
use forkline_syntax::{NodeId, SyntaxElement, SyntaxKind, SyntaxTree, TokenId};

use crate::model::*;

type LoweredWaveform = (Option<ExprId>, Option<ExprId>, Vec<(ExprId, Option<ExprId>)>);

struct SelectedParts {
    selector: ExprId,
    target: ExprId,
    alts: Vec<SelectedWaveform>,
    full: Vec<LoweredWaveform>,
    delay_mode: DelayMode,
    guarded: bool,
    matching: bool,
}

fn is_expr_kind(k: SyntaxKind) -> bool {
    matches!(
        k,
        SyntaxKind::NameExpr
            | SyntaxKind::SelectedName
            | SyntaxKind::IndexedOrCall
            | SyntaxKind::SliceName
            | SyntaxKind::AttrName
            | SyntaxKind::ExternalName
            | SyntaxKind::LiteralExpr
            | SyntaxKind::ParenExpr
            | SyntaxKind::AggregateExpr
            | SyntaxKind::QualifiedExpr
            | SyntaxKind::AllocatorExpr
            | SyntaxKind::UnaryExpr
            | SyntaxKind::BinaryExpr
    )
}


/// Lower a lossless [`SyntaxTree`] into a file-local [`FileHir`].
pub fn lower_file(tree: &SyntaxTree, src: &str, interner: &mut SymbolInterner) -> FileHir {
    let mut lowerer = Lowerer {
        tree,
        src,
        interner,
        hir: FileHir {
            file: tree.file,
            exprs: Vec::new(),
            units: Vec::new(),
        },
    };
    lowerer.lower_root();
    lowerer.hir
}

struct Lowerer<'a> {
    tree: &'a SyntaxTree,
    src: &'a str,
    interner: &'a mut SymbolInterner,
    hir: FileHir,
}


impl<'a> Lowerer<'a> {
    fn tok_text(&self, tid: TokenId) -> &'a str {
        self.tree.token_text(tid, self.src)
    }

    fn tok_kind(&self, tid: TokenId) -> SyntaxKind {
        self.tree.token(tid).kind
    }

    fn tok_span(&self, tid: TokenId) -> Span {
        self.tree.token(tid).span
    }

    fn intern(&mut self, raw: &str) -> Symbol {
        self.interner.intern_vhdl(raw)
    }

    fn intern_tok(&mut self, tid: TokenId) -> Symbol {
        let txt = self.tok_text(tid);
        if self.tok_kind(tid) == SyntaxKind::StringLit {
            // Operator designators like `"+"`, `"AND"` are case-insensitive in VHDL.
            self.interner.intern_vhdl(txt)
        } else {
            self.interner.intern_vhdl(txt)
        }
    }

    fn sig_children(&self, id: NodeId) -> Vec<SyntaxElement> {
        self.tree
            .node(id)
            .children
            .iter()
            .copied()
            .filter(|e| match *e {
                SyntaxElement::Node(_) => true,
                SyntaxElement::Token(t) => !self.tok_kind(t).is_trivia(),
            })
            .collect()
    }

    fn lower_root(&mut self) {
        let unit_nodes: Vec<NodeId> = self.tree.child_nodes(self.tree.root).collect();
        for uid in unit_nodes {
            if self.tree.node(uid).kind == SyntaxKind::DesignUnit
                && let Some(du) = self.lower_design_unit(uid) {
                    self.hir.units.push(du);
                }
        }
    }

    fn lower_design_unit(&mut self, id: NodeId) -> Option<DesignUnitHir> {
        let span = self.tree.node(id).span;
        let mut context = ContextClauseHir::default();
        let mut unit: Option<UnitKind> = None;

        for cid in self.tree.child_nodes(id).collect::<Vec<_>>() {
            match self.tree.node(cid).kind {
                SyntaxKind::ContextClause => context = self.lower_context_clause(cid),
                SyntaxKind::EntityDecl => unit = Some(UnitKind::Entity(self.lower_entity(cid))),
                SyntaxKind::ArchDecl => unit = Some(UnitKind::Arch(self.lower_arch(cid))),
                SyntaxKind::PackageDecl => unit = Some(UnitKind::Package(self.lower_package(cid))),
                SyntaxKind::PackageBody => {
                    unit = Some(UnitKind::PackageBody(self.lower_package_body(cid)))
                }
                SyntaxKind::PackageInstDecl => {
                    unit = Some(UnitKind::PackageInst(self.lower_package_inst(cid)))
                }
                SyntaxKind::ContextDecl => unit = Some(UnitKind::Context(self.lower_context_decl(cid))),
                SyntaxKind::ConfigDecl => unit = Some(UnitKind::Config(self.lower_config_decl(cid))),
                _ => {}
            }
        }

        unit.map(|u| DesignUnitHir {
            context,
            unit: u,
            span,
        })
    }

    fn lower_context_clause(&mut self, id: NodeId) -> ContextClauseHir {
        let mut clause = ContextClauseHir::default();
        for cid in self.tree.child_nodes(id).collect::<Vec<_>>() {
            match self.tree.node(cid).kind {
                SyntaxKind::LibraryClause => {
                    for tid in self.tree.sig_tokens(cid).collect::<Vec<_>>() {
                        if self.tok_kind(tid).is_ident_like() {
                            clause.libraries.push(self.intern_tok(tid));
                        }
                    }
                }
                SyntaxKind::UseClause => {
                    clause.uses.extend(self.lower_use_clause(cid));
                }
                SyntaxKind::ContextRef => {
                    for item in self.lower_selected_list(cid) {
                        clause.contexts.push(item.0);
                    }
                }
                _ => {}
            }
        }
        clause
    }

    fn lower_use_clause(&mut self, id: NodeId) -> Vec<UseItem> {
        let mut out = Vec::new();
        for (mut path, span) in self.lower_selected_list(id) {
            let all_sym = self.intern("all");
            let all = path.last().copied() == Some(all_sym);
            if all {
                path.pop();
            }
            if !path.is_empty() {
                out.push(UseItem { path, all, span });
            }
        }
        out
    }

    fn lower_selected_list(&mut self, id: NodeId) -> Vec<(Vec<Symbol>, Span)> {
        let mut out = Vec::new();
        for elem in self.sig_children(id) {
            match elem {
                SyntaxElement::Node(nid) if self.tree.node(nid).kind == SyntaxKind::SelectedName => {
                    let span = self.tree.node(nid).span;
                    out.push((self.extract_selected_name(nid), span));
                }
                SyntaxElement::Token(tid) if self.tok_kind(tid).is_ident_like() => {
                    out.push((vec![self.intern_tok(tid)], self.tok_span(tid)));
                }
                _ => {}
            }
        }
        out
    }

    fn extract_selected_name(&mut self, id: NodeId) -> Vec<Symbol> {
        let mut parts = Vec::new();
        self.collect_selected_parts(id, &mut parts);
        parts
    }

    fn collect_selected_parts(&mut self, id: NodeId, out: &mut Vec<Symbol>) {
        for elem in self.sig_children(id) {
            match elem {
                SyntaxElement::Node(nid) => self.collect_selected_parts(nid, out),
                SyntaxElement::Token(tid) => {
                    let k = self.tok_kind(tid);
                    if k.is_ident_like()
                        || k == SyntaxKind::KwAll
                        || k == SyntaxKind::StringLit
                        || k == SyntaxKind::CharLit
                    {
                        out.push(self.intern_tok(tid));
                    }
                }
            }
        }
    }

    fn lower_entity(&mut self, id: NodeId) -> EntityHir {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let name = self.first_ident_after(&elems, SyntaxKind::KwEntity);
        let mut generics = Vec::new();
        let mut ports = Vec::new();
        let mut decls = Vec::new();
        let mut stmts = Vec::new();
        let mut in_begin = false;

        for elem in elems {
            match elem {
                SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwBegin => {
                    in_begin = true;
                }
                SyntaxElement::Node(nid) => match self.tree.node(nid).kind {
                    SyntaxKind::GenericClause => generics = self.lower_clause_interfaces(nid),
                    SyntaxKind::PortClause => ports = self.lower_clause_interfaces(nid),
                    _ => {
                        if in_begin {
                            if let Some(s) = self.lower_conc_stmt(nid) {
                                stmts.push(s);
                            }
                        } else if let Some(d) = self.lower_decl(nid) {
                            decls.push(d);
                        }
                    }
                },
                _ => {}
            }
        }

        EntityHir {
            name,
            generics,
            ports,
            decls,
            stmts,
            span,
        }
    }

    fn lower_arch(&mut self, id: NodeId) -> ArchHir {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let name = self.first_ident_after(&elems, SyntaxKind::KwArchitecture);
        let mut entity = Vec::new();
        let mut decls = Vec::new();
        let mut config_specs = Vec::new();
        let mut stmts = Vec::new();
        let mut saw_of = false;
        let mut saw_is = false;
        let mut in_begin = false;

        for elem in elems {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwOf => saw_of = true,
                    SyntaxKind::KwIs => saw_is = true,
                    SyntaxKind::KwBegin => in_begin = true,
                    k if saw_of && !saw_is && k.is_ident_like() => {
                        entity.push(self.intern_tok(t));
                    }
                    _ => {}
                },
                SyntaxElement::Node(nid) => {
                    if saw_of && !saw_is && self.tree.node(nid).kind == SyntaxKind::SelectedName {
                        entity = self.extract_selected_name(nid);
                    } else if in_begin {
                        if self.tree.node(nid).kind == SyntaxKind::PslStmt {
                            // Harvested into `psl_stmts` below
                        } else if let Some(s) = self.lower_conc_stmt(nid) {
                            stmts.push(s);
                        }
                    } else if saw_is {
                        if self.tree.node(nid).kind == SyntaxKind::ConfigSpec {
                            config_specs.push(self.lower_comp_config(nid));
                        } else if let Some(d) = self.lower_decl(nid) {
                            decls.push(d);
                        }
                    }
                }
            }
        }

        let psl_stmts = self.extract_arch_psl(id, span);
        ArchHir {
            name,
            entity,
            decls,
            config_specs,
            stmts,
            psl_stmts,
            span,
        }
    }

    fn lower_package(&mut self, id: NodeId) -> PackageHir {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let name = self.first_ident_after(&elems, SyntaxKind::KwPackage);
        let end_name = self.trailing_end_name(&elems);
        let mut generics = Vec::new();
        let mut decls = Vec::new();
        for elem in elems {
            if let SyntaxElement::Node(nid) = elem {
                match self.tree.node(nid).kind {
                    SyntaxKind::GenericClause => generics = self.lower_clause_interfaces(nid),
                    _ => {
                        if let Some(d) = self.lower_decl(nid) {
                            decls.push(d);
                        }
                    }
                }
            }
        }
        PackageHir {
            name,
            end_name,
            generics,
            decls,
            span,
        }
    }

    fn lower_package_inst(&mut self, id: NodeId) -> PackageInstHir {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let name = self.first_ident_after(&elems, SyntaxKind::KwPackage);
        let mut uninst_pkg = Vec::new();
        let mut generic_map = Vec::new();
        let mut saw_new = false;
        for elem in elems {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwNew => saw_new = true,
                    k if saw_new && uninst_pkg.is_empty() && k.is_ident_like() => {
                        uninst_pkg.push(self.intern_tok(t));
                    }
                    _ => {}
                },
                SyntaxElement::Node(nid) => match self.tree.node(nid).kind {
                    SyntaxKind::SelectedName if saw_new && uninst_pkg.is_empty() => {
                        uninst_pkg = self.extract_selected_name(nid);
                    }
                    SyntaxKind::GenericMapAspect => {
                        generic_map = self.lower_map_aspect(nid);
                    }
                    _ => {}
                },
            }
        }
        PackageInstHir {
            name,
            uninst_pkg,
            generic_map,
            span,
        }
    }

    fn lower_package_body(&mut self, id: NodeId) -> PackageBodyHir {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let name = self.first_ident_after(&elems, SyntaxKind::KwBody);
        let end_name = self.trailing_end_name(&elems);
        let mut decls = Vec::new();
        for elem in elems {
            if let SyntaxElement::Node(nid) = elem
                && let Some(d) = self.lower_decl(nid) {
                    decls.push(d);
                }
        }
        PackageBodyHir { name, end_name, decls, span }
    }

    fn lower_context_decl(&mut self, id: NodeId) -> ContextHir {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let name = self.first_ident_after(&elems, SyntaxKind::KwContext);
        let mut clause = ContextClauseHir::default();
        for elem in elems {
            if let SyntaxElement::Node(nid) = elem
                && self.tree.node(nid).kind == SyntaxKind::ContextClause {
                    clause = self.lower_context_clause(nid);
                }
        }
        ContextHir { name, clause, span }
    }

    fn lower_config_decl(&mut self, id: NodeId) -> ConfigHir {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let name = self.first_ident_after(&elems, SyntaxKind::KwConfiguration);
        let mut entity = Vec::new();
        let mut block = None;
        let mut saw_of = false;
        let mut saw_is = false;
        for elem in elems {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwOf => saw_of = true,
                    SyntaxKind::KwIs => saw_is = true,
                    k if saw_of && !saw_is && k.is_ident_like() => entity.push(self.intern_tok(t)),
                    _ => {}
                },
                SyntaxElement::Node(nid) => match self.tree.node(nid).kind {
                    SyntaxKind::SelectedName if saw_of && !saw_is => {
                        entity = self.extract_selected_name(nid);
                    }
                    SyntaxKind::BlockConfig => {
                        block = Some(self.lower_block_config(nid));
                    }
                    _ => {}
                },
            }
        }
        ConfigHir {
            name,
            entity,
            block,
            span,
        }
    }

    fn lower_block_config(&mut self, id: NodeId) -> BlockConfigHir {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let mut arch_or_label = Vec::new();
        let mut comp_configs = Vec::new();
        let mut sub_blocks = Vec::new();
        for elem in elems {
            match elem {
                SyntaxElement::Token(t) => {
                    let k = self.tok_kind(t);
                    if arch_or_label.is_empty() && k.is_ident_like() {
                        arch_or_label.push(self.intern_tok(t));
                    }
                }
                SyntaxElement::Node(nid) => match self.tree.node(nid).kind {
                    SyntaxKind::SelectedName if arch_or_label.is_empty() => {
                        arch_or_label = self.extract_selected_name(nid);
                    }
                    SyntaxKind::CompConfig => {
                        comp_configs.push(self.lower_comp_config(nid));
                    }
                    SyntaxKind::BlockConfig => {
                        sub_blocks.push(self.lower_block_config(nid));
                    }
                    _ => {}
                },
            }
        }
        BlockConfigHir {
            arch_or_label,
            comp_configs,
            sub_blocks,
            span,
        }
    }

    fn lower_comp_config(&mut self, id: NodeId) -> CompConfigHir {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let mut inst_labels = Vec::new();
        let mut all_or_others = false;
        let mut comp_name = Vec::new();
        let mut uses_configuration = false;
        let mut target_entity = Vec::new();
        let mut target_arch = None;
        let mut generic_map = Vec::new();
        let mut block = None;
        let mut port_map = Vec::new();
        let mut saw_colon = false;
        let mut saw_use = false;
        let mut in_paren = false;
        for elem in elems {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwAll | SyntaxKind::KwOthers if !saw_colon => {
                        all_or_others = true;
                    }
                    SyntaxKind::Colon => saw_colon = true,
                    SyntaxKind::KwUse => saw_use = true,
                    SyntaxKind::KwConfiguration if saw_use => uses_configuration = true,
                    SyntaxKind::LParen if saw_use => in_paren = true,
                    SyntaxKind::RParen if saw_use => in_paren = false,
                    k if k.is_ident_like() => {
                        let sym = self.intern_tok(t);
                        if !saw_colon {
                            inst_labels.push(sym);
                        } else if !saw_use && comp_name.is_empty() {
                            comp_name.push(sym);
                        } else if saw_use && in_paren && target_arch.is_none() {
                            target_arch = Some(sym);
                        } else if saw_use && !in_paren && target_entity.is_empty() {
                            target_entity.push(sym);
                        }
                    }
                    _ => {}
                },
                SyntaxElement::Node(nid) => match self.tree.node(nid).kind {
                    SyntaxKind::SelectedName => {
                        if saw_colon && !saw_use && comp_name.is_empty() {
                            comp_name = self.extract_selected_name(nid);
                        } else if saw_use && target_entity.is_empty() {
                            target_entity = self.extract_selected_name(nid);
                        }
                    }
                    SyntaxKind::GenericMapAspect => {
                        generic_map = self.lower_map_aspect(nid);
                    }
                    SyntaxKind::BlockConfig => {
                        block = Some(self.lower_block_config(nid));
                    }
                    SyntaxKind::PortMapAspect => {
                        port_map = self.lower_map_aspect(nid);
                    }
                    _ => {}
                },
            }
        }
        CompConfigHir {
            inst_labels,
            all_or_others,
            comp_name,
            uses_configuration,
            target_entity,
            target_arch,
            generic_map,
            block,
            port_map,
            span,
        }
    }

    fn first_ident_after(&mut self, elems: &[SyntaxElement], kw: SyntaxKind) -> Symbol {
        let mut seen = false;
        for &elem in elems {
            if let SyntaxElement::Token(tid) = elem {
                let k = self.tok_kind(tid);
                if !seen {
                    if k == kw {
                        seen = true;
                    }
                } else if k.is_ident_like() || k == SyntaxKind::StringLit {
                    return self.intern_tok(tid);
                }
            }
        }
        self.intern("<anon>")
    }

    // -------------------------------------------------------------------------
    // Interfaces & Subtype Indications
    // -------------------------------------------------------------------------

    fn lower_clause_interfaces(&mut self, clause_id: NodeId) -> Vec<InterfaceDecl> {
        let mut out = Vec::new();
        for cid in self.tree.child_nodes(clause_id).collect::<Vec<_>>() {
            if self.tree.node(cid).kind == SyntaxKind::InterfaceList {
                out.extend(self.lower_interface_list(cid));
            }
        }
        out
    }

    fn lower_interface_list(&mut self, list_id: NodeId) -> Vec<InterfaceDecl> {
        let mut out = Vec::new();
        for cid in self.tree.child_nodes(list_id).collect::<Vec<_>>() {
            if self.tree.node(cid).kind == SyntaxKind::InterfaceDecl
                && let Some(d) = self.lower_interface_decl(cid) {
                    out.push(d);
                }
        }
        out
    }

    fn lower_interface_decl(&mut self, id: NodeId) -> Option<InterfaceDecl> {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let gen_sym = self.intern("<generic>");
        let dummy_subtype = || SubtypeInd {
            resolution: None,
            type_mark: vec![gen_sym],
            type_attr: None,
            range: None,
            index_constraints: Vec::new(),
            record_constraints: Vec::new(),
            span,
        };
        if let Some(SyntaxElement::Token(first_tok)) = elems.first() {
            match self.tok_kind(*first_tok) {
                SyntaxKind::KwType => {
                    let name = self.first_ident_after(&elems, SyntaxKind::KwType);
                    return Some(InterfaceDecl {
                        iface_kind: InterfaceKind::Type,
                        class: ObjectClass::Default,
                        names: vec![name],
                        mode: None,
                        subtype: dummy_subtype(),
                        default: None,
                        span,
                    });
                }
                SyntaxKind::KwPackage => {
                    let name = self.first_ident_after(&elems, SyntaxKind::KwPackage);
                    let mut uninst_pkg = Vec::new();
                    let mut saw_new = false;
                    for elem in &elems {
                        match elem {
                            SyntaxElement::Token(t) => match self.tok_kind(*t) {
                                SyntaxKind::KwNew => saw_new = true,
                                k if saw_new && uninst_pkg.is_empty() && k.is_ident_like() => {
                                    uninst_pkg.push(self.intern_tok(*t));
                                }
                                _ => {}
                            },
                            SyntaxElement::Node(nid)
                                if saw_new
                                    && uninst_pkg.is_empty()
                                    && self.tree.node(*nid).kind == SyntaxKind::SelectedName =>
                            {
                                uninst_pkg = self.extract_selected_name(*nid);
                            }
                            _ => {}
                        }
                    }
                    return Some(InterfaceDecl {
                        iface_kind: InterfaceKind::Package { uninst_pkg },
                        class: ObjectClass::Default,
                        names: vec![name],
                        mode: None,
                        subtype: dummy_subtype(),
                        default: None,
                        span,
                    });
                }
                SyntaxKind::KwFunction
                | SyntaxKind::KwProcedure
                | SyntaxKind::KwPure
                | SyntaxKind::KwImpure => {
                    let mut kind = SubprogKind::Procedure;
                    let mut name = self.intern("<subprog>");
                    let mut params = Vec::new();
                    let mut ret = None;
                    let mut expect_name = false;
                    let mut expect_ret = false;
                    let mut past_is = false;
                    for elem in &elems {
                        match elem {
                            SyntaxElement::Token(t) => match self.tok_kind(*t) {
                                SyntaxKind::KwFunction if !past_is => {
                                    kind = SubprogKind::Function;
                                    expect_name = true;
                                }
                                SyntaxKind::KwProcedure if !past_is => {
                                    kind = SubprogKind::Procedure;
                                    expect_name = true;
                                }
                                SyntaxKind::KwReturn if !past_is => expect_ret = true,
                                SyntaxKind::KwIs => {
                                    expect_ret = false;
                                    past_is = true;
                                }
                                k if expect_name
                                    && (k.is_ident_like() || k == SyntaxKind::StringLit) =>
                                {
                                    name = self.intern_tok(*t);
                                    expect_name = false;
                                }
                                k if expect_ret && k.is_ident_like() => {
                                    ret = Some(vec![self.intern_tok(*t)]);
                                    expect_ret = false;
                                }
                                _ => {}
                            },
                            SyntaxElement::Node(nid) => {
                                let nk = self.tree.node(*nid).kind;
                                if !past_is && nk == SyntaxKind::InterfaceList {
                                    params = self.lower_interface_list(*nid);
                                } else if expect_ret && nk == SyntaxKind::SelectedName {
                                    ret = Some(self.extract_selected_name(*nid));
                                    expect_ret = false;
                                }
                            }
                        }
                    }
                    return Some(InterfaceDecl {
                        iface_kind: InterfaceKind::Subprogram { kind, params, ret },
                        class: ObjectClass::Default,
                        names: vec![name],
                        mode: None,
                        subtype: dummy_subtype(),
                        default: None,
                        span,
                    });
                }
                _ => {}
            }
        }
        let mut class = ObjectClass::Default;
        let mut names = Vec::new();
        let mut mode = None;
        let mut subtype = None;
        let mut default = None;
        let mut past_colon = false;
        let mut past_assign = false;

        for elem in elems {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwConstant if !past_colon => class = ObjectClass::Constant,
                    SyntaxKind::KwSignal if !past_colon => class = ObjectClass::Signal,
                    SyntaxKind::KwVariable if !past_colon => class = ObjectClass::Variable,
                    SyntaxKind::KwFile if !past_colon => class = ObjectClass::File,
                    SyntaxKind::Colon => past_colon = true,
                    SyntaxKind::Assign => past_assign = true,
                    SyntaxKind::KwIn if past_colon && !past_assign => mode = Some(PortMode::In),
                    SyntaxKind::KwOut if past_colon && !past_assign => mode = Some(PortMode::Out),
                    SyntaxKind::KwInout if past_colon && !past_assign => {
                        mode = Some(PortMode::InOut)
                    }
                    SyntaxKind::KwBuffer if past_colon && !past_assign => {
                        mode = Some(PortMode::Buffer)
                    }
                    SyntaxKind::KwLinkage if past_colon && !past_assign => {
                        mode = Some(PortMode::Linkage)
                    }
                    k if !past_colon && k.is_ident_like() => names.push(self.intern_tok(t)),
                    _ => {}
                },
                SyntaxElement::Node(nid) => {
                    if self.tree.node(nid).kind == SyntaxKind::SubtypeIndication {
                        subtype = Some(self.lower_subtype_ind(nid));
                    } else if past_assign {
                        default = Some(self.lower_expr(nid));
                    }
                }
            }
        }

        Some(InterfaceDecl {
            iface_kind: InterfaceKind::Object,
            class,
            names,
            mode,
            subtype: subtype.unwrap_or_else(|| SubtypeInd {
                resolution: None,
                type_mark: vec![self.intern("<error>")],
                type_attr: None,
                range: None,
                index_constraints: Vec::new(),
                record_constraints: Vec::new(),
                span,
            }),
            default,
            span,
        })
    }

    fn lower_subtype_ind(&mut self, id: NodeId) -> SubtypeInd {
        let span = self.tree.node(id).span;
        let mut marks: Vec<Vec<Symbol>> = Vec::new();
        let mut range = None;
        let mut index_constraints = Vec::new();
        let mut record_constraints = Vec::new();
        let mut type_attr = None;
        let mut saw_tick = false;

        for elem in self.sig_children(id) {
            match elem {
                SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::Tick => {
                    saw_tick = true;
                }
                SyntaxElement::Token(t)
                    if saw_tick
                        && (self.tok_kind(t).is_ident_like()
                            || matches!(
                                self.tok_kind(t),
                                SyntaxKind::KwSubtype
                                    | SyntaxKind::KwRange
                                    | SyntaxKind::KwArray
                                    | SyntaxKind::KwRecord
                            )) =>
                {
                    type_attr = Some(self.intern_tok(t));
                    saw_tick = false;
                }
                SyntaxElement::Token(t) if self.tok_kind(t).is_ident_like() => {
                    marks.push(vec![self.intern_tok(t)]);
                    saw_tick = false;
                }
                SyntaxElement::Node(nid) => match self.tree.node(nid).kind {
                    SyntaxKind::SelectedName => marks.push(self.extract_selected_name(nid)),
                    SyntaxKind::RangeConstraint => {
                        if let Some(rn) = self
                            .tree
                            .child_nodes(nid)
                            .find(|&n| self.tree.node(n).kind == SyntaxKind::RangeExpr)
                        {
                            range = Some(self.lower_range_expr(rn));
                        }
                    }
                    SyntaxKind::IndexConstraint => {
                        self.lower_index_or_record_constraint(
                            nid,
                            &mut index_constraints,
                            &mut record_constraints,
                        );
                    }
                    _ => {}
                },
                _ => {}
            }
        }

        let (resolution, type_mark) = match marks.len() {
            0 => (None, vec![self.intern("<error>")]),
            1 => (None, marks.remove(0)),
            _ => (Some(marks.remove(0)), marks.remove(0)),
        };
        SubtypeInd {
            resolution,
            type_mark,
            type_attr,
            range,
            index_constraints,
            record_constraints,
            span,
        }
    }

    /// Lower `(1 to 8)` / `(open)` or a VHDL-2008 record element constraint
    /// `(adr(29 downto 0), dat(31 downto 0))`.
    fn lower_index_or_record_constraint(
        &mut self,
        id: NodeId,
        index_constraints: &mut Vec<Vec<RangeHir>>,
        record_constraints: &mut Vec<(Symbol, SubtypeInd)>,
    ) {
        let span = self.tree.node(id).span;
        let mut dims = Vec::new();
        let mut pending_field: Option<Symbol> = None;
        let mut field_indexes: Vec<Vec<RangeHir>> = Vec::new();
        let mut field_records: Vec<(Symbol, SubtypeInd)> = Vec::new();

        let flush_field = |_s: &mut Self,
                           pending_field: &mut Option<Symbol>,
                           field_indexes: &mut Vec<Vec<RangeHir>>,
                           field_records: &mut Vec<(Symbol, SubtypeInd)>,
                           record_constraints: &mut Vec<(Symbol, SubtypeInd)>,
                           span: forkline_base::Span| {
            if let Some(field) = pending_field.take() {
                record_constraints.push((
                    field,
                    SubtypeInd {
                        resolution: None,
                        type_mark: Vec::new(),
                        type_attr: None,
                        range: None,
                        index_constraints: std::mem::take(field_indexes),
                        record_constraints: std::mem::take(field_records),
                        span,
                    },
                ));
            }
        };

        for child in self.sig_children(id) {
            match child {
                SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwOpen => {
                    dims.push(RangeHir::Unconstrained {
                        type_mark: Vec::new(),
                        span: self.tree.token(t).span,
                    });
                }
                SyntaxElement::Token(t) if self.tok_kind(t).is_ident_like() => {
                    flush_field(
                        self,
                        &mut pending_field,
                        &mut field_indexes,
                        &mut field_records,
                        record_constraints,
                        span,
                    );
                    pending_field = Some(self.intern_tok(t));
                }
                SyntaxElement::Node(cn) if self.tree.node(cn).kind == SyntaxKind::RangeExpr => {
                    dims.push(self.lower_range_expr(cn));
                }
                SyntaxElement::Node(cn) if self.tree.node(cn).kind == SyntaxKind::IndexConstraint => {
                    if pending_field.is_some() {
                        self.lower_index_or_record_constraint(
                            cn,
                            &mut field_indexes,
                            &mut field_records,
                        );
                    } else {
                        self.lower_index_or_record_constraint(
                            cn,
                            index_constraints,
                            record_constraints,
                        );
                    }
                }
                _ => {}
            }
        }
        flush_field(
            self,
            &mut pending_field,
            &mut field_indexes,
            &mut field_records,
            record_constraints,
            span,
        );
        if !dims.is_empty() {
            index_constraints.push(dims);
        }
    }

    fn lower_range_expr(&mut self, id: NodeId) -> RangeHir {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let mut dir = None;
        let mut exprs = Vec::new();
        for elem in elems {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwTo => dir = Some(Dir::To),
                    SyntaxKind::KwDownto => dir = Some(Dir::Downto),
                    _ => {}
                },
                SyntaxElement::Node(nid) => exprs.push(self.lower_expr(nid)),
            }
        }
        if let (Some(d), Some(&lhs), Some(&rhs)) = (dir, exprs.first(), exprs.last()) {
            if exprs.len() >= 2 {
                // Handle `type_mark range a to b` (3 exprs -> take last two)
                let l = exprs[exprs.len() - 2];
                return RangeHir::Bounds {
                    lhs: l,
                    dir: d,
                    rhs,
                    span,
                };
            }
            return RangeHir::Bounds {
                lhs,
                dir: d,
                rhs,
                span,
            };
        }
        let expr = exprs
            .into_iter()
            .next()
            .unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span));
        RangeHir::Attr { expr, span }
    }

    // -------------------------------------------------------------------------
    // Declarations
    // -------------------------------------------------------------------------

    fn lower_decl(&mut self, id: NodeId) -> Option<Decl> {
        let span = self.tree.node(id).span;
        match self.tree.node(id).kind {
            SyntaxKind::SignalDecl => {
                let (names, subtype, init) = self.lower_object_decl_parts(id);
                let kind = self.sig_children(id).into_iter().find_map(|e| match e {
                    SyntaxElement::Token(t) => match self.tok_kind(t) {
                        SyntaxKind::KwBus => Some(SignalKind::Bus),
                        SyntaxKind::KwRegister => Some(SignalKind::Register),
                        _ => None,
                    },
                    _ => None,
                });
                Some(Decl::Signal {
                    names,
                    subtype,
                    init,
                    kind,
                    span,
                })
            }
            SyntaxKind::ConstantDecl => {
                let (names, subtype, init) = self.lower_object_decl_parts(id);
                Some(Decl::Constant {
                    names,
                    subtype,
                    init,
                    span,
                })
            }
            SyntaxKind::VariableDecl => {
                let shared = self
                    .tree
                    .sig_tokens(id)
                    .any(|t| self.tok_kind(t) == SyntaxKind::KwShared);
                let (names, subtype, init) = self.lower_object_decl_parts(id);
                Some(Decl::Variable {
                    shared,
                    names,
                    subtype,
                    init,
                    span,
                })
            }
            SyntaxKind::FileDecl => {
                let (names, subtype, _) = self.lower_object_decl_parts(id);
                let mut open_mode: Option<ExprId> = None;
                let mut open_path: Option<ExprId> = None;
                let mut after_open = false;
                let mut after_is = false;
                let mut vhdl87_out = false;
                for child in self.sig_children(id) {
                    match child {
                        SyntaxElement::Token(t) => match self.tok_kind(t) {
                            SyntaxKind::KwOpen => {
                                after_open = true;
                                after_is = false;
                            }
                            SyntaxKind::KwIs => {
                                after_is = true;
                                after_open = false;
                            }
                            SyntaxKind::KwOut if after_is => {
                                vhdl87_out = true;
                            }
                            _ => {}
                        },
                        SyntaxElement::Node(n) => {
                            if self.tree.node(n).kind == SyntaxKind::SubtypeIndication {
                                continue;
                            }
                            if after_open && open_mode.is_none() {
                                open_mode = Some(self.lower_expr(n));
                            } else if after_is && open_path.is_none() {
                                open_path = Some(self.lower_expr(n));
                            }
                        }
                    }
                }
                if open_mode.is_none() && vhdl87_out {
                    let wm = self.intern("write_mode");
                    open_mode = Some(self.hir.alloc_expr(Expr::Name(wm), span));
                }
                Some(Decl::File {
                    names,
                    subtype,
                    open_mode,
                    open_path,
                    span,
                })
            }
            SyntaxKind::PackageInstDecl => Some(Decl::PackageInst(self.lower_package_inst(id))),
            SyntaxKind::PackageDecl => Some(Decl::Package(self.lower_package(id))),
            SyntaxKind::TypeDecl => Some(self.lower_type_decl(id)),
            SyntaxKind::SubtypeDecl => {
                let elems = self.sig_children(id);
                let name = self.first_ident_after(&elems, SyntaxKind::KwSubtype);
                let ind = self
                    .tree
                    .child_nodes(id)
                    .find(|&n| self.tree.node(n).kind == SyntaxKind::SubtypeIndication)
                    .map(|n| self.lower_subtype_ind(n))
                    .unwrap_or_else(|| SubtypeInd {
                        resolution: None,
                        type_mark: vec![self.intern("<error>")],
                        type_attr: None,
                        range: None,
                        index_constraints: Vec::new(),
                        record_constraints: Vec::new(),
                        span,
                    });
                Some(Decl::Subtype { name, ind, span })
            }
            SyntaxKind::ComponentDecl => {
                let elems = self.sig_children(id);
                let name = self.first_ident_after(&elems, SyntaxKind::KwComponent);
                let mut generics = Vec::new();
                let mut ports = Vec::new();
                for cn in self.tree.child_nodes(id).collect::<Vec<_>>() {
                    match self.tree.node(cn).kind {
                        SyntaxKind::GenericClause => generics = self.lower_clause_interfaces(cn),
                        SyntaxKind::PortClause => ports = self.lower_clause_interfaces(cn),
                        _ => {}
                    }
                }
                Some(Decl::Component {
                    name,
                    generics,
                    ports,
                    span,
                })
            }
            SyntaxKind::SubprogramDecl | SyntaxKind::SubprogramBody => {
                Some(self.lower_subprogram(id))
            }
            SyntaxKind::SubprogramInstDecl => Some(self.lower_subprogram_inst(id)),
            SyntaxKind::AliasDecl => Some(self.lower_alias_decl(id)),
            SyntaxKind::AttributeDecl => {
                let elems = self.sig_children(id);
                let name = self.first_ident_after(&elems, SyntaxKind::KwAttribute);
                let mut tm = Vec::new();
                let mut past_colon = false;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::Colon => {
                            past_colon = true;
                        }
                        SyntaxElement::Token(t)
                            if past_colon && self.tok_kind(t).is_ident_like() =>
                        {
                            tm.push(self.intern_tok(t));
                        }
                        SyntaxElement::Node(nid)
                            if past_colon && self.tree.node(nid).kind == SyntaxKind::SelectedName =>
                        {
                            tm = self.extract_selected_name(nid);
                        }
                        _ => {}
                    }
                }
                Some(Decl::AttributeDecl {
                    name,
                    type_mark: tm,
                    span,
                })
            }
            SyntaxKind::AttributeSpec => Some(self.lower_attribute_spec(id)),
            SyntaxKind::UseClause => Some(Decl::Use(self.lower_use_clause(id))),
            _ => None,
        }
    }

    fn lower_object_decl_parts(&mut self, id: NodeId) -> (Vec<Symbol>, SubtypeInd, Option<ExprId>) {
        let span = self.tree.node(id).span;
        let mut names = Vec::new();
        let mut subtype = None;
        let mut init = None;
        let mut past_colon = false;
        let mut past_assign = false;

        for elem in self.sig_children(id) {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::Colon => past_colon = true,
                    SyntaxKind::Assign => past_assign = true,
                    k if !past_colon && k.is_ident_like() => names.push(self.intern_tok(t)),
                    _ => {}
                },
                SyntaxElement::Node(nid) => {
                    if self.tree.node(nid).kind == SyntaxKind::SubtypeIndication {
                        subtype = Some(self.lower_subtype_ind(nid));
                    } else if past_assign {
                        init = Some(self.lower_expr(nid));
                    }
                }
            }
        }
        (
            names,
            subtype.unwrap_or_else(|| SubtypeInd {
                resolution: None,
                type_mark: vec![self.intern("<error>")],
                type_attr: None,
                range: None,
                index_constraints: Vec::new(),
                record_constraints: Vec::new(),
                span,
            }),
            init,
        )
    }

    fn lower_type_decl(&mut self, id: NodeId) -> Decl {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let name = self.first_ident_after(&elems, SyntaxKind::KwType);
        let mut def = None;

        for cn in self.tree.child_nodes(id).collect::<Vec<_>>() {
            match self.tree.node(cn).kind {
                SyntaxKind::EnumTypeDef => {
                    let mut lits = Vec::new();
                    for tid in self.tree.sig_tokens(cn).collect::<Vec<_>>() {
                        let k = self.tok_kind(tid);
                        if k.is_ident_like() {
                            let raw = self.tok_text(tid).to_owned();
                            let sym = self.intern(&raw);
                            lits.push(EnumLit::Ident { sym, raw });
                        } else if k == SyntaxKind::CharLit
                            && let Some(ch) = self.tok_text(tid).chars().nth(1) {
                                lits.push(EnumLit::Char(ch));
                            }
                    }
                    def = Some(TypeDef::Enum(lits));
                }
                SyntaxKind::RangeTypeDef => {
                    if let Some(rn) = self
                        .tree
                        .child_nodes(cn)
                        .find(|&n| self.tree.node(n).kind == SyntaxKind::RangeExpr)
                    {
                        def = Some(TypeDef::Range(self.lower_range_expr(rn)));
                    }
                }
                SyntaxKind::PhysicalTypeDef => {
                    let rn = self
                        .tree
                        .child_nodes(cn)
                        .find(|&n| self.tree.node(n).kind == SyntaxKind::RangeExpr)
                        .map(|n| self.lower_range_expr(n))
                        .unwrap_or(RangeHir::Attr {
                            expr: self.hir.alloc_expr(Expr::Error, span),
                            span,
                        });
                    let mut base_unit = self.intern("fs");
                    let mut units = Vec::new();
                    let ce = self.sig_children(cn);
                    let mut i = 0;
                    while i < ce.len() {
                        if matches!(ce[i], SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwUnits)
                        {
                            i += 1;
                            if let Some(&SyntaxElement::Token(t)) = ce.get(i) {
                                base_unit = self.intern_tok(t);
                            }
                            break;
                        }
                        i += 1;
                    }
                    // Secondary units: `ident = expr;`
                    while i < ce.len() {
                        if let (
                            Some(&SyntaxElement::Token(t_name)),
                            Some(&SyntaxElement::Token(t_eq)),
                            Some(&SyntaxElement::Node(n_val)),
                        ) = (ce.get(i), ce.get(i + 1), ce.get(i + 2))
                            && self.tok_kind(t_name).is_ident_like()
                                && self.tok_kind(t_eq) == SyntaxKind::Eq
                            {
                                let u = self.intern_tok(t_name);
                                let v = self.lower_expr(n_val);
                                units.push((u, v));
                                i += 3;
                                continue;
                            }
                        i += 1;
                    }
                    def = Some(TypeDef::Physical {
                        range: rn,
                        base_unit,
                        units,
                    });
                }
                SyntaxKind::ArrayTypeDef => {
                    let mut indices = Vec::new();
                    let mut elem_ty = None;
                    let ce = self.sig_children(cn);
                    let mut idx_pos = 0;
                    while idx_pos < ce.len() {
                        match ce[idx_pos] {
                            SyntaxElement::Node(nid) => match self.tree.node(nid).kind {
                                SyntaxKind::RangeExpr => indices.push(self.lower_range_expr(nid)),
                                SyntaxKind::SelectedName => {
                                    let tm = self.extract_selected_name(nid);
                                    let is_unconstrained = matches!(
                                        ce.get(idx_pos + 1),
                                        Some(&SyntaxElement::Token(t2))
                                            if self.tok_kind(t2) == SyntaxKind::KwRange
                                    );
                                    if is_unconstrained {
                                        // Unconstrained `type_mark range <>`
                                        indices.push(RangeHir::Unconstrained {
                                            type_mark: tm,
                                            span: self.tree.node(nid).span,
                                        });
                                    } else if let Some(&last_sym) = tm.last() {
                                        // Constrained discrete type mark: e.g. `array (enum_t) of T`
                                        let sp = self.tree.node(nid).span;
                                        let e = self.hir.alloc_expr(Expr::Name(last_sym), sp);
                                        indices.push(RangeHir::Attr { expr: e, span: sp });
                                    }
                                }
                                SyntaxKind::SubtypeIndication => {
                                    elem_ty = Some(self.lower_subtype_ind(nid));
                                }
                                _ => {}
                            },
                            SyntaxElement::Token(t)
                                if self.tok_kind(t).is_ident_like()
                                    && matches!(
                                        ce.get(idx_pos + 1),
                                        Some(&SyntaxElement::Token(t2))
                                            if self.tok_kind(t2) == SyntaxKind::KwRange
                                    ) =>
                            {
                                let tm = vec![self.intern_tok(t)];
                                indices.push(RangeHir::Unconstrained {
                                    type_mark: tm,
                                    span: self.tok_span(t),
                                });
                            }
                            _ => {}
                        }
                        idx_pos += 1;
                    }
                    def = Some(TypeDef::Array {
                        indices,
                        elem: elem_ty.unwrap_or_else(|| SubtypeInd {
                            resolution: None,
                            type_mark: vec![self.intern("<error>")],
                            type_attr: None,
                            range: None,
                            index_constraints: Vec::new(),
                            record_constraints: Vec::new(),
                            span,
                        }),
                    });
                }
                SyntaxKind::RecordTypeDef => {
                    let mut fields = Vec::new();
                    for fnid in self.tree.child_nodes(cn).collect::<Vec<_>>() {
                        if self.tree.node(fnid).kind == SyntaxKind::RecordField {
                            let (fnames, fsub, _) = self.lower_object_decl_parts(fnid);
                            fields.push(RecordFieldHir {
                                names: fnames,
                                subtype: fsub,
                                span: self.tree.node(fnid).span,
                            });
                        }
                    }
                    def = Some(TypeDef::Record(fields));
                }
                SyntaxKind::AccessTypeDef => {
                    if let Some(sub) = self
                        .tree
                        .child_nodes(cn)
                        .find(|&n| self.tree.node(n).kind == SyntaxKind::SubtypeIndication)
                        .map(|n| self.lower_subtype_ind(n))
                    {
                        def = Some(TypeDef::Access(sub));
                    }
                }
                SyntaxKind::FileTypeDef => {
                    let mut tm = Vec::new();
                    for el in self.sig_children(cn) {
                        match el {
                            SyntaxElement::Node(nid)
                                if self.tree.node(nid).kind == SyntaxKind::SelectedName =>
                            {
                                tm = self.extract_selected_name(nid);
                            }
                            SyntaxElement::Token(t) if self.tok_kind(t).is_ident_like() => {
                                tm.push(self.intern_tok(t));
                            }
                            _ => {}
                        }
                    }
                    def = Some(TypeDef::FileOf(tm));
                }
                SyntaxKind::ProtectedTypeDecl => {
                    let pdecls = self
                        .tree
                        .child_nodes(cn)
                        .collect::<Vec<_>>()
                        .into_iter()
                        .filter_map(|n| self.lower_decl(n))
                        .collect();
                    def = Some(TypeDef::ProtectedDecl(pdecls));
                }
                SyntaxKind::ProtectedTypeBody => {
                    let pdecls = self
                        .tree
                        .child_nodes(cn)
                        .collect::<Vec<_>>()
                        .into_iter()
                        .filter_map(|n| self.lower_decl(n))
                        .collect();
                    def = Some(TypeDef::ProtectedBody(pdecls));
                }
                _ => {}
            }
        }

        Decl::Type { name, def, span }
    }

    fn lower_subprogram(&mut self, id: NodeId) -> Decl {
        let span = self.tree.node(id).span;
        let is_body = self.tree.node(id).kind == SyntaxKind::SubprogramBody;
        let elems = self.sig_children(id);
        let mut pure = true;
        let mut kind = SubprogKind::Procedure;
        let mut name = self.intern("<subprog>");
        let mut generics = Vec::new();
        let mut params = Vec::new();
        let mut ret = None;
        let mut decls = Vec::new();
        let mut body = Vec::new();

        let mut expect_name = false;
        let mut expect_ret = false;
        let mut in_generic_list = false;
        let mut in_is = false;
        let mut in_begin = false;

        for elem in elems {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwImpure => pure = false,
                    SyntaxKind::KwFunction if !in_is => {
                        kind = SubprogKind::Function;
                        expect_name = true;
                    }
                    SyntaxKind::KwProcedure if !in_is => {
                        kind = SubprogKind::Procedure;
                        expect_name = true;
                    }
                    SyntaxKind::KwGeneric if !in_is => {
                        in_generic_list = true;
                    }
                    SyntaxKind::RParen if !in_is && in_generic_list => {
                        in_generic_list = false;
                    }
                    SyntaxKind::KwParameter if !in_is => {
                        in_generic_list = false;
                    }
                    SyntaxKind::KwReturn if !in_is => expect_ret = true,
                    SyntaxKind::KwIs => {
                        expect_ret = false;
                        in_generic_list = false;
                        in_is = true;
                    }
                    SyntaxKind::KwBegin => in_begin = true,
                    k if expect_name && (k.is_ident_like() || k == SyntaxKind::StringLit) => {
                        name = self.intern_tok(t);
                        expect_name = false;
                    }
                    k if expect_ret && k.is_ident_like() => {
                        ret = Some(vec![self.intern_tok(t)]);
                        expect_ret = false;
                    }
                    _ => {}
                },
                SyntaxElement::Node(nid) => {
                    let nk = self.tree.node(nid).kind;
                    if !in_is && nk == SyntaxKind::InterfaceList {
                        if in_generic_list {
                            generics = self.lower_interface_list(nid);
                        } else {
                            params = self.lower_interface_list(nid);
                        }
                    } else if expect_ret && nk == SyntaxKind::SelectedName {
                        ret = Some(self.extract_selected_name(nid));
                        expect_ret = false;
                    } else if in_begin {
                        if let Some(s) = self.lower_seq_stmt(nid) {
                            body.push(s);
                        }
                    } else if in_is
                        && let Some(d) = self.lower_decl(nid)
                    {
                        decls.push(d);
                    }
                }
            }
        }

        Decl::Subprogram {
            kind,
            pure,
            name,
            generics,
            params,
            ret,
            decls,
            body: if is_body { Some(body) } else { None },
            span,
        }
    }

    fn lower_subprogram_inst(&mut self, id: NodeId) -> Decl {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let mut kind = SubprogKind::Procedure;
        let mut name = self.intern("<subprog_inst>");
        let mut uninst = Vec::new();
        let mut generic_map = Vec::new();
        let mut expect_name = false;
        let mut saw_new = false;
        for elem in elems {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwFunction if !saw_new => {
                        kind = SubprogKind::Function;
                        expect_name = true;
                    }
                    SyntaxKind::KwProcedure if !saw_new => {
                        kind = SubprogKind::Procedure;
                        expect_name = true;
                    }
                    SyntaxKind::KwNew => saw_new = true,
                    k if expect_name && (k.is_ident_like() || k == SyntaxKind::StringLit) => {
                        name = self.intern_tok(t);
                        expect_name = false;
                    }
                    k if saw_new
                        && uninst.is_empty()
                        && (k.is_ident_like() || k == SyntaxKind::StringLit) =>
                    {
                        uninst.push(self.intern_tok(t));
                    }
                    _ => {}
                },
                SyntaxElement::Node(nid) => match self.tree.node(nid).kind {
                    SyntaxKind::SelectedName if saw_new && uninst.is_empty() => {
                        uninst = self.extract_selected_name(nid);
                    }
                    SyntaxKind::GenericMapAspect => {
                        generic_map = self.lower_map_aspect(nid);
                    }
                    _ => {}
                },
            }
        }
        Decl::SubprogInst {
            kind,
            name,
            uninst,
            generic_map,
            span,
        }
    }

    fn lower_alias_decl(&mut self, id: NodeId) -> Decl {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let mut name = None;
        let mut saw_alias = false;
        let mut subtype = None;
        let mut target = None;
        let mut signature = None;
        let mut past_is = false;

        for elem in elems {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwAlias => saw_alias = true,
                    SyntaxKind::KwIs => past_is = true,
                    k if saw_alias
                        && name.is_none()
                        && !past_is
                        && (k.is_ident_like()
                            || k == SyntaxKind::StringLit
                            || k == SyntaxKind::CharLit) =>
                    {
                        name = Some(self.intern_tok(t));
                    }
                    _ => {}
                },
                SyntaxElement::Node(nid) => {
                    let nk = self.tree.node(nid).kind;
                    if !past_is && nk == SyntaxKind::SubtypeIndication {
                        subtype = Some(self.lower_subtype_ind(nid));
                    } else if nk == SyntaxKind::Signature {
                        signature = Some(self.lower_signature(nid));
                    } else if past_is {
                        if let Some(sig_cn) = self
                            .tree
                            .child_nodes(nid)
                            .find(|&cn| self.tree.node(cn).kind == SyntaxKind::Signature)
                        {
                            signature = Some(self.lower_signature(sig_cn));
                        }
                        target = Some(self.lower_expr(nid));
                    }
                }
            }
        }

        Decl::Alias {
            name: name.unwrap_or_else(|| self.intern("<error>")),
            subtype,
            target: target.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
            signature,
            span,
        }
    }

    fn lower_signature(&mut self, id: NodeId) -> AliasSignatureHir {
        let mut params = Vec::new();
        let mut ret = None;
        let mut past_return = false;
        for elem in self.sig_children(id) {
            match elem {
                SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwReturn => {
                    past_return = true;
                }
                SyntaxElement::Node(nid) if self.tree.node(nid).kind == SyntaxKind::SelectedName => {
                    let tm = self.extract_selected_name(nid);
                    if past_return {
                        ret = Some(tm);
                    } else {
                        params.push(tm);
                    }
                }
                SyntaxElement::Token(t) if self.tok_kind(t).is_ident_like() => {
                    let tm = vec![self.intern_tok(t)];
                    if past_return {
                        ret = Some(tm);
                    } else {
                        params.push(tm);
                    }
                }
                _ => {}
            }
        }
        AliasSignatureHir { params, ret }
    }

    fn lower_attribute_spec(&mut self, id: NodeId) -> Decl {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let attr = self.first_ident_after(&elems, SyntaxKind::KwAttribute);
        let mut targets = Vec::new();
        let mut entity_class = self.intern("unknown");
        let mut expr = None;
        let mut phase = 0u8; // 0: before of, 1: targets, 2: class, 3: expr

        for elem in elems {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwOf if phase == 0 => phase = 1,
                    SyntaxKind::Colon if phase == 1 => phase = 2,
                    SyntaxKind::KwIs if phase == 2 => phase = 3,
                    k if phase == 1
                        && (k.is_ident_like()
                            || k == SyntaxKind::StringLit
                            || k == SyntaxKind::CharLit
                            || k == SyntaxKind::KwAll
                            || k == SyntaxKind::KwOthers) =>
                    {
                        targets.push(self.intern_tok(t));
                    }
                    _ if phase == 2 => {
                        entity_class = self.intern_tok(t);
                    }
                    _ => {}
                },
                SyntaxElement::Node(nid) if phase == 3 => {
                    expr = Some(self.lower_expr(nid));
                }
                _ => {}
            }
        }

        Decl::AttributeSpec {
            attr,
            targets,
            entity_class,
            expr: expr.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
            span,
        }
    }

    // -------------------------------------------------------------------------
    // Concurrent Statements
    // -------------------------------------------------------------------------

    /// Simple name after the last top-level `end` in `elems`.
    ///
    /// Nested `end` tokens live inside child nodes, so they do not appear here.
    /// Keywords that may sit between `end` and the name (`end package body foo`)
    /// are skipped. A semicolon is ignored. Any other top-level token leaves the
    /// "after end" window.
    fn trailing_end_name(&mut self, elems: &[SyntaxElement]) -> Option<Symbol> {
        let mut after_end = false;
        let mut name = None;
        for elem in elems {
            let SyntaxElement::Token(t) = elem else {
                continue;
            };
            let k = self.tok_kind(*t);
            if k == SyntaxKind::KwEnd {
                after_end = true;
                name = None;
                continue;
            }
            if !after_end {
                continue;
            }
            match k {
                SyntaxKind::KwPackage
                | SyntaxKind::KwBody
                | SyntaxKind::KwProcess
                | SyntaxKind::KwPostponed
                | SyntaxKind::KwLoop
                | SyntaxKind::KwIf
                | SyntaxKind::KwCase
                | SyntaxKind::KwBlock
                | SyntaxKind::KwGenerate
                | SyntaxKind::KwEntity
                | SyntaxKind::KwArchitecture
                | SyntaxKind::KwConfiguration
                | SyntaxKind::KwContext => {}
                SyntaxKind::Semi => {}
                k if k.is_ident_like() => {
                    name = Some(self.intern_tok(*t));
                }
                _ => {
                    after_end = false;
                }
            }
        }
        name
    }

    fn extract_optional_label(&mut self, elems: &[SyntaxElement]) -> Option<Symbol> {
        if let (Some(&SyntaxElement::Token(t0)), Some(&SyntaxElement::Token(t1))) =
            (elems.first(), elems.get(1))
            && self.tok_kind(t0).is_ident_like() && self.tok_kind(t1) == SyntaxKind::Colon {
                return Some(self.intern_tok(t0));
            }
        None
    }

    fn lower_conc_stmt(&mut self, id: NodeId) -> Option<ConcStmt> {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);
        let label = self.extract_optional_label(&elems);

        match self.tree.node(id).kind {
            SyntaxKind::ProcessStmt => {
                let mut sensitivity = Sensitivity::None;
                let mut decls = Vec::new();
                let mut body = Vec::new();
                let mut in_begin = false;
                // Leading `postponed process` (not the optional `end postponed process`).
                let end_label = self.trailing_end_name(&elems);
                let postponed = {
                    let mut seen_process = false;
                    let mut post = false;
                    for elem in &elems {
                        if let SyntaxElement::Token(t) = elem {
                            match self.tok_kind(*t) {
                                SyntaxKind::KwProcess => seen_process = true,
                                SyntaxKind::KwPostponed if !seen_process => post = true,
                                SyntaxKind::KwBegin => break,
                                _ => {}
                            }
                        }
                    }
                    post
                };

                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwBegin => {
                            in_begin = true;
                        }
                        SyntaxElement::Node(nid) => match self.tree.node(nid).kind {
                            SyntaxKind::SensitivityList => {
                                if self
                                    .tree
                                    .sig_tokens(nid)
                                    .any(|t| self.tok_kind(t) == SyntaxKind::KwAll)
                                {
                                    sensitivity = Sensitivity::All;
                                } else {
                                    let list = self
                                        .tree
                                        .child_nodes(nid)
                                        .collect::<Vec<_>>()
                                        .into_iter()
                                        .map(|n| self.lower_expr(n))
                                        .collect();
                                    sensitivity = Sensitivity::List(list);
                                }
                            }
                            _ => {
                                if in_begin {
                                    if let Some(s) = self.lower_seq_stmt(nid) {
                                        body.push(s);
                                    }
                                } else if let Some(d) = self.lower_decl(nid) {
                                    decls.push(d);
                                }
                            }
                        },
                        _ => {}
                    }
                }
                Some(ConcStmt::Process {
                    label,
                    end_label,
                    postponed,
                    sensitivity,
                    decls,
                    body,
                    span,
                })
            }
            SyntaxKind::ConcurrentSigAssign => {
                let (target, waveforms) = self.lower_sig_assign_parts(&elems, span);
                let guarded = elems.iter().any(|e| {
                    matches!(e, SyntaxElement::Token(t) if self.tok_kind(*t) == SyntaxKind::KwGuarded)
                });
                if guarded {
                    // IEEE 1076 §11.6: `if GUARD then <assign> else <target> <= null; end if;`
                    // sensitive to GUARD and the signals read. The kernel ignores the
                    // implicit null transaction when the target is not a guarded signal.
                    let gsym = self.intern("guard");
                    let cond = self.hir.alloc_expr(Expr::Name(gsym), span);
                    let null_v = self.hir.alloc_expr(Expr::Null, span);
                    let body = vec![SeqStmt::If {
                        cond,
                        then_stmts: vec![SeqStmt::SigAssign {
                            target,
                            waveforms,
                            span,
                        }],
                        elsifs: Vec::new(),
                        else_stmts: vec![SeqStmt::SigAssign {
                            target,
                            waveforms: vec![CondWaveform {
                                value: Some(null_v),
                                after: None,
                                extra_elems: Vec::new(),
                                delay_mode: DelayMode::Inertial,
                                cond: None,
                            }],
                            span,
                        }],
                        span,
                    }];
                    return Some(ConcStmt::Process {
                        label,
                        end_label: None,
                        postponed: false,
                        sensitivity: Sensitivity::All,
                        decls: Vec::new(),
                        body,
                        span,
                    });
                }
                Some(ConcStmt::SigAssign {
                    label,
                    target,
                    waveforms,
                    span,
                })
            }
            SyntaxKind::SelectedSigAssign => Some(self.lower_selected_assign(label, &elems, span)),
            SyntaxKind::InstantiationStmt => Some(self.lower_instantiation(label, &elems, span)),
            SyntaxKind::ForGenerateStmt => Some(self.lower_for_generate(label, &elems, span)),
            SyntaxKind::IfGenerateStmt => Some(self.lower_if_generate(label, &elems, span)),
            SyntaxKind::CaseGenerateStmt => Some(self.lower_case_generate(label, &elems, span)),
            SyntaxKind::BlockStmt => {
                let mut b_generics = Vec::new();
                let mut b_generic_map = Vec::new();
                let mut b_ports = Vec::new();
                let mut b_port_map = Vec::new();
                let mut decls = Vec::new();
                let mut config_specs = Vec::new();
                let mut stmts = Vec::new();
                let mut guard = None;
                let mut in_begin = false;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwBegin => {
                            in_begin = true;
                        }
                        SyntaxElement::Node(nid) => {
                            if in_begin {
                                if let Some(s) = self.lower_conc_stmt(nid) {
                                    stmts.push(s);
                                }
                            } else {
                                match self.tree.node(nid).kind {
                                    SyntaxKind::GenericClause => {
                                        b_generics = self.lower_clause_interfaces(nid);
                                    }
                                    SyntaxKind::GenericMapAspect => {
                                        b_generic_map = self.lower_map_aspect(nid);
                                    }
                                    SyntaxKind::PortClause => {
                                        b_ports = self.lower_clause_interfaces(nid);
                                    }
                                    SyntaxKind::PortMapAspect => {
                                        b_port_map = self.lower_map_aspect(nid);
                                    }
                                    k if is_expr_kind(k) && guard.is_none() => {
                                        guard = Some(self.lower_expr(nid));
                                    }
                                    SyntaxKind::ConfigSpec => {
                                        config_specs.push(self.lower_comp_config(nid));
                                    }
                                    _ => {
                                        if let Some(d) = self.lower_decl(nid) {
                                            decls.push(d);
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if !b_generics.is_empty() {
                    let mut synth = Vec::new();
                    let mut flat: Vec<(Symbol, InterfaceKind, SubtypeInd, Option<ExprId>)> =
                        Vec::new();
                    for g in &b_generics {
                        for &gn in &g.names {
                            flat.push((gn, g.iface_kind.clone(), g.subtype.clone(), g.default));
                        }
                    }
                    let mut mapped: Vec<Option<ExprId>> = vec![None; flat.len()];
                    for (pos, assoc) in b_generic_map.iter().enumerate() {
                        let fidx_opt = assoc
                            .formal
                            .and_then(|fe| match self.hir.expr(fe).kind {
                                Expr::Name(fs) => flat.iter().position(|x| x.0 == fs),
                                _ => None,
                            })
                            .or_else(|| (pos < flat.len()).then_some(pos));
                        if let Some(fi) = fidx_opt {
                            mapped[fi] = assoc.actual;
                        }
                    }
                    for (idx, (gn, ikind, gsub, gdef)) in flat.into_iter().enumerate() {
                        match ikind {
                            InterfaceKind::Type => {
                                if let Some(ae) = mapped[idx] {
                                    let mut tm = Vec::new();
                                    let mut cur = ae;
                                    loop {
                                        match self.hir.expr(cur).kind {
                                            Expr::Name(s) => {
                                                tm.push(s);
                                                break;
                                            }
                                            Expr::Selected { prefix, field } => {
                                                tm.push(field);
                                                cur = prefix;
                                            }
                                            _ => break,
                                        }
                                    }
                                    tm.reverse();
                                    if !tm.is_empty() {
                                        synth.push(Decl::Subtype {
                                            name: gn,
                                            ind: SubtypeInd {
                                                resolution: None,
                                                type_mark: tm,
                                                type_attr: None,
                                                range: None,
                                                index_constraints: Vec::new(),
                                                record_constraints: Vec::new(),
                                                span,
                                            },
                                            span,
                                        });
                                    }
                                }
                            }
                            InterfaceKind::Object => {
                                let init = mapped[idx].or(gdef);
                                synth.push(Decl::Constant {
                                    names: vec![gn],
                                    subtype: gsub,
                                    init,
                                    span,
                                });
                            }
                            _ => {}
                        }
                    }
                    synth.extend(decls);
                    decls = synth;
                }
                if let Some(_gexpr) = guard {
                    // IEEE 1076 §11.2: implicit BOOLEAN signal GUARD in the
                    // block declarative part. The kernel, not a driver, keeps
                    // it equal to the guard expression (§14.7.3.2).
                    let gsym = self.intern("guard");
                    let bool_sym = self.intern("boolean");
                    let mut with_guard = vec![Decl::Signal {
                        names: vec![gsym],
                        subtype: SubtypeInd {
                            resolution: None,
                            type_mark: vec![bool_sym],
                            type_attr: None,
                            range: None,
                            index_constraints: Vec::new(),
                            record_constraints: Vec::new(),
                            span,
                        },
                        init: None,
                        kind: None,
                        span,
                    }];
                    with_guard.extend(decls);
                    decls = with_guard;
                }
                Some(ConcStmt::Block {
                    label,
                    guard,
                    ports: b_ports,
                    port_map: b_port_map,
                    decls,
                    config_specs,
                    stmts,
                    span,
                })
            }
            SyntaxKind::ConcurrentAssertStmt => {
                let mut cond = None;
                let mut report = None;
                let mut severity = None;
                let mut phase = 0u8;
                let mut seen_assert = false;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) => match self.tok_kind(t) {
                            SyntaxKind::KwAssert => {
                                seen_assert = true;
                                phase = 0;
                            }
                            SyntaxKind::KwReport => phase = 1,
                            SyntaxKind::KwSeverity => phase = 2,
                            _ => {}
                        },
                        SyntaxElement::Node(nid) if seen_assert => {
                            let e = self.lower_expr(nid);
                            match phase {
                                0 => cond = Some(e),
                                1 => report = Some(e),
                                _ => severity = Some(e),
                            }
                        }
                        _ => {}
                    }
                }
                Some(ConcStmt::Assert {
                    label,
                    cond: cond.unwrap_or_else(|| {
                        let true_sym = self.intern("true");
                        self.hir.alloc_expr(Expr::Name(true_sym), span)
                    }),
                    report,
                    severity,
                    span,
                })
            }
            SyntaxKind::ConcurrentCallStmt => {
                let expr = self
                    .tree
                    .child_nodes(id)
                    .next()
                    .map(|n| self.lower_expr(n))
                    .unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span));
                Some(ConcStmt::Call { label, expr, span })
            }
            _ => None,
        }
    }

    fn lower_sig_assign_parts(
        &mut self,
        elems: &[SyntaxElement],
        span: Span,
    ) -> (ExprId, Vec<CondWaveform>) {
        let mut target = None;
        let mut waveforms = Vec::new();
        let mut past_le = false;
        let mut delay_mode = DelayMode::Inertial;
        let mut pending_wf: Option<LoweredWaveform> = None;

        let mut i = 0;
        while i < elems.len() {
            match elems[i] {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::Le => past_le = true,
                    SyntaxKind::KwTransport if past_le => {
                        delay_mode = DelayMode::Transport;
                    }
                    SyntaxKind::KwReject if past_le => {
                        if let Some(&SyntaxElement::Node(rej_n)) = elems.get(i + 1) {
                            delay_mode = DelayMode::RejectInertial(self.lower_expr(rej_n));
                            i += 2;
                            continue;
                        }
                    }
                    SyntaxKind::KwWhen if past_le => {
                        if let Some(&SyntaxElement::Node(cond_n)) = elems.get(i + 1) {
                            let cond = self.lower_expr(cond_n);
                            if let Some((val, after, extra_elems)) = pending_wf.take() {
                                waveforms.push(CondWaveform {
                                    value: val,
                                    after,
                                    extra_elems,
                                    delay_mode: delay_mode.clone(),
                                    cond: Some(cond),
                                });
                            }
                            i += 2;
                            continue;
                        }
                    }
                    _ => {}
                },
                SyntaxElement::Node(nid) => {
                    if !past_le {
                        target = Some(self.lower_expr(nid));
                    } else if self.tree.node(nid).kind == SyntaxKind::Waveform {
                        if let Some((val, after, extra_elems)) = pending_wf.take() {
                            waveforms.push(CondWaveform {
                                value: val,
                                after,
                                extra_elems,
                                delay_mode: delay_mode.clone(),
                                cond: None,
                            });
                        }
                        pending_wf = Some(self.lower_waveform(nid));
                    }
                }
            }
            i += 1;
        }
        if let Some((val, after, extra_elems)) = pending_wf.take() {
            waveforms.push(CondWaveform {
                value: val,
                after,
                extra_elems,
                delay_mode,
                cond: None,
            });
        }
        (
            target.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
            waveforms,
        )
    }

    fn lower_waveform(&mut self, wf_id: NodeId) -> LoweredWaveform {
        let mut first: Option<(Option<ExprId>, Option<ExprId>)> = None;
        let mut extra = Vec::new();
        for cn in self.tree.child_nodes(wf_id).collect::<Vec<_>>() {
            if self.tree.node(cn).kind == SyntaxKind::WaveformElem {
                let mut val = None;
                let mut after = None;
                let mut saw_after = false;
                for elem in self.sig_children(cn) {
                    match elem {
                        SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwAfter => {
                            saw_after = true;
                        }
                        // IEEE 1076 §10.5.2.2 null transaction: `Expr::Null` value
                        // (signals are never access-typed, so this is unambiguous).
                        SyntaxElement::Token(t)
                            if self.tok_kind(t) == SyntaxKind::KwNull && !saw_after =>
                        {
                            let sp = self.tok_span(t);
                            val = Some(self.hir.alloc_expr(Expr::Null, sp));
                        }
                        SyntaxElement::Node(nid) => {
                            if saw_after {
                                after = Some(self.lower_expr(nid));
                            } else {
                                val = Some(self.lower_expr(nid));
                            }
                        }
                        _ => {}
                    }
                }
                if first.is_none() {
                    first = Some((val, after));
                } else if let Some(ve) = val {
                    extra.push((ve, after));
                }
            }
        }
        let (v, a) = first.unwrap_or((None, None));
        (v, a, extra)
    }

    fn lower_selected_assign(
        &mut self,
        label: Option<Symbol>,
        elems: &[SyntaxElement],
        span: Span,
    ) -> ConcStmt {
        let SelectedParts { selector, target, alts, full, delay_mode, guarded, matching } =
            self.lower_selected_parts(elems, span);
        self.selected_to_conc(label, span, selector, target, alts, full, delay_mode, guarded, matching)
    }

    /// Selector, target and alternatives (with full waveforms) of a selected assignment.
    fn lower_selected_parts(&mut self, elems: &[SyntaxElement], span: Span) -> SelectedParts {
        let mut selector = None;
        let mut target = None;
        let mut alts = Vec::new();
        // Full waveform per alternative (value, after, extra elements), parallel to `alts`.
        let mut full: Vec<LoweredWaveform> = Vec::new();
        let mut phase = 0u8; // 0: before select, 1: target, 2: alts
        let mut pending_val: Option<LoweredWaveform> = None;
        let mut delay_mode = DelayMode::Inertial;
        let mut guarded = false;
        let mut matching = false;

        let mut i = 0;
        while i < elems.len() {
            let elem = elems[i];
            i += 1;
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwSelect => phase = 1,
                    SyntaxKind::QMark if phase == 1 => matching = true,
                    SyntaxKind::Le | SyntaxKind::Assign => phase = 2,
                    SyntaxKind::KwGuarded if phase == 2 => guarded = true,
                    SyntaxKind::KwTransport if phase == 2 => delay_mode = DelayMode::Transport,
                    SyntaxKind::KwReject if phase == 2 => {
                        if let Some(&SyntaxElement::Node(rej_n)) = elems.get(i) {
                            delay_mode = DelayMode::RejectInertial(self.lower_expr(rej_n));
                            i += 1;
                        }
                    }
                    _ => {}
                },
                SyntaxElement::Node(nid) => {
                    if phase == 0 {
                        selector = Some(self.lower_expr(nid));
                    } else if phase == 1 {
                        target = Some(self.lower_expr(nid));
                    } else {
                        match self.tree.node(nid).kind {
                            SyntaxKind::Waveform => {
                                pending_val = Some(self.lower_waveform(nid));
                            }
                            SyntaxKind::Choices => {
                                let choices = self.lower_choices(nid);
                                let wf = pending_val.take().unwrap_or((None, None, Vec::new()));
                                alts.push(SelectedWaveform { value: wf.0, choices });
                                full.push(wf);
                            }
                            _ => {
                                // Sequential `with x select v := expr when choices`
                                pending_val = Some((Some(self.lower_expr(nid)), None, Vec::new()));
                            }
                        }
                    }
                }
            }
        }
        let selector = selector.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span));
        let target = target.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span));
        SelectedParts { selector, target, alts, full, delay_mode, guarded, matching }
    }

    #[allow(clippy::too_many_arguments)]
    fn selected_to_conc(
        &mut self,
        label: Option<Symbol>,
        span: Span,
        selector: ExprId,
        target: ExprId,
        alts: Vec<SelectedWaveform>,
        full: Vec<LoweredWaveform>,
        delay_mode: DelayMode,
        guarded: bool,
        matching: bool,
    ) -> ConcStmt {
        // The compact form carries only the first value. Anything with timing, more
        // elements, null, a delay mechanism or a guard lowers to its equivalent process
        // (IEEE 1076 §11.5/§11.6): `case sel is when c => target <= waveform; ... end case;`.
        let needs_process = guarded
            || matching
            || !matches!(delay_mode, DelayMode::Inertial)
            || full.iter().any(|(v, a, x)| {
                a.is_some()
                    || !x.is_empty()
                    || v.is_some_and(|e| matches!(self.hir.expr(e).kind, Expr::Null))
            });
        if !needs_process {
            return ConcStmt::SelectedAssign { label, selector, target, alts, span };
        }
        let case_alts = alts
            .into_iter()
            .zip(full)
            .map(|(alt, (value, after, extra_elems))| {
                let stmts = if value.is_none() {
                    Vec::new() // `unaffected`
                } else {
                    vec![SeqStmt::SigAssign {
                        target,
                        waveforms: vec![CondWaveform {
                            value,
                            after,
                            extra_elems,
                            delay_mode: delay_mode.clone(),
                            cond: None,
                        }],
                        span,
                    }]
                };
                (alt.choices, stmts)
            })
            .collect();
        let case = SeqStmt::Case { selector, alts: case_alts, matching, span };
        let body = if guarded {
            let gsym = self.intern("guard");
            let cond = self.hir.alloc_expr(Expr::Name(gsym), span);
            let null_v = self.hir.alloc_expr(Expr::Null, span);
            vec![SeqStmt::If {
                cond,
                then_stmts: vec![case],
                elsifs: Vec::new(),
                else_stmts: vec![SeqStmt::SigAssign {
                    target,
                    waveforms: vec![CondWaveform {
                        value: Some(null_v),
                        after: None,
                        extra_elems: Vec::new(),
                        delay_mode: DelayMode::Inertial,
                        cond: None,
                    }],
                    span,
                }],
                span,
            }]
        } else {
            vec![case]
        };
        ConcStmt::Process { label, end_label: None, postponed: false, sensitivity: Sensitivity::All, decls: Vec::new(), body, span }
    }

    fn lower_instantiation(
        &mut self,
        label: Option<Symbol>,
        elems: &[SyntaxElement],
        span: Span,
    ) -> ConcStmt {
        let mut kind = InstKind::Component;
        let mut target = Vec::new();
        let mut arch = None;
        let mut generic_map = Vec::new();
        let mut port_map = Vec::new();

        let start = if label.is_some() { 2 } else { 0 };
        let mut in_arch_paren = false;
        for &elem in &elems[start..] {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwEntity => kind = InstKind::Entity,
                    SyntaxKind::KwComponent => kind = InstKind::Component,
                    SyntaxKind::KwConfiguration => kind = InstKind::Configuration,
                    SyntaxKind::LParen => in_arch_paren = true,
                    SyntaxKind::RParen => in_arch_paren = false,
                    k if k.is_ident_like() => {
                        if in_arch_paren {
                            arch = Some(self.intern_tok(t));
                        } else if target.is_empty() {
                            target.push(self.intern_tok(t));
                        }
                    }
                    _ => {}
                },
                SyntaxElement::Node(nid) => match self.tree.node(nid).kind {
                    SyntaxKind::SelectedName if target.is_empty() => {
                        target = self.extract_selected_name(nid);
                    }
                    SyntaxKind::GenericMapAspect => generic_map = self.lower_map_aspect(nid),
                    SyntaxKind::PortMapAspect => port_map = self.lower_map_aspect(nid),
                    _ => {}
                },
            }
        }

        ConcStmt::Inst {
            label,
            kind,
            target,
            arch,
            generic_map,
            port_map,
            span,
        }
    }

    fn lower_map_aspect(&mut self, aspect_id: NodeId) -> Vec<Assoc> {
        for cn in self.tree.child_nodes(aspect_id).collect::<Vec<_>>() {
            if self.tree.node(cn).kind == SyntaxKind::AssocList {
                return self.lower_assoc_list(cn);
            }
        }
        Vec::new()
    }

    fn lower_assoc_list(&mut self, list_id: NodeId) -> Vec<Assoc> {
        let mut out = Vec::new();
        for cn in self.tree.child_nodes(list_id).collect::<Vec<_>>() {
            if self.tree.node(cn).kind == SyntaxKind::AssocElem {
                out.push(self.lower_assoc_elem(cn));
            }
        }
        out
    }

    fn lower_assoc_elem(&mut self, id: NodeId) -> Assoc {
        let span = self.tree.node(id).span;
        let mut formal = None;
        let mut actual = None;
        let mut saw_arrow = false;
        let mut is_open = false;
        let mut delayed = false;

        for elem in self.sig_children(id) {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::Arrow => saw_arrow = true,
                    SyntaxKind::KwOpen if saw_arrow => is_open = true,
                    SyntaxKind::KwOpen if !saw_arrow && formal.is_none() => is_open = true,
                    SyntaxKind::KwInertial | SyntaxKind::KwTransport if saw_arrow => delayed = true,
                    _ => {}
                },
                SyntaxElement::Node(nid) => {
                    let e = self.lower_expr(nid);
                    if saw_arrow {
                        actual = Some(e);
                    } else {
                        formal = Some(e);
                    }
                }
            }
        }
        if !saw_arrow {
            // Positional association: the single expression is the actual, not formal.
            actual = if is_open { None } else { formal.take() };
        } else if is_open {
            actual = None;
        }
        Assoc {
            formal,
            actual,
            span,
            delayed,
        }
    }

    fn lower_for_generate(
        &mut self,
        label: Option<Symbol>,
        elems: &[SyntaxElement],
        span: Span,
    ) -> ConcStmt {
        let var = self.first_ident_after(elems, SyntaxKind::KwFor);
        let mut range = None;
        let mut decls = Vec::new();
        let mut stmts = Vec::new();
        let mut past_gen = false;

        for &elem in elems {
            match elem {
                SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwGenerate => {
                    past_gen = true;
                }
                SyntaxElement::Node(nid) => {
                    if !past_gen && self.tree.node(nid).kind == SyntaxKind::RangeExpr {
                        range = Some(self.lower_range_expr(nid));
                    } else if past_gen {
                        if let Some(d) = self.lower_decl(nid) {
                            decls.push(d);
                        } else if let Some(s) = self.lower_conc_stmt(nid) {
                            stmts.push(s);
                        }
                    }
                }
                _ => {}
            }
        }

        ConcStmt::ForGenerate {
            label,
            var,
            range: range.unwrap_or(RangeHir::Attr {
                expr: self.hir.alloc_expr(Expr::Error, span),
                span,
            }),
            body: GenBody {
                alt_label: None,
                decls,
                stmts,
            },
            span,
        }
    }

    fn lower_if_generate(
        &mut self,
        label: Option<Symbol>,
        elems: &[SyntaxElement],
        span: Span,
    ) -> ConcStmt {
        let mut branches = Vec::new();
        let mut else_branch = None;
        let mut first_cond = None;
        let mut first_decls = Vec::new();
        let mut first_stmts = Vec::new();
        let mut past_gen = false;

        for &elem in elems {
            match elem {
                SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwGenerate => {
                    past_gen = true;
                }
                SyntaxElement::Node(nid) => {
                    let nk = self.tree.node(nid).kind;
                    if nk == SyntaxKind::GenerateBranch {
                        let be = self.sig_children(nid);
                        let is_else = matches!(
                            be.first(),
                            Some(&SyntaxElement::Token(t)) if self.tok_kind(t) == SyntaxKind::KwElse
                        );
                        let mut b_cond = None;
                        let mut b_decls = Vec::new();
                        let mut b_stmts = Vec::new();
                        let mut b_past_gen = false;
                        for bel in be {
                            match bel {
                                SyntaxElement::Token(t)
                                    if self.tok_kind(t) == SyntaxKind::KwGenerate =>
                                {
                                    b_past_gen = true;
                                }
                                SyntaxElement::Node(bn) => {
                                    if !b_past_gen {
                                        b_cond = Some(self.lower_expr(bn));
                                    } else if let Some(d) = self.lower_decl(bn) {
                                        b_decls.push(d);
                                    } else if let Some(s) = self.lower_conc_stmt(bn) {
                                        b_stmts.push(s);
                                    }
                                }
                                _ => {}
                            }
                        }
                        let body = GenBody {
                            alt_label: None,
                            decls: b_decls,
                            stmts: b_stmts,
                        };
                        if is_else {
                            else_branch = Some(body);
                        } else {
                            branches.push(IfGenBranch {
                                cond: b_cond
                                    .unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
                                body,
                            });
                        }
                    } else if !past_gen {
                        first_cond = Some(self.lower_expr(nid));
                    } else if let Some(d) = self.lower_decl(nid) {
                        first_decls.push(d);
                    } else if let Some(s) = self.lower_conc_stmt(nid) {
                        first_stmts.push(s);
                    }
                }
                _ => {}
            }
        }

        let mut all_branches = vec![IfGenBranch {
            cond: first_cond.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
            body: GenBody {
                alt_label: None,
                decls: first_decls,
                stmts: first_stmts,
            },
        }];
        all_branches.extend(branches);

        ConcStmt::IfGenerate {
            label,
            branches: all_branches,
            else_branch,
            span,
        }
    }

    fn lower_case_generate(
        &mut self,
        label: Option<Symbol>,
        elems: &[SyntaxElement],
        span: Span,
    ) -> ConcStmt {
        let mut selector = None;
        let mut branches = Vec::new();
        for &elem in elems {
            if let SyntaxElement::Node(nid) = elem {
                if self.tree.node(nid).kind == SyntaxKind::GenerateBranch {
                    let mut choices = Vec::new();
                    let mut decls = Vec::new();
                    let mut stmts = Vec::new();
                    for cn in self.tree.child_nodes(nid).collect::<Vec<_>>() {
                        if self.tree.node(cn).kind == SyntaxKind::Choices {
                            choices = self.lower_choices(cn);
                        } else if let Some(d) = self.lower_decl(cn) {
                            decls.push(d);
                        } else if let Some(s) = self.lower_conc_stmt(cn) {
                            stmts.push(s);
                        }
                    }
                    branches.push(CaseGenBranch {
                        choices,
                        body: GenBody {
                            alt_label: None,
                            decls,
                            stmts,
                        },
                    });
                } else if selector.is_none() {
                    selector = Some(self.lower_expr(nid));
                }
            }
        }
        ConcStmt::CaseGenerate {
            label,
            selector: selector.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
            branches,
            span,
        }
    }

    // -------------------------------------------------------------------------
    // Sequential Statements
    // -------------------------------------------------------------------------

    fn lower_seq_stmt(&mut self, id: NodeId) -> Option<SeqStmt> {
        let span = self.tree.node(id).span;
        let elems = self.sig_children(id);

        match self.tree.node(id).kind {
            SyntaxKind::SigAssignStmt => {
                let (target, waveforms) = self.lower_sig_assign_parts(&elems, span);
                Some(SeqStmt::SigAssign {
                    target,
                    waveforms,
                    span,
                })
            }
            SyntaxKind::VarAssignStmt => {
                let mut target = None;
                let mut values = Vec::new();
                let mut past_assign = false;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::Assign => {
                            past_assign = true;
                        }
                        SyntaxElement::Node(nid) => {
                            let e = self.lower_expr(nid);
                            if !past_assign {
                                target = Some(e);
                            } else {
                                values.push(e);
                            }
                        }
                        _ => {}
                    }
                }
                let target_id = target.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span));
                let value = values
                    .first()
                    .copied()
                    .unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span));
                let mut cond_else = Vec::new();
                let mut idx = 1;
                while idx + 1 < values.len() {
                    cond_else.push((values[idx], values[idx + 1]));
                    idx += 2;
                }
                if idx < values.len() {
                    cond_else.push((values[idx], target_id));
                }
                Some(SeqStmt::VarAssign {
                    target: target_id,
                    value,
                    cond_else,
                    span,
                })
            }
            SyntaxKind::ForceStmt => {
                let exprs: Vec<ExprId> = self
                    .tree
                    .child_nodes(id)
                    .map(|n| self.lower_expr(n))
                    .collect();
                let target = exprs
                    .first()
                    .copied()
                    .unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span));
                let first_val = exprs
                    .get(1)
                    .copied()
                    .unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span));
                if exprs.len() <= 2 {
                    Some(SeqStmt::Force {
                        target,
                        value: first_val,
                        span,
                    })
                } else {
                    // VHDL-2008 conditional `force`: `tgt <= force v0 when c0 else v1 when c1 else v2;`
                    let mut branches = Vec::new();
                    let mut i = 1;
                    while i + 1 < exprs.len() {
                        let val_e = exprs[i];
                        let cond_e = exprs[i + 1];
                        branches.push((
                            cond_e,
                            vec![SeqStmt::Force {
                                target,
                                value: val_e,
                                span,
                            }],
                        ));
                        i += 2;
                    }
                    let else_body = if i < exprs.len() {
                        vec![SeqStmt::Force {
                            target,
                            value: exprs[i],
                            span,
                        }]
                    } else {
                        Vec::new()
                    };
                    let (cond, then_stmts) = branches.remove(0);
                    Some(SeqStmt::If {
                        cond,
                        then_stmts,
                        elsifs: branches,
                        else_stmts: else_body,
                        span,
                    })
                }
            }
            SyntaxKind::ReleaseStmt => {
                let target = self
                    .tree
                    .child_nodes(id)
                    .next()
                    .map(|n| self.lower_expr(n))
                    .unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span));
                Some(SeqStmt::Release { target, span })
            }
            SyntaxKind::IfStmt => Some(self.lower_if_stmt(&elems, span)),
            SyntaxKind::CaseStmt => Some(self.lower_case_stmt(&elems, span)),
            SyntaxKind::LoopStmt => Some(self.lower_loop_stmt(&elems, span)),
            SyntaxKind::WaitStmt => {
                let mut on = Vec::new();
                let mut until = None;
                let mut for_expr = None;
                let mut phase = 0u8; // 1=on, 2=until, 3=for
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) => match self.tok_kind(t) {
                            SyntaxKind::KwOn => phase = 1,
                            SyntaxKind::KwUntil => phase = 2,
                            SyntaxKind::KwFor => phase = 3,
                            _ => {}
                        },
                        SyntaxElement::Node(nid) => {
                            let e = self.lower_expr(nid);
                            match phase {
                                1 => on.push(e),
                                2 => until = Some(e),
                                3 => for_expr = Some(e),
                                _ => {}
                            }
                        }
                    }
                }
                Some(SeqStmt::Wait {
                    on,
                    until,
                    for_expr,
                    span,
                })
            }
            SyntaxKind::AssertStmt => {
                let mut cond = None;
                let mut report = None;
                let mut severity = None;
                let mut phase = 0u8;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) => match self.tok_kind(t) {
                            SyntaxKind::KwReport => phase = 1,
                            SyntaxKind::KwSeverity => phase = 2,
                            _ => {}
                        },
                        SyntaxElement::Node(nid) => {
                            let e = self.lower_expr(nid);
                            match phase {
                                0 => cond = Some(e),
                                1 => report = Some(e),
                                _ => severity = Some(e),
                            }
                        }
                    }
                }
                Some(SeqStmt::Assert {
                    cond: cond.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
                    report,
                    severity,
                    span,
                })
            }
            SyntaxKind::ReportStmt => {
                let mut msg = None;
                let mut severity = None;
                let mut past_sev = false;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwSeverity => {
                            past_sev = true;
                        }
                        SyntaxElement::Node(nid) => {
                            let e = self.lower_expr(nid);
                            if past_sev {
                                severity = Some(e);
                            } else {
                                msg = Some(e);
                            }
                        }
                        _ => {}
                    }
                }
                Some(SeqStmt::Report {
                    msg: msg.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
                    severity,
                    span,
                })
            }
            SyntaxKind::CallStmt => {
                let expr = self
                    .tree
                    .child_nodes(id)
                    .next()
                    .map(|n| self.lower_expr(n))
                    .unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span));
                Some(SeqStmt::Call { expr, span })
            }
            SyntaxKind::ReturnStmt => {
                let expr = self.tree.child_nodes(id).next().map(|n| self.lower_expr(n));
                Some(SeqStmt::Return { expr, span })
            }
            SyntaxKind::NextStmt => {
                let mut lbl = None;
                let mut when = None;
                let mut past_next = false;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) => {
                            if self.tok_kind(t) == SyntaxKind::KwNext {
                                past_next = true;
                            } else if past_next && self.tok_kind(t).is_ident_like() && lbl.is_none()
                            {
                                lbl = Some(self.intern_tok(t));
                            }
                        }
                        SyntaxElement::Node(nid) => when = Some(self.lower_expr(nid)),
                    }
                }
                Some(SeqStmt::Next {
                    label: lbl,
                    when,
                    span,
                })
            }
            SyntaxKind::ExitStmt => {
                let mut lbl = None;
                let mut when = None;
                let mut past_exit = false;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) => {
                            if self.tok_kind(t) == SyntaxKind::KwExit {
                                past_exit = true;
                            } else if past_exit && self.tok_kind(t).is_ident_like() && lbl.is_none()
                            {
                                lbl = Some(self.intern_tok(t));
                            }
                        }
                        SyntaxElement::Node(nid) => when = Some(self.lower_expr(nid)),
                    }
                }
                Some(SeqStmt::Exit {
                    label: lbl,
                    when,
                    span,
                })
            }
            SyntaxKind::NullStmt => Some(SeqStmt::Null { span }),
            SyntaxKind::SelectedSigAssign => {
                // Convert sequential selected assignment into a Case statement over the selector!
                let mut is_var_assign = false;
                let mut matching = false;
                for &elem in &elems {
                    if let SyntaxElement::Token(t) = elem {
                        match self.tok_kind(t) {
                            SyntaxKind::Assign => is_var_assign = true,
                            SyntaxKind::QMark => matching = true,
                            _ => {}
                        }
                    }
                }
                // Sequential form stays a plain case statement (IEEE 1076-2008 §10.5.4).
                let SelectedParts { selector, target, alts, full, delay_mode, .. } =
                    self.lower_selected_parts(&elems, span);
                let case_alts = alts
                    .into_iter()
                    .zip(full)
                    .map(|(a, (_, after, extra_elems))| {
                        let stmt = if is_var_assign {
                            if let Some(val) = a.value {
                                SeqStmt::VarAssign {
                                    target,
                                    value: val,
                                    cond_else: Vec::new(),
                                    span,
                                }
                            } else {
                                SeqStmt::Null { span }
                            }
                        } else {
                            SeqStmt::SigAssign {
                                target,
                                waveforms: vec![CondWaveform {
                                    value: a.value,
                                    after,
                                    extra_elems,
                                    delay_mode: delay_mode.clone(),
                                    cond: None,
                                }],
                                span,
                            }
                        };
                        (a.choices, vec![stmt])
                    })
                    .collect();
                Some(SeqStmt::Case {
                    selector,
                    alts: case_alts,
                    matching,
                    span,
                })
            }
            _ => None,
        }
    }

    fn lower_if_stmt(&mut self, elems: &[SyntaxElement], span: Span) -> SeqStmt {
        let mut cond = None;
        let mut then_stmts = Vec::new();
        let mut elsifs = Vec::new();
        let mut else_stmts = Vec::new();
        let mut past_then = false;

        for &elem in elems {
            match elem {
                SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwThen => {
                    past_then = true;
                }
                SyntaxElement::Node(nid) => match self.tree.node(nid).kind {
                    SyntaxKind::ElsifBranch => {
                        let mut ec = None;
                        let mut es = Vec::new();
                        let mut epast = false;
                        for eel in self.sig_children(nid) {
                            match eel {
                                SyntaxElement::Token(t)
                                    if self.tok_kind(t) == SyntaxKind::KwThen =>
                                {
                                    epast = true;
                                }
                                SyntaxElement::Node(en) => {
                                    if !epast {
                                        ec = Some(self.lower_expr(en));
                                    } else if let Some(s) = self.lower_seq_stmt(en) {
                                        es.push(s);
                                    }
                                }
                                _ => {}
                            }
                        }
                        elsifs.push((
                            ec.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
                            es,
                        ));
                    }
                    SyntaxKind::ElseBranch => {
                        for en in self.tree.child_nodes(nid).collect::<Vec<_>>() {
                            if let Some(s) = self.lower_seq_stmt(en) {
                                else_stmts.push(s);
                            }
                        }
                    }
                    _ => {
                        if !past_then {
                            cond = Some(self.lower_expr(nid));
                        } else if let Some(s) = self.lower_seq_stmt(nid) {
                            then_stmts.push(s);
                        }
                    }
                },
                _ => {}
            }
        }

        SeqStmt::If {
            cond: cond.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
            then_stmts,
            elsifs,
            else_stmts,
            span,
        }
    }

    fn lower_case_stmt(&mut self, elems: &[SyntaxElement], span: Span) -> SeqStmt {
        let mut selector = None;
        let mut alts = Vec::new();
        let mut matching = false;
        for &elem in elems {
            match elem {
                SyntaxElement::Token(tok) if self.tree.token(tok).kind == SyntaxKind::QMark => {
                    matching = true;
                }
                SyntaxElement::Node(nid) => {
                    if self.tree.node(nid).kind == SyntaxKind::CaseAlt {
                        let mut choices = Vec::new();
                        let mut stmts = Vec::new();
                        for cn in self.tree.child_nodes(nid).collect::<Vec<_>>() {
                            if self.tree.node(cn).kind == SyntaxKind::Choices {
                                choices = self.lower_choices(cn);
                            } else if let Some(s) = self.lower_seq_stmt(cn) {
                                stmts.push(s);
                            }
                        }
                        alts.push((choices, stmts));
                    } else if selector.is_none() {
                        selector = Some(self.lower_expr(nid));
                    }
                }
                _ => {}
            }
        }
        SeqStmt::Case {
            selector: selector.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
            alts,
            matching,
            span,
        }
    }

    fn lower_loop_stmt(&mut self, elems: &[SyntaxElement], span: Span) -> SeqStmt {
        let label = self.extract_optional_label(elems);
        let end_label = self.trailing_end_name(elems);
        let mut kind = LoopKind::Infinite;
        let mut body = Vec::new();
        let mut past_loop = false;
        let mut is_while = false;
        let mut for_var = None;

        for &elem in elems {
            match elem {
                SyntaxElement::Token(t) => match self.tok_kind(t) {
                    SyntaxKind::KwWhile if !past_loop => is_while = true,
                    SyntaxKind::KwFor if !past_loop => {
                        for_var = Some(self.first_ident_after(elems, SyntaxKind::KwFor));
                    }
                    SyntaxKind::KwLoop => past_loop = true,
                    _ => {}
                },
                SyntaxElement::Node(nid) => {
                    if !past_loop {
                        if is_while {
                            kind = LoopKind::While(self.lower_expr(nid));
                        } else if let Some(v) = for_var
                            && self.tree.node(nid).kind == SyntaxKind::RangeExpr {
                                kind = LoopKind::For {
                                    var: v,
                                    range: self.lower_range_expr(nid),
                                };
                            }
                    } else if let Some(s) = self.lower_seq_stmt(nid) {
                        body.push(s);
                    }
                }
            }
        }
        SeqStmt::Loop { label, end_label, kind, body, span }
    }

    fn lower_choices(&mut self, id: NodeId) -> Vec<Choice> {
        let mut out = Vec::new();
        let elems = self.sig_children(id);
        let mut i = 0;
        while i < elems.len() {
            match elems[i] {
                SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::KwOthers => {
                    out.push(Choice::Others);
                    i += 1;
                }
                SyntaxElement::Node(nid) => {
                    let lhs = self.lower_expr(nid);
                    if let (
                        Some(&SyntaxElement::Token(td)),
                        Some(&SyntaxElement::Node(rnid)),
                    ) = (elems.get(i + 1), elems.get(i + 2))
                    {
                        let dk = self.tok_kind(td);
                        if dk == SyntaxKind::KwTo || dk == SyntaxKind::KwDownto {
                            let rhs = self.lower_expr(rnid);
                            let sp = self.tree.node(nid).span.merge(self.tree.node(rnid).span);
                            out.push(Choice::Range(RangeHir::Bounds {
                                lhs,
                                dir: if dk == SyntaxKind::KwTo {
                                    Dir::To
                                } else {
                                    Dir::Downto
                                },
                                rhs,
                                span: sp,
                            }));
                            i += 3;
                            continue;
                        }
                    }
                    out.push(Choice::Expr(lhs));
                    i += 1;
                }
                _ => i += 1,
            }
        }
        out
    }

    // -------------------------------------------------------------------------
    // Expressions
    // -------------------------------------------------------------------------

    fn lower_expr(&mut self, id: NodeId) -> ExprId {
        let span = self.tree.node(id).span;
        let kind = self.tree.node(id).kind;
        let elems = self.sig_children(id);

        let expr = match kind {
            SyntaxKind::NameExpr => {
                if let Some(SyntaxElement::Token(t)) = elems.first() {
                    Expr::Name(self.intern_tok(*t))
                } else {
                    Expr::Error
                }
            }
            SyntaxKind::SelectedName => {
                let mut prefix = None;
                let mut field = None;
                for elem in elems {
                    match elem {
                        SyntaxElement::Node(nid) => prefix = Some(self.lower_expr(nid)),
                        SyntaxElement::Token(t) => {
                            let k = self.tok_kind(t);
                            if k.is_ident_like()
                                || k == SyntaxKind::KwAll
                                || k == SyntaxKind::StringLit
                                || k == SyntaxKind::CharLit
                            {
                                let sym = self.intern_tok(t);
                                if prefix.is_none() {
                                    prefix = Some(self.hir.alloc_expr(Expr::Name(sym), self.tok_span(t)));
                                } else {
                                    field = Some(sym);
                                }
                            }
                        }
                    }
                }
                match (prefix, field) {
                    (Some(p), Some(f)) => Expr::Selected {
                        prefix: p,
                        field: f,
                    },
                    (Some(p), None) => return p,
                    _ => Expr::Error,
                }
            }
            SyntaxKind::IndexedOrCall => {
                let mut prefix = None;
                let mut args = Vec::new();
                for elem in elems {
                    if let SyntaxElement::Node(nid) = elem {
                        if self.tree.node(nid).kind == SyntaxKind::AssocList {
                            args = self.lower_assoc_list(nid);
                        } else if prefix.is_none() {
                            prefix = Some(self.lower_expr(nid));
                        }
                    }
                }
                Expr::IndexedOrCall {
                    prefix: prefix.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
                    args,
                }
            }
            SyntaxKind::SliceName => {
                let mut prefix = None;
                let mut range = None;
                for elem in elems {
                    if let SyntaxElement::Node(nid) = elem {
                        if self.tree.node(nid).kind == SyntaxKind::RangeExpr {
                            range = Some(self.lower_range_expr(nid));
                        } else if prefix.is_none() {
                            prefix = Some(self.lower_expr(nid));
                        }
                    }
                }
                Expr::Slice {
                    prefix: prefix.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
                    range: range.unwrap_or(RangeHir::Attr {
                        expr: self.hir.alloc_expr(Expr::Error, span),
                        span,
                    }),
                }
            }
            SyntaxKind::AttrName => {
                let mut prefix = None;
                let mut attr = self.intern("<attr>");
                let mut arg = None;
                let mut past_tick = false;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) => {
                            if self.tok_kind(t) == SyntaxKind::Tick {
                                past_tick = true;
                            } else if past_tick
                                && (self.tok_kind(t).is_ident_like()
                                    || matches!(
                                        self.tok_kind(t),
                                        // Same keyword set as lower_subtype_ind / the
                                        // parser's tick-attribute names (`'range`,
                                        // `'subtype`; `'array`/`'record` in type marks).
                                        SyntaxKind::KwSubtype
                                            | SyntaxKind::KwRange
                                            | SyntaxKind::KwArray
                                            | SyntaxKind::KwRecord
                                    ))
                            {
                                attr = self.intern_tok(t);
                            }
                        }
                        SyntaxElement::Node(nid) => {
                            if !past_tick {
                                // `foo [integer return boolean]'instance_name`: skip the
                                // signature so the prefix stays the name (attr21).
                                if self.tree.node(nid).kind != SyntaxKind::Signature {
                                    prefix = Some(self.lower_expr(nid));
                                }
                            } else if self.tree.node(nid).kind == SyntaxKind::AssocList {
                                let al = self.lower_assoc_list(nid);
                                arg = al.into_iter().next().and_then(|a| a.actual);
                            }
                        }
                    }
                }
                Expr::Attr {
                    prefix: prefix.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
                    attr,
                    arg,
                }
            }
            SyntaxKind::ExternalName => {
                let mut class = ObjectClass::Signal;
                let mut path = String::new();
                let mut subtype = None;
                let mut in_path = false;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) => match self.tok_kind(t) {
                            SyntaxKind::KwConstant => {
                                class = ObjectClass::Constant;
                                in_path = true;
                            }
                            SyntaxKind::KwSignal => {
                                class = ObjectClass::Signal;
                                in_path = true;
                            }
                            SyntaxKind::KwVariable => {
                                class = ObjectClass::Variable;
                                in_path = true;
                            }
                            SyntaxKind::Colon => in_path = false,
                            _ if in_path => path.push_str(self.tok_text(t)),
                            _ => {}
                        },
                        SyntaxElement::Node(nid)
                            if self.tree.node(nid).kind == SyntaxKind::SubtypeIndication =>
                        {
                            subtype = Some(self.lower_subtype_ind(nid));
                        }
                        _ => {}
                    }
                }
                Expr::ExternalName {
                    class,
                    path,
                    subtype: Box::new(subtype.unwrap_or_else(|| SubtypeInd {
                        resolution: None,
                        type_mark: vec![self.intern("<error>")],
                        type_attr: None,
                        range: None,
                        index_constraints: Vec::new(),
                        record_constraints: Vec::new(),
                        span,
                    })),
                }
            }
            SyntaxKind::LiteralExpr => self.lower_literal(&elems),
            SyntaxKind::ParenExpr => {
                if let Some(nid) = self.tree.child_nodes(id).next() {
                    Expr::Paren(self.lower_expr(nid))
                } else {
                    Expr::Error
                }
            }
            SyntaxKind::AggregateExpr => {
                let mut agg = Vec::new();
                let mut pending_choices = Vec::new();
                for elem in elems {
                    if let SyntaxElement::Node(nid) = elem {
                        if self.tree.node(nid).kind == SyntaxKind::Choices {
                            pending_choices = self.lower_choices(nid);
                        } else {
                            let val = self.lower_expr(nid);
                            agg.push(AggElem {
                                choices: std::mem::take(&mut pending_choices),
                                value: val,
                            });
                        }
                    }
                }
                Expr::Aggregate(agg)
            }
            SyntaxKind::QualifiedExpr => {
                let mut tm = Vec::new();
                let mut expr_id = None;
                let mut past_tick = false;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) if self.tok_kind(t) == SyntaxKind::Tick => {
                            past_tick = true;
                        }
                        SyntaxElement::Node(nid) => {
                            if !past_tick {
                                tm = self.extract_selected_name(nid);
                            } else {
                                expr_id = Some(self.lower_expr(nid));
                            }
                        }
                        SyntaxElement::Token(t)
                            if !past_tick && self.tok_kind(t).is_ident_like() =>
                        {
                            tm.push(self.intern_tok(t));
                        }
                        _ => {}
                    }
                }
                Expr::Qualified {
                    type_mark: tm,
                    expr: expr_id.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
                }
            }
            SyntaxKind::AllocatorExpr => {
                let inner = self
                    .tree
                    .child_nodes(id)
                    .next()
                    .map(|n| self.lower_expr(n))
                    .unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span));
                Expr::Allocator(inner)
            }
            SyntaxKind::UnaryExpr => {
                let mut op = UnaryOp::Plus;
                let mut rhs = None;
                for elem in elems {
                    match elem {
                        SyntaxElement::Token(t) => {
                            op = match self.tok_kind(t) {
                                SyntaxKind::Plus => UnaryOp::Plus,
                                SyntaxKind::Minus => UnaryOp::Minus,
                                SyntaxKind::KwNot => UnaryOp::Not,
                                SyntaxKind::KwAbs => UnaryOp::Abs,
                                SyntaxKind::QQ => UnaryOp::Cond,
                                SyntaxKind::KwAnd => UnaryOp::RedAnd,
                                SyntaxKind::KwOr => UnaryOp::RedOr,
                                SyntaxKind::KwNand => UnaryOp::RedNand,
                                SyntaxKind::KwNor => UnaryOp::RedNor,
                                SyntaxKind::KwXor => UnaryOp::RedXor,
                                SyntaxKind::KwXnor => UnaryOp::RedXnor,
                                _ => op,
                            };
                        }
                        SyntaxElement::Node(nid) => rhs = Some(self.lower_expr(nid)),
                    }
                }
                Expr::Unary {
                    op,
                    rhs: rhs.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
                }
            }
            SyntaxKind::BinaryExpr => {
                let mut lhs = None;
                let mut rhs = None;
                let mut op = BinaryOp::Add;
                for elem in elems {
                    match elem {
                        SyntaxElement::Node(nid) => {
                            let e = self.lower_expr(nid);
                            if lhs.is_none() {
                                lhs = Some(e);
                            } else {
                                rhs = Some(e);
                            }
                        }
                        SyntaxElement::Token(t) => {
                            op = match self.tok_kind(t) {
                                SyntaxKind::KwAnd => BinaryOp::And,
                                SyntaxKind::KwOr => BinaryOp::Or,
                                SyntaxKind::KwNand => BinaryOp::Nand,
                                SyntaxKind::KwNor => BinaryOp::Nor,
                                SyntaxKind::KwXor => BinaryOp::Xor,
                                SyntaxKind::KwXnor => BinaryOp::Xnor,
                                SyntaxKind::Eq => BinaryOp::Eq,
                                SyntaxKind::Neq => BinaryOp::Neq,
                                SyntaxKind::Lt => BinaryOp::Lt,
                                SyntaxKind::Le => BinaryOp::Le,
                                SyntaxKind::Gt => BinaryOp::Gt,
                                SyntaxKind::Ge => BinaryOp::Ge,
                                SyntaxKind::QEq => BinaryOp::QEq,
                                SyntaxKind::QNeq => BinaryOp::QNeq,
                                SyntaxKind::QLt => BinaryOp::QLt,
                                SyntaxKind::QLe => BinaryOp::QLe,
                                SyntaxKind::QGt => BinaryOp::QGt,
                                SyntaxKind::QGe => BinaryOp::QGe,
                                SyntaxKind::KwSll => BinaryOp::Sll,
                                SyntaxKind::KwSrl => BinaryOp::Srl,
                                SyntaxKind::KwSla => BinaryOp::Sla,
                                SyntaxKind::KwSra => BinaryOp::Sra,
                                SyntaxKind::KwRol => BinaryOp::Rol,
                                SyntaxKind::KwRor => BinaryOp::Ror,
                                SyntaxKind::Plus => BinaryOp::Add,
                                SyntaxKind::Minus => BinaryOp::Sub,
                                SyntaxKind::Amp => BinaryOp::Concat,
                                SyntaxKind::Star => BinaryOp::Mul,
                                SyntaxKind::Slash => BinaryOp::Div,
                                SyntaxKind::KwMod => BinaryOp::Mod,
                                SyntaxKind::KwRem => BinaryOp::Rem,
                                SyntaxKind::StarStar => BinaryOp::Pow,
                                _ => op,
                            };
                        }
                    }
                }
                Expr::Binary {
                    op,
                    lhs: lhs.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
                    rhs: rhs.unwrap_or_else(|| self.hir.alloc_expr(Expr::Error, span)),
                }
            }
            _ => Expr::Error,
        };

        self.hir.alloc_expr(expr, span)
    }

    fn lower_literal(&mut self, elems: &[SyntaxElement]) -> Expr {
        let Some(&SyntaxElement::Token(t0)) = elems.first() else {
            return Expr::Error;
        };
        let txt = self.tok_text(t0);
        let unit_tok = match elems.get(1) {
            Some(&SyntaxElement::Token(t1)) if self.tok_kind(t1).is_ident_like() => Some(t1),
            _ => None,
        };

        match self.tok_kind(t0) {
            SyntaxKind::IntLit => {
                let v = parse_vhdl_int(txt).unwrap_or(0);
                if let Some(ut) = unit_tok {
                    Expr::PhysicalLit {
                        int_val: v,
                        real_val: v as f64,
                        is_int: true,
                        unit: self.intern_tok(ut),
                    }
                } else {
                    Expr::IntLit(v)
                }
            }
            SyntaxKind::RealLit => {
                let v = parse_vhdl_real(txt).unwrap_or(0.0);
                if let Some(ut) = unit_tok {
                    Expr::PhysicalLit {
                        int_val: v as i64,
                        real_val: v,
                        is_int: false,
                        unit: self.intern_tok(ut),
                    }
                } else {
                    Expr::RealLit(v)
                }
            }
            SyntaxKind::CharLit => Expr::CharLit(txt.chars().nth(1).unwrap_or('\0')),
            SyntaxKind::StringLit => {
                let inner = txt.strip_prefix('"').and_then(|s| s.strip_suffix('"')).unwrap_or(txt);
                Expr::StringLit(inner.replace("\"\"", "\""))
            }
            SyntaxKind::BitStringLit => Expr::BitStringLit(txt.to_owned()),
            SyntaxKind::KwNull => Expr::Null,
            _ => Expr::Error,
        }
    }

    fn extract_arch_psl(&mut self, arch_id: NodeId, arch_span: Span) -> Vec<PslDirective> {
        let mut raw_stmts: Vec<(String, Span)> = Vec::new();
        let mut cur_buf = String::new();
        let mut cur_span: Option<Span> = None;

        for tid in self.tree.psl_comments() {
            let tok = self.tree.token(tid);
            if tok.span.start < arch_span.start || tok.span.end > arch_span.end {
                continue;
            }
            let text = self.tree.token_text(tid, self.src);
            let after_dashes = text.trim_start().strip_prefix("--").unwrap_or(text).trim_start();
            let body = if after_dashes.len() >= 3 && after_dashes[..3].eq_ignore_ascii_case("psl") {
                after_dashes[3..].trim_start().strip_prefix(':').unwrap_or(&after_dashes[3..]).trim()
            } else {
                continue;
            };
            if body.is_empty() {
                continue;
            }
            if cur_span.is_none() {
                cur_span = Some(tok.span);
            } else if let Some(ref mut s) = cur_span {
                s.end = tok.span.end;
            }
            if !cur_buf.is_empty() {
                cur_buf.push(' ');
            }
            cur_buf.push_str(body);
            if let Some((before, _)) = cur_buf.split_once(';') {
                let stmt_str = before.trim().to_owned();
                if let Some(sp) = cur_span.take()
                    && !stmt_str.is_empty() {
                        raw_stmts.push((stmt_str, sp));
                    }
                cur_buf.clear();
            }
        }
        if !cur_buf.trim().is_empty()
            && let Some(sp) = cur_span {
                raw_stmts.push((cur_buf.trim().to_owned(), sp));
            }

        // Also harvest statement-level VHDL-2008 PSL directives (`default clock is ...;`, `cover { ... };`, etc.)
        for elem in self.sig_children(arch_id) {
            if let SyntaxElement::Node(nid) = elem
                && self.tree.node(nid).kind == SyntaxKind::PslStmt {
                    let sp = self.tree.node(nid).span;
                    let raw = self.src[sp.start as usize..sp.end as usize]
                        .trim()
                        .trim_end_matches(';')
                        .trim();
                    if !raw.is_empty() {
                        raw_stmts.push((raw.to_owned(), sp));
                    }
                }
        }

        // Sort by source order so `default clock is ...;` applies to subsequent statements
        raw_stmts.sort_by_key(|(_, sp)| sp.start);

        let mut out = Vec::new();
        for (stmt, sp) in raw_stmts {
            if let Some(dir) = self.parse_psl_directive(&stmt, sp) {
                out.push(dir);
            }
        }
        out
    }

    fn parse_psl_directive(&mut self, raw: &str, span: Span) -> Option<PslDirective> {
        let s = raw.trim();
        let low = s.to_ascii_lowercase();
        // 1. `default clock is rising_edge(clk)` / `rising(clk)` / `falling_edge(clk)` / `falling(clk)`
        if low.starts_with("default") && low.contains("clock") {
            let is_pos = low.find(" is ")?;
            let rhs = s[is_pos + 4..].trim();
            let rhs_low = rhs.to_ascii_lowercase();
            let (rising, inner) = if rhs_low.starts_with("rising_edge") || rhs_low.starts_with("rising(") {
                (true, extract_paren_inner(rhs)?)
            } else if rhs_low.starts_with("falling_edge") || rhs_low.starts_with("falling(") {
                (false, extract_paren_inner(rhs)?)
            } else {
                (true, rhs)
            };
            let clk_expr = self.parse_psl_vhdl_expr(inner, span)?;
            return Some(PslDirective::DefaultClock {
                clk_expr,
                rising,
                span,
            });
        }

        // Optional `label : ...` prefix
        let (label, rest) = split_psl_label(s);
        let rest_low = rest.to_ascii_lowercase();

        // 2. `assert always ...`
        if let Some(after) = strip_kw_prefix(rest, &rest_low, "assert") {
            let after_low = after.to_ascii_lowercase();
            if let Some(prop) = strip_kw_prefix(after, &after_low, "always") {
                let (ant_str, cons_raw) = if let Some((a, b)) = split_top_level_arrow(prop) {
                    (Some(a.trim()), b.trim())
                } else {
                    (None, prop.trim())
                };
                let cons_low = cons_raw.to_ascii_lowercase();
                let (next_cycle, cons_expr_str) =
                    if let Some(after_next) = strip_kw_prefix(cons_raw, &cons_low, "next") {
                        (true, after_next.trim())
                    } else {
                        (false, cons_raw)
                    };
                let antecedent = match ant_str {
                    Some(a) => Some(self.parse_psl_vhdl_expr(a, span)?),
                    None => None,
                };
                let consequent = self.parse_psl_vhdl_expr(cons_expr_str, span)?;
                return Some(PslDirective::AssertAlways {
                    label,
                    antecedent,
                    consequent,
                    next_cycle,
                    span,
                });
            }
            if let Some(prop) = strip_kw_prefix(after, &after_low, "never") {
                let expr = self.parse_psl_vhdl_expr(prop.trim(), span)?;
                return Some(PslDirective::AssertNever { label, expr, span });
            }
        }

        // 3. `cover { P }` (single-cycle boolean cover point)
        if let Some(after) = strip_kw_prefix(rest, &rest_low, "cover") {
            let inner = after
                .trim()
                .strip_prefix('{')
                .and_then(|t| t.strip_suffix('}'))
                .unwrap_or(after)
                .trim();
            if !inner.contains(';') {
                let expr = self.parse_psl_vhdl_expr(inner, span)?;
                return Some(PslDirective::Cover { label, expr, span });
            }
        }
        None
    }

    fn parse_psl_vhdl_expr(&mut self, expr_src: &str, span: Span) -> Option<ExprId> {
        let wrapped = format!(
            "architecture psl_wrap of psl_wrap is constant psl_c : boolean := ({expr_src}); begin end;"
        );
        let parsed = forkline_syntax::parse(self.hir.file, &wrapped);
        if parsed.diags.has_errors() {
            return None;
        }
        let sub_hir = lower_file(&parsed.tree, &wrapped, self.interner);
        let UnitKind::Arch(arch) = &sub_hir.units.first()?.unit else {
            return None;
        };
        let Decl::Constant {
            init: Some(sub_root),
            ..
        } = arch.decls.first()?
        else {
            return None;
        };
        // Remap sub_hir's ExprIds into `self.hir.exprs` with exact original PSL `span`!
        let base = self.hir.exprs.len() as u32;
        for node in &sub_hir.exprs {
            let remapped = remap_expr_ids(&node.kind, base);
            self.hir.exprs.push(ExprNode {
                kind: remapped,
                span,
            });
        }
        Some(ExprId(sub_root.0 + base))
    }
}

fn remap_expr_ids(expr: &Expr, base: u32) -> Expr {
    let r = |id: ExprId| ExprId(id.0 + base);
    let r_opt = |o: Option<ExprId>| o.map(r);
    let r_range = |rg: &RangeHir| match rg {
        RangeHir::Bounds { lhs, dir, rhs, span } => RangeHir::Bounds {
            lhs: r(*lhs),
            dir: *dir,
            rhs: r(*rhs),
            span: *span,
        },
        RangeHir::Attr { expr, span } => RangeHir::Attr {
            expr: r(*expr),
            span: *span,
        },
        RangeHir::Unconstrained { type_mark, span } => RangeHir::Unconstrained {
            type_mark: type_mark.clone(),
            span: *span,
        },
    };
    match expr {
        Expr::Paren(e) => Expr::Paren(r(*e)),
        Expr::Unary { op, rhs } => Expr::Unary {
            op: *op,
            rhs: r(*rhs),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: r(*lhs),
            rhs: r(*rhs),
        },
        Expr::Selected { prefix, field } => Expr::Selected {
            prefix: r(*prefix),
            field: *field,
        },
        Expr::Attr { prefix, attr, arg } => Expr::Attr {
            prefix: r(*prefix),
            attr: *attr,
            arg: r_opt(*arg),
        },
        Expr::IndexedOrCall { prefix, args } => Expr::IndexedOrCall {
            prefix: r(*prefix),
            args: args
                .iter()
                .map(|a| Assoc {
                    formal: r_opt(a.formal),
                    actual: r_opt(a.actual),
                    span: a.span,
                    delayed: a.delayed,
                })
                .collect(),
        },
        Expr::Slice { prefix, range } => Expr::Slice {
            prefix: r(*prefix),
            range: r_range(range),
        },
        Expr::Qualified { type_mark, expr } => Expr::Qualified {
            type_mark: type_mark.clone(),
            expr: r(*expr),
        },
        Expr::Aggregate(elems) => Expr::Aggregate(
            elems
                .iter()
                .map(|el| AggElem {
                    choices: el
                        .choices
                        .iter()
                        .map(|c| match c {
                            Choice::Expr(ce) => Choice::Expr(r(*ce)),
                            Choice::Range(rg) => Choice::Range(r_range(rg)),
                            Choice::Others => Choice::Others,
                        })
                        .collect(),
                    value: r(el.value),
                })
                .collect(),
        ),
        Expr::Allocator(e) => Expr::Allocator(r(*e)),
        other => other.clone(),
    }
}

fn extract_paren_inner(s: &str) -> Option<&str> {
    let open = s.find('(')?;
    let close = s.rfind(')')?;
    (close > open).then(|| s[open + 1..close].trim())
}

fn split_psl_label(s: &str) -> (Option<String>, &str) {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    if i > 0 {
        let rest = s[i..].trim_start();
        if let Some(after) = rest.strip_prefix(':') {
            return (Some(s[..i].to_owned()), after.trim_start());
        }
    }
    (None, s)
}

fn strip_kw_prefix<'a>(s: &'a str, low: &str, kw: &str) -> Option<&'a str> {
    if low.starts_with(kw)
        && s.as_bytes()
            .get(kw.len())
            .is_some_and(|c| c.is_ascii_whitespace() || *c == b'(' || *c == b'{')
    {
        Some(s[kw.len()..].trim_start())
    } else {
        None
    }
}

fn split_top_level_arrow(s: &str) -> Option<(&str, &str)> {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth = (depth - 1).max(0),
            b'-' if depth == 0 && bytes[i + 1] == b'>' => {
                return Some((&s[..i], &s[i + 2..]));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

pub fn parse_vhdl_int(raw: &str) -> Option<i64> {
    let clean: String = raw.chars().filter(|&c| c != '_').collect();
    if let Some((base_s, rest)) = clean.split_once('#') {
        let base: u32 = base_s.parse().ok()?;
        if !(2..=16).contains(&base) {
            return None;
        }
        let (digits, exp_part) = rest.split_once('#')?;
        if digits.is_empty() {
            return None;
        }
        let mut val = i64::from_str_radix(digits, base).ok()?;
        if !exp_part.is_empty() {
            let exp_s = exp_part.strip_prefix(['e', 'E'])?;
            let exp: u32 = exp_s.strip_prefix('+').unwrap_or(exp_s).parse().ok()?;
            val = val.checked_mul((base as i64).checked_pow(exp)?)?;
        }
        return Some(val);
    }
    if let Some((mant, exp_s)) = clean.split_once(['e', 'E']) {
        let m: i64 = mant.parse().ok()?;
        let exp: u32 = exp_s.strip_prefix('+').unwrap_or(exp_s).parse().ok()?;
        return m.checked_mul(10i64.checked_pow(exp)?);
    }
    clean.parse().ok()
}

pub fn parse_vhdl_real(raw: &str) -> Option<f64> {
    let clean: String = raw.chars().filter(|&c| c != '_').collect();
    if let Some((base_s, rest)) = clean.split_once('#') {
        let base: u32 = base_s.parse().ok()?;
        if !(2..=16).contains(&base) {
            return None;
        }
        let (digits, exp_part) = rest.split_once('#')?;
        let (int_s, frac_s) = match digits.split_once('.') {
            Some((i, f)) => {
                if i.is_empty() || f.is_empty() {
                    return None;
                }
                (i, f)
            }
            None => {
                if digits.is_empty() {
                    return None;
                }
                (digits, "")
            }
        };
        let base_f = base as f64;
        let mut val = 0.0_f64;
        for ch in int_s.chars() {
            let d = ch.to_digit(base)? as f64;
            val = val * base_f + d;
        }
        let mut scale = 1.0_f64 / base_f;
        for ch in frac_s.chars() {
            let d = ch.to_digit(base)? as f64;
            val += d * scale;
            scale /= base_f;
        }
        if !exp_part.is_empty() {
            let exp_s = exp_part.strip_prefix(['e', 'E'])?;
            let exp: i32 = exp_s.strip_prefix('+').unwrap_or(exp_s).parse().ok()?;
            val *= base_f.powi(exp);
        }
        return val.is_finite().then_some(val);
    }
    clean.parse::<f64>().ok().filter(|v| v.is_finite())
}
