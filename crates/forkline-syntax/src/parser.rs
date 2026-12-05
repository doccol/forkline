use forkline_base::{DiagBag, FileId, Span};

use crate::cst::{Checkpoint, SyntaxTree, TokenId, TreeBuilder};
use crate::kind::SyntaxKind;
use crate::lexer::{Token, lex};

const MAX_PARSE_DEPTH: u16 = 96;

pub struct ParseResult {
    pub tree: SyntaxTree,
    pub diags: DiagBag,
}

pub fn parse(file: FileId, text: &str) -> ParseResult {
    let mut diags = DiagBag::new();
    let tokens = lex(file, text, &mut diags);
    let mut sig_indices = Vec::with_capacity(tokens.len());
    for (i, t) in tokens.iter().enumerate() {
        if !t.kind.is_trivia() {
            sig_indices.push(i);
        }
    }
    let builder = TreeBuilder::new(file, tokens.clone());
    let mut parser = Parser {
        file,
        src: text,
        tokens,
        sig_indices,
        sig_pos: 0,
        raw_pos: 0,
        builder,
        diags,
        nest_depth: 0,
        depth_error_emitted: false,
    };
    parser.parse_root();
    parser.flush_trailing_trivia();
    let tree = parser.builder.finish();
    ParseResult {
        tree,
        diags: parser.diags,
    }
}

struct Parser<'a> {
    file: FileId,
    src: &'a str,
    tokens: Vec<Token>,
    sig_indices: Vec<usize>,
    sig_pos: usize,
    raw_pos: usize,
    builder: TreeBuilder,
    diags: DiagBag,
    nest_depth: u16,
    depth_error_emitted: bool,
}

impl<'a> Parser<'a> {
    fn enter_nesting(&mut self) -> bool {
        if self.nest_depth >= MAX_PARSE_DEPTH {
            if !self.depth_error_emitted {
                self.depth_error_emitted = true;
                let sp = self.current_span();
                self.diags.error(
                    "E_PARSE_DEPTH",
                    sp,
                    format!("maximum syntax nesting depth ({MAX_PARSE_DEPTH}) exceeded"),
                );
            }
            self.start_node(SyntaxKind::Error);
            if !self.at_eof() {
                self.bump();
            }
            self.finish_node();
            return false;
        }
        self.nest_depth += 1;
        true
    }

    fn leave_nesting(&mut self) {
        self.nest_depth = self.nest_depth.saturating_sub(1);
    }
    fn peek_text(&self, n: usize) -> &str {
        self.sig_indices
            .get(self.sig_pos + n)
            .map(|&idx| {
                let sp = self.tokens[idx].span;
                &self.src[sp.start as usize..sp.end as usize]
            })
            .unwrap_or("")
    }
    // -------------------------------------------------------------------------
    // Token stream primitives (lossless trivia handling)
    // -------------------------------------------------------------------------

    fn peek(&self, n: usize) -> SyntaxKind {
        self.sig_indices
            .get(self.sig_pos + n)
            .map(|&idx| self.tokens[idx].kind)
            .unwrap_or(SyntaxKind::Eof)
    }

    fn current(&self) -> SyntaxKind {
        self.peek(0)
    }

    fn current_span(&self) -> Span {
        if let Some(&idx) = self.sig_indices.get(self.sig_pos) {
            self.tokens[idx].span
        } else if let Some(last) = self.tokens.last() {
            Span::new(self.file, last.span.end, last.span.end)
        } else {
            Span::new(self.file, 0, 0)
        }
    }

    fn at(&self, kind: SyntaxKind) -> bool {
        self.current() == kind
    }

    fn at_eof(&self) -> bool {
        self.sig_pos >= self.sig_indices.len()
    }

    fn at_ident(&self) -> bool {
        self.current().is_ident_like()
    }

    fn eat_trivia_before_current(&mut self) {
        let target = self
            .sig_indices
            .get(self.sig_pos)
            .copied()
            .unwrap_or(self.tokens.len());
        while self.raw_pos < target {
            self.builder.token(TokenId(self.raw_pos as u32));
            self.raw_pos += 1;
        }
    }

    fn flush_trailing_trivia(&mut self) {
        while self.raw_pos < self.tokens.len() {
            self.builder.token(TokenId(self.raw_pos as u32));
            self.raw_pos += 1;
        }
    }

    fn bump(&mut self) {
        if self.at_eof() {
            return;
        }
        self.eat_trivia_before_current();
        let idx = self.sig_indices[self.sig_pos];
        debug_assert_eq!(self.raw_pos, idx);
        self.builder.token(TokenId(idx as u32));
        self.raw_pos += 1;
        self.sig_pos += 1;
    }

    fn eat(&mut self, kind: SyntaxKind) -> bool {
        if self.at(kind) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn eat_ident(&mut self) -> bool {
        if self.at_ident() {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: SyntaxKind) -> bool {
        if self.eat(kind) {
            true
        } else {
            self.diags.error(
                "E_PARSE_EXPECT",
                self.current_span(),
                format!("expected {:?}, found {:?}", kind, self.current()),
            );
            false
        }
    }

    fn expect_ident(&mut self) -> bool {
        if self.eat_ident() {
            true
        } else {
            self.diags.error(
                "E_PARSE_IDENT",
                self.current_span(),
                format!("expected identifier, found {:?}", self.current()),
            );
            false
        }
    }

    fn checkpoint(&mut self) -> Checkpoint {
        self.eat_trivia_before_current();
        self.builder.checkpoint()
    }

    fn start_node(&mut self, kind: SyntaxKind) {
        self.eat_trivia_before_current();
        self.builder.start_node(kind);
    }

    fn finish_node(&mut self) {
        self.builder.finish_node();
    }

    fn ensure_progress(&mut self, prev: usize, ctx: &str) {
        if self.sig_pos == prev && !self.at_eof() {
            self.diags.error(
                "E_PARSE_UNEXPECTED",
                self.current_span(),
                format!("unexpected token {:?} in {ctx}", self.current()),
            );
            self.start_node(SyntaxKind::Error);
            self.bump();
            self.finish_node();
        }
    }

    fn error_and_skip_to_semi(&mut self, msg: impl Into<String>) {
        self.diags.error("E_PARSE", self.current_span(), msg);
        self.start_node(SyntaxKind::Error);
        while !self.at_eof() {
            let prev = self.sig_pos;
            if self.eat(SyntaxKind::Semi) {
                break;
            }
            if matches!(
                self.current(),
                SyntaxKind::KwEnd
                    | SyntaxKind::KwBegin
                    | SyntaxKind::KwEntity
                    | SyntaxKind::KwArchitecture
                    | SyntaxKind::KwPackage
                    | SyntaxKind::KwConfiguration
            ) {
                break;
            }
            self.bump();
            self.ensure_progress(prev, "error recovery");
        }
        self.finish_node();
    }

    // -------------------------------------------------------------------------
    // Root & Design Units
    // -------------------------------------------------------------------------

    fn parse_root(&mut self) {
        while !self.at_eof() {
            let prev = self.sig_pos;
            self.parse_design_unit();
            if self.sig_pos == prev && !self.at_eof() {
                self.error_and_skip_to_semi(format!(
                    "unexpected token {:?} at top level",
                    self.current()
                ));
                self.ensure_progress(prev, "design file");
            }
        }
    }

    fn parse_design_unit(&mut self) {
        self.start_node(SyntaxKind::DesignUnit);

        // Context clause (library / use / context ref), careful to distinguish
        // `context <id> is ...` (context declaration) from `context <name>;` (context ref).
        let has_context_items = self.at_context_clause_item();
        if has_context_items {
            self.start_node(SyntaxKind::ContextClause);
            while self.at_context_clause_item() {
                match self.current() {
                    SyntaxKind::KwLibrary => self.parse_library_clause(),
                    SyntaxKind::KwUse => self.parse_use_clause(),
                    SyntaxKind::KwContext => self.parse_context_ref(),
                    _ => break,
                }
            }
            self.finish_node();
        }

        if !self.at_eof() {
            match self.current() {
                SyntaxKind::KwEntity => self.parse_entity_decl(),
                SyntaxKind::KwArchitecture => self.parse_arch_decl(),
                SyntaxKind::KwPackage => self.parse_package_unit(),
                SyntaxKind::KwContext => self.parse_context_decl(),
                SyntaxKind::KwConfiguration => self.parse_config_decl(),
                _ => {
                    if !has_context_items {
                        self.error_and_skip_to_semi(format!(
                            "expected design unit (entity, architecture, package, context, configuration), found {:?}",
                            self.current()
                        ));
                    }
                }
            }
        }

        self.finish_node();
    }

    fn at_context_clause_item(&self) -> bool {
        match self.current() {
            SyntaxKind::KwLibrary | SyntaxKind::KwUse => true,
            // `context foo.bar;` is a context reference; `context foo is ...` is a context declaration.
            SyntaxKind::KwContext => self.peek(2) != SyntaxKind::KwIs,
            _ => false,
        }
    }

    fn parse_library_clause(&mut self) {
        self.start_node(SyntaxKind::LibraryClause);
        self.expect(SyntaxKind::KwLibrary);
        self.expect_ident();
        while self.eat(SyntaxKind::Comma) {
            self.expect_ident();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_use_clause(&mut self) {
        self.start_node(SyntaxKind::UseClause);
        self.expect(SyntaxKind::KwUse);
        self.parse_selected_name();
        while self.eat(SyntaxKind::Comma) {
            self.parse_selected_name();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_context_ref(&mut self) {
        self.start_node(SyntaxKind::ContextRef);
        self.expect(SyntaxKind::KwContext);
        self.parse_selected_name();
        while self.eat(SyntaxKind::Comma) {
            self.parse_selected_name();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_context_decl(&mut self) {
        self.start_node(SyntaxKind::ContextDecl);
        self.expect(SyntaxKind::KwContext);
        self.expect_ident();
        self.expect(SyntaxKind::KwIs);
        self.start_node(SyntaxKind::ContextClause);
        while self.at_context_clause_item() {
            match self.current() {
                SyntaxKind::KwLibrary => self.parse_library_clause(),
                SyntaxKind::KwUse => self.parse_use_clause(),
                SyntaxKind::KwContext => self.parse_context_ref(),
                _ => break,
            }
        }
        self.finish_node();
        self.expect(SyntaxKind::KwEnd);
        self.eat(SyntaxKind::KwContext);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_entity_decl(&mut self) {
        self.start_node(SyntaxKind::EntityDecl);
        self.expect(SyntaxKind::KwEntity);
        self.expect_ident();
        self.expect(SyntaxKind::KwIs);
        if self.at(SyntaxKind::KwGeneric) {
            self.parse_generic_clause();
        }
        if self.at(SyntaxKind::KwPort) {
            self.parse_port_clause();
        }
        self.parse_declarations_until(&[SyntaxKind::KwBegin, SyntaxKind::KwEnd]);
        if self.eat(SyntaxKind::KwBegin) {
            self.parse_concurrent_stmts_until(&[SyntaxKind::KwEnd]);
        }
        self.expect(SyntaxKind::KwEnd);
        self.eat(SyntaxKind::KwEntity);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_arch_decl(&mut self) {
        self.start_node(SyntaxKind::ArchDecl);
        self.expect(SyntaxKind::KwArchitecture);
        self.expect_ident();
        self.expect(SyntaxKind::KwOf);
        self.parse_selected_name();
        self.expect(SyntaxKind::KwIs);
        self.parse_declarations_until(&[SyntaxKind::KwBegin, SyntaxKind::KwEnd]);
        self.expect(SyntaxKind::KwBegin);
        self.parse_concurrent_stmts_until(&[SyntaxKind::KwEnd]);
        self.expect(SyntaxKind::KwEnd);
        self.eat(SyntaxKind::KwArchitecture);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_package_unit(&mut self) {
        if self.peek(1) == SyntaxKind::KwBody {
            self.start_node(SyntaxKind::PackageBody);
            self.expect(SyntaxKind::KwPackage);
            self.expect(SyntaxKind::KwBody);
            self.expect_ident();
            self.expect(SyntaxKind::KwIs);
            self.parse_declarations_until(&[SyntaxKind::KwEnd]);
            self.expect(SyntaxKind::KwEnd);
            if self.eat(SyntaxKind::KwPackage) {
                self.eat(SyntaxKind::KwBody);
            }
            self.eat_ident();
            self.expect(SyntaxKind::Semi);
            self.finish_node();
        } else if self.peek(2) == SyntaxKind::KwIs && self.peek(3) == SyntaxKind::KwNew {
            self.start_node(SyntaxKind::PackageInstDecl);
            self.expect(SyntaxKind::KwPackage);
            self.expect_ident();
            self.expect(SyntaxKind::KwIs);
            self.expect(SyntaxKind::KwNew);
            self.parse_selected_name();
            if self.at(SyntaxKind::KwGeneric) && self.peek(1) == SyntaxKind::KwMap {
                self.parse_generic_map_aspect();
            }
            self.expect(SyntaxKind::Semi);
            self.finish_node();
        } else {
            self.start_node(SyntaxKind::PackageDecl);
            self.expect(SyntaxKind::KwPackage);
            self.expect_ident();
            self.expect(SyntaxKind::KwIs);
            if self.at(SyntaxKind::KwGeneric) && self.peek(1) != SyntaxKind::KwMap {
                self.parse_generic_clause();
            }
            if self.at(SyntaxKind::KwGeneric) && self.peek(1) == SyntaxKind::KwMap {
                self.parse_generic_map_aspect();
                self.eat(SyntaxKind::Semi);
            }
            self.parse_declarations_until(&[SyntaxKind::KwEnd]);
            self.expect(SyntaxKind::KwEnd);
            self.eat(SyntaxKind::KwPackage);
            self.eat_ident();
            self.expect(SyntaxKind::Semi);
            self.finish_node();
        }
    }

    fn parse_config_decl(&mut self) {
        self.start_node(SyntaxKind::ConfigDecl);
        self.expect(SyntaxKind::KwConfiguration);
        self.expect_ident();
        self.expect(SyntaxKind::KwOf);
        self.parse_selected_name();
        self.expect(SyntaxKind::KwIs);
        while !self.at_eof() && !self.at(SyntaxKind::KwEnd) {
            let prev = self.sig_pos;
            match self.current() {
                SyntaxKind::KwUse => self.parse_use_clause(),
                SyntaxKind::KwAttribute => self.parse_attribute_decl_or_spec(),
                SyntaxKind::KwGroup => self.parse_group_decl(),
                SyntaxKind::KwFor => self.parse_block_config(),
                _ => {
                    self.error_and_skip_to_semi(format!(
                        "unexpected token {:?} in configuration",
                        self.current()
                    ));
                }
            }
            self.ensure_progress(prev, "configuration");
        }
        self.expect(SyntaxKind::KwEnd);
        self.eat(SyntaxKind::KwConfiguration);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_block_config(&mut self) {
        if !self.enter_nesting() {
            return;
        }
        self.start_node(SyntaxKind::BlockConfig);
        self.expect(SyntaxKind::KwFor);
        // Block specification: arch_name | label [ ( index ) ]
        self.parse_selected_name();
        if self.at(SyntaxKind::LParen) {
            self.parse_paren_group_raw();
        }
        while !self.at_eof() && !self.at(SyntaxKind::KwEnd) {
            let prev = self.sig_pos;
            if self.at(SyntaxKind::KwUse) {
                self.parse_use_clause();
            } else if self.at(SyntaxKind::KwFor) {
                if self.is_comp_config_ahead() {
                    self.parse_comp_config();
                } else {
                    self.parse_block_config();
                }
            } else {
                self.error_and_skip_to_semi(format!(
                    "unexpected token {:?} in block configuration",
                    self.current()
                ));
            }
            self.ensure_progress(prev, "block configuration");
        }
        self.expect(SyntaxKind::KwEnd);
        self.expect(SyntaxKind::KwFor);
        self.expect(SyntaxKind::Semi);
        self.finish_node();
        self.leave_nesting();
    }

    fn is_comp_config_ahead(&self) -> bool {
        // `for <inst_list> : <comp_name> ...` has a `:` before `;` or `end` or `for`
        let mut k = 1;
        while k < 32 {
            match self.peek(k) {
                SyntaxKind::Colon => return true,
                SyntaxKind::Semi | SyntaxKind::KwFor | SyntaxKind::KwEnd | SyntaxKind::Eof => {
                    return false;
                }
                _ => k += 1,
            }
        }
        false
    }

    fn parse_comp_config(&mut self) {
        if !self.enter_nesting() {
            return;
        }
        self.start_node(SyntaxKind::CompConfig);
        self.expect(SyntaxKind::KwFor);
        self.parse_comp_spec();
        if self.at(SyntaxKind::KwUse) || self.at(SyntaxKind::KwGeneric) || self.at(SyntaxKind::KwPort)
        {
            self.parse_binding_indication();
            self.expect(SyntaxKind::Semi);
        }
        if self.at(SyntaxKind::KwFor) {
            self.parse_block_config();
        }
        self.expect(SyntaxKind::KwEnd);
        self.expect(SyntaxKind::KwFor);
        self.expect(SyntaxKind::Semi);
        self.finish_node();
        self.leave_nesting();
    }

    fn parse_comp_spec(&mut self) {
        if self.eat(SyntaxKind::KwAll) || self.eat(SyntaxKind::KwOthers) {
            // ok
        } else {
            self.expect_ident();
            while self.eat(SyntaxKind::Comma) {
                self.expect_ident();
            }
        }
        self.expect(SyntaxKind::Colon);
        self.parse_selected_name();
    }

    fn parse_binding_indication(&mut self) {
        if self.eat(SyntaxKind::KwUse) {
            if self.eat(SyntaxKind::KwOpen) {
                // open
            } else if self.eat(SyntaxKind::KwEntity) {
                self.parse_selected_name();
                if self.at(SyntaxKind::LParen) {
                    self.bump();
                    self.expect_ident();
                    self.expect(SyntaxKind::RParen);
                }
            } else {
                self.eat(SyntaxKind::KwConfiguration);
                self.parse_selected_name();
            }
        }
        if self.at(SyntaxKind::KwGeneric) && self.peek(1) == SyntaxKind::KwMap {
            self.parse_generic_map_aspect();
        }
        if self.at(SyntaxKind::KwPort) && self.peek(1) == SyntaxKind::KwMap {
            self.parse_port_map_aspect();
        }
    }

    // -------------------------------------------------------------------------
    // Generic / Port Clauses & Maps
    // -------------------------------------------------------------------------

    fn parse_generic_clause(&mut self) {
        self.start_node(SyntaxKind::GenericClause);
        self.expect(SyntaxKind::KwGeneric);
        self.expect(SyntaxKind::LParen);
        if self.at(SyntaxKind::RParen) {
            self.diags.error(
                "E_PARSE_EMPTY_LIST",
                self.current_span(),
                "a generic list must declare at least one generic".to_owned(),
            );
        }
        self.parse_interface_list();
        self.expect(SyntaxKind::RParen);
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_port_clause(&mut self) {
        self.start_node(SyntaxKind::PortClause);
        self.expect(SyntaxKind::KwPort);
        self.expect(SyntaxKind::LParen);
        if self.at(SyntaxKind::RParen) {
            self.diags.error(
                "E_PARSE_EMPTY_LIST",
                self.current_span(),
                "a port list must declare at least one port".to_owned(),
            );
        }
        self.parse_interface_list();
        self.expect(SyntaxKind::RParen);
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_generic_map_aspect(&mut self) {
        self.start_node(SyntaxKind::GenericMapAspect);
        self.expect(SyntaxKind::KwGeneric);
        self.expect(SyntaxKind::KwMap);
        self.expect(SyntaxKind::LParen);
        self.parse_assoc_list();
        self.expect(SyntaxKind::RParen);
        self.finish_node();
    }

    fn parse_port_map_aspect(&mut self) {
        self.start_node(SyntaxKind::PortMapAspect);
        self.expect(SyntaxKind::KwPort);
        self.expect(SyntaxKind::KwMap);
        self.expect(SyntaxKind::LParen);
        self.parse_assoc_list();
        self.expect(SyntaxKind::RParen);
        self.finish_node();
    }

    fn parse_interface_list(&mut self) {
        self.start_node(SyntaxKind::InterfaceList);
        while !self.at_eof() && !self.at(SyntaxKind::RParen) {
            let prev = self.sig_pos;
            self.parse_interface_decl();
            if !self.eat(SyntaxKind::Semi) {
                break;
            }
            self.ensure_progress(prev, "interface list");
        }
        self.finish_node();
    }

    fn parse_interface_decl(&mut self) {
        self.start_node(SyntaxKind::InterfaceDecl);
        // VHDL-2008 interface type / subprogram / package declarations inside generics:
        if self.at(SyntaxKind::KwType) {
            self.bump();
            self.expect_ident();
            // Optional VHDL-2019 generic type constraint (`is range <>`, `is (<>)`, `is array (...) of ...`, `is private`)
            if self.eat(SyntaxKind::KwIs) {
                let mut depth = 0u32;
                while !(self.at_eof()
                    || (depth == 0
                        && matches!(self.current(), SyntaxKind::Semi | SyntaxKind::RParen)))
                {
                    if self.at(SyntaxKind::LParen) {
                        depth += 1;
                    } else if self.at(SyntaxKind::RParen) {
                        depth = depth.saturating_sub(1);
                    }
                    self.bump();
                }
            }
            self.finish_node();
            return;
        }
        if matches!(
            self.current(),
            SyntaxKind::KwPure | SyntaxKind::KwImpure | SyntaxKind::KwFunction | SyntaxKind::KwProcedure
        ) {
            self.parse_subprogram_spec();
            if self.eat(SyntaxKind::KwIs) && !self.eat(SyntaxKind::Box) {
                if self.at(SyntaxKind::StringLit) {
                    self.bump();
                } else {
                    self.parse_selected_name();
                }
            }
            self.finish_node();
            return;
        }
        if self.at(SyntaxKind::KwPackage) {
            self.bump();
            self.expect_ident();
            self.expect(SyntaxKind::KwIs);
            self.expect(SyntaxKind::KwNew);
            self.parse_selected_name();
            if self.at(SyntaxKind::KwGeneric) && self.peek(1) == SyntaxKind::KwMap {
                self.expect(SyntaxKind::KwGeneric);
                self.expect(SyntaxKind::KwMap);
                self.expect(SyntaxKind::LParen);
                if !self.eat(SyntaxKind::Box) && !self.eat(SyntaxKind::KwDefault) {
                    self.parse_assoc_list();
                }
                self.expect(SyntaxKind::RParen);
            }
            self.finish_node();
            return;
        }

        // Standard object interface declaration: [constant|signal|variable|file] id, ... : [mode] subtype [bus] [:= expr]
        if matches!(
            self.current(),
            SyntaxKind::KwConstant
                | SyntaxKind::KwSignal
                | SyntaxKind::KwVariable
                | SyntaxKind::KwFile
        ) {
            self.bump();
        }
        self.expect_ident();
        while self.eat(SyntaxKind::Comma) {
            self.expect_ident();
        }
        self.expect(SyntaxKind::Colon);
        if matches!(
            self.current(),
            SyntaxKind::KwIn
                | SyntaxKind::KwOut
                | SyntaxKind::KwInout
                | SyntaxKind::KwBuffer
                | SyntaxKind::KwLinkage
        ) {
            self.bump();
        } else if self.at(SyntaxKind::KwView) && self.peek(1).is_ident_like() {
            // VHDL-2019 view mode hook
            self.bump();
        }
        self.parse_subtype_indication();
        self.eat(SyntaxKind::KwBus);
        if self.eat(SyntaxKind::Assign) {
            self.parse_expr();
        }
        self.finish_node();
    }

    fn parse_assoc_list(&mut self) {
        self.start_node(SyntaxKind::AssocList);
        while !self.at_eof() && !self.at(SyntaxKind::RParen) {
            let prev = self.sig_pos;
            self.parse_assoc_elem();
            if !self.eat(SyntaxKind::Comma) {
                break;
            }
            self.ensure_progress(prev, "association list");
        }
        self.finish_node();
    }

    fn parse_assoc_elem(&mut self) {
        self.start_node(SyntaxKind::AssocElem);
        if self.has_arrow_at_top_level() {
            // Formal part (`name =>` or `conv(name) =>` or `others =>`)
            if self.at(SyntaxKind::KwOthers) {
                self.bump();
            } else {
                self.parse_expr_stopping_at_arrow();
            }
            self.expect(SyntaxKind::Arrow);
        }
        if self.eat(SyntaxKind::KwOpen) {
            // open
        } else {
            self.eat(SyntaxKind::KwInertial);
            self.parse_expr();
        }
        self.finish_node();
    }

    fn has_arrow_at_top_level(&self) -> bool {
        let mut depth = 0usize;
        let mut k = 0usize;
        loop {
            match self.peek(k) {
                SyntaxKind::LParen | SyntaxKind::LBracket => depth += 1,
                SyntaxKind::RParen | SyntaxKind::RBracket => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                SyntaxKind::Arrow if depth == 0 => return true,
                SyntaxKind::Comma | SyntaxKind::Semi | SyntaxKind::Eof if depth == 0 => {
                    return false;
                }
                _ => {}
            }
            k += 1;
            if k > 256 {
                return false;
            }
        }
    }

    fn parse_expr_stopping_at_arrow(&mut self) {
        // Parse a formal/choice expression (can be a name, slice, type conversion, or choices separated by `|`).
        self.parse_expr();
        if self.at(SyntaxKind::KwTo) || self.at(SyntaxKind::KwDownto) {
            self.bump();
            self.parse_expr();
        }
        while self.eat(SyntaxKind::Bar) {
            if !self.eat(SyntaxKind::KwOthers) {
                self.parse_expr();
                if self.at(SyntaxKind::KwTo) || self.at(SyntaxKind::KwDownto) {
                    self.bump();
                    self.parse_expr();
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Declarations
    // -------------------------------------------------------------------------

    fn parse_declarations_until(&mut self, stop: &[SyntaxKind]) {
        if !self.enter_nesting() {
            return;
        }
        self.parse_declarations_until_inner(stop);
        self.leave_nesting();
    }

    fn parse_declarations_until_inner(&mut self, stop: &[SyntaxKind]) {
        while !self.at_eof() && !stop.contains(&self.current()) {
            let prev = self.sig_pos;
            match self.current() {
                SyntaxKind::KwSignal => self.parse_signal_decl(),
                SyntaxKind::KwConstant => self.parse_constant_decl(),
                SyntaxKind::KwVariable | SyntaxKind::KwShared => self.parse_variable_decl(),
                SyntaxKind::KwFile => self.parse_file_decl(),
                SyntaxKind::KwType => self.parse_type_decl(),
                SyntaxKind::KwSubtype => self.parse_subtype_decl(),
                SyntaxKind::KwComponent => self.parse_component_decl(),
                SyntaxKind::KwPure
                | SyntaxKind::KwImpure
                | SyntaxKind::KwFunction
                | SyntaxKind::KwProcedure => self.parse_subprogram_decl_or_body(),
                SyntaxKind::KwAlias => self.parse_alias_decl(),
                SyntaxKind::KwAttribute => self.parse_attribute_decl_or_spec(),
                SyntaxKind::KwUse => self.parse_use_clause(),
                SyntaxKind::KwGroup => self.parse_group_decl(),
                SyntaxKind::KwDisconnect => self.parse_disconnect_spec(),
                SyntaxKind::KwFor => self.parse_config_spec(),
                SyntaxKind::KwPackage => self.parse_package_unit(),
                SyntaxKind::KwDefault => {
                    // VHDL-2008 inline PSL `default clock is <expr>;`
                    while !self.at_eof() && !self.at(SyntaxKind::Semi) {
                        self.bump();
                    }
                    self.eat(SyntaxKind::Semi);
                }
                _ => {
                    self.error_and_skip_to_semi(format!(
                        "unexpected token {:?} in declarative part",
                        self.current()
                    ));
                }
            }
            self.ensure_progress(prev, "declarative part");
        }
    }

    fn parse_signal_decl(&mut self) {
        self.start_node(SyntaxKind::SignalDecl);
        self.expect(SyntaxKind::KwSignal);
        self.expect_ident();
        while self.eat(SyntaxKind::Comma) {
            self.expect_ident();
        }
        self.expect(SyntaxKind::Colon);
        self.parse_subtype_indication();
        if self.at(SyntaxKind::KwRegister) || self.at(SyntaxKind::KwBus) {
            self.bump();
        }
        if self.eat(SyntaxKind::Assign) {
            self.parse_expr();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_constant_decl(&mut self) {
        self.start_node(SyntaxKind::ConstantDecl);
        self.expect(SyntaxKind::KwConstant);
        self.expect_ident();
        while self.eat(SyntaxKind::Comma) {
            self.expect_ident();
        }
        self.expect(SyntaxKind::Colon);
        self.parse_subtype_indication();
        if self.eat(SyntaxKind::Assign) {
            self.parse_expr();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_variable_decl(&mut self) {
        self.start_node(SyntaxKind::VariableDecl);
        self.eat(SyntaxKind::KwShared);
        self.expect(SyntaxKind::KwVariable);
        self.expect_ident();
        while self.eat(SyntaxKind::Comma) {
            self.expect_ident();
        }
        self.expect(SyntaxKind::Colon);
        self.parse_subtype_indication();
        if self.eat(SyntaxKind::Assign) {
            self.parse_expr();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_file_decl(&mut self) {
        self.start_node(SyntaxKind::FileDecl);
        self.expect(SyntaxKind::KwFile);
        self.expect_ident();
        while self.eat(SyntaxKind::Comma) {
            self.expect_ident();
        }
        self.expect(SyntaxKind::Colon);
        self.parse_subtype_indication();
        if self.eat(SyntaxKind::KwOpen) {
            self.parse_expr();
        }
        if self.eat(SyntaxKind::KwIs) {
            // VHDL-87 optional mode before filename (e.g. `is in "foo.txt"`)
            if self.at(SyntaxKind::KwIn) || self.at(SyntaxKind::KwOut) {
                self.bump();
            }
            self.parse_expr();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_type_decl(&mut self) {
        self.start_node(SyntaxKind::TypeDecl);
        self.expect(SyntaxKind::KwType);
        self.expect_ident();
        if self.eat(SyntaxKind::KwIs) {
            match self.current() {
                SyntaxKind::LParen => self.parse_enum_type_def(),
                SyntaxKind::KwRange => self.parse_range_or_physical_type_def(),
                SyntaxKind::KwArray => self.parse_array_type_def(),
                SyntaxKind::KwRecord => self.parse_record_type_def(),
                SyntaxKind::KwAccess => {
                    self.start_node(SyntaxKind::AccessTypeDef);
                    self.bump();
                    self.parse_subtype_indication();
                    self.finish_node();
                }
                SyntaxKind::KwFile => {
                    self.start_node(SyntaxKind::FileTypeDef);
                    self.bump();
                    self.expect(SyntaxKind::KwOf);
                    self.parse_selected_name();
                    self.finish_node();
                }
                SyntaxKind::KwProtected => self.parse_protected_type_def(),
                _ => {
                    self.error_and_skip_to_semi(format!(
                        "expected type definition, found {:?}",
                        self.current()
                    ));
                    self.finish_node();
                    return;
                }
            }
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_enum_type_def(&mut self) {
        self.start_node(SyntaxKind::EnumTypeDef);
        self.expect(SyntaxKind::LParen);
        while !self.at_eof() && !self.at(SyntaxKind::RParen) {
            let prev = self.sig_pos;
            if self.at_ident() || self.at(SyntaxKind::CharLit) {
                self.bump();
            } else {
                self.diags.error(
                    "E_PARSE_ENUM",
                    self.current_span(),
                    format!("expected enumeration literal, found {:?}", self.current()),
                );
                self.bump();
            }
            if !self.eat(SyntaxKind::Comma) {
                break;
            }
            self.ensure_progress(prev, "enumeration type definition");
        }
        self.expect(SyntaxKind::RParen);
        self.finish_node();
    }

    fn parse_range_or_physical_type_def(&mut self) {
        let cp = self.checkpoint();
        self.expect(SyntaxKind::KwRange);
        self.parse_range_expr();
        if self.eat(SyntaxKind::KwUnits) {
            self.builder.start_node_at(cp, SyntaxKind::PhysicalTypeDef);
            // Primary unit declaration: `id;`
            self.expect_ident();
            self.expect(SyntaxKind::Semi);
            while !self.at_eof() && !self.at(SyntaxKind::KwEnd) {
                let prev = self.sig_pos;
                if self.at_ident() {
                    self.bump();
                    self.expect(SyntaxKind::Eq);
                    self.parse_expr();
                    self.expect(SyntaxKind::Semi);
                }
                self.ensure_progress(prev, "physical type units");
            }
            self.expect(SyntaxKind::KwEnd);
            self.expect(SyntaxKind::KwUnits);
            self.eat_ident();
            self.finish_node();
        } else {
            self.builder.start_node_at(cp, SyntaxKind::RangeTypeDef);
            self.finish_node();
        }
    }

    fn parse_array_type_def(&mut self) {
        self.start_node(SyntaxKind::ArrayTypeDef);
        self.expect(SyntaxKind::KwArray);
        self.expect(SyntaxKind::LParen);
        while !self.at_eof() && !self.at(SyntaxKind::RParen) {
            let prev = self.sig_pos;
            self.parse_array_index_spec();
            if !self.eat(SyntaxKind::Comma) {
                break;
            }
            self.ensure_progress(prev, "array index specification");
        }
        self.expect(SyntaxKind::RParen);
        self.expect(SyntaxKind::KwOf);
        self.parse_subtype_indication();
        self.finish_node();
    }

    fn parse_array_index_spec(&mut self) {
        // Either unconstrained `type_mark range <>` OR discrete_range (`expr to/downto expr` or `type_mark [range ...]`).
        if self.is_unconstrained_index_ahead() {
            self.parse_selected_name();
            self.expect(SyntaxKind::KwRange);
            self.expect(SyntaxKind::Box);
        } else {
            self.parse_discrete_range();
        }
    }

    fn is_unconstrained_index_ahead(&self) -> bool {
        let mut k = 0;
        while k < 16 {
            match self.peek(k) {
                SyntaxKind::KwRange => return self.peek(k + 1) == SyntaxKind::Box,
                SyntaxKind::Comma | SyntaxKind::RParen | SyntaxKind::Eof => return false,
                _ => k += 1,
            }
        }
        false
    }

    fn parse_record_type_def(&mut self) {
        self.start_node(SyntaxKind::RecordTypeDef);
        self.expect(SyntaxKind::KwRecord);
        while !self.at_eof() && !self.at(SyntaxKind::KwEnd) {
            let prev = self.sig_pos;
            if self.at_ident() {
                self.start_node(SyntaxKind::RecordField);
                self.bump();
                while self.eat(SyntaxKind::Comma) {
                    self.expect_ident();
                }
                self.expect(SyntaxKind::Colon);
                self.parse_subtype_indication();
                self.expect(SyntaxKind::Semi);
                self.finish_node();
            }
            self.ensure_progress(prev, "record type definition");
        }
        self.expect(SyntaxKind::KwEnd);
        self.expect(SyntaxKind::KwRecord);
        self.eat_ident();
        self.finish_node();
    }

    fn parse_protected_type_def(&mut self) {
        if self.peek(1) == SyntaxKind::KwBody {
            self.start_node(SyntaxKind::ProtectedTypeBody);
            self.expect(SyntaxKind::KwProtected);
            self.expect(SyntaxKind::KwBody);
            self.parse_declarations_until(&[SyntaxKind::KwEnd]);
            self.expect(SyntaxKind::KwEnd);
            self.expect(SyntaxKind::KwProtected);
            self.expect(SyntaxKind::KwBody);
            self.eat_ident();
            self.finish_node();
        } else {
            self.start_node(SyntaxKind::ProtectedTypeDecl);
            self.expect(SyntaxKind::KwProtected);
            self.parse_declarations_until(&[SyntaxKind::KwEnd]);
            self.expect(SyntaxKind::KwEnd);
            self.expect(SyntaxKind::KwProtected);
            self.eat_ident();
            self.finish_node();
        }
    }

    fn parse_subtype_decl(&mut self) {
        self.start_node(SyntaxKind::SubtypeDecl);
        self.expect(SyntaxKind::KwSubtype);
        self.expect_ident();
        self.expect(SyntaxKind::KwIs);
        self.parse_subtype_indication();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_subtype_indication(&mut self) {
        self.start_node(SyntaxKind::SubtypeIndication);
        // Optional VHDL-2008 parenthesized element resolution indication `(res_fn)` or `(field res_fn, ...)`
        if self.at(SyntaxKind::LParen) {
            self.parse_paren_group_raw();
        }
        // Parse type_mark (or resolution_fn followed by type_mark)
        self.parse_selected_name();
        // VHDL-2008 subtype attribute (`obj'subtype`, `arr'element`, `T'base`)
        while self.eat(SyntaxKind::Tick) {
            if self.at_ident()
                || matches!(
                    self.current(),
                    SyntaxKind::KwSubtype
                        | SyntaxKind::KwRange
                        | SyntaxKind::KwArray
                        | SyntaxKind::KwRecord
                )
            {
                self.bump();
            }
        }
        if self.at_ident() {
            // The first selected_name was a resolution function! Parse the actual type_mark now.
            self.parse_selected_name();
            while self.eat(SyntaxKind::Tick) {
                if self.at_ident() || matches!(self.current(), SyntaxKind::KwSubtype | SyntaxKind::KwRange) {
                    self.bump();
                }
            }
        }
        // Optional range or index/record constraint(s)
        if self.at(SyntaxKind::KwRange) {
            self.start_node(SyntaxKind::RangeConstraint);
            self.bump();
            self.parse_range_expr();
            self.finish_node();
        }
        while self.at(SyntaxKind::LParen) {
            self.parse_index_or_record_constraint();
        }
        self.finish_node();
    }

    /// Array index constraint `(1 to 8, 0 to 3)` or VHDL-2008 record element
    /// constraint `(adr(29 downto 0), dat(31 downto 0))`, possibly nested.
    fn parse_index_or_record_constraint(&mut self) {
        self.start_node(SyntaxKind::IndexConstraint);
        self.expect(SyntaxKind::LParen);
        while !self.at_eof() && !self.at(SyntaxKind::RParen) {
            let prev = self.sig_pos;
            if self.eat(SyntaxKind::KwOpen) {
                // VHDL-2008 `(open)`
            } else if self.at_ident()
                && self.peek(1) == SyntaxKind::LParen
                && !self.is_expr_range_ahead()
            {
                // `field(7 downto 0)` or `field(0 to n)(payload(7 downto 0))`
                self.bump();
                while self.at(SyntaxKind::LParen) {
                    self.parse_index_or_record_constraint();
                }
            } else {
                self.parse_discrete_range();
            }
            if !self.eat(SyntaxKind::Comma) {
                break;
            }
            self.ensure_progress(prev, "index constraint");
        }
        self.expect(SyntaxKind::RParen);
        self.finish_node();
    }

    fn is_expr_range_ahead(&self) -> bool {
        let mut depth = 0usize;
        let mut k = 0usize;
        while k < 64 {
            match self.peek(k) {
                SyntaxKind::LParen => depth += 1,
                SyntaxKind::RParen => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                SyntaxKind::KwTo | SyntaxKind::KwDownto if depth == 0 => return true,
                SyntaxKind::Comma | SyntaxKind::Semi | SyntaxKind::Eof if depth == 0 => {
                    return false;
                }
                _ => {}
            }
            k += 1;
        }
        false
    }

    fn parse_component_decl(&mut self) {
        self.start_node(SyntaxKind::ComponentDecl);
        self.expect(SyntaxKind::KwComponent);
        self.expect_ident();
        self.eat(SyntaxKind::KwIs);
        if self.at(SyntaxKind::KwGeneric) {
            self.parse_generic_clause();
        }
        if self.at(SyntaxKind::KwPort) {
            self.parse_port_clause();
        }
        self.expect(SyntaxKind::KwEnd);
        self.expect(SyntaxKind::KwComponent);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_subprogram_decl_or_body(&mut self) {
        let cp = self.checkpoint();
        self.parse_subprogram_spec();
        if self.eat(SyntaxKind::KwIs) {
            if self.eat(SyntaxKind::KwNew) {
                self.builder.start_node_at(cp, SyntaxKind::SubprogramInstDecl);
                self.parse_selected_name();
                if self.at(SyntaxKind::LBracket) {
                    self.parse_signature();
                }
                if self.at(SyntaxKind::KwGeneric) && self.peek(1) == SyntaxKind::KwMap {
                    self.parse_generic_map_aspect();
                }
                self.expect(SyntaxKind::Semi);
                self.finish_node();
                return;
            }
            self.builder.start_node_at(cp, SyntaxKind::SubprogramBody);
            self.parse_declarations_until(&[SyntaxKind::KwBegin, SyntaxKind::KwEnd]);
            self.expect(SyntaxKind::KwBegin);
            self.parse_seq_stmts_until(&[SyntaxKind::KwEnd]);
            self.expect(SyntaxKind::KwEnd);
            if self.at(SyntaxKind::KwFunction) || self.at(SyntaxKind::KwProcedure) {
                self.bump();
            }
            if self.at_ident() || self.at(SyntaxKind::StringLit) {
                self.bump();
            }
            self.expect(SyntaxKind::Semi);
            self.finish_node();
        } else {
            self.builder.start_node_at(cp, SyntaxKind::SubprogramDecl);
            self.expect(SyntaxKind::Semi);
            self.finish_node();
        }
    }

    fn parse_subprogram_spec(&mut self) {
        if self.at(SyntaxKind::KwPure) || self.at(SyntaxKind::KwImpure) {
            self.bump();
        }
        let is_func = if self.eat(SyntaxKind::KwFunction) {
            true
        } else {
            self.expect(SyntaxKind::KwProcedure);
            false
        };
        // Designator: identifier or operator symbol ("+", "and", ...)
        if self.at_ident() || self.at(SyntaxKind::StringLit) {
            self.bump();
        } else {
            self.expect_ident();
        }
        // Optional VHDL-2008 subprogram generic list & map
        if self.at(SyntaxKind::KwGeneric) {
            if self.peek(1) == SyntaxKind::KwMap {
                self.parse_generic_map_aspect();
            } else {
                self.expect(SyntaxKind::KwGeneric);
                self.expect(SyntaxKind::LParen);
                self.parse_interface_list();
                self.expect(SyntaxKind::RParen);
                if self.at(SyntaxKind::KwGeneric) && self.peek(1) == SyntaxKind::KwMap {
                    self.parse_generic_map_aspect();
                }
            }
        }
        self.eat(SyntaxKind::KwParameter);
        if self.eat(SyntaxKind::LParen) {
            self.parse_interface_list();
            self.expect(SyntaxKind::RParen);
        }
        if is_func && !(self.at(SyntaxKind::KwIs) && self.peek(1) == SyntaxKind::KwNew) {
            self.expect(SyntaxKind::KwReturn);
            self.parse_selected_name();
        }
    }

    fn parse_alias_decl(&mut self) {
        self.start_node(SyntaxKind::AliasDecl);
        self.expect(SyntaxKind::KwAlias);
        if self.at_ident() || self.at(SyntaxKind::CharLit) || self.at(SyntaxKind::StringLit) {
            self.bump();
        } else {
            self.expect_ident();
        }
        if self.eat(SyntaxKind::Colon) {
            self.parse_subtype_indication();
        }
        self.expect(SyntaxKind::KwIs);
        self.parse_name_expr();
        if self.at(SyntaxKind::LBracket) {
            self.parse_signature();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_attribute_decl_or_spec(&mut self) {
        let cp = self.checkpoint();
        self.expect(SyntaxKind::KwAttribute);
        self.expect_ident();
        if self.eat(SyntaxKind::Colon) {
            self.builder.start_node_at(cp, SyntaxKind::AttributeDecl);
            self.parse_selected_name();
            self.expect(SyntaxKind::Semi);
            self.finish_node();
        } else {
            self.builder.start_node_at(cp, SyntaxKind::AttributeSpec);
            self.expect(SyntaxKind::KwOf);
            if self.eat(SyntaxKind::KwOthers) || self.eat(SyntaxKind::KwAll) {
                // ok
            } else {
                self.parse_entity_designator();
                while self.eat(SyntaxKind::Comma) {
                    self.parse_entity_designator();
                }
            }
            self.expect(SyntaxKind::Colon);
            // Entity class: entity | architecture | configuration | procedure | function | package
            // | type | subtype | constant | signal | variable | component | label | literal | units | group | file | property | sequence
            if !self.at_eof() && !self.at(SyntaxKind::KwIs) {
                self.bump();
            }
            self.expect(SyntaxKind::KwIs);
            self.parse_expr();
            self.expect(SyntaxKind::Semi);
            self.finish_node();
        }
    }

    fn parse_entity_designator(&mut self) {
        if self.at_ident() || self.at(SyntaxKind::CharLit) || self.at(SyntaxKind::StringLit) {
            self.bump();
        } else {
            self.expect_ident();
        }
        if self.at(SyntaxKind::LBracket) {
            self.parse_signature();
        }
    }

    fn parse_signature(&mut self) {
        self.start_node(SyntaxKind::Signature);
        self.expect(SyntaxKind::LBracket);
        while !self.at_eof() && !self.at(SyntaxKind::RBracket) {
            let prev = self.sig_pos;
            if self.eat(SyntaxKind::KwReturn) {
                self.parse_selected_name();
            } else if self.at_ident() || self.at(SyntaxKind::StringLit) {
                self.parse_selected_name();
                self.eat(SyntaxKind::Comma);
            }
            self.ensure_progress(prev, "signature");
        }
        self.expect(SyntaxKind::RBracket);
        self.finish_node();
    }

    fn parse_group_decl(&mut self) {
        let cp = self.checkpoint();
        self.expect(SyntaxKind::KwGroup);
        self.expect_ident();
        if self.eat(SyntaxKind::KwIs) {
            self.builder.start_node_at(cp, SyntaxKind::GroupTemplateDecl);
            self.parse_paren_group_raw();
            self.expect(SyntaxKind::Semi);
            self.finish_node();
        } else {
            self.builder.start_node_at(cp, SyntaxKind::GroupDecl);
            self.expect(SyntaxKind::Colon);
            self.parse_selected_name();
            self.parse_paren_group_raw();
            self.expect(SyntaxKind::Semi);
            self.finish_node();
        }
    }

    fn parse_disconnect_spec(&mut self) {
        self.start_node(SyntaxKind::DisconnectSpec);
        self.expect(SyntaxKind::KwDisconnect);
        if !(self.eat(SyntaxKind::KwAll) || self.eat(SyntaxKind::KwOthers)) {
            self.parse_name_expr();
            while self.eat(SyntaxKind::Comma) {
                self.parse_name_expr();
            }
        }
        self.expect(SyntaxKind::Colon);
        self.parse_selected_name();
        self.expect(SyntaxKind::KwAfter);
        self.parse_expr();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_config_spec(&mut self) {
        self.start_node(SyntaxKind::ConfigSpec);
        self.expect(SyntaxKind::KwFor);
        self.parse_comp_spec();
        self.parse_binding_indication();
        self.expect(SyntaxKind::Semi);
        if self.at(SyntaxKind::KwEnd) && self.peek(1) == SyntaxKind::KwFor {
            self.bump();
            self.bump();
            self.expect(SyntaxKind::Semi);
        }
        self.finish_node();
    }

    // -------------------------------------------------------------------------
    // Concurrent Statements
    // -------------------------------------------------------------------------

    fn parse_concurrent_stmts_until(&mut self, stop: &[SyntaxKind]) {
        while !self.at_eof() && !stop.contains(&self.current()) {
            let prev = self.sig_pos;
            self.parse_concurrent_stmt();
            self.ensure_progress(prev, "concurrent statements");
        }
    }

    fn parse_concurrent_stmt(&mut self) {
        if !self.enter_nesting() {
            return;
        }
        self.parse_concurrent_stmt_inner();
        self.leave_nesting();
    }

    fn parse_concurrent_stmt_inner(&mut self) {
        let cp = self.checkpoint();
        let has_label = self.at_ident() && self.peek(1) == SyntaxKind::Colon;
        if has_label {
            self.bump(); // label
            self.bump(); // :
        }

        // Optional `postponed`
        let is_postponed = self.eat(SyntaxKind::KwPostponed);

        match self.current() {
            SyntaxKind::KwProcess => self.parse_process_stmt(cp),
            SyntaxKind::KwAssert => {
                let next_txt = self.peek_text(1);
                if next_txt.eq_ignore_ascii_case("always")
                    || next_txt.eq_ignore_ascii_case("never")
                {
                    self.parse_psl_stmt(cp);
                } else {
                    self.parse_concurrent_assert(cp);
                }
            }
            SyntaxKind::KwDefault
            | SyntaxKind::KwCover
            | SyntaxKind::KwAssume
            | SyntaxKind::KwAssumeGuarantee
            | SyntaxKind::KwRestrict
            | SyntaxKind::KwRestrictGuarantee
            | SyntaxKind::KwFairness
            | SyntaxKind::KwStrong
            | SyntaxKind::KwProperty
            | SyntaxKind::KwSequence => self.parse_psl_stmt(cp),
            SyntaxKind::KwWith => self.parse_selected_sig_assign(cp),
            SyntaxKind::KwBlock => self.parse_block_stmt(cp),
            SyntaxKind::KwFor => self.parse_for_generate(cp),
            SyntaxKind::KwIf => self.parse_if_generate(cp),
            SyntaxKind::KwCase => self.parse_case_generate(cp),
            SyntaxKind::KwEntity | SyntaxKind::KwComponent | SyntaxKind::KwConfiguration => {
                self.parse_instantiation_stmt(cp);
            }
            _ => {
                if !is_postponed && has_label && self.is_component_instantiation_ahead() {
                    self.parse_instantiation_stmt(cp);
                } else if self.is_sig_assign_ahead() {
                    self.parse_concurrent_sig_assign(cp);
                } else {
                    self.parse_concurrent_call(cp);
                }
            }
        }
    }

    fn is_component_instantiation_ahead(&self) -> bool {
        // After `label :`, component instantiation has `selected_name generic map` or `selected_name port map`
        // (without `<=` before it).
        let mut k = 0;
        if !self.peek(0).is_ident_like() {
            return false;
        }
        k += 1;
        while self.peek(k) == SyntaxKind::Dot && self.peek(k + 1).is_ident_like() {
            k += 2;
        }
        matches!(
            (self.peek(k), self.peek(k + 1)),
            (SyntaxKind::KwGeneric, SyntaxKind::KwMap) | (SyntaxKind::KwPort, SyntaxKind::KwMap)
        )
    }

    fn is_sig_assign_ahead(&self) -> bool {
        let mut depth = 0usize;
        let mut k = 0usize;
        while k < 256 {
            match self.peek(k) {
                SyntaxKind::LParen | SyntaxKind::LBracket => depth += 1,
                SyntaxKind::RParen | SyntaxKind::RBracket => depth = depth.saturating_sub(1),
                SyntaxKind::Le if depth == 0 => return true,
                SyntaxKind::Semi | SyntaxKind::Assign | SyntaxKind::Eof if depth == 0 => {
                    return false;
                }
                _ => {}
            }
            k += 1;
        }
        false
    }

    fn parse_process_stmt(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::ProcessStmt);
        self.expect(SyntaxKind::KwProcess);
        if self.eat(SyntaxKind::LParen) {
            self.start_node(SyntaxKind::SensitivityList);
            if self.eat(SyntaxKind::KwAll) {
                // process(all)
            } else {
                while !self.at_eof() && !self.at(SyntaxKind::RParen) {
                    let prev = self.sig_pos;
                    self.parse_name_expr();
                    if !self.eat(SyntaxKind::Comma) {
                        break;
                    }
                    self.ensure_progress(prev, "sensitivity list");
                }
            }
            self.finish_node();
            self.expect(SyntaxKind::RParen);
        }
        self.eat(SyntaxKind::KwIs);
        self.parse_declarations_until(&[SyntaxKind::KwBegin, SyntaxKind::KwEnd]);
        self.expect(SyntaxKind::KwBegin);
        self.parse_seq_stmts_until(&[SyntaxKind::KwEnd]);
        self.expect(SyntaxKind::KwEnd);
        self.eat(SyntaxKind::KwPostponed);
        self.expect(SyntaxKind::KwProcess);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_psl_stmt(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::PslStmt);
        let mut brace_depth = 0usize;
        let mut paren_depth = 0usize;
        while !self.at_eof() {
            let prev = self.sig_pos;
            match self.current() {
                SyntaxKind::LBrace => {
                    brace_depth += 1;
                    self.bump();
                }
                SyntaxKind::RBrace => {
                    brace_depth = brace_depth.saturating_sub(1);
                    self.bump();
                }
                SyntaxKind::LParen => {
                    paren_depth += 1;
                    self.bump();
                }
                SyntaxKind::RParen => {
                    paren_depth = paren_depth.saturating_sub(1);
                    self.bump();
                }
                SyntaxKind::Semi if brace_depth == 0 && paren_depth == 0 => {
                    self.bump();
                    break;
                }
                SyntaxKind::KwEnd if brace_depth == 0 && paren_depth == 0 => {
                    break;
                }
                _ => self.bump(),
            }
            self.ensure_progress(prev, "PSL statement");
        }
        self.finish_node();
    }

    fn parse_concurrent_assert(&mut self, cp: Checkpoint) {
        self.builder
            .start_node_at(cp, SyntaxKind::ConcurrentAssertStmt);
        self.expect(SyntaxKind::KwAssert);
        // Check for VHDL-2008 inline PSL temporal assertion (`assert always ...;`)
        let is_psl = (self.at_ident()
            && matches!(
                self.peek_text(0).to_ascii_lowercase().as_str(),
                "always" | "never" | "eventually"
            ))
            || (self.at(SyntaxKind::LParen)
                && matches!(self.peek(1), SyntaxKind::Ident)
                && matches!(
                    self.peek_text(1).to_ascii_lowercase().as_str(),
                    "always" | "never"
                ));
        if is_psl {
            while !self.at_eof() && !self.at(SyntaxKind::Semi) {
                self.bump();
            }
            self.expect(SyntaxKind::Semi);
            self.finish_node();
            return;
        }
        self.parse_expr();
        if self.eat(SyntaxKind::KwReport) {
            self.parse_expr();
        }
        if self.eat(SyntaxKind::KwSeverity) {
            self.parse_expr();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_instantiation_stmt(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::InstantiationStmt);
        if self.eat(SyntaxKind::KwEntity) {
            self.parse_selected_name();
            if self.eat(SyntaxKind::LParen) {
                self.expect_ident();
                self.expect(SyntaxKind::RParen);
            }
        } else if self.eat(SyntaxKind::KwConfiguration) {
            self.parse_selected_name();
        } else {
            self.eat(SyntaxKind::KwComponent);
            self.parse_selected_name();
        }
        if self.at(SyntaxKind::KwGeneric) && self.peek(1) == SyntaxKind::KwMap {
            self.parse_generic_map_aspect();
        }
        if self.at(SyntaxKind::KwPort) && self.peek(1) == SyntaxKind::KwMap {
            self.parse_port_map_aspect();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_concurrent_sig_assign(&mut self, cp: Checkpoint) {
        self.builder
            .start_node_at(cp, SyntaxKind::ConcurrentSigAssign);
        self.parse_target();
        self.expect(SyntaxKind::Le);
        self.eat(SyntaxKind::KwGuarded);
        self.parse_optional_delay_mech();
        self.parse_waveform();
        while self.eat(SyntaxKind::KwWhen) {
            self.parse_expr();
            if self.eat(SyntaxKind::KwElse) {
                self.parse_waveform();
            } else {
                break;
            }
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_selected_sig_assign(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::SelectedSigAssign);
        self.expect(SyntaxKind::KwWith);
        self.parse_expr();
        self.expect(SyntaxKind::KwSelect);
        self.eat(SyntaxKind::QMark);
        self.parse_target();
        self.expect(SyntaxKind::Le);
        self.eat(SyntaxKind::KwGuarded);
        self.parse_optional_delay_mech();
        loop {
            self.parse_waveform();
            self.expect(SyntaxKind::KwWhen);
            self.parse_choices();
            if !self.eat(SyntaxKind::Comma) {
                break;
            }
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_concurrent_call(&mut self, cp: Checkpoint) {
        self.builder
            .start_node_at(cp, SyntaxKind::ConcurrentCallStmt);
        self.parse_name_expr();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_block_stmt(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::BlockStmt);
        self.expect(SyntaxKind::KwBlock);
        if self.eat(SyntaxKind::LParen) {
            self.parse_expr();
            self.expect(SyntaxKind::RParen);
        }
        self.eat(SyntaxKind::KwIs);
        if self.at(SyntaxKind::KwGeneric) && self.peek(1) != SyntaxKind::KwMap {
            self.parse_generic_clause();
        }
        if self.at(SyntaxKind::KwGeneric) && self.peek(1) == SyntaxKind::KwMap {
            self.parse_generic_map_aspect();
            self.expect(SyntaxKind::Semi);
        }
        if self.at(SyntaxKind::KwPort) && self.peek(1) != SyntaxKind::KwMap {
            self.parse_port_clause();
        }
        if self.at(SyntaxKind::KwPort) && self.peek(1) == SyntaxKind::KwMap {
            self.parse_port_map_aspect();
            self.expect(SyntaxKind::Semi);
        }
        self.parse_declarations_until(&[SyntaxKind::KwBegin, SyntaxKind::KwEnd]);
        self.expect(SyntaxKind::KwBegin);
        self.parse_concurrent_stmts_until(&[SyntaxKind::KwEnd]);
        self.expect(SyntaxKind::KwEnd);
        self.expect(SyntaxKind::KwBlock);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_for_generate(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::ForGenerateStmt);
        self.expect(SyntaxKind::KwFor);
        self.expect_ident();
        self.expect(SyntaxKind::KwIn);
        self.parse_discrete_range();
        self.expect(SyntaxKind::KwGenerate);
        self.parse_generate_body(&[SyntaxKind::KwEnd]);
        self.expect(SyntaxKind::KwEnd);
        self.expect(SyntaxKind::KwGenerate);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_if_generate(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::IfGenerateStmt);
        self.expect(SyntaxKind::KwIf);
        if self.at_ident() && self.peek(1) == SyntaxKind::Colon {
            self.bump();
            self.bump();
        }
        self.parse_expr();
        self.expect(SyntaxKind::KwGenerate);
        self.parse_generate_body(&[SyntaxKind::KwElsif, SyntaxKind::KwElse, SyntaxKind::KwEnd]);
        while self.at(SyntaxKind::KwElsif) {
            self.start_node(SyntaxKind::GenerateBranch);
            self.bump();
            if self.at_ident() && self.peek(1) == SyntaxKind::Colon {
                self.bump();
                self.bump();
            }
            self.parse_expr();
            self.expect(SyntaxKind::KwGenerate);
            self.parse_generate_body(&[
                SyntaxKind::KwElsif,
                SyntaxKind::KwElse,
                SyntaxKind::KwEnd,
            ]);
            self.finish_node();
        }
        if self.at(SyntaxKind::KwElse) {
            self.start_node(SyntaxKind::GenerateBranch);
            self.bump();
            if self.at_ident() && self.peek(1) == SyntaxKind::Colon {
                self.bump();
                self.bump();
            }
            self.expect(SyntaxKind::KwGenerate);
            self.parse_generate_body(&[SyntaxKind::KwEnd]);
            self.finish_node();
        }
        self.expect(SyntaxKind::KwEnd);
        self.expect(SyntaxKind::KwGenerate);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_case_generate(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::CaseGenerateStmt);
        self.expect(SyntaxKind::KwCase);
        self.parse_expr();
        self.expect(SyntaxKind::KwGenerate);
        while self.at(SyntaxKind::KwWhen) {
            self.start_node(SyntaxKind::GenerateBranch);
            self.bump();
            if self.at_ident() && self.peek(1) == SyntaxKind::Colon {
                self.bump();
                self.bump();
            }
            self.parse_choices();
            self.expect(SyntaxKind::Arrow);
            self.parse_generate_body(&[SyntaxKind::KwWhen, SyntaxKind::KwEnd]);
            self.finish_node();
        }
        self.expect(SyntaxKind::KwEnd);
        self.expect(SyntaxKind::KwGenerate);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_generate_body(&mut self, stop: &[SyntaxKind]) {
        // VHDL-2008 generate body: optional `[decls] begin` before concurrent statements,
        // OR directly concurrent statements. Distinguish by checking if we start with a declaration keyword or `begin`.
        if self.at_decl_start() || self.at(SyntaxKind::KwBegin) {
            self.parse_declarations_until(&[SyntaxKind::KwBegin, SyntaxKind::KwEnd]);
            if self.eat(SyntaxKind::KwBegin) {
                self.parse_concurrent_stmts_until(stop);
                // VHDL-2008 optional `end [alt_label];` inside an if/case generate alternative
                if self.at(SyntaxKind::KwEnd)
                    && self.peek(1) != SyntaxKind::KwGenerate
                    && !stop.contains(&SyntaxKind::KwEnd)
                {
                    self.bump();
                    self.eat_ident();
                    self.eat(SyntaxKind::Semi);
                }
            }
        } else {
            self.parse_concurrent_stmts_until(stop);
        }
    }

    fn at_decl_start(&self) -> bool {
        matches!(
            self.current(),
            SyntaxKind::KwSignal
                | SyntaxKind::KwConstant
                | SyntaxKind::KwVariable
                | SyntaxKind::KwShared
                | SyntaxKind::KwFile
                | SyntaxKind::KwType
                | SyntaxKind::KwSubtype
                | SyntaxKind::KwComponent
                | SyntaxKind::KwPure
                | SyntaxKind::KwImpure
                | SyntaxKind::KwFunction
                | SyntaxKind::KwProcedure
                | SyntaxKind::KwAlias
                | SyntaxKind::KwAttribute
                | SyntaxKind::KwUse
                | SyntaxKind::KwGroup
                | SyntaxKind::KwDisconnect
                | SyntaxKind::KwPackage
        )
    }

    // -------------------------------------------------------------------------
    // Sequential Statements
    // -------------------------------------------------------------------------

    fn parse_seq_stmts_until(&mut self, stop: &[SyntaxKind]) {
        while !self.at_eof() && !stop.contains(&self.current()) {
            let prev = self.sig_pos;
            self.parse_seq_stmt();
            self.ensure_progress(prev, "sequential statements");
        }
    }

    fn parse_seq_stmt(&mut self) {
        if !self.enter_nesting() {
            return;
        }
        self.parse_seq_stmt_inner();
        self.leave_nesting();
    }

    fn parse_seq_stmt_inner(&mut self) {
        let cp = self.checkpoint();
        if self.at_ident() && self.peek(1) == SyntaxKind::Colon {
            self.bump();
            self.bump();
        }
        match self.current() {
            SyntaxKind::KwWait => self.parse_wait_stmt(cp),
            SyntaxKind::KwAssert => self.parse_assert_stmt(cp),
            SyntaxKind::KwReport => self.parse_report_stmt(cp),
            SyntaxKind::KwIf => self.parse_if_stmt(cp),
            SyntaxKind::KwCase => self.parse_case_stmt(cp),
            SyntaxKind::KwWhile | SyntaxKind::KwFor | SyntaxKind::KwLoop => {
                self.parse_loop_stmt(cp)
            }
            SyntaxKind::KwNext => {
                self.builder.start_node_at(cp, SyntaxKind::NextStmt);
                self.bump();
                if self.at_ident() {
                    self.bump();
                }
                if self.eat(SyntaxKind::KwWhen) {
                    self.parse_expr();
                }
                self.expect(SyntaxKind::Semi);
                self.finish_node();
            }
            SyntaxKind::KwExit => {
                self.builder.start_node_at(cp, SyntaxKind::ExitStmt);
                self.bump();
                if self.at_ident() {
                    self.bump();
                }
                if self.eat(SyntaxKind::KwWhen) {
                    self.parse_expr();
                }
                self.expect(SyntaxKind::Semi);
                self.finish_node();
            }
            SyntaxKind::KwReturn => {
                self.builder.start_node_at(cp, SyntaxKind::ReturnStmt);
                self.bump();
                if !self.at(SyntaxKind::Semi) {
                    self.parse_expr();
                }
                self.expect(SyntaxKind::Semi);
                self.finish_node();
            }
            SyntaxKind::KwNull => {
                self.builder.start_node_at(cp, SyntaxKind::NullStmt);
                self.bump();
                self.expect(SyntaxKind::Semi);
                self.finish_node();
            }
            SyntaxKind::KwWith => self.parse_seq_selected_assign(cp),
            _ => {
                match self.classify_seq_assign_or_call() {
                    SeqKind::SigAssign => self.parse_seq_sig_assign(cp),
                    SeqKind::VarAssign => self.parse_seq_var_assign(cp),
                    SeqKind::Call => {
                        self.builder.start_node_at(cp, SyntaxKind::CallStmt);
                        self.parse_name_expr();
                        self.expect(SyntaxKind::Semi);
                        self.finish_node();
                    }
                }
            }
        }
    }

    fn classify_seq_assign_or_call(&self) -> SeqKind {
        let mut depth = 0usize;
        let mut k = 0usize;
        while k < 256 {
            match self.peek(k) {
                SyntaxKind::LParen | SyntaxKind::LBracket => depth += 1,
                SyntaxKind::RParen | SyntaxKind::RBracket => depth = depth.saturating_sub(1),
                SyntaxKind::Le if depth == 0 => return SeqKind::SigAssign,
                SyntaxKind::Assign if depth == 0 => return SeqKind::VarAssign,
                SyntaxKind::Semi | SyntaxKind::Eof if depth == 0 => return SeqKind::Call,
                _ => {}
            }
            k += 1;
        }
        SeqKind::Call
    }

    fn parse_wait_stmt(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::WaitStmt);
        self.expect(SyntaxKind::KwWait);
        if self.eat(SyntaxKind::KwOn) {
            self.parse_name_expr();
            while self.eat(SyntaxKind::Comma) {
                self.parse_name_expr();
            }
        }
        if self.eat(SyntaxKind::KwUntil) {
            self.parse_expr();
        }
        if self.eat(SyntaxKind::KwFor) {
            self.parse_expr();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_assert_stmt(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::AssertStmt);
        self.expect(SyntaxKind::KwAssert);
        self.parse_expr();
        if self.eat(SyntaxKind::KwReport) {
            self.parse_expr();
        }
        if self.eat(SyntaxKind::KwSeverity) {
            self.parse_expr();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_report_stmt(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::ReportStmt);
        self.expect(SyntaxKind::KwReport);
        self.parse_expr();
        if self.eat(SyntaxKind::KwSeverity) {
            self.parse_expr();
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_if_stmt(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::IfStmt);
        self.expect(SyntaxKind::KwIf);
        self.parse_expr();
        self.expect(SyntaxKind::KwThen);
        self.parse_seq_stmts_until(&[SyntaxKind::KwElsif, SyntaxKind::KwElse, SyntaxKind::KwEnd]);
        while self.at(SyntaxKind::KwElsif) {
            self.start_node(SyntaxKind::ElsifBranch);
            self.bump();
            self.parse_expr();
            self.expect(SyntaxKind::KwThen);
            self.parse_seq_stmts_until(&[
                SyntaxKind::KwElsif,
                SyntaxKind::KwElse,
                SyntaxKind::KwEnd,
            ]);
            self.finish_node();
        }
        if self.at(SyntaxKind::KwElse) {
            self.start_node(SyntaxKind::ElseBranch);
            self.bump();
            self.parse_seq_stmts_until(&[SyntaxKind::KwEnd]);
            self.finish_node();
        }
        self.expect(SyntaxKind::KwEnd);
        self.expect(SyntaxKind::KwIf);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_case_stmt(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::CaseStmt);
        self.expect(SyntaxKind::KwCase);
        self.eat(SyntaxKind::QMark);
        self.parse_expr();
        self.expect(SyntaxKind::KwIs);
        while self.at(SyntaxKind::KwWhen) {
            self.start_node(SyntaxKind::CaseAlt);
            self.bump();
            self.parse_choices();
            self.expect(SyntaxKind::Arrow);
            self.parse_seq_stmts_until(&[SyntaxKind::KwWhen, SyntaxKind::KwEnd]);
            self.finish_node();
        }
        self.expect(SyntaxKind::KwEnd);
        self.expect(SyntaxKind::KwCase);
        self.eat(SyntaxKind::QMark);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_loop_stmt(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::LoopStmt);
        if self.eat(SyntaxKind::KwWhile) {
            self.parse_expr();
        } else if self.eat(SyntaxKind::KwFor) {
            self.expect_ident();
            self.expect(SyntaxKind::KwIn);
            self.parse_discrete_range();
        }
        self.expect(SyntaxKind::KwLoop);
        self.parse_seq_stmts_until(&[SyntaxKind::KwEnd]);
        self.expect(SyntaxKind::KwEnd);
        self.expect(SyntaxKind::KwLoop);
        self.eat_ident();
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_seq_sig_assign(&mut self, cp: Checkpoint) {
        self.parse_target();
        self.expect(SyntaxKind::Le);
        if self.eat(SyntaxKind::KwForce) {
            self.builder.start_node_at(cp, SyntaxKind::ForceStmt);
            if self.at(SyntaxKind::KwIn) || self.at(SyntaxKind::KwOut) {
                self.bump();
            }
            self.parse_expr();
            while self.eat(SyntaxKind::KwWhen) {
                self.parse_expr();
                if self.eat(SyntaxKind::KwElse) {
                    self.parse_expr();
                } else {
                    break;
                }
            }
            self.expect(SyntaxKind::Semi);
            self.finish_node();
            return;
        }
        if self.eat(SyntaxKind::KwRelease) {
            self.builder.start_node_at(cp, SyntaxKind::ReleaseStmt);
            if self.at(SyntaxKind::KwIn) || self.at(SyntaxKind::KwOut) {
                self.bump();
            }
            self.expect(SyntaxKind::Semi);
            self.finish_node();
            return;
        }
        self.builder.start_node_at(cp, SyntaxKind::SigAssignStmt);
        self.parse_optional_delay_mech();
        self.parse_waveform();
        while self.eat(SyntaxKind::KwWhen) {
            self.parse_expr();
            if self.eat(SyntaxKind::KwElse) {
                self.parse_waveform();
            } else {
                break;
            }
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_seq_var_assign(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::VarAssignStmt);
        self.parse_target();
        self.expect(SyntaxKind::Assign);
        self.parse_expr();
        while self.eat(SyntaxKind::KwWhen) {
            self.parse_expr();
            if self.eat(SyntaxKind::KwElse) {
                self.parse_expr();
            } else {
                break;
            }
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_seq_selected_assign(&mut self, cp: Checkpoint) {
        self.builder.start_node_at(cp, SyntaxKind::SelectedSigAssign);
        self.expect(SyntaxKind::KwWith);
        self.parse_expr();
        self.expect(SyntaxKind::KwSelect);
        self.eat(SyntaxKind::QMark);
        self.parse_target();
        if self.eat(SyntaxKind::Le) {
            self.parse_optional_delay_mech();
            loop {
                self.parse_waveform();
                self.expect(SyntaxKind::KwWhen);
                self.parse_choices();
                if !self.eat(SyntaxKind::Comma) {
                    break;
                }
            }
        } else {
            self.expect(SyntaxKind::Assign);
            loop {
                self.parse_expr();
                self.expect(SyntaxKind::KwWhen);
                self.parse_choices();
                if !self.eat(SyntaxKind::Comma) {
                    break;
                }
            }
        }
        self.expect(SyntaxKind::Semi);
        self.finish_node();
    }

    fn parse_target(&mut self) {
        if self.at(SyntaxKind::LParen) {
            self.parse_paren_or_aggregate();
        } else {
            self.parse_name_expr();
        }
    }

    fn parse_optional_delay_mech(&mut self) {
        if self.eat(SyntaxKind::KwTransport) {
            return;
        }
        if self.eat(SyntaxKind::KwReject) {
            self.parse_expr();
            self.expect(SyntaxKind::KwInertial);
        } else {
            self.eat(SyntaxKind::KwInertial);
        }
    }

    fn parse_waveform(&mut self) {
        self.start_node(SyntaxKind::Waveform);
        if self.eat(SyntaxKind::KwUnaffected) {
            self.finish_node();
            return;
        }
        loop {
            self.start_node(SyntaxKind::WaveformElem);
            if !self.eat(SyntaxKind::KwNull) {
                self.parse_expr();
            }
            if self.eat(SyntaxKind::KwAfter) {
                self.parse_expr();
            }
            self.finish_node();
            if !self.eat(SyntaxKind::Comma) {
                break;
            }
        }
        self.finish_node();
    }

    fn parse_choices(&mut self) {
        self.start_node(SyntaxKind::Choices);
        loop {
            if !self.eat(SyntaxKind::KwOthers) {
                self.parse_expr();
                if self.at(SyntaxKind::KwTo) || self.at(SyntaxKind::KwDownto) {
                    self.bump();
                    self.parse_expr();
                }
            }
            if !self.eat(SyntaxKind::Bar) {
                break;
            }
        }
        self.finish_node();
    }

    // -------------------------------------------------------------------------
    // Ranges & Names
    // -------------------------------------------------------------------------

    fn parse_range_expr(&mut self) {
        self.start_node(SyntaxKind::RangeExpr);
        self.parse_expr();
        if self.at(SyntaxKind::KwTo) || self.at(SyntaxKind::KwDownto) {
            self.bump();
            self.parse_expr();
        }
        self.finish_node();
    }

    fn parse_discrete_range(&mut self) {
        // Either `type_mark range <range>` OR `<expr> [to|downto <expr>]`
        self.start_node(SyntaxKind::RangeExpr);
        self.parse_expr();
        if self.eat(SyntaxKind::KwRange) {
            self.parse_expr();
            if self.at(SyntaxKind::KwTo) || self.at(SyntaxKind::KwDownto) {
                self.bump();
                self.parse_expr();
            }
        } else if self.at(SyntaxKind::KwTo) || self.at(SyntaxKind::KwDownto) {
            self.bump();
            self.parse_expr();
        }
        self.finish_node();
    }

    fn parse_selected_name(&mut self) {
        let cp = self.checkpoint();
        if self.at_ident() || self.at(SyntaxKind::StringLit) {
            self.bump();
        } else {
            self.expect_ident();
        }
        while self.at(SyntaxKind::Dot) {
            self.builder.start_node_at(cp, SyntaxKind::SelectedName);
            self.bump();
            if self.at_ident()
                || self.at(SyntaxKind::KwAll)
                || self.at(SyntaxKind::CharLit)
                || self.at(SyntaxKind::StringLit)
            {
                self.bump();
            } else {
                self.expect_ident();
            }
            self.finish_node();
        }
    }

    // -------------------------------------------------------------------------
    // Pratt Expression Parser (IEEE 1076-2008 Precedence)
    // -------------------------------------------------------------------------

    fn parse_expr(&mut self) {
        self.parse_expr_bp(0);
    }

    fn parse_expr_bp(&mut self, min_bp: u8) {
        if !self.enter_nesting() {
            return;
        }
        let cp = self.checkpoint();
        self.parse_prefix_expr(min_bp);

        let mut first_logical_op: Option<SyntaxKind> = None;
        let mut last_l_bp: Option<u8> = None;
        loop {
            let op = self.current();
            let Some((l_bp, r_bp)) = infix_bp(op) else {
                break;
            };
            if l_bp < min_bp {
                break;
            }
            if last_l_bp == Some(l_bp) && matches!(l_bp, 6 | 8 | 16) {
                let (code, msg) = match l_bp {
                    6 => (
                        "E_PARSE_RELATIONAL_ASSOC",
                        "relational operators are non-associative and cannot be chained without parentheses (IEEE 1076-2008 §9.1)",
                    ),
                    8 => (
                        "E_PARSE_SHIFT_ASSOC",
                        "shift operators are non-associative and cannot be chained without parentheses (IEEE 1076-2008 §9.1)",
                    ),
                    _ => (
                        "E_PARSE_POW_ASSOC",
                        "`**` is non-associative and cannot be chained without parentheses (IEEE 1076-2008 §9.1)",
                    ),
                };
                self.diags.error(code, self.current_span(), msg);
            }
            last_l_bp = Some(l_bp);
            if is_logical_op(op) {
                if let Some(prev_op) = first_logical_op {
                    if prev_op != op {
                        self.diags.error(
                            "E_PARSE_LOGICAL_MIX",
                            self.current_span(),
                            "cannot mix different logical operators without parentheses (IEEE 1076-2008 §9.1)",
                        );
                    } else if matches!(op, SyntaxKind::KwNand | SyntaxKind::KwNor) {
                        self.diags.error(
                            "E_PARSE_LOGICAL_ASSOC",
                            self.current_span(),
                            "`nand` and `nor` are non-associative and cannot be chained without parentheses (IEEE 1076-2008 §9.1)",
                        );
                    }
                } else {
                    first_logical_op = Some(op);
                }
            }
            self.builder.start_node_at(cp, SyntaxKind::BinaryExpr);
            self.bump(); // operator
            self.parse_expr_bp(r_bp);
            self.finish_node();
        }
        self.leave_nesting();
    }

    fn parse_prefix_expr(&mut self, min_bp: u8) {
        // Prefix unary operators
        if let Some(r_bp) = prefix_bp(self.current()) {
            // IEEE 1076-2008 §9.1: unary sign (`+`/`-`) may only appear as the leading sign of a
            // `simple_expression` (not immediately after adding, multiplying, exponentiation, or unary operators).
            if matches!(self.current(), SyntaxKind::Plus | SyntaxKind::Minus) && min_bp > 9 {
                self.diags.error(
                    "E_PARSE_UNARY_SIGN",
                    self.current_span(),
                    "unary sign (`+` or `-`) requires parentheses here (IEEE 1076-2008 §9.1)",
                );
            }
            self.start_node(SyntaxKind::UnaryExpr);
            self.bump();
            self.parse_expr_bp(r_bp);
            self.finish_node();
            return;
        }

        // Allocator: `new <subtype_or_qualified>`
        if self.at(SyntaxKind::KwNew) {
            self.start_node(SyntaxKind::AllocatorExpr);
            self.bump();
            // `new T'(...)` vs `new T(range)` vs `new T`
            self.parse_name_expr();
            self.finish_node();
            return;
        }

        // Primary + postfix
        let cp = self.checkpoint();
        match self.current() {
            SyntaxKind::IntLit | SyntaxKind::RealLit => {
                self.start_node(SyntaxKind::LiteralExpr);
                self.bump();
                // Physical literal unit (e.g. `10 ns`, `1.5 us`)
                if self.at_physical_unit() {
                    self.bump();
                }
                self.finish_node();
            }
            SyntaxKind::CharLit => {
                self.start_node(SyntaxKind::LiteralExpr);
                self.bump();
                self.finish_node();
                if self.at(SyntaxKind::LBracket) || self.at(SyntaxKind::Tick) {
                    self.parse_postfix_chain(cp);
                }
            }
            SyntaxKind::BitStringLit | SyntaxKind::KwNull => {
                self.start_node(SyntaxKind::LiteralExpr);
                self.bump();
                self.finish_node();
            }
            SyntaxKind::StringLit => {
                // Can be string literal OR operator symbol call `"+"(a, b)`
                self.start_node(SyntaxKind::LiteralExpr);
                self.bump();
                self.finish_node();
                self.parse_postfix_chain(cp);
            }
            SyntaxKind::LParen => {
                self.parse_paren_or_aggregate();
                self.parse_postfix_chain(cp);
            }
            SyntaxKind::LtLt => {
                self.parse_external_name();
                self.parse_postfix_chain(cp);
            }
            _ if self.at_ident() => {
                self.parse_name_expr();
            }
            _ => {
                self.diags.error(
                    "E_PARSE_EXPR",
                    self.current_span(),
                    format!("expected expression, found {:?}", self.current()),
                );
                self.start_node(SyntaxKind::Error);
                if !self.at_eof()
                    && !matches!(
                        self.current(),
                        SyntaxKind::Semi | SyntaxKind::RParen | SyntaxKind::Comma | SyntaxKind::KwEnd
                    )
                {
                    self.bump();
                }
                self.finish_node();
            }
        }
    }

    fn at_physical_unit(&self) -> bool {
        self.at_ident()
    }

    fn parse_name_expr(&mut self) {
        let cp = self.checkpoint();
        if self.at(SyntaxKind::LtLt) {
            self.parse_external_name();
            self.parse_postfix_chain(cp);
            return;
        }
        self.start_node(SyntaxKind::NameExpr);
        if self.at_ident() || self.at(SyntaxKind::StringLit) {
            self.bump();
        } else {
            self.expect_ident();
        }
        self.finish_node();
        self.parse_postfix_chain(cp);
    }

    fn parse_postfix_chain(&mut self, cp: Checkpoint) {
        loop {
            match self.current() {
                SyntaxKind::Dot => {
                    self.builder.start_node_at(cp, SyntaxKind::SelectedName);
                    self.bump();
                    if self.at_ident()
                        || self.at(SyntaxKind::KwAll)
                        || self.at(SyntaxKind::CharLit)
                        || self.at(SyntaxKind::StringLit)
                    {
                        self.bump();
                    } else {
                        self.expect_ident();
                    }
                    self.finish_node();
                }
                SyntaxKind::LBracket => {
                    // Optional signature before attribute tick: `func[int return int]'...`
                    self.parse_signature();
                }
                SyntaxKind::Tick => {
                    if self.peek(1) == SyntaxKind::LParen {
                        // Qualified expression: `std_logic_vector'(...)`
                        self.builder.start_node_at(cp, SyntaxKind::QualifiedExpr);
                        self.bump(); // '
                        self.parse_paren_or_aggregate();
                        self.finish_node();
                    } else {
                        // Attribute name: `sig'event`, `arr'range(1)`, `sig'delayed(1 ns)`
                        self.builder.start_node_at(cp, SyntaxKind::AttrName);
                        self.bump(); // '
                        if self.at_ident()
                            || matches!(self.current(), SyntaxKind::KwRange | SyntaxKind::KwSubtype)
                        {
                            self.bump();
                        } else {
                            self.expect_ident();
                        }
                        if self.at(SyntaxKind::LParen) {
                            self.bump();
                            if !self.at(SyntaxKind::RParen) {
                                self.parse_assoc_list();
                            }
                            self.expect(SyntaxKind::RParen);
                        }
                        self.finish_node();
                    }
                }
                SyntaxKind::LParen => {
                    // Distinguish slice `(a downto b)` / `(a to b)` from call/index `(a, b, k => v)`.
                    if self.is_paren_slice() {
                        self.builder.start_node_at(cp, SyntaxKind::SliceName);
                        self.bump(); // (
                        self.parse_discrete_range();
                        self.expect(SyntaxKind::RParen);
                        self.finish_node();
                    } else {
                        self.builder.start_node_at(cp, SyntaxKind::IndexedOrCall);
                        self.bump(); // (
                        if !self.at(SyntaxKind::RParen) {
                            self.parse_assoc_list();
                        }
                        self.expect(SyntaxKind::RParen);
                        self.finish_node();
                    }
                }
                _ => break,
            }
        }
    }

    fn is_paren_slice(&self) -> bool {
        // Inside `(...)`, if top-level has `to` or `downto` and NO `=>` and NO `,`, it's a slice.
        if !self.at(SyntaxKind::LParen) {
            return false;
        }
        let mut depth = 0usize;
        let mut k = 1usize;
        let mut has_dir = false;
        while k < 128 {
            match self.peek(k) {
                SyntaxKind::LParen | SyntaxKind::LBracket => depth += 1,
                SyntaxKind::RParen => {
                    if depth == 0 {
                        return has_dir;
                    }
                    depth -= 1;
                }
                SyntaxKind::RBracket => depth = depth.saturating_sub(1),
                SyntaxKind::Arrow | SyntaxKind::Comma if depth == 0 => return false,
                SyntaxKind::KwTo | SyntaxKind::KwDownto if depth == 0 => has_dir = true,
                SyntaxKind::Eof => return false,
                _ => {}
            }
            k += 1;
        }
        false
    }

    fn parse_paren_or_aggregate(&mut self) {
        let is_agg = self.is_aggregate_ahead();
        self.start_node(if is_agg {
            SyntaxKind::AggregateExpr
        } else {
            SyntaxKind::ParenExpr
        });
        self.expect(SyntaxKind::LParen);
        if is_agg {
            while !self.at_eof() && !self.at(SyntaxKind::RParen) {
                let prev = self.sig_pos;
                if self.has_arrow_at_top_level() {
                    self.parse_choices();
                    self.expect(SyntaxKind::Arrow);
                }
                self.parse_expr();
                if !self.eat(SyntaxKind::Comma) {
                    break;
                }
                self.ensure_progress(prev, "aggregate");
            }
        } else if !self.at(SyntaxKind::RParen) {
            self.parse_expr();
        }
        self.expect(SyntaxKind::RParen);
        self.finish_node();
    }

    fn is_aggregate_ahead(&self) -> bool {
        if !self.at(SyntaxKind::LParen) {
            return false;
        }
        let mut depth = 0usize;
        let mut k = 1usize;
        while k < 256 {
            match self.peek(k) {
                SyntaxKind::LParen | SyntaxKind::LBracket => depth += 1,
                SyntaxKind::RParen => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                SyntaxKind::RBracket => depth = depth.saturating_sub(1),
                SyntaxKind::Comma | SyntaxKind::Arrow if depth == 0 => return true,
                SyntaxKind::Eof => return false,
                _ => {}
            }
            k += 1;
        }
        false
    }

    fn parse_external_name(&mut self) {
        // << constant|signal|variable <external_pathname> : <subtype_indication> >>
        self.start_node(SyntaxKind::ExternalName);
        self.expect(SyntaxKind::LtLt);
        if matches!(
            self.current(),
            SyntaxKind::KwConstant | SyntaxKind::KwSignal | SyntaxKind::KwVariable
        ) {
            self.bump();
        }
        // Pathname: `.tb.u_dut.gen(0).r_sig` or `^.^.r_sig` or `@pkg.sig`
        while !self.at_eof() && !self.at(SyntaxKind::Colon) && !self.at(SyntaxKind::GtGt) {
            let prev = self.sig_pos;
            if self.at(SyntaxKind::LParen) {
                self.parse_paren_group_raw();
            } else {
                self.bump();
            }
            self.ensure_progress(prev, "external name");
        }
        self.expect(SyntaxKind::Colon);
        self.parse_subtype_indication();
        self.expect(SyntaxKind::GtGt);
        self.finish_node();
    }

    fn parse_paren_group_raw(&mut self) {
        if !self.eat(SyntaxKind::LParen) {
            return;
        }
        let mut depth = 1usize;
        while !self.at_eof() && depth > 0 {
            let prev = self.sig_pos;
            if self.at(SyntaxKind::LParen) {
                depth += 1;
            } else if self.at(SyntaxKind::RParen) {
                depth -= 1;
            }
            self.bump();
            self.ensure_progress(prev, "parenthesized group");
        }
    }
}

fn is_logical_op(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::KwAnd
            | SyntaxKind::KwOr
            | SyntaxKind::KwNand
            | SyntaxKind::KwNor
            | SyntaxKind::KwXor
            | SyntaxKind::KwXnor
    )
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum SeqKind {
    SigAssign,
    VarAssign,
    Call,
}

fn prefix_bp(kind: SyntaxKind) -> Option<u8> {
    match kind {
        SyntaxKind::QQ => Some(2),
        SyntaxKind::KwAnd
        | SyntaxKind::KwOr
        | SyntaxKind::KwNand
        | SyntaxKind::KwNor
        | SyntaxKind::KwXor
        | SyntaxKind::KwXnor => Some(18), // VHDL-2008 unary reduction operators
        SyntaxKind::Plus | SyntaxKind::Minus => Some(12),
        SyntaxKind::KwAbs | SyntaxKind::KwNot => Some(18),
        _ => None,
    }
}

fn infix_bp(kind: SyntaxKind) -> Option<(u8, u8)> {
    match kind {
        SyntaxKind::KwAnd
        | SyntaxKind::KwOr
        | SyntaxKind::KwNand
        | SyntaxKind::KwNor
        | SyntaxKind::KwXor
        | SyntaxKind::KwXnor => Some((4, 5)),

        SyntaxKind::Eq
        | SyntaxKind::Neq
        | SyntaxKind::Lt
        | SyntaxKind::Le
        | SyntaxKind::Gt
        | SyntaxKind::Ge
        | SyntaxKind::QEq
        | SyntaxKind::QNeq
        | SyntaxKind::QLt
        | SyntaxKind::QLe
        | SyntaxKind::QGt
        | SyntaxKind::QGe => Some((6, 7)),

        SyntaxKind::KwSll
        | SyntaxKind::KwSrl
        | SyntaxKind::KwSla
        | SyntaxKind::KwSra
        | SyntaxKind::KwRol
        | SyntaxKind::KwRor => Some((8, 9)),

        SyntaxKind::Plus | SyntaxKind::Minus | SyntaxKind::Amp => Some((10, 11)),

        SyntaxKind::Star | SyntaxKind::Slash | SyntaxKind::KwMod | SyntaxKind::KwRem => {
            Some((14, 15))
        }

        SyntaxKind::StarStar => Some((16, 17)),

        _ => None,
    }
}
