use forkline_base::{FileId, Span, Symbol};

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct ExprId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum PortMode {
    In,
    Out,
    InOut,
    Buffer,
    Linkage,
    /// VHDL-2019 interface view hook (reserved for `--std=2019`).
    View(Symbol),
}

impl PortMode {
    pub fn as_str(self) -> &'static str {
        match self {
            PortMode::In => "in",
            PortMode::Out => "out",
            PortMode::InOut => "inout",
            PortMode::Buffer => "buffer",
            PortMode::Linkage => "linkage",
            PortMode::View(_) => "view",
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ObjectClass {
    Default,
    Constant,
    Signal,
    Variable,
    File,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Dir {
    To,
    Downto,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum SubprogKind {
    Function,
    Procedure,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum InstKind {
    Entity,
    Component,
    Configuration,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum UnaryOp {
    Plus,
    Minus,
    Not,
    Abs,
    Cond, // ??
    RedAnd,
    RedOr,
    RedNand,
    RedNor,
    RedXor,
    RedXnor,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum BinaryOp {
    And,
    Or,
    Nand,
    Nor,
    Xor,
    Xnor,
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
    QEq,
    QNeq,
    QLt,
    QLe,
    QGt,
    QGe,
    Sll,
    Srl,
    Sla,
    Sra,
    Rol,
    Ror,
    Add,
    Sub,
    Concat,
    Mul,
    Div,
    Mod,
    Rem,
    Pow,
}

impl BinaryOp {
    pub fn operator_symbol(self) -> &'static str {
        match self {
            BinaryOp::And => "\"and\"",
            BinaryOp::Or => "\"or\"",
            BinaryOp::Nand => "\"nand\"",
            BinaryOp::Nor => "\"nor\"",
            BinaryOp::Xor => "\"xor\"",
            BinaryOp::Xnor => "\"xnor\"",
            BinaryOp::Eq => "\"=\"",
            BinaryOp::Neq => "\"/=\"",
            BinaryOp::Lt => "\"<\"",
            BinaryOp::Le => "\"<=\"",
            BinaryOp::Gt => "\">\"",
            BinaryOp::Ge => "\">=\"",
            BinaryOp::QEq => "\"?=\"",
            BinaryOp::QNeq => "\"?/=\"",
            BinaryOp::QLt => "\"?<\"",
            BinaryOp::QLe => "\"?<=\"",
            BinaryOp::QGt => "\"?>\"",
            BinaryOp::QGe => "\"?>=\"",
            BinaryOp::Sll => "\"sll\"",
            BinaryOp::Srl => "\"srl\"",
            BinaryOp::Sla => "\"sla\"",
            BinaryOp::Sra => "\"sra\"",
            BinaryOp::Rol => "\"rol\"",
            BinaryOp::Ror => "\"ror\"",
            BinaryOp::Add => "\"+\"",
            BinaryOp::Sub => "\"-\"",
            BinaryOp::Concat => "\"&\"",
            BinaryOp::Mul => "\"*\"",
            BinaryOp::Div => "\"/\"",
            BinaryOp::Mod => "\"mod\"",
            BinaryOp::Rem => "\"rem\"",
            BinaryOp::Pow => "\"**\"",
        }
    }
}

#[derive(Clone, Debug)]
pub struct FileHir {
    pub file: FileId,
    pub exprs: Vec<ExprNode>,
    pub units: Vec<DesignUnitHir>,
}

impl FileHir {
    pub fn alloc_expr(&mut self, kind: Expr, span: Span) -> ExprId {
        let id = ExprId(self.exprs.len() as u32);
        self.exprs.push(ExprNode { kind, span });
        id
    }

    pub fn expr(&self, id: ExprId) -> &ExprNode {
        &self.exprs[id.0 as usize]
    }

    /// `Some(path)` iff `expr` is a selected name (`a`, `a.b`, `work.pkg.c`) with no
    /// call/index/slice. Used to tell a bare `label : name;` component instantiation
    /// from a concurrent procedure call that has an argument list.
    pub fn as_selected_name(&self, expr: ExprId) -> Option<Vec<Symbol>> {
        fn rec(hir: &FileHir, e: ExprId, out: &mut Vec<Symbol>) -> bool {
            match &hir.expr(e).kind {
                Expr::Name(s) => {
                    out.push(*s);
                    true
                }
                Expr::Selected { prefix, field } => {
                    rec(hir, *prefix, out) && {
                        out.push(*field);
                        true
                    }
                }
                Expr::Paren(inner) => rec(hir, *inner, out),
                _ => false,
            }
        }
        let mut path = Vec::new();
        if rec(self, expr, &mut path) && !path.is_empty() {
            Some(path)
        } else {
            None
        }
    }
}

#[derive(Clone, Debug)]
pub struct ExprNode {
    pub kind: Expr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct DesignUnitHir {
    pub context: ContextClauseHir,
    pub unit: UnitKind,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct ContextClauseHir {
    pub libraries: Vec<Symbol>,
    pub uses: Vec<UseItem>,
    pub contexts: Vec<Vec<Symbol>>,
}

#[derive(Clone, Debug)]
pub struct UseItem {
    pub path: Vec<Symbol>,
    pub all: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum UnitKind {
    Entity(EntityHir),
    Arch(ArchHir),
    Package(PackageHir),
    PackageBody(PackageBodyHir),
    PackageInst(PackageInstHir),
    Context(ContextHir),
    Config(ConfigHir),
}

#[derive(Clone, Debug)]
pub struct EntityHir {
    pub name: Symbol,
    pub generics: Vec<InterfaceDecl>,
    pub ports: Vec<InterfaceDecl>,
    pub decls: Vec<Decl>,
    pub stmts: Vec<ConcStmt>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum PslDirective {
    DefaultClock {
        clk_expr: ExprId,
        rising: bool,
        span: Span,
    },
    AssertAlways {
        label: Option<String>,
        antecedent: Option<ExprId>,
        consequent: ExprId,
        next_cycle: bool,
        span: Span,
    },
    AssertNever {
        label: Option<String>,
        expr: ExprId,
        span: Span,
    },
    Cover {
        label: Option<String>,
        expr: ExprId,
        span: Span,
    },
}

#[derive(Clone, Debug)]
pub struct ArchHir {
    pub name: Symbol,
    pub entity: Vec<Symbol>,
    pub decls: Vec<Decl>,
    /// Architecture configuration specifications (`for inst : comp use entity ...`).
    pub config_specs: Vec<CompConfigHir>,
    pub stmts: Vec<ConcStmt>,
    pub psl_stmts: Vec<PslDirective>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct PackageHir {
    pub name: Symbol,
    /// Optional simple name after `end package`.
    pub end_name: Option<Symbol>,
    pub generics: Vec<InterfaceDecl>,
    pub decls: Vec<Decl>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct PackageInstHir {
    pub name: Symbol,
    pub uninst_pkg: Vec<Symbol>,
    pub generic_map: Vec<Assoc>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct PackageBodyHir {
    pub name: Symbol,
    /// Optional simple name after `end package body`.
    pub end_name: Option<Symbol>,
    pub decls: Vec<Decl>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ContextHir {
    pub name: Symbol,
    pub clause: ContextClauseHir,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ConfigHir {
    pub name: Symbol,
    pub entity: Vec<Symbol>,
    pub block: Option<BlockConfigHir>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct BlockConfigHir {
    pub arch_or_label: Vec<Symbol>,
    pub comp_configs: Vec<CompConfigHir>,
    pub sub_blocks: Vec<BlockConfigHir>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CompConfigHir {
    pub inst_labels: Vec<Symbol>,
    pub all_or_others: bool,
    pub comp_name: Vec<Symbol>,
    /// True when the binding indication is `use configuration <name>`.
    pub uses_configuration: bool,
    pub target_entity: Vec<Symbol>,
    pub target_arch: Option<Symbol>,
    pub generic_map: Vec<Assoc>,
    /// Optional block configuration of the bound architecture.
    pub block: Option<BlockConfigHir>,
    pub port_map: Vec<Assoc>,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub enum InterfaceKind {
    #[default]
    Object,
    Type,
    Subprogram {
        kind: SubprogKind,
        params: Vec<InterfaceDecl>,
        ret: Option<Vec<Symbol>>,
    },
    Package {
        uninst_pkg: Vec<Symbol>,
    },
}

#[derive(Clone, Debug)]
pub struct InterfaceDecl {
    pub iface_kind: InterfaceKind,
    pub class: ObjectClass,
    pub names: Vec<Symbol>,
    pub mode: Option<PortMode>,
    pub subtype: SubtypeInd,
    pub default: Option<ExprId>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct SubtypeInd {
    pub resolution: Option<Vec<Symbol>>,
    pub type_mark: Vec<Symbol>,
    /// Optional VHDL-2008 type attribute on the type mark (`obj'subtype`, `T'base`, `arr'element`).
    pub type_attr: Option<Symbol>,
    pub range: Option<RangeHir>,
    pub index_constraints: Vec<Vec<RangeHir>>,
    /// VHDL-2008 record element constraints (`field(7 downto 0)`, possibly nested).
    pub record_constraints: Vec<(Symbol, SubtypeInd)>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum RangeHir {
    Bounds {
        lhs: ExprId,
        dir: Dir,
        rhs: ExprId,
        span: Span,
    },
    Attr {
        expr: ExprId,
        span: Span,
    },
    Unconstrained {
        type_mark: Vec<Symbol>,
        span: Span,
    },
}

#[derive(Clone, Debug)]
pub enum EnumLit {
    Ident { sym: Symbol, raw: String },
    Char(char),
}

#[derive(Clone, Debug)]
pub struct RecordFieldHir {
    pub names: Vec<Symbol>,
    pub subtype: SubtypeInd,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TypeDef {
    Enum(Vec<EnumLit>),
    Range(RangeHir),
    Physical {
        range: RangeHir,
        base_unit: Symbol,
        units: Vec<(Symbol, ExprId)>,
    },
    Array {
        indices: Vec<RangeHir>,
        elem: SubtypeInd,
    },
    Record(Vec<RecordFieldHir>),
    Access(SubtypeInd),
    FileOf(Vec<Symbol>),
    ProtectedDecl(Vec<Decl>),
    ProtectedBody(Vec<Decl>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AliasSignatureHir {
    pub params: Vec<Vec<Symbol>>,
    pub ret: Option<Vec<Symbol>>,
}

/// Kind of a guarded signal (IEEE 1076 §6.4.2.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignalKind {
    Bus,
    Register,
}

#[derive(Clone, Debug)]
pub enum Decl {
    Signal {
        names: Vec<Symbol>,
        subtype: SubtypeInd,
        init: Option<ExprId>,
        /// `bus` / `register` signal kind (IEEE 1076 §6.4.2.3); `None` = not guarded.
        kind: Option<SignalKind>,
        span: Span,
    },
    Constant {
        names: Vec<Symbol>,
        subtype: SubtypeInd,
        init: Option<ExprId>,
        span: Span,
    },
    Variable {
        shared: bool,
        names: Vec<Symbol>,
        subtype: SubtypeInd,
        init: Option<ExprId>,
        span: Span,
    },
    File {
        names: Vec<Symbol>,
        subtype: SubtypeInd,
        open_mode: Option<ExprId>,
        open_path: Option<ExprId>,
        span: Span,
    },
    Type {
        name: Symbol,
        def: Option<TypeDef>,
        span: Span,
    },
    Subtype {
        name: Symbol,
        ind: SubtypeInd,
        span: Span,
    },
    Component {
        name: Symbol,
        generics: Vec<InterfaceDecl>,
        ports: Vec<InterfaceDecl>,
        span: Span,
    },
    Subprogram {
        kind: SubprogKind,
        pure: bool,
        name: Symbol,
        generics: Vec<InterfaceDecl>,
        params: Vec<InterfaceDecl>,
        ret: Option<Vec<Symbol>>,
        decls: Vec<Decl>,
        body: Option<Vec<SeqStmt>>,
        span: Span,
    },
    SubprogInst {
        kind: SubprogKind,
        name: Symbol,
        uninst: Vec<Symbol>,
        generic_map: Vec<Assoc>,
        span: Span,
    },
    Alias {
        name: Symbol,
        subtype: Option<SubtypeInd>,
        target: ExprId,
        signature: Option<AliasSignatureHir>,
        span: Span,
    },
    AttributeDecl {
        name: Symbol,
        type_mark: Vec<Symbol>,
        span: Span,
    },
    AttributeSpec {
        attr: Symbol,
        targets: Vec<Symbol>,
        entity_class: Symbol,
        expr: ExprId,
        span: Span,
    },
    Use(Vec<UseItem>),
    PackageInst(PackageInstHir),
    /// Nested package declaration (IEEE 1076-2008 §4.8 / §12.2).
    Package(PackageHir),
}

#[derive(Clone, Debug)]
pub enum Sensitivity {
    All,
    List(Vec<ExprId>),
    None,
}

#[derive(Clone, Debug, Default)]
pub enum DelayMode {
    #[default]
    Inertial,
    RejectInertial(ExprId),
    Transport,
}

#[derive(Clone, Debug)]
pub struct CondWaveform {
    pub value: Option<ExprId>, // None = unaffected / null
    pub after: Option<ExprId>,
    /// Additional waveform elements after the first (e.g. `s <= '1', 'Z' after 1 ps;`).
    pub extra_elems: Vec<(ExprId, Option<ExprId>)>,
    pub delay_mode: DelayMode,
    pub cond: Option<ExprId>,
}

#[derive(Clone, Debug)]
pub struct SelectedWaveform {
    pub value: Option<ExprId>,
    pub choices: Vec<Choice>,
}

#[derive(Clone, Debug)]
pub struct Assoc {
    pub formal: Option<ExprId>,
    pub actual: Option<ExprId>, // None = open
    pub span: Span,
    /// True when the association uses an explicit `inertial` or `transport`
    /// delay mechanism (`r.y => inertial t`). That is a 0-delay signal
    /// assignment, not a same-delta port conversion (NVC conv19).
    pub delayed: bool,
}

#[derive(Clone, Debug)]
pub struct GenBody {
    pub alt_label: Option<Symbol>,
    pub decls: Vec<Decl>,
    pub stmts: Vec<ConcStmt>,
}

#[derive(Clone, Debug)]
pub struct IfGenBranch {
    pub cond: ExprId,
    pub body: GenBody,
}

#[derive(Clone, Debug)]
pub struct CaseGenBranch {
    pub choices: Vec<Choice>,
    pub body: GenBody,
}

#[derive(Clone, Debug)]
pub enum ConcStmt {
    Process {
        label: Option<Symbol>,
        /// Optional simple name after `end process`.
        end_label: Option<Symbol>,
        postponed: bool,
        sensitivity: Sensitivity,
        decls: Vec<Decl>,
        body: Vec<SeqStmt>,
        span: Span,
    },
    SigAssign {
        label: Option<Symbol>,
        target: ExprId,
        waveforms: Vec<CondWaveform>,
        span: Span,
    },
    SelectedAssign {
        label: Option<Symbol>,
        selector: ExprId,
        target: ExprId,
        alts: Vec<SelectedWaveform>,
        span: Span,
    },
    Inst {
        label: Option<Symbol>,
        kind: InstKind,
        target: Vec<Symbol>,
        arch: Option<Symbol>,
        generic_map: Vec<Assoc>,
        port_map: Vec<Assoc>,
        span: Span,
    },
    ForGenerate {
        label: Option<Symbol>,
        var: Symbol,
        range: RangeHir,
        body: GenBody,
        span: Span,
    },
    IfGenerate {
        label: Option<Symbol>,
        branches: Vec<IfGenBranch>,
        else_branch: Option<GenBody>,
        span: Span,
    },
    CaseGenerate {
        label: Option<Symbol>,
        selector: ExprId,
        branches: Vec<CaseGenBranch>,
        span: Span,
    },
    Block {
        label: Option<Symbol>,
        /// Guard expression from `block ( expr )`. When present, an implicit
        /// BOOLEAN signal `GUARD` is declared in the block and driven by this
        /// expression (IEEE 1076 §11.2).
        guard: Option<ExprId>,
        /// Block port clause (IEEE 1076 §11.2). Empty if omitted.
        ports: Vec<InterfaceDecl>,
        /// Block port map aspect. Empty if omitted; unassociated ports keep
        /// their defaults.
        port_map: Vec<Assoc>,
        decls: Vec<Decl>,
        /// Configuration specifications in the block declarative part (§7.3).
        config_specs: Vec<CompConfigHir>,
        stmts: Vec<ConcStmt>,
        span: Span,
    },
    Assert {
        label: Option<Symbol>,
        cond: ExprId,
        report: Option<ExprId>,
        severity: Option<ExprId>,
        span: Span,
    },
    Call {
        label: Option<Symbol>,
        expr: ExprId,
        span: Span,
    },
}

#[derive(Clone, Debug)]
pub enum Choice {
    Expr(ExprId),
    Range(RangeHir),
    Others,
}

#[derive(Clone, Debug)]
pub enum LoopKind {
    Infinite,
    While(ExprId),
    For { var: Symbol, range: RangeHir },
}

#[derive(Clone, Debug)]
pub enum SeqStmt {
    SigAssign {
        target: ExprId,
        waveforms: Vec<CondWaveform>,
        span: Span,
    },
    VarAssign {
        target: ExprId,
        value: ExprId,
        cond_else: Vec<(ExprId, ExprId)>,
        span: Span,
    },
    Force {
        target: ExprId,
        value: ExprId,
        span: Span,
    },
    Release {
        target: ExprId,
        span: Span,
    },
    If {
        cond: ExprId,
        then_stmts: Vec<SeqStmt>,
        elsifs: Vec<(ExprId, Vec<SeqStmt>)>,
        else_stmts: Vec<SeqStmt>,
        span: Span,
    },
    Case {
        selector: ExprId,
        alts: Vec<(Vec<Choice>, Vec<SeqStmt>)>,
        /// True for VHDL-2008 matching case statement (`case? ... is`).
        matching: bool,
        span: Span,
    },
    Loop {
        /// Optional start label (`ident :` before `while`/`for`/`loop`).
        label: Option<Symbol>,
        /// Optional simple name after `end loop`.
        end_label: Option<Symbol>,
        kind: LoopKind,
        body: Vec<SeqStmt>,
        span: Span,
    },
    Wait {
        on: Vec<ExprId>,
        until: Option<ExprId>,
        for_expr: Option<ExprId>,
        span: Span,
    },
    Assert {
        cond: ExprId,
        report: Option<ExprId>,
        severity: Option<ExprId>,
        span: Span,
    },
    Report {
        msg: ExprId,
        severity: Option<ExprId>,
        span: Span,
    },
    Call {
        expr: ExprId,
        span: Span,
    },
    Return {
        expr: Option<ExprId>,
        span: Span,
    },
    Next {
        label: Option<Symbol>,
        when: Option<ExprId>,
        span: Span,
    },
    Exit {
        label: Option<Symbol>,
        when: Option<ExprId>,
        span: Span,
    },
    Null {
        span: Span,
    },
}

#[derive(Clone, Debug)]
pub struct AggElem {
    pub choices: Vec<Choice>,
    pub value: ExprId,
}

#[derive(Clone, Debug)]
pub enum Expr {
    Name(Symbol),
    Selected {
        prefix: ExprId,
        field: Symbol,
    },
    IndexedOrCall {
        prefix: ExprId,
        args: Vec<Assoc>,
    },
    Slice {
        prefix: ExprId,
        range: RangeHir,
    },
    Attr {
        prefix: ExprId,
        attr: Symbol,
        arg: Option<ExprId>,
    },
    ExternalName {
        class: ObjectClass,
        path: String,
        subtype: Box<SubtypeInd>,
    },
    IntLit(i64),
    RealLit(f64),
    PhysicalLit {
        int_val: i64,
        real_val: f64,
        is_int: bool,
        unit: Symbol,
    },
    CharLit(char),
    StringLit(String),
    BitStringLit(String),
    Null,
    Unary {
        op: UnaryOp,
        rhs: ExprId,
    },
    Binary {
        op: BinaryOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    Paren(ExprId),
    Aggregate(Vec<AggElem>),
    Qualified {
        type_mark: Vec<Symbol>,
        expr: ExprId,
    },
    Allocator(ExprId),
    Error,
}
