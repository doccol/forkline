/// Every lexical token and syntactic node kind in VHDL-2008 (+ VHDL-2019 hooks).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
#[repr(u16)]
pub enum SyntaxKind {
    // --- Trivia ---
    Whitespace,
    LineComment,
    PslComment,
    BlockComment,
    ToolDirective, // VHDL-2019 `if / `elsif / `else / `end / `warning / `error

    // --- Literals & Identifiers ---
    Ident,
    ExtendedIdent,
    IntLit,
    RealLit,
    CharLit,
    StringLit,
    BitStringLit,

    // --- Punctuation & Operators ---
    LParen,      // (
    RParen,      // )
    LBracket,    // [
    RBracket,    // ]
    LBrace,      // {
    RBrace,      // }
    Comma,       // ,
    Semi,        // ;
    Colon,       // :
    Dot,         // .
    Bar,         // |
    Tick,        // '
    Amp,         // &
    Plus,        // +
    Minus,       // -
    Star,        // *
    Slash,       // /
    Eq,          // =
    Neq,         // /=
    Lt,          // <
    Le,          // <=
    Gt,          // >
    Ge,          // >=
    Assign,      // :=
    Arrow,       // =>
    StarStar,    // **
    Box,         // <>
    LtLt,        // <<
    GtGt,        // >>
    QMark,       // ?
    QQ,          // ??
    QEq,         // ?=
    QNeq,        // ?/=
    QLt,         // ?<
    QLe,         // ?<=
    QGt,         // ?>
    QGe,         // ?>=
    At,          // @
    Caret,       // ^

    // --- VHDL-2008 Keywords (all case-insensitive) ---
    KwAbs,
    KwAccess,
    KwAfter,
    KwAlias,
    KwAll,
    KwAnd,
    KwArchitecture,
    KwArray,
    KwAssert,
    KwAssume,
    KwAssumeGuarantee,
    KwAttribute,
    KwBegin,
    KwBlock,
    KwBody,
    KwBuffer,
    KwBus,
    KwCase,
    KwComponent,
    KwConfiguration,
    KwConstant,
    KwContext,
    KwCover,
    KwDefault,
    KwDisconnect,
    KwDownto,
    KwElse,
    KwElsif,
    KwEnd,
    KwEntity,
    KwExit,
    KwFairness,
    KwFile,
    KwFor,
    KwForce,
    KwFunction,
    KwGenerate,
    KwGeneric,
    KwGroup,
    KwGuarded,
    KwIf,
    KwImpure,
    KwIn,
    KwInertial,
    KwInout,
    KwIs,
    KwLabel,
    KwLibrary,
    KwLinkage,
    KwLiteral,
    KwLoop,
    KwMap,
    KwMod,
    KwNand,
    KwNew,
    KwNext,
    KwNor,
    KwNot,
    KwNull,
    KwOf,
    KwOn,
    KwOpen,
    KwOr,
    KwOthers,
    KwOut,
    KwPackage,
    KwParameter,
    KwPort,
    KwPostponed,
    KwPrivate, // VHDL-2019 hook
    KwProcedure,
    KwProcess,
    KwProperty,
    KwProtected,
    KwPure,
    KwRange,
    KwRecord,
    KwRegister,
    KwReject,
    KwRelease,
    KwRem,
    KwReport,
    KwRestrict,
    KwRestrictGuarantee,
    KwReturn,
    KwRol,
    KwRor,
    KwSelect,
    KwSequence,
    KwSeverity,
    KwShared,
    KwSignal,
    KwSla,
    KwSll,
    KwSra,
    KwSrl,
    KwStrong,
    KwSubtype,
    KwThen,
    KwTo,
    KwTransport,
    KwType,
    KwUnaffected,
    KwUnits,
    KwUntil,
    KwUse,
    KwVariable,
    KwView, // VHDL-2019 hook (treated as contextual ident in 2008)
    KwVmode,
    KwVprop,
    KwVunit,
    KwWait,
    KwWhen,
    KwWhile,
    KwWith,
    KwXnor,
    KwXor,

    UnknownToken,
    Eof,

    // --- Composite CST Nodes ---
    Root,
    DesignUnit,
    ContextClause,
    LibraryClause,
    UseClause,
    ContextRef,

    // Primary & secondary units
    EntityDecl,
    ArchDecl,
    PackageDecl,
    PackageBody,
    PackageInstDecl,
    ContextDecl,
    ConfigDecl,

    // Headers & interfaces
    GenericClause,
    PortClause,
    GenericMapAspect,
    PortMapAspect,
    InterfaceList,
    InterfaceDecl,
    AssocList,
    AssocElem,

    // Declarations
    SignalDecl,
    ConstantDecl,
    VariableDecl,
    FileDecl,
    TypeDecl,
    SubtypeDecl,
    EnumTypeDef,
    RangeTypeDef,
    PhysicalTypeDef,
    ArrayTypeDef,
    RecordTypeDef,
    RecordField,
    AccessTypeDef,
    FileTypeDef,
    ProtectedTypeDecl,
    ProtectedTypeBody,
    ComponentDecl,
    SubprogramDecl,
    SubprogramBody,
    SubprogramInstDecl,
    AliasDecl,
    AttributeDecl,
    AttributeSpec,
    GroupTemplateDecl,
    GroupDecl,
    DisconnectSpec,
    UseItem,
    ConfigSpec,
    BlockConfig,
    CompConfig,

    // Concurrent statements
    ProcessStmt,
    SensitivityList,
    ConcurrentSigAssign,
    ConditionalSigAssign,
    SelectedSigAssign,
    ConcurrentAssertStmt,
    PslStmt,
    ConcurrentCallStmt,
    InstantiationStmt,
    BlockStmt,
    ForGenerateStmt,
    IfGenerateStmt,
    CaseGenerateStmt,
    GenerateBranch,

    // Sequential statements
    WaitStmt,
    AssertStmt,
    ReportStmt,
    SigAssignStmt,
    VarAssignStmt,
    ForceStmt,
    ReleaseStmt,
    CallStmt,
    IfStmt,
    ElsifBranch,
    ElseBranch,
    CaseStmt,
    CaseAlt,
    LoopStmt,
    NextStmt,
    ExitStmt,
    ReturnStmt,
    NullStmt,

    // Waveforms & types
    Waveform,
    WaveformElem,
    SubtypeIndication,
    IndexConstraint,
    RangeConstraint,
    RangeExpr,
    Signature,
    Choices,

    // Expressions & names
    NameExpr,
    SelectedName,
    AttrName,
    IndexedOrCall,
    SliceName,
    ExternalName,
    LiteralExpr,
    ParenExpr,
    AggregateExpr,
    QualifiedExpr,
    AllocatorExpr,
    UnaryExpr,
    BinaryExpr,
    ConditionalExpr,

    Error,
}

impl SyntaxKind {
    pub fn is_trivia(self) -> bool {
        matches!(
            self,
            SyntaxKind::Whitespace
                | SyntaxKind::LineComment
                | SyntaxKind::PslComment
                | SyntaxKind::BlockComment
                | SyntaxKind::ToolDirective
        )
    }

    pub fn is_ident_like(self) -> bool {
        matches!(
            self,
            SyntaxKind::Ident
                | SyntaxKind::ExtendedIdent
                // VHDL-2019 contextual keywords that remain valid identifiers in VHDL-2008:
                | SyntaxKind::KwView
                | SyntaxKind::KwPrivate
                // Common PSL-only keywords that appear as identifiers in VHDL-2008 RTL:
                | SyntaxKind::KwDefault
                | SyntaxKind::KwProperty
                | SyntaxKind::KwSequence
                | SyntaxKind::KwCover
                | SyntaxKind::KwStrong
                | SyntaxKind::KwAssume
                | SyntaxKind::KwRestrict
                | SyntaxKind::KwFairness
                | SyntaxKind::KwVmode
                | SyntaxKind::KwVprop
                | SyntaxKind::KwVunit
        )
    }

    pub fn lookup_keyword(ident: &str) -> SyntaxKind {
        // Fast ASCII lowercase match on stack buffer for identifiers up to 24 bytes.
        let bytes = ident.as_bytes();
        if bytes.len() > 20 {
            return SyntaxKind::Ident;
        }
        let mut buf = [0u8; 20];
        for (i, &b) in bytes.iter().enumerate() {
            buf[i] = b.to_ascii_lowercase();
        }
        let lower = std::str::from_utf8(&buf[..bytes.len()]).unwrap_or("");
        match lower {
            "abs" => SyntaxKind::KwAbs,
            "access" => SyntaxKind::KwAccess,
            "after" => SyntaxKind::KwAfter,
            "alias" => SyntaxKind::KwAlias,
            "all" => SyntaxKind::KwAll,
            "and" => SyntaxKind::KwAnd,
            "architecture" => SyntaxKind::KwArchitecture,
            "array" => SyntaxKind::KwArray,
            "assert" => SyntaxKind::KwAssert,
            "assume" => SyntaxKind::KwAssume,
            "assume_guarantee" => SyntaxKind::KwAssumeGuarantee,
            "attribute" => SyntaxKind::KwAttribute,
            "begin" => SyntaxKind::KwBegin,
            "block" => SyntaxKind::KwBlock,
            "body" => SyntaxKind::KwBody,
            "buffer" => SyntaxKind::KwBuffer,
            "bus" => SyntaxKind::KwBus,
            "case" => SyntaxKind::KwCase,
            "component" => SyntaxKind::KwComponent,
            "configuration" => SyntaxKind::KwConfiguration,
            "constant" => SyntaxKind::KwConstant,
            "context" => SyntaxKind::KwContext,
            "cover" => SyntaxKind::KwCover,
            "default" => SyntaxKind::KwDefault,
            "disconnect" => SyntaxKind::KwDisconnect,
            "downto" => SyntaxKind::KwDownto,
            "else" => SyntaxKind::KwElse,
            "elsif" => SyntaxKind::KwElsif,
            "end" => SyntaxKind::KwEnd,
            "entity" => SyntaxKind::KwEntity,
            "exit" => SyntaxKind::KwExit,
            "fairness" => SyntaxKind::KwFairness,
            "file" => SyntaxKind::KwFile,
            "for" => SyntaxKind::KwFor,
            "force" => SyntaxKind::KwForce,
            "function" => SyntaxKind::KwFunction,
            "generate" => SyntaxKind::KwGenerate,
            "generic" => SyntaxKind::KwGeneric,
            "group" => SyntaxKind::KwGroup,
            "guarded" => SyntaxKind::KwGuarded,
            "if" => SyntaxKind::KwIf,
            "impure" => SyntaxKind::KwImpure,
            "in" => SyntaxKind::KwIn,
            "inertial" => SyntaxKind::KwInertial,
            "inout" => SyntaxKind::KwInout,
            "is" => SyntaxKind::KwIs,
            "label" => SyntaxKind::KwLabel,
            "library" => SyntaxKind::KwLibrary,
            "linkage" => SyntaxKind::KwLinkage,
            "literal" => SyntaxKind::KwLiteral,
            "loop" => SyntaxKind::KwLoop,
            "map" => SyntaxKind::KwMap,
            "mod" => SyntaxKind::KwMod,
            "nand" => SyntaxKind::KwNand,
            "new" => SyntaxKind::KwNew,
            "next" => SyntaxKind::KwNext,
            "nor" => SyntaxKind::KwNor,
            "not" => SyntaxKind::KwNot,
            "null" => SyntaxKind::KwNull,
            "of" => SyntaxKind::KwOf,
            "on" => SyntaxKind::KwOn,
            "open" => SyntaxKind::KwOpen,
            "or" => SyntaxKind::KwOr,
            "others" => SyntaxKind::KwOthers,
            "out" => SyntaxKind::KwOut,
            "package" => SyntaxKind::KwPackage,
            "parameter" => SyntaxKind::KwParameter,
            "port" => SyntaxKind::KwPort,
            "postponed" => SyntaxKind::KwPostponed,
            "private" => SyntaxKind::KwPrivate,
            "procedure" => SyntaxKind::KwProcedure,
            "process" => SyntaxKind::KwProcess,
            "property" => SyntaxKind::KwProperty,
            "protected" => SyntaxKind::KwProtected,
            "pure" => SyntaxKind::KwPure,
            "range" => SyntaxKind::KwRange,
            "record" => SyntaxKind::KwRecord,
            "register" => SyntaxKind::KwRegister,
            "reject" => SyntaxKind::KwReject,
            "release" => SyntaxKind::KwRelease,
            "rem" => SyntaxKind::KwRem,
            "report" => SyntaxKind::KwReport,
            "restrict" => SyntaxKind::KwRestrict,
            "restrict_guarantee" => SyntaxKind::KwRestrictGuarantee,
            "return" => SyntaxKind::KwReturn,
            "rol" => SyntaxKind::KwRol,
            "ror" => SyntaxKind::KwRor,
            "select" => SyntaxKind::KwSelect,
            "sequence" => SyntaxKind::KwSequence,
            "severity" => SyntaxKind::KwSeverity,
            "shared" => SyntaxKind::KwShared,
            "signal" => SyntaxKind::KwSignal,
            "sla" => SyntaxKind::KwSla,
            "sll" => SyntaxKind::KwSll,
            "sra" => SyntaxKind::KwSra,
            "srl" => SyntaxKind::KwSrl,
            "strong" => SyntaxKind::KwStrong,
            "subtype" => SyntaxKind::KwSubtype,
            "then" => SyntaxKind::KwThen,
            "to" => SyntaxKind::KwTo,
            "transport" => SyntaxKind::KwTransport,
            "type" => SyntaxKind::KwType,
            "unaffected" => SyntaxKind::KwUnaffected,
            "units" => SyntaxKind::KwUnits,
            "until" => SyntaxKind::KwUntil,
            "use" => SyntaxKind::KwUse,
            "variable" => SyntaxKind::KwVariable,
            "view" => SyntaxKind::KwView,
            "vmode" => SyntaxKind::KwVmode,
            "vprop" => SyntaxKind::KwVprop,
            "vunit" => SyntaxKind::KwVunit,
            "wait" => SyntaxKind::KwWait,
            "when" => SyntaxKind::KwWhen,
            "while" => SyntaxKind::KwWhile,
            "with" => SyntaxKind::KwWith,
            "xnor" => SyntaxKind::KwXnor,
            "xor" => SyntaxKind::KwXor,
            _ => SyntaxKind::Ident,
        }
    }
}
