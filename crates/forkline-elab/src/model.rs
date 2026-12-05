use forkline_base::FastHashMap as HashMap;
use std::sync::Arc;

use forkline_base::{Span, Symbol, SymbolInterner};
use forkline_hir::{CondWaveform, Decl, Dir, ExprId, FileHir, PortMode, SelectedWaveform, SeqStmt};
use forkline_sema::{ConstVal, TypeId};

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct InstId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct SigId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct ProcId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct AssignId(pub u32);

#[derive(Clone, Debug)]
pub struct AssignSite {
    pub id: AssignId,
    pub proc: ProcId,
    pub inst: InstId,
    pub target_sig: SigId,
    pub file_idx: usize,
    pub span: forkline_base::Span, // exact RTL range; line/col come from SourceDb
    pub read_sigs: Vec<SigId>,     // RHS + enclosing if/case / waveform-condition signals, resolved
    pub is_clocked: bool,
}

/// Concrete VHDL vector subtype family for external-name & replay codegen.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum LogicVecKind {
    StdLogicVector,
    StdUlogicVector,
    Unsigned,
    Signed,
    BitVector,
}

impl LogicVecKind {
    pub fn vhdl_name(self) -> &'static str {
        match self {
            LogicVecKind::StdLogicVector => "std_logic_vector",
            LogicVecKind::StdUlogicVector => "std_ulogic_vector",
            LogicVecKind::Unsigned => "unsigned",
            LogicVecKind::Signed => "signed",
            LogicVecKind::BitVector => "bit_vector",
        }
    }
}

/// Package origin `(library, package, type_name)` for a package-declared custom VHDL type.
pub type PkgTypeOrigin = (String, String, String);

/// Recursive VHDL type tree mirroring a signal's [`ValueLayout`] with exact package-origin,
/// signedness, range, and field-offset metadata for complex-RTL fault injection & replay.
#[derive(Clone, Debug)]
pub enum VhdlTypeNode {
    Logic {
        resolved: bool,
    },
    Bit,
    Boolean,
    Integer {
        lo: i64,
        hi: i64,
    },
    Enum {
        variants: Vec<String>,
        pkg_origin: Option<PkgTypeOrigin>,
    },
    LogicVec {
        kind: LogicVecKind,
        left: i64,
        dir: Dir,
        right: i64,
        pkg_origin: Option<PkgTypeOrigin>,
    },
    Array {
        left: i64,
        dir: Dir,
        right: i64,
        elem_bytes: usize,
        elem: Box<VhdlTypeNode>,
        pkg_origin: Option<PkgTypeOrigin>,
    },
    Record {
        fields: Vec<(String, usize, VhdlTypeNode)>,
        pkg_origin: Option<PkgTypeOrigin>,
    },
    Unsupported,
}

impl VhdlTypeNode {
    pub fn pkg_origin(&self) -> Option<&PkgTypeOrigin> {
        match self {
            VhdlTypeNode::Enum { pkg_origin, .. }
            | VhdlTypeNode::LogicVec { pkg_origin, .. }
            | VhdlTypeNode::Array { pkg_origin, .. }
            | VhdlTypeNode::Record { pkg_origin, .. } => pkg_origin.as_ref(),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum ValueLayout {
    Scalar {
        bytes: usize,
        bits: usize,
        default_val: i64,
    },
    Logic9,
    Enum {
        variants: Vec<String>,
    },
    Array {
        left: i64,
        dir: Dir,
        right: i64,
        elem_bytes: usize,
        elem: Box<ValueLayout>,
    },
    Record {
        fields: Vec<(String, usize, ValueLayout)>,
    },
}

impl ValueLayout {
    pub fn byte_size(&self) -> usize {
        match self {
            ValueLayout::Scalar { bytes, .. } => *bytes,
            ValueLayout::Logic9 => 1,
            ValueLayout::Enum { variants } => {
                if variants.len() <= 256 {
                    1
                } else {
                    4
                }
            }
            ValueLayout::Array {
                left,
                dir,
                right,
                elem_bytes,
                ..
            } => {
                let n: i128 = match dir {
                    Dir::To => (*right as i128) - (*left as i128) + 1,
                    Dir::Downto => (*left as i128) - (*right as i128) + 1,
                };
                let len = if n <= 0 {
                    0usize
                } else {
                    usize::try_from(n).unwrap_or(usize::MAX)
                };
                len.saturating_mul(*elem_bytes)
            }
            ValueLayout::Record { fields } => fields
                .iter()
                .map(|(_, off, lay)| off + lay.byte_size())
                .max()
                .unwrap_or(0),
        }
    }
}

#[derive(Clone, Debug)]
pub struct PortInfo {
    pub name: String,
    pub mode: PortMode,
    pub width: Option<usize>,
    pub ty: TypeId,
    pub sig_id: SigId,
    pub line: u32,
}

/// IEEE 1076 §11.2 / §14.7.3.2: implicit BOOLEAN `GUARD` of a guarded block.
/// The kernel keeps it equal to the guard expression; it has no driver.
#[derive(Clone, Debug)]
pub struct GuardSignal {
    pub sig: SigId,
    pub inst: InstId,
    pub file_idx: usize,
    pub expr: ExprId,
    /// Signals read by `expr`. Empty means a constant expression (init only).
    pub sens: Vec<SigId>,
}

#[derive(Clone, Debug)]
pub struct SignalInfo {

    pub id: SigId,
    pub inst: InstId,
    /// Canonical lowercase probe path: `.tb.u_dut.gen_arr(1).r_elem`
    pub path: String,
    /// Local RTL display name (original casing)
    pub display_name: String,
    pub ty: TypeId,
    /// Written type mark (`my_int` in `signal i : my_int`), when known.
    pub type_name: Option<String>,
    pub is_port: bool,
    pub port_mode: Option<PortMode>,
    pub is_signed: bool,
    pub is_unsigned: bool,
    pub is_boolean: bool,
    pub is_resolved: bool,
    /// User resolution function on the signal type itself (`subtype r is resolve rec`).
    pub resolution_fn: Option<Symbol>,
    /// Per-subelement user resolution functions when the composite itself is unresolved
    /// but fields/elements are (`f : resolved_max integer`). `(byte_offset, byte_len, fn, layout)`.
    pub elem_resolvers: Vec<(u32, u32, Symbol, ValueLayout)>,
    /// Declared integer/subtype `(lo, hi)` range bounds for IEEE 1076 §14.7 runtime checks.
    pub scalar_range: Option<(i64, i64)>,
    pub width: Option<usize>,
    /// Contiguous offset in Milestone 2 `SimState::effective` flat arena
    pub state_offset: usize,
    pub state_bytes: usize,
    pub layout: ValueLayout,
    pub init_expr: Option<(usize, ExprId)>,
    pub span: Span,
    /// `bus` / `register` (IEEE 1076 §6.4.2.3): drivers may be disconnected by null transactions.
    pub guarded_kind: Option<forkline_hir::SignalKind>,
    /// User resolution function (not std_logic `resolved`), called by the kernel cold path
    /// with the connected drivers' values. Looked up from the subtype indication.
    pub resolver: Option<Symbol>,
}

impl SignalInfo {
    /// True when a user resolution function (whole type, subtype indication, or element) must run.
    pub fn needs_user_resolution(&self) -> bool {
        self.resolver.is_some() || self.resolution_fn.is_some() || !self.elem_resolvers.is_empty()
    }
}

#[derive(Clone, Debug)]
pub enum ElabSensitivity {
    WaitDriven,
    All,
    Signals(Vec<SigId>),
}

#[derive(Clone, Debug)]
pub enum ElabProcKind {
    Sequential {
        decls: Vec<Decl>,
        body: Vec<SeqStmt>,
    },
    ConcSigAssign {
        target: ExprId,
        waveforms: Vec<CondWaveform>,
    },
    ConcSelectedAssign {
        selector: ExprId,
        target: ExprId,
        alts: Vec<SelectedWaveform>,
    },
    PortAssign {
        dst_sig: SigId,
        /// Optional `(byte_offset, field_layout)` when an `out` port drives a record field
        /// (e.g. `o_Ack => wb_s2m.ack`). `None` writes the entire `dst_sig`.
        dst_sub: Option<(usize, ValueLayout)>,
        src_inst: InstId,
        src_file_idx: usize,
        src_expr: ExprId,
        /// The formal in the association (`p` in `p => expr`), for runtime-error snippets;
        /// `Span::DUMMY` when positional.
        formal_span: Span,
    },
}

#[derive(Clone, Debug)]
pub struct ElabProcess {
    pub id: ProcId,
    pub inst: InstId,
    pub file_idx: usize,
    pub name: String,
    pub sensitivity: ElabSensitivity,
    /// Byte ranges for sliced/indexed/selected names in a process sensitivity list.
    /// Empty means every listed signal is whole-signal. Used with `has_event_slice`.
    pub sens_slices: Vec<(SigId, u32, u32)>,
    pub kind: ElabProcKind,
    pub span: Span,
    /// IEEE 1076 postponed process: resumes only after the last delta of a time point.
    pub postponed: bool,
    /// Port association with an explicit `inertial`/`transport` delay mechanism.
    /// These stay on the process-write path (one extra delta), not port_assign_fanout.
    pub delayed_port: bool,
}

#[derive(Clone, Debug)]
pub struct Instance {
    pub id: InstId,
    pub parent: Option<InstId>,
    /// Canonical probe path (e.g. `.tb.u_dut` or `.tb.u_dut.gen_arr(1)`)
    pub path: String,
    pub entity_name: String,
    pub arch_name: Option<String>,
    pub is_generate_scope: bool,
    pub generics: HashMap<String, ConstVal>,
    pub ports: Vec<PortInfo>,
    pub signals: Vec<SigId>,
    pub local_signals: HashMap<Symbol, SigId>,
    pub local_consts: HashMap<Symbol, ConstVal>,
    /// Architecture/block-local constant expressions (including aggregate arrays/records):
    /// `sym -> (file_idx, expr_id, type_mark, optional_index_range)`.
    pub local_const_exprs: HashMap<Symbol, (usize, ExprId, Option<Symbol>, Option<forkline_hir::RangeHir>)>,
    pub local_enums: HashMap<Symbol, (usize, String)>,
    /// Architecture-local subprogram bodies (preserving all overloads): `sym -> Vec<(file_idx, Decl)>`.
    pub local_funcs: HashMap<Symbol, Vec<(usize, Decl)>>,
    pub children: Vec<InstId>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct DriverEdge {
    pub inst: InstId,
    pub target_path: String,
    pub target_local: String,
    pub field: Option<String>,
    pub file: String,
    pub line: u32,
    pub rhs: Vec<String>,
    pub cond: Vec<String>,
    pub seq: bool,
    pub clk: Option<String>,
    pub edge: Option<String>,
    pub areset: Option<String>,
    pub proc_name: String,
    pub kind: &'static str,
    pub value: Option<String>,
    pub case_alts: Vec<String>,
    pub ops: Vec<String>,
    pub indexed: bool,
}

#[derive(Clone, Debug)]
pub struct FsmTransition {
    pub from: String,
    pub to: String,
    pub line: u32,
}

#[derive(Clone, Debug)]
pub struct FsmInfo {
    pub entity: String,
    pub instance_path: String,
    pub signal: String,
    pub signal_path: String,
    pub states: Vec<String>,
    pub transitions: Vec<FsmTransition>,
    pub file: String,
    pub line: u32,
}

#[derive(Clone, Debug)]
pub struct PortConn {
    pub parent_net: String,
    pub child_net: String,
    pub child_mode: PortMode,
    pub line: u32,
}

#[derive(Clone, Debug)]
pub struct FaninNode {
    pub path: String,
    pub depth: usize,
    pub seq: bool,
    pub file: String,
    pub line: u32,
}

#[derive(Clone, Debug)]
pub enum ElabPslKind {
    Always {
        antecedent: Option<ExprId>,
        consequent: ExprId,
        next_cycle: bool,
    },
    Never {
        expr: ExprId,
    },
    Cover {
        expr: ExprId,
    },
}

#[derive(Clone, Debug)]
pub struct ElabPslAssert {
    pub inst: InstId,
    pub file_idx: usize,
    pub label: String,
    pub clk_sig: SigId,
    pub rising: bool,
    pub kind: ElabPslKind,
    pub span: Span,
}

/// IEEE 1076 §16.2.3: implicit BIT signal `S'TRANSACTION`, created only for prefixes
/// whose `'TRANSACTION` is referenced. The kernel toggles it (no driver) in each cycle in
/// which `src` (or the `slice` byte range of it) is active. Initial value '1'.
#[derive(Clone, Debug)]
pub struct TransactionSignal {
    pub src: SigId,
    /// Byte range `(offset, len)` within `src` for an element/slice prefix; `None` = whole.
    pub slice: Option<(u32, u32)>,
    pub sig: SigId,
}

/// Predefined implicit signal attribute (IEEE 1076 §16.2 / §14.7.4).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum ImplicitAttrKind {
    Delayed,
    Stable,
    Quiet,
    Transaction,
}

impl ImplicitAttrKind {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "delayed" => Some(Self::Delayed),
            "stable" => Some(Self::Stable),
            "quiet" => Some(Self::Quiet),
            "transaction" => Some(Self::Transaction),
            _ => None,
        }
    }
}

/// Elaborated implicit signal for `S'delayed(T)`, `S'stable(T)`, `S'quiet(T)`, or `S'transaction`.
/// Driven as a small implicit process on the existing waveform scheduler.
#[derive(Clone, Debug)]
pub struct ImplicitAttr {
    pub kind: ImplicitAttrKind,
    pub prefix: SigId,
    /// Byte offset of a static subelement prefix; 0 with `sub_len == 0` means the whole signal.
    pub sub_off: u32,
    pub sub_len: u32,
    /// Static delay in femtoseconds. `0` means one delta (`'delayed` / `'stable` / `'quiet` default).
    pub delay_fs: u64,
    pub dst: SigId,
}

#[derive(Clone, Debug)]
pub struct ElaboratedDesign {
    /// Implicit `'delayed`/`'stable`/`'quiet`/`'transaction` signals, deduped per prefix+kind+delay.
    pub implicit_attrs: Vec<ImplicitAttr>,

    pub top: InstId,
    pub top_name: String,
    /// IEEE 1076 year (1993, 2002, 2008, ...). Used for std-dependent runtime
    /// such as TEXTIO WRITE of boolean (uppercase in 93, lowercase from 2008).
    pub vhdl_std: u16,
    pub interner: SymbolInterner,
    pub hir_files: Vec<Arc<FileHir>>,
    pub instances: Vec<Instance>,
    pub signals: Vec<SignalInfo>,
    /// Implicit `GUARD` signals updated by the kernel, not by a driver.
    pub guard_signals: Vec<GuardSignal>,
    /// Implicit `S'TRANSACTION` signals toggled by the kernel (empty in most designs).
    pub transaction_signals: Vec<TransactionSignal>,
    pub processes: Vec<ElabProcess>,
    pub path_to_sig: HashMap<String, SigId>,
    pub path_to_inst: HashMap<String, InstId>,
    pub drivers: Vec<DriverEdge>,
    pub assign_sites: Vec<AssignSite>,
    pub fsms: Vec<FsmInfo>,
    pub port_conns: Vec<PortConn>,
    /// Directed net-read adjacency: `net -> [nets it reads through port maps]`
    pub connections: HashMap<String, Vec<String>>,
    /// Protected type bodies indexed by type name: `type_sym -> (file_idx, body_decls)`.
    pub protected_bodies: HashMap<Symbol, (usize, Vec<Decl>)>,
    /// Shared variables of protected type: `(var_sym, type_sym, file_idx)`.
    pub shared_vars: Vec<(Symbol, Symbol, usize)>,
    /// Package prefix of a shared variable's type (`stack : stack_pkg.t_stack` → `stack_pkg`),
    /// so initialization can inject that instance's generics.
    pub shared_var_pkg: HashMap<Symbol, Symbol>,
    /// Shared variables of a package instance: `(scope, inst_pkg) -> [(var, type, file)]`.
    /// `scope` is `None` for library-level instances.
    pub inst_pkg_shared_vars: HashMap<(Option<InstId>, Symbol), Vec<(Symbol, Symbol, usize)>>,
    /// Non-protected architecture/generate `shared variable` declarations (e.g. Xilinx/Intel/Open-Logic
    /// dual-port BRAM inference arrays `shared variable Mem_v : ...`): `(inst_id, file_idx, decl)`.
    pub shared_var_decls: Vec<(InstId, usize, Decl)>,
    /// Signal/object/subprogram aliases per instance: `(inst_id, alias_sym) -> (file_idx, target_expr, subtype, signature)`.
    #[allow(clippy::type_complexity)]
    pub aliases: HashMap<
        (InstId, Symbol),
        (
            usize,
            ExprId,
            Option<forkline_hir::SubtypeInd>,
            Option<forkline_hir::AliasSignatureHir>,
        ),
    >,
    /// Package-level subprograms with bodies (preserving all overloads): `sym -> Vec<(file_idx, Decl)>`.
    pub pkg_subprograms: HashMap<Symbol, Vec<(usize, Decl)>>,
    /// Owner package symbol for each `(file_idx, subprog_sym)` in `pkg_subprograms`.
    /// Last writer wins when two packages in one file share a name (see `pkg_subprog_pkgs`).
    pub pkg_subprog_owners: HashMap<(usize, Symbol), Symbol>,
    /// Owner package for each `pkg_subprograms[name][i]` (parallel vec; used for visibility).
    pub pkg_subprog_pkgs: HashMap<Symbol, Vec<Symbol>>,
    /// Package-level subprogram/object aliases: `alias_sym -> target_sym`.
    pub pkg_aliases: HashMap<Symbol, Symbol>,
    /// Optional explicit subtype on package-level object/signal aliases (`alias t : bit_vector(3 downto 1) is s`).
    pub pkg_alias_subtypes: HashMap<Symbol, (usize, forkline_hir::SubtypeInd)>,
    /// Optional signature filter on package-level subprogram aliases.
    pub pkg_alias_sigs: HashMap<Symbol, forkline_hir::AliasSignatureHir>,
    /// Named constrained 1-D array types (`type_sym -> (file_idx, range_hir)`) for variable materialization.
    pub array_type_bounds: HashMap<Symbol, (usize, forkline_hir::RangeHir)>,
    /// Optional 2nd index dimension for 2-D array types (`type_sym -> (file_idx, range_hir)`).
    pub array_type_dim2: HashMap<Symbol, (usize, forkline_hir::RangeHir)>,
    /// Number of index dimensions on a named array type (`bv_2d` with two `range <>` is 2).
    /// `array_type_dim2` is only populated when dim 2 is a constrained range.
    pub array_ndims: HashMap<Symbol, u8>,
    /// Named constrained logic-vector subtypes (`type_sym -> is_signed`) for variable materialization.
    pub vector_subtypes: HashMap<Symbol, bool>,
    /// Element vector bounds for array-of-vector types (`arr_type_sym -> (file_idx, elem_range, is_signed)`).
    pub array_elem_vec: HashMap<Symbol, (usize, forkline_hir::RangeHir, bool)>,
    /// Named integer/scalar range types (`type_sym -> (file_idx, range_hir)`) for `'left`/`'right`/`'ascending`/`'leftof`/`'rightof`.
    pub scalar_type_ranges: HashMap<Symbol, (usize, forkline_hir::RangeHir)>,
    /// User physical units: `unit_sym -> multiplier in the type's base units` (`kHz` → 1000).
    pub physical_units: HashMap<Symbol, i64>,
    /// Primary unit of the physical type that declares `unit_sym` (`u_bar` → `u_foo`, `ns` → `fs`).
    pub physical_base_units: HashMap<Symbol, Symbol>,
    /// Named VHDL record types for exact overload resolution (`SimVal::Record` vs scalar subtypes).
    pub record_types: forkline_base::FastHashSet<Symbol>,
    /// Named VHDL access types (default value is `null`).
    pub access_types: forkline_base::FastHashSet<Symbol>,
    /// Record field declarations (`record_type_sym -> Vec<(field_sym, field_type_mark)>`) for positional/others record materialization.
    pub record_type_fields: HashMap<Symbol, Vec<(Symbol, Option<Symbol>)>>,
    /// Full record field subtype indications (`record_type_sym -> Vec<(field_sym, file_idx, SubtypeInd)>`).
    pub record_field_subtypes: HashMap<Symbol, Vec<(Symbol, usize, forkline_hir::SubtypeInd)>>,
    /// Element subtype indication for named array types (`arr_type_sym -> (file_idx, elem_subtype)`).
    pub array_elem_subtypes: HashMap<Symbol, (usize, forkline_hir::SubtypeInd)>,
    /// Unconstrained 1st-dimension index type mark (`arr_type_sym -> index_type_sym`, e.g. `R1` in `array (R1 range <>) of Bit`).
    pub array_index_types: HashMap<Symbol, Symbol>,
    /// Package-level constant expressions (`const_sym -> (file_idx, expr_id)`).
    pub pkg_consts: HashMap<Symbol, (usize, ExprId)>,
    /// File-scoped package/package-body constants (`(file_idx, const_sym) -> expr_id`).
    pub pkg_file_consts: HashMap<(usize, Symbol), ExprId>,
    /// Package-scoped constant expressions (`(pkg_sym, const_sym) -> (file_idx, expr_id)`).
    pub pkg_scoped_consts: HashMap<(Symbol, Symbol), (usize, ExprId)>,
    /// Type mark of a package/file constant (`(file_idx, const_sym) -> type_sym`).
    pub pkg_const_types: HashMap<(usize, Symbol), Option<Symbol>>,
    /// Package-level enum literals (`lit_sym -> (ordinal, raw_name)`).
    pub pkg_enums: HashMap<Symbol, (usize, String)>,
    /// Package-scoped enum literals (`(pkg_sym, lit_sym) -> (ordinal, raw_name)`).
    pub pkg_scoped_enums: HashMap<(Symbol, Symbol), (usize, String)>,
    /// Named enumeration type variants (`type_sym -> Vec<raw_name>`) for `'val`/`'succ`/`'pred`/`'value`.
    pub enum_type_variants: HashMap<Symbol, Vec<String>>,
    /// Ordered list of packages imported via `use`/`context` clauses for each `file_idx`.
    pub file_imported_pkgs: Vec<Vec<Symbol>>,
    /// Packages imported via local `use` clauses inside entity/arch/generate scopes.
    pub inst_imported_pkgs: HashMap<InstId, Vec<Symbol>>,
    /// Package-level signals (`sig_sym -> SigId`, e.g. `tbf_ep_done_sig`, `tbf_ep_kick_sig`).
    pub pkg_signals: HashMap<Symbol, SigId>,
    /// Signals of a package *instance*, keyed by declaring scope (`None` = library-level)
    /// and the instance name, so `p2.s` and `p3.s` (and two same-named instances in
    /// different scopes) stay distinct. Bare names from `use inst.all` go through
    /// `inst_imported_pkgs` + `lookup_imported_pkg_signal`.
    pub inst_pkg_signals: HashMap<(Option<InstId>, Symbol), HashMap<Symbol, SigId>>,
    /// Flattened bare names from `use pkg.all` visible at each instance (own imports
    /// plus generate-parent imports). Built at the end of elaboration so
    /// `resolve_signal` is a single map lookup instead of walking packages in the
    /// kernel/eval loop.
    pub imported_bare_signals: HashMap<(InstId, Symbol), SigId>,
    /// Native concurrent PSL assertions/covers (`-- psl`) across all elaborated instances.
    pub psl_asserts: Vec<ElabPslAssert>,
    /// Evaluated constants & generics for instantiated generic packages (`inst_pkg_sym -> { name -> val }`).
    pub pkg_inst_consts: HashMap<Symbol, HashMap<Symbol, ConstVal>>,
    /// Per-instance-scope package instance constants/generics: a package instance declared in an
    /// architecture / block / generate keeps its own generics (`(declaring_inst, inst_pkg_sym)`),
    /// so two same-named instances in different scopes no longer collide in `pkg_inst_consts`.
    pub inst_pkg_consts: HashMap<(InstId, Symbol), HashMap<Symbol, ConstVal>>,
    /// Package generic formals of an elaborated entity instance:
    /// `(child_inst, formal_pkg_sym) -> (scope_of_actual, actual_pkg_sym)` where `scope_of_actual`
    /// is the instance declaring the actual package instance (`None` = library/package level).
    pub inst_pkg_formals: HashMap<(InstId, Symbol), (Option<InstId>, Symbol)>,
    /// Precomputed flat set of all constant/generic names across `pkg_inst_consts` for O(1) call-frame checks.
    pub pkg_inst_const_names: forkline_base::FastHashSet<Symbol>,
    /// Generic constant bindings for instantiated generic subprograms (`(inst_id, fn_sym, overload_idx) -> [(gen_sym, val)]`).
    pub func_generic_consts: HashMap<(InstId, Symbol, usize), Vec<(Symbol, ConstVal)>>,
    /// Instances of generic subprograms, as (instance name, declaration span): NVC traces
    /// print these as `Function NAME` without a signature.
    pub subprog_inst_decls: std::collections::HashSet<(Symbol, Span)>,
    /// Generic constant bindings for package-level instantiated generic subprograms (`(fn_sym, overload_idx) -> [(gen_sym, val)]`).
    pub pkg_func_generic_consts: HashMap<(Symbol, usize), Vec<(Symbol, ConstVal)>>,
    /// Subprogram alias bindings for instantiated generic subprograms (`(opt_inst_id, fn_sym, overload_idx) -> [(formal_sym, actual_sym)]`).
    #[allow(clippy::type_complexity)]
    pub func_subprog_aliases: HashMap<(Option<InstId>, Symbol, usize), Vec<(Symbol, Symbol)>>,
    /// Mapping from instantiated package symbol to its uninstantiated generic package symbol.
    pub pkg_inst_map: HashMap<Symbol, Symbol>,
    /// Mapping from instantiated package symbol to its formal-to-actual interface package map.
    pub pkg_inst_pkg_args: HashMap<Symbol, HashMap<Symbol, Symbol>>,
    /// Mapping from instantiated package symbol to its formal-to-actual interface subprogram map.
    pub pkg_inst_subprog_args: HashMap<Symbol, HashMap<Symbol, Symbol>>,
    /// User-defined attribute specifications, keyed by `(target_sym, attr_sym) -> (file_idx, expr_id)`.
    pub attr_specs: HashMap<(Symbol, Symbol), (usize, ExprId)>,
    /// Non-fatal elaboration warnings (e.g., black-box fallback for missing entities).
    pub warnings: Vec<String>,
    /// Recursive VHDL type & package-origin metadata indexed 1-to-1 by `SigId`.
    pub signal_type_tree: Vec<VhdlTypeNode>,
    /// Exact flat arena byte length for Milestone 2 `SimState::effective`.
    pub total_state_bytes: usize,
}

impl ElaboratedDesign {
    /// The implicit `S'TRANSACTION` signal for `src` / `slice` (`None` = whole signal).
    pub fn transaction_signal(&self, src: SigId, slice: Option<(u32, u32)>) -> Option<SigId> {
        let whole = |sl: Option<(u32, u32)>| match sl {
            Some((0, len)) if len as usize >= self.signals[src.0 as usize].state_bytes => None,
            other => other,
        };
        let want = whole(slice);
        self.transaction_signals
            .iter()
            .find(|t| t.src == src && whole(t.slice).map(|x| x.0) == want.map(|x| x.0))
            .map(|t| t.sig)
    }

    pub fn signal_type_node(&self, id: SigId) -> &VhdlTypeNode {
        self.signal_type_tree
            .get(id.0 as usize)
            .unwrap_or(&VhdlTypeNode::Unsupported)
    }
    pub fn instance(&self, id: InstId) -> &Instance {
        &self.instances[id.0 as usize]
    }

    pub fn signal(&self, id: SigId) -> &SignalInfo {
        &self.signals[id.0 as usize]
    }

    pub fn lookup_implicit_attr(
        &self,
        prefix: SigId,
        sub_off: u32,
        sub_len: u32,
        kind: ImplicitAttrKind,
        delay_fs: u64,
    ) -> Option<SigId> {
        self.implicit_attrs.iter().find(|a| {
            a.prefix == prefix
                && a.sub_off == sub_off
                && a.sub_len == sub_len
                && a.kind == kind
                && a.delay_fs == delay_fs
        }).map(|a| a.dst)
    }

    pub fn process(&self, id: ProcId) -> &ElabProcess {
        &self.processes[id.0 as usize]
    }

    pub fn assign_site(&self, id: AssignId) -> Option<&AssignSite> {
        self.assign_sites.get(id.0 as usize)
    }

    #[allow(clippy::type_complexity)]
    pub fn resolve_alias(
        &self,
        mut inst: InstId,
        sym: Symbol,
    ) -> Option<(
        usize,
        ExprId,
        Option<forkline_hir::SubtypeInd>,
        Option<forkline_hir::AliasSignatureHir>,
    )> {
        loop {
            if let Some(res) = self.aliases.get(&(inst, sym)) {
                return Some(res.clone());
            }
            let cur = self.instance(inst);
            if !cur.is_generate_scope {
                return None;
            }
            inst = cur.parent?;
        }
    }

    /// Resolve a signal visible inside `inst` (walking enclosing generate/block scopes, then package signals).
    pub fn resolve_signal(&self, mut inst: InstId, sym: Symbol) -> Option<SigId> {
        let orig = inst;
        loop {
            let cur = self.instance(inst);
            if let Some(&sid) = cur.local_signals.get(&sym) {
                return Some(sid);
            }
            if !cur.is_generate_scope {
                break;
            }
            inst = cur.parent?;
        }
        if let Some(sid) = self.lookup_imported_pkg_signal(orig, sym) {
            return Some(sid);
        }
        self.pkg_signals.get(&sym).copied()
    }

    /// Map a package name used in `inst` to `(declaring scope, actual package name)`:
    /// a package generic formal aliases its actual; an architecture/block/generate-local
    /// package instance maps to its own scope; otherwise library-level (`None`).
    pub fn resolve_pkg_scope(&self, inst: InstId, psym: Symbol) -> (Option<InstId>, Symbol) {
        if self.inst_pkg_signals.is_empty()
            && self.inst_pkg_consts.is_empty()
            && self.inst_pkg_formals.is_empty()
        {
            return (None, psym);
        }
        let mut cur = Some(inst);
        while let Some(iid) = cur {
            if let Some(&(sc, asym)) = self.inst_pkg_formals.get(&(iid, psym)) {
                return (sc, asym);
            }
            if self.inst_pkg_signals.contains_key(&(Some(iid), psym))
                || self.inst_pkg_consts.contains_key(&(iid, psym))
            {
                return (Some(iid), psym);
            }
            if !self.instance(iid).is_generate_scope {
                break;
            }
            cur = self.instance(iid).parent;
        }
        (None, psym)
    }

    pub fn lookup_pkg_signal(&self, inst: InstId, psym: Symbol, sig: Symbol) -> Option<SigId> {
        let (scope, name) = self.resolve_pkg_scope(inst, psym);
        self.inst_pkg_signals
            .get(&(scope, name))
            .and_then(|m| m.get(&sig).copied())
    }

    pub fn lookup_imported_pkg_signal(&self, inst: InstId, sig: Symbol) -> Option<SigId> {
        self.imported_bare_signals.get(&(inst, sig)).copied()
    }

    /// Precompute `imported_bare_signals` for every instance. Nearest scope wins.
    pub fn finalize_imported_bare_signals(&mut self) {
        self.imported_bare_signals.clear();
        if self.inst_imported_pkgs.is_empty() {
            return;
        }
        let n = self.instances.len();
        for i in 0..n {
            let inst = InstId(i as u32);
            let mut cur = inst;
            loop {
                if let Some(pkgs) = self.inst_imported_pkgs.get(&cur).cloned() {
                    for pkg in pkgs {
                        let (scope, name) = self.resolve_pkg_scope(cur, pkg);
                        if let Some(map) = self.inst_pkg_signals.get(&(scope, name)) {
                            let pairs: Vec<(Symbol, SigId)> =
                                map.iter().map(|(&sig, &sid)| (sig, sid)).collect();
                            for (sig, sid) in pairs {
                                self.imported_bare_signals.entry((inst, sig)).or_insert(sid);
                            }
                        }
                    }
                }
                let inst_ref = &self.instances[cur.0 as usize];
                if !inst_ref.is_generate_scope {
                    break;
                }
                match inst_ref.parent {
                    Some(p) => cur = p,
                    None => break,
                }
            }
        }
    }

    pub fn resolve_const(&self, mut inst: InstId, sym: Symbol) -> Option<&ConstVal> {
        loop {
            let cur = self.instance(inst);
            if let Some(v) = cur.local_consts.get(&sym) {
                return Some(v);
            }
            if !cur.is_generate_scope {
                return None;
            }
            inst = cur.parent?;
        }
    }

    pub fn resolve_const_expr(
        &self,
        mut inst: InstId,
        sym: Symbol,
    ) -> Option<(usize, ExprId, Option<Symbol>, Option<forkline_hir::RangeHir>)> {
        loop {
            let cur = self.instance(inst);
            if let Some(v) = cur.local_const_exprs.get(&sym) {
                return Some(v.clone());
            }
            if !cur.is_generate_scope {
                return None;
            }
            inst = cur.parent?;
        }
    }

    /// Expand a VHDL-2008 external pathname (`^.^.g(N).uut.k`, `g(1).uut.x`,
    /// `.top.u.s`) relative to `from` into a canonical probe path.
    pub fn expand_external_pathname(&self, from: InstId, raw: &str) -> Option<String> {
        let low = raw.trim().to_ascii_lowercase();
        if low.is_empty() {
            return None;
        }
        if self.path_to_sig.contains_key(&low) || self.path_to_inst.contains_key(&low) {
            return Some(low);
        }
        let segs = split_ext_pathname(&low);
        if segs.is_empty() {
            return None;
        }
        let (mut prefix, rest): (String, &[String]) = if segs[0].is_empty() {
            (String::new(), &segs[1..])
        } else {
            let mut inst = from;
            let mut i = 0usize;
            while i < segs.len() && segs[i] == "^" {
                inst = self.instance(inst).parent?;
                i += 1;
            }
            (self.instance(inst).path.clone(), &segs[i..])
        };
        for seg in rest {
            let ev = self.eval_ext_segment(from, seg)?;
            if ev.is_empty() {
                continue;
            }
            if prefix.is_empty() {
                prefix = format!(".{ev}");
            } else {
                prefix.push('.');
                prefix.push_str(&ev);
            }
        }
        if prefix.is_empty() {
            None
        } else {
            Some(prefix)
        }
    }

    pub fn resolve_external_signal(&self, from: InstId, raw: &str) -> Option<SigId> {
        let path = self.expand_external_pathname(from, raw)?;
        self.path_to_sig.get(&path).copied()
    }

    pub fn resolve_external_const(&self, from: InstId, raw: &str) -> Option<&ConstVal> {
        let path = self.expand_external_pathname(from, raw)?;
        let (parent, name) = path.rsplit_once('.')?;
        let &iid = self.path_to_inst.get(parent)?;
        let inst = self.instance(iid);
        if let Some(sym) = self.interner.lookup_vhdl(name)
            && let Some(v) = inst.local_consts.get(&sym)
        {
            return Some(v);
        }
        inst.generics
            .get(name)
            .or_else(|| inst.generics.get(&name.to_ascii_lowercase()))
    }

    fn eval_ext_segment(&self, from: InstId, seg: &str) -> Option<String> {
        let Some((lpar, rpar)) = seg.find('(').zip(seg.rfind(')')) else {
            return Some(seg.to_owned());
        };
        if rpar <= lpar {
            return Some(seg.to_owned());
        }
        let name = &seg[..lpar];
        let idx = seg[lpar + 1..rpar].trim();
        let val = self.eval_ext_index(from, idx)?;
        Some(format!("{name}({val})"))
    }

    fn eval_ext_index(&self, from: InstId, idx: &str) -> Option<i64> {
        if let Ok(n) = idx.parse::<i64>() {
            return Some(n);
        }
        if let Some(sym) = self.interner.lookup_vhdl(idx)
            && let Some(ConstVal::Int(n)) = self.resolve_const(from, sym)
        {
            return Some(*n);
        }
        let inst = self.instance(from);
        match inst
            .generics
            .get(idx)
            .or_else(|| inst.generics.get(&idx.to_ascii_lowercase()))
        {
            Some(ConstVal::Int(n)) => Some(*n),
            _ => None,
        }
    }

    pub fn resolve_enum(&self, mut inst: InstId, sym: Symbol) -> Option<&(usize, String)> {
        loop {
            let cur = self.instance(inst);
            if let Some(v) = cur.local_enums.get(&sym) {
                return Some(v);
            }
            if !cur.is_generate_scope {
                return None;
            }
            inst = cur.parent?;
        }
    }

    pub fn resolve_func(&self, mut inst: InstId, sym: Symbol) -> Option<&(usize, Decl)> {
        loop {
            let cur = self.instance(inst);
            if let Some(list) = cur.local_funcs.get(&sym)
                && let Some(first) = list.first() {
                    return Some(first);
                }
            if !cur.is_generate_scope {
                return None;
            }
            inst = cur.parent?;
        }
    }

    pub fn resolve_funcs(&self, mut inst: InstId, sym: Symbol) -> Vec<(usize, &Decl)> {
        let mut out = Vec::new();
        loop {
            let cur = self.instance(inst);
            if let Some(list) = cur.local_funcs.get(&sym) {
                for (fidx, decl) in list {
                    out.push((*fidx, decl));
                }
            }
            if !cur.is_generate_scope {
                break;
            }
            let Some(parent) = cur.parent else { break };
            inst = parent;
        }
        out
    }

    /// Collect all candidate subprogram bodies visible from `inst` (local instance + package bodies,
    /// following local and package-level aliases with optional `[T1, T2 return R]` signature filtering).
    pub fn lookup_subprograms(&self, inst: InstId, sym: Symbol) -> Vec<(usize, &Decl)> {
        let mut out = self.resolve_funcs(inst, sym);
        if let Some(list) = self.pkg_subprograms.get(&sym) {
            for (fidx, decl) in list {
                out.push((*fidx, decl));
            }
        }
        if out.is_empty()
            && let Some((afidx, aexpr, None, sig_opt)) = self.resolve_alias(inst, sym)
        {
            let tsym_opt = match &self.hir_files[afidx].expr(aexpr).kind {
                forkline_hir::Expr::Name(s) => Some(*s),
                forkline_hir::Expr::Selected { field, .. } => Some(*field),
                forkline_hir::Expr::StringLit(st) => {
                    self.interner.lookup_vhdl(&format!("\"{}\"", st.to_ascii_lowercase()))
                }
                _ => None,
            };
            if let Some(tsym) = tsym_opt && tsym != sym {
                for (fidx, decl) in self.lookup_subprograms(inst, tsym) {
                    if decl_matches_alias_sig(decl, sig_opt.as_ref()) {
                        out.push((fidx, decl));
                    }
                }
            }
        }
        if out.is_empty()
            && let Some(&target_sym) = self.pkg_aliases.get(&sym)
            && let Some(list) = self.pkg_subprograms.get(&target_sym)
        {
            let sig_opt = self.pkg_alias_sigs.get(&sym);
            for (fidx, decl) in list {
                if decl_matches_alias_sig(decl, sig_opt) {
                    out.push((*fidx, decl));
                }
            }
        }
        out
    }

    /// Multi-hop fan-in cone traversal through processes and port maps (matches `StaticModel.fanin`).
    pub fn fanin(&self, start_path: &str, max_depth: usize) -> Vec<FaninNode> {
        use std::collections::{HashSet, VecDeque};

        let start = start_path.to_ascii_lowercase();
        let mut visited: HashSet<String> = HashSet::new();
        let mut queue: VecDeque<(String, usize)> = VecDeque::new();
        visited.insert(start.clone());
        queue.push_back((start, 0));

        let mut out = Vec::new();
        while let Some((cur, depth)) = queue.pop_front() {
            if depth >= max_depth {
                continue;
            }
            // 1. Traverse drivers in processes / concurrent assignments
            for drv in &self.drivers {
                if drv.target_path == cur {
                    let scope = parent_scope(&cur);
                    for src_name in drv.rhs.iter().chain(drv.cond.iter()) {
                        let next_path = format!("{scope}.{src_name}");
                        if visited.insert(next_path.clone()) {
                            out.push(FaninNode {
                                path: next_path.clone(),
                                depth: depth + 1,
                                seq: drv.seq,
                                file: drv.file.clone(),
                                line: drv.line,
                            });
                            queue.push_back((next_path, depth + 1));
                        }
                    }
                }
            }
            // 2. Traverse port-map connections
            if let Some(peers) = self.connections.get(&cur) {
                for peer in peers {
                    if visited.insert(peer.clone()) {
                        out.push(FaninNode {
                            path: peer.clone(),
                            depth: depth + 1,
                            seq: false,
                            file: String::new(),
                            line: 0,
                        });
                        queue.push_back((peer.clone(), depth + 1));
                    }
                }
            }
        }
        out
    }

    pub fn drivers_for(&self, path: &str) -> Vec<&DriverEdge> {
        let p = path.to_ascii_lowercase();
        self.drivers.iter().filter(|d| d.target_path == p).collect()
    }
}

pub fn parent_scope(path: &str) -> &str {
    match path.rfind('.') {
        Some(idx) if idx > 0 => &path[..idx],
        _ => "",
    }
}

/// Check whether a `Decl::Subprogram` matches an optional VHDL alias signature `[T1, T2 return R]`.
pub fn decl_matches_alias_sig(
    decl: &Decl,
    sig_opt: Option<&forkline_hir::AliasSignatureHir>,
) -> bool {
    let Some(asig) = sig_opt else {
        return true;
    };
    let Decl::Subprogram { params, ret, .. } = decl else {
        return false;
    };
    if ret.is_some() != asig.ret.is_some() {
        return false;
    }
    let flat_marks: Vec<Option<Symbol>> = params
        .iter()
        .flat_map(|p| {
            let tm = p.subtype.type_mark.last().copied();
            std::iter::repeat_n(tm, p.names.len())
        })
        .collect();
    if flat_marks.len() != asig.params.len() {
        return false;
    }
    for (have_opt, want_tm) in flat_marks.iter().zip(&asig.params) {
        if let (Some(have), Some(want)) = (*have_opt, want_tm.last().copied())
            && have != want
        {
            return false;
        }
    }
    if let (Some(have_ret), Some(want_ret)) = (ret, &asig.ret)
        && let (Some(&hr), Some(&wr)) = (have_ret.last(), want_ret.last())
        && hr != wr
    {
        return false;
    }
    true
}

/// Returns `true` when every scalar leaf of `lay` is `ValueLayout::Logic9` (`std_logic` / `std_ulogic`),
/// including 1D/multi-D arrays and records of `std_logic` / `std_logic_vector`.
pub fn layout_all_logic9(lay: &ValueLayout) -> bool {
    match lay {
        ValueLayout::Logic9 => true,
        ValueLayout::Array { elem, .. } => layout_all_logic9(elem),
        ValueLayout::Record { fields } => {
            !fields.is_empty() && fields.iter().all(|(_, _, fl)| layout_all_logic9(fl))
        }
        _ => false,
    }
}

/// Optional helper symbol wrapper for external callers.
pub type ElabSymbol = Symbol;


/// Split an external pathname on `.` that are not inside parentheses.
fn split_ext_pathname(path: &str) -> Vec<String> {
    let mut segs = Vec::new();
    let mut cur = String::new();
    let mut depth = 0i32;
    for c in path.chars() {
        match c {
            '(' => {
                depth += 1;
                cur.push(c);
            }
            ')' => {
                depth = depth.saturating_sub(1);
                cur.push(c);
            }
            '.' if depth == 0 => {
                segs.push(std::mem::take(&mut cur));
            }
            _ => cur.push(c),
        }
    }
    segs.push(cur);
    segs
}
