//! Safety-grade Copy-on-Write Fault Injection Engine v2 (M12).
//!
//! Supports:
//! - Fault models: `SEU` (single-bit flip), `MBU` (adjacent multi-bit upset),
//!   `SET` (timed transient glitch with automatic release), `StuckAt0`, `StuckAt1`.
//! - Target layouts: `std_logic`, `std_logic_vector`/`unsigned`/`signed`, and `Enum` FSM state registers.
//! - Structural Cone-of-Influence (COI) pruning using `ElaboratedDesign` driver & port graphs.
//! - Causal fault clustering grouping undetected/masked faults by `(signal, model)`.
//! - Deterministic cross-thread results (`-j 1 == -j N`) and qualification-grade
//!   JSON manifest (with FIPS 180-4 SHA-256 source hashes), CSV, and self-contained HTML reports.

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::fmt::Write as _;
use std::sync::atomic::{AtomicUsize, Ordering};

use forkline_base::{Json, SourceDb, sha256_hex};
use forkline_elab::{
    ElabProcKind, ElabSensitivity, ElaboratedDesign, LogicVecKind, SigId, ValueLayout, VhdlTypeNode,
};
use forkline_hir::{Dir, Expr, ExprId, PortMode, SeqStmt};

use crate::kernel::{FaultLeafKind, SimPlan, Simulator};
use crate::platform::Instant;
use crate::state::SimState;

#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
#[derive(Default)]
pub enum FaultModel {
    /// Single-Event Upset: single-bit transient deposit flip.
    #[default]
    Seu,
    /// Multi-Bit Upset: flips `width` adjacent bits (`bit .. bit + width`).
    Mbu { width: usize },
    /// Single-Event Transient: forces flipped bit for `duration_ns` then releases.
    Set { duration_ns: u64 },
    /// Permanent Stuck-At-0 force on the target bit.
    StuckAt0,
    /// Permanent Stuck-At-1 force on the target bit.
    StuckAt1,
}


impl FaultModel {
    pub fn as_str(self) -> String {
        match self {
            FaultModel::Seu => "seu".to_owned(),
            FaultModel::Mbu { width } => format!("mbu{width}"),
            FaultModel::Set { duration_ns } => format!("set:{duration_ns}ns"),
            FaultModel::StuckAt0 => "sa0".to_owned(),
            FaultModel::StuckAt1 => "sa1".to_owned(),
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        let low = raw.trim().to_ascii_lowercase();
        match low.as_str() {
            "seu" | "flip" => Ok(FaultModel::Seu),
            "sa0" | "stuck0" | "stuck-at-0" => Ok(FaultModel::StuckAt0),
            "sa1" | "stuck1" | "stuck-at-1" => Ok(FaultModel::StuckAt1),
            "mbu" => Ok(FaultModel::Mbu { width: 2 }),
            "set" => Ok(FaultModel::Set { duration_ns: 2 }),
            other => {
                if let Some(rest) = other.strip_prefix("mbu") {
                    let w = rest
                        .trim_start_matches(':')
                        .parse::<usize>()
                        .map_err(|_| format!("invalid MBU width in `{raw}`"))?;
                    Ok(FaultModel::Mbu { width: w.max(2) })
                } else if let Some(rest) = other.strip_prefix("set:") {
                    let ns_str = rest.trim_end_matches("ns");
                    let dur = ns_str
                        .parse::<u64>()
                        .map_err(|_| format!("invalid SET duration in `{raw}`"))?;
                    Ok(FaultModel::Set {
                        duration_ns: dur.max(1),
                    })
                } else {
                    Err(format!(
                        "unknown fault model `{raw}` (expected: seu, mbu[N], set:Nns, sa0, sa1)"
                    ))
                }
            }
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum FaultClass {
    Detected,
    Undetected,
    Latent,
    Masked,
    PrunedCoi,
    Skipped,
}

impl FaultClass {
    pub fn as_str(self) -> &'static str {
        match self {
            FaultClass::Detected => "detected",
            FaultClass::Undetected => "undetected",
            FaultClass::Latent => "latent",
            FaultClass::Masked => "masked",
            FaultClass::PrunedCoi => "pruned_coi",
            FaultClass::Skipped => "skipped",
        }
    }

    /// ISO 26262 Part 5 terminology (`residual` instead of `undetected`).
    pub fn iso26262_str(self) -> &'static str {
        match self {
            FaultClass::Detected => "detected",
            FaultClass::Undetected => "residual",
            FaultClass::Latent => "latent",
            FaultClass::Masked => "masked",
            FaultClass::PrunedCoi => "pruned_coi",
            FaultClass::Skipped => "skipped",
        }
    }
}

/// Strategy for discovering target signals inside `FaultConfig::scope`.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub enum FaultTargetMode {
    /// Legacy prefix match (`include_prefix`, e.g., `"r_"`).
    #[default]
    Prefix,
    /// Auto-discover all clocked flip-flop registers (`d.seq && d.clk.is_some()`),
    /// regardless of naming convention (supports GRLIB `r`, `_reg`, `_q`, `_ff`, etc.).
    Registers,
    /// Include all signals inside `scope` (excluding `exclude_substrings`).
    All,
}

impl FaultTargetMode {
    pub fn as_str(self) -> &'static str {
        match self {
            FaultTargetMode::Prefix => "prefix",
            FaultTargetMode::Registers => "registers",
            FaultTargetMode::All => "all",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "prefix" => Ok(FaultTargetMode::Prefix),
            "registers" | "register" | "ff" => Ok(FaultTargetMode::Registers),
            "all" => Ok(FaultTargetMode::All),
            other => Err(format!(
                "invalid target_mode `{other}` (expected: prefix, registers, all)"
            )),
        }
    }
}

#[derive(Clone, Debug)]
pub struct FaultConfig {
    pub scope: String,
    pub include_prefix: String,
    pub exclude_substrings: Vec<String>,
    pub inject_times_ns: Vec<u64>,
    pub stop_ns: u64,
    pub detect_substr: String,
    pub out_substr: String,
    pub force_mode: bool,
    pub early_stop: bool,
    pub threads: usize,
    /// When true, the golden run records causal provenance. Default false so
    /// campaign timings match the no-provenance path.
    pub provenance: bool,
    /// Fault model (`Seu`, `Mbu`, `Set`, `StuckAt0`, `StuckAt1`). When `force_mode` is true and
    /// `model == FaultModel::Seu`, preserves legacy stuck-flip behavior.
    pub model: FaultModel,
    /// When true, prune structurally unobservable sites via COI analysis before simulation.
    pub coi_prune: bool,
    /// When true, include `Enum` FSM registers in addition to logic/vector registers.
    pub include_enums: bool,
    /// When true, include `integer`/`natural`/`positive` scalar registers.
    pub include_integers: bool,
    /// Target discovery mode (`Prefix`, `Registers`, or `All`).
    pub target_mode: FaultTargetMode,
    /// Maximum elements enumerated per composite array dimension (`0` = unlimited, default `16`).
    pub max_array_elems: usize,
    /// Deterministic campaign seed recorded in qualification manifests.
    pub seed: u64,
}

impl Default for FaultConfig {
    fn default() -> Self {
        Self {
            scope: String::new(),
            include_prefix: "r_".to_owned(),
            exclude_substrings: Vec::new(),
            inject_times_ns: vec![100],
            stop_ns: 10_000,
            detect_substr: "FI_ALARM".to_owned(),
            out_substr: "FI_OUT".to_owned(),
            force_mode: false,
            early_stop: true,
            threads: 0,
            provenance: false,
            model: FaultModel::Seu,
            coi_prune: false,
            include_enums: true,
            include_integers: true,
            target_mode: FaultTargetMode::Prefix,
            max_array_elems: 16,
            seed: 1,
        }
    }
}

#[derive(Clone, Debug)]
pub struct FaultRow {
    pub sig_id: SigId,
    /// Full hierarchical leaf path (e.g. `.tb.u_dut.r_data` or `.tb.u_dut.r.pipe(1).data`).
    pub path: String,
    /// Sub-element suffix relative to the root signal (e.g. `""`, `".hdr.valid"`, `"(2)"`).
    pub leaf_suffix: String,
    /// Byte offset of this leaf inside the root signal's flat `SimState` bytes.
    pub leaf_byte_offset: usize,
    /// Concrete leaf type kind for sub-slice injection & replay codegen.
    pub leaf_kind: FaultLeafKind,
    /// Optional vector bounds `(left, dir, right)` for `Logic9Vec` / `BitVec` leaves.
    pub leaf_vec_bounds: Option<(i64, Dir, i64)>,
    pub bit: usize,
    /// Declared VHDL element index for vector leaves (e.g. `0..7` for `7 downto 0`,
    /// or `7..0` for `0 to 7`); `None` for scalar `std_logic`, `bit`, `boolean`, `integer`, or `Enum`.
    pub vhdl_index: Option<i64>,
    pub time_ns: u64,
    pub model: FaultModel,
    pub class: FaultClass,
    pub old_bit: char,
    pub new_bit: char,
    /// Exact enum literal, integer literal, boolean literal, or scalar bit before/after injection.
    pub old_literal: Option<String>,
    pub new_literal: Option<String>,
    /// Timestamp (fs) when detection or termination occurred (for selective causal slicing).
    pub detect_time_fs: Option<u64>,
    pub reason: String,
}

/// Convert a 0-based LSB bit index to a declared VHDL element index given `(left, dir, right)` and `len`.
pub fn vhdl_leaf_bit_index(
    bounds: Option<(i64, Dir, i64)>,
    len: usize,
    bit_lsb: usize,
) -> Option<i64> {
    let (left, dir, right) = bounds?;
    if bit_lsb >= len {
        return None;
    }
    match dir {
        Dir::Downto => Some(right + bit_lsb as i64),
        Dir::To => Some(left + (len - 1 - bit_lsb) as i64),
    }
}

/// Convert a 0-based LSB bit index to the signal's declared VHDL element index.
pub fn vhdl_bit_index(sig: &forkline_elab::SignalInfo, bit_lsb: usize) -> Option<i64> {
    match &sig.layout {
        ValueLayout::Array {
            left,
            right,
            dir,
            elem,
            ..
        } if matches!(**elem, ValueLayout::Logic9)
            || matches!(
                elem.as_ref(),
                ValueLayout::Enum { variants } if crate::value::is_bit_enum(variants)
            ) =>
        {
            vhdl_leaf_bit_index(Some((*left, *dir, *right)), sig.state_bytes, bit_lsb)
        }
        _ => None,
    }
}

/// Format a standard IEEE VHDL-2008 type indication for external-name wrappers,
/// returning `None` for non-standard / architecture-private enum types.
pub fn vhdl_signal_type_expr(sig: &forkline_elab::SignalInfo) -> Option<String> {
    match &sig.layout {
        ValueLayout::Logic9 => Some(if sig.is_resolved {
            "std_logic".to_owned()
        } else {
            "std_ulogic".to_owned()
        }),
        ValueLayout::Array {
            left,
            right,
            dir,
            elem,
            ..
        } if matches!(**elem, ValueLayout::Logic9) => {
            let dir_kw = if *dir == forkline_hir::Dir::To {
                "to"
            } else {
                "downto"
            };
            let base = if sig.is_signed {
                "signed"
            } else if sig.is_unsigned {
                "unsigned"
            } else if sig.is_resolved {
                "std_logic_vector"
            } else {
                "std_ulogic_vector"
            };
            Some(format!("{base}({left} {dir_kw} {right})"))
        }
        ValueLayout::Array {
            left,
            right,
            dir,
            elem,
            ..
        } if matches!(
            elem.as_ref(),
            ValueLayout::Enum { variants } if crate::value::is_bit_enum(variants)
        ) =>
        {
            let dir_kw = if *dir == forkline_hir::Dir::To {
                "to"
            } else {
                "downto"
            };
            Some(format!("bit_vector({left} {dir_kw} {right})"))
        }
        ValueLayout::Enum { variants } => {
            if sig.is_boolean {
                Some("boolean".to_owned())
            } else if crate::value::is_bit_enum(variants) {
                Some("bit".to_owned())
            } else {
                None
            }
        }
        ValueLayout::Scalar { .. } => match sig.scalar_range {
            Some((lo, hi)) if lo > i32::MIN as i64 || hi < i32::MAX as i64 => {
                Some(format!("integer range {lo} to {hi}"))
            }
            _ => Some("integer".to_owned()),
        },
        _ => None,
    }
}

/// Resolve the IEEE 1076-2008 external-name root type indication and optional `(library, package)`
/// import needed to alias `sig_id` from a standalone VHDL-2008 replay wrapper.
///
/// Supports all standard IEEE types (`std_logic`, `std_logic_vector`, `unsigned`, `signed`,
/// `bit`, `bit_vector`, `boolean`, `integer [range lo to hi]`) AND any package-declared custom
/// type (nested `record`, 2D/3D `array`, custom `enum`). Returns `None` only for
/// architecture-private custom types (which replay via Questa `.do`).
pub fn vhdl_root_external_type(
    design: &ElaboratedDesign,
    sig_id: SigId,
) -> Option<(Option<(String, String)>, String)> {
    match design.signal_type_node(sig_id) {
        VhdlTypeNode::Logic { resolved } => Some((
            None,
            if *resolved { "std_logic" } else { "std_ulogic" }.to_owned(),
        )),
        VhdlTypeNode::Bit => Some((None, "bit".to_owned())),
        VhdlTypeNode::Boolean => Some((None, "boolean".to_owned())),
        VhdlTypeNode::Integer { lo, hi } => {
            let expr = if *lo > i32::MIN as i64 || *hi < i32::MAX as i64 {
                format!("integer range {lo} to {hi}")
            } else {
                "integer".to_owned()
            };
            Some((None, expr))
        }
        VhdlTypeNode::LogicVec {
            kind,
            left,
            dir,
            right,
            pkg_origin,
        } => {
            let dir_kw = if *dir == Dir::To { "to" } else { "downto" };
            if let Some((lib, pkg, tname)) = pkg_origin {
                Some((
                    Some((lib.clone(), pkg.clone())),
                    format!("{tname}({left} {dir_kw} {right})"),
                ))
            } else {
                Some((None, format!("{}({left} {dir_kw} {right})", kind.vhdl_name())))
            }
        }
        VhdlTypeNode::Enum {
            pkg_origin: Some((lib, pkg, tname)),
            ..
        }
        | VhdlTypeNode::Array {
            pkg_origin: Some((lib, pkg, tname)),
            ..
        }
        | VhdlTypeNode::Record {
            pkg_origin: Some((lib, pkg, tname)),
            ..
        } => Some((Some((lib.clone(), pkg.clone())), tname.clone())),
        _ => vhdl_signal_type_expr(design.signal(sig_id)).map(|expr| (None, expr)),
    }
}

#[derive(Clone, Debug)]
pub struct FaultCluster {
    pub path: String,
    pub model: String,
    pub class: FaultClass,
    pub count: usize,
    pub bits: Vec<usize>,
    pub min_time_ns: u64,
    pub max_time_ns: u64,
}

#[derive(Clone, Debug)]
pub struct FaultCampaignReport {
    pub total_faults: usize,
    pub detected: usize,
    pub undetected: usize,
    pub masked: usize,
    pub pruned_coi: usize,
    pub skipped: usize,
    pub coverage_pct: f64,
    pub golden_ms: f64,
    pub campaign_ms: f64,
    pub state_bytes: usize,
    pub rows: Vec<FaultRow>,
    pub clusters: Vec<FaultCluster>,
    pub golden_dirty: bool,
    pub golden_errors: usize,
    pub golden_alarms: usize,
}

/// Compute structural observability for every signal relative to `scope`.
///
/// A signal inside `scope` is structurally observable if there exists a directed dependency path
/// (through `design.drivers`, `design.connections`, or process fanout) to:
/// - any signal outside `scope` (testbench / top-level / sibling blocks),
/// - any output/inout port of `scope`, or
/// - any PSL monitor signal or wait-driven observer process.
pub fn compute_structural_coi(design: &ElaboratedDesign, scope: &str) -> Vec<bool> {
    let n = design.signals.len();
    let scope_low = scope.to_ascii_lowercase();
    let mut rev_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut observable = vec![false; n];
    let mut queue = VecDeque::new();

    let mark_obs = |sid: usize, obs: &mut [bool], q: &mut VecDeque<usize>| {
        if sid < obs.len() && !obs[sid] {
            obs[sid] = true;
            q.push_back(sid);
        }
    };

    // 1. Reverse edges from elaborated driver edges (`rhs` + `cond` -> `target`)
    //    Walk `inst.parent` and strip record/array suffixes so `generate` scopes and
    //    record-field expressions resolve cleanly without false COI pruning.
    let resolve_in_scope = |inst_id: forkline_elab::InstId, raw_name: &str| -> Option<SigId> {
        let low = raw_name.to_ascii_lowercase();
        if let Some(&sid) = design.path_to_sig.get(&low) {
            return Some(sid);
        }
        let base_local = low.split(['.', '(']).next().unwrap_or(&low);
        let mut cur = Some(inst_id);
        while let Some(iid) = cur {
            let inst = design.instance(iid);
            let cand = format!("{}.{low}", inst.path);
            if let Some(&sid) = design.path_to_sig.get(&cand) {
                return Some(sid);
            }
            if base_local != low {
                let cand_base = format!("{}.{base_local}", inst.path);
                if let Some(&sid) = design.path_to_sig.get(&cand_base) {
                    return Some(sid);
                }
            }
            cur = inst.parent;
        }
        None
    };

    for drv in &design.drivers {
        let Some(&dst) = design.path_to_sig.get(&drv.target_path) else {
            continue;
        };
        let d_idx = dst.0 as usize;
        for src_name in drv.rhs.iter().chain(drv.cond.iter()) {
            if let Some(src_sid) = resolve_in_scope(drv.inst, src_name) {
                let s_idx = src_sid.0 as usize;
                if s_idx != d_idx {
                    rev_adj[d_idx].push(s_idx);
                }
            }
        }
    }

    // 1b. Exact elaborated-process reverse dataflow edges (handles `for ... generate`
    //     indexed concurrent assignments like `o_q(g) <= r_lane;`, nested record/array
    //     targets, port maps, and per-statement guarded sequential dataflow with resolved `SigId`s).
    let mut add_edge = |dst: SigId, src: SigId| {
        let d_idx = dst.0 as usize;
        let s_idx = src.0 as usize;
        if s_idx != d_idx && !rev_adj[d_idx].contains(&s_idx) {
            rev_adj[d_idx].push(s_idx);
        }
    };
    for proc in &design.processes {
        match &proc.kind {
            ElabProcKind::ConcSigAssign {
                target, waveforms, ..
            } => {
                if let Some(dst) = target_base_sig(design, proc.inst, proc.file_idx, *target) {
                    let mut srcs: Vec<SigId> = Vec::new();
                    collect_target_index_sigs(design, proc.inst, proc.file_idx, *target, &mut srcs);
                    for wf in waveforms {
                        if let Some(c) = wf.cond {
                            collect_expr_read_sigs(design, proc.inst, proc.file_idx, c, &mut srcs);
                        }
                        if let Some(v) = wf.value {
                            collect_expr_read_sigs(design, proc.inst, proc.file_idx, v, &mut srcs);
                        }
                    }
                    for s in srcs {
                        add_edge(dst, s);
                    }
                }
            }
            ElabProcKind::ConcSelectedAssign {
                selector,
                target,
                alts,
            } => {
                if let Some(dst) = target_base_sig(design, proc.inst, proc.file_idx, *target) {
                    let mut srcs: Vec<SigId> = Vec::new();
                    collect_target_index_sigs(design, proc.inst, proc.file_idx, *target, &mut srcs);
                    collect_expr_read_sigs(design, proc.inst, proc.file_idx, *selector, &mut srcs);
                    for alt in alts {
                        if let Some(v) = alt.value {
                            collect_expr_read_sigs(design, proc.inst, proc.file_idx, v, &mut srcs);
                        }
                    }
                    for s in srcs {
                        add_edge(dst, s);
                    }
                }
            }
            ElabProcKind::PortAssign {
                dst_sig,
                src_inst,
                src_file_idx,
                src_expr,
                ..
            } => {
                let mut srcs: Vec<SigId> = Vec::new();
                collect_expr_read_sigs(design, *src_inst, *src_file_idx, *src_expr, &mut srcs);
                for s in srcs {
                    add_edge(*dst_sig, s);
                }
            }
            ElabProcKind::Sequential { body, .. } => {
                let mut var_srcs: Vec<SigId> = Vec::new();
                let mut guards: Vec<SigId> = Vec::new();
                collect_var_assign_read_sigs(
                    design,
                    proc.inst,
                    proc.file_idx,
                    body,
                    &mut guards,
                    &mut var_srcs,
                );
                guards.clear();
                collect_seq_dataflow_edges(
                    design,
                    proc.inst,
                    proc.file_idx,
                    body,
                    &var_srcs,
                    &mut guards,
                    &mut add_edge,
                );
            }
        }
    }

    // 2. Reverse edges from port connections (`net -> connected_nets`)
    for (net_a, peers) in &design.connections {
        let Some(&a_sid) = design.path_to_sig.get(net_a) else {
            continue;
        };
        for net_b in peers {
            let Some(&b_sid) = design.path_to_sig.get(net_b) else {
                continue;
            };
            let a_idx = a_sid.0 as usize;
            let b_idx = b_sid.0 as usize;
            if a_idx != b_idx {
                rev_adj[a_idx].push(b_idx);
                rev_adj[b_idx].push(a_idx);
            }
        }
    }

    // 3. Seed observable sinks:
    //    - Any signal outside `scope`
    //    - Any output/buffer/inout port of `scope` itself
    //    - Any signal with PSL monitors
    //    - Any signal read inside a VHDL `assert`/`report` process within `scope`
    for (idx, sig) in design.signals.iter().enumerate() {
        let in_scope = !scope_low.is_empty() && sig.path.starts_with(&scope_low);
        if !in_scope {
            mark_obs(idx, &mut observable, &mut queue);
            continue;
        }
        if sig.is_port
            && matches!(
                sig.port_mode,
                Some(PortMode::Out | PortMode::Buffer | PortMode::InOut)
            )
            && design.instance(sig.inst).path == scope_low
        {
            mark_obs(idx, &mut observable, &mut queue);
        }
    }
    for psl in &design.psl_asserts {
        // Conservatively mark all signals in instances carrying PSL assertions as observable
        let inst = design.instance(psl.inst);
        for &sid in &inst.signals {
            mark_obs(sid.0 as usize, &mut observable, &mut queue);
        }
    }
    for proc in &design.processes {
        let inst_path = &design.instance(proc.inst).path;
        if !scope_low.is_empty() && !inst_path.starts_with(&scope_low) {
            continue;
        }
        if let ElabProcKind::Sequential { body, .. } = &proc.kind
            && stmts_contain_assert_or_report(body)
        {
            let mut obs_sigs = Vec::new();
            collect_seq_assert_read_sigs(
                design,
                proc.inst,
                proc.file_idx,
                body,
                false,
                &mut obs_sigs,
            );
            if let ElabSensitivity::Signals(ref sens) = proc.sensitivity {
                for &s in sens {
                    if !obs_sigs.contains(&s) {
                        obs_sigs.push(s);
                    }
                }
            }
            for s in obs_sigs {
                mark_obs(s.0 as usize, &mut observable, &mut queue);
            }
        }
    }

    // 4. Reverse BFS to mark every signal with a structural path to an observer
    while let Some(cur) = queue.pop_front() {
        for &pred in &rev_adj[cur] {
            if !observable[pred] {
                observable[pred] = true;
                queue.push_back(pred);
            }
        }
    }
    observable
}

fn stmts_contain_assert_or_report(stmts: &[SeqStmt]) -> bool {
    for st in stmts {
        match st {
            SeqStmt::Assert { .. } | SeqStmt::Report { .. } => return true,
            SeqStmt::If {
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                if stmts_contain_assert_or_report(then_stmts)
                    || elsifs.iter().any(|(_, b)| stmts_contain_assert_or_report(b))
                    || stmts_contain_assert_or_report(else_stmts)
                {
                    return true;
                }
            }
            SeqStmt::Case { alts, .. } => {
                if alts.iter().any(|(_, b)| stmts_contain_assert_or_report(b)) {
                    return true;
                }
            }
            SeqStmt::Loop { body, .. } if stmts_contain_assert_or_report(body) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn collect_expr_read_sigs(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    expr_id: ExprId,
    out: &mut Vec<SigId>,
) {
    let hir = &design.hir_files[file_idx];
    match &hir.expr(expr_id).kind {
        Expr::Name(sym) => {
            if let Some(sid) = design.resolve_signal(inst, *sym)
                && !out.contains(&sid)
            {
                out.push(sid);
            }
        }
        Expr::Selected { prefix, .. } => {
            collect_expr_read_sigs(design, inst, file_idx, *prefix, out);
        }
        Expr::IndexedOrCall { prefix, args } => {
            collect_expr_read_sigs(design, inst, file_idx, *prefix, out);
            for a in args {
                if let Some(act) = a.actual {
                    collect_expr_read_sigs(design, inst, file_idx, act, out);
                }
            }
        }
        Expr::Slice { prefix, range } => {
            collect_expr_read_sigs(design, inst, file_idx, *prefix, out);
            if let forkline_hir::RangeHir::Bounds { lhs, rhs, .. } = range {
                collect_expr_read_sigs(design, inst, file_idx, *lhs, out);
                collect_expr_read_sigs(design, inst, file_idx, *rhs, out);
            }
        }
        Expr::Unary { rhs: expr, .. } | Expr::Paren(expr) | Expr::Qualified { expr, .. } => {
            collect_expr_read_sigs(design, inst, file_idx, *expr, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_read_sigs(design, inst, file_idx, *lhs, out);
            collect_expr_read_sigs(design, inst, file_idx, *rhs, out);
        }
        Expr::Attr { prefix, arg, .. } => {
            collect_expr_read_sigs(design, inst, file_idx, *prefix, out);
            if let Some(a) = arg {
                collect_expr_read_sigs(design, inst, file_idx, *a, out);
            }
        }
        Expr::Aggregate(elems) => {
            for e in elems {
                collect_expr_read_sigs(design, inst, file_idx, e.value, out);
            }
        }
        _ => {}
    }
}

fn target_base_sig(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    mut expr_id: ExprId,
) -> Option<SigId> {
    let hir = &design.hir_files[file_idx];
    loop {
        match &hir.expr(expr_id).kind {
            Expr::Name(sym) => return design.resolve_signal(inst, *sym),
            Expr::Selected { prefix, .. }
            | Expr::IndexedOrCall { prefix, .. }
            | Expr::Slice { prefix, .. }
            | Expr::Paren(prefix) => expr_id = *prefix,
            _ => return None,
        }
    }
}

fn collect_target_index_sigs(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    expr_id: ExprId,
    out: &mut Vec<SigId>,
) {
    let hir = &design.hir_files[file_idx];
    match &hir.expr(expr_id).kind {
        Expr::Selected { prefix, .. } | Expr::Paren(prefix) => {
            collect_target_index_sigs(design, inst, file_idx, *prefix, out);
        }
        Expr::IndexedOrCall { prefix, args } => {
            collect_target_index_sigs(design, inst, file_idx, *prefix, out);
            for a in args {
                if let Some(act) = a.actual {
                    collect_expr_read_sigs(design, inst, file_idx, act, out);
                }
            }
        }
        Expr::Slice { prefix, range } => {
            collect_target_index_sigs(design, inst, file_idx, *prefix, out);
            if let forkline_hir::RangeHir::Bounds { lhs, rhs, .. } = range {
                collect_expr_read_sigs(design, inst, file_idx, *lhs, out);
                collect_expr_read_sigs(design, inst, file_idx, *rhs, out);
            }
        }
        _ => {}
    }
}

fn collect_var_assign_read_sigs(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    stmts: &[SeqStmt],
    guards: &mut Vec<SigId>,
    out: &mut Vec<SigId>,
) {
    for st in stmts {
        match st {
            SeqStmt::VarAssign {
                target,
                value,
                cond_else,
                ..
            } => {
                for &g in guards.iter() {
                    if !out.contains(&g) {
                        out.push(g);
                    }
                }
                collect_target_index_sigs(design, inst, file_idx, *target, out);
                collect_expr_read_sigs(design, inst, file_idx, *value, out);
                for (c, v) in cond_else {
                    collect_expr_read_sigs(design, inst, file_idx, *c, out);
                    collect_expr_read_sigs(design, inst, file_idx, *v, out);
                }
            }
            SeqStmt::If {
                cond,
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                let save = guards.len();
                collect_expr_read_sigs(design, inst, file_idx, *cond, guards);
                collect_var_assign_read_sigs(design, inst, file_idx, then_stmts, guards, out);
                for (ec, eb) in elsifs {
                    collect_expr_read_sigs(design, inst, file_idx, *ec, guards);
                    collect_var_assign_read_sigs(design, inst, file_idx, eb, guards, out);
                }
                collect_var_assign_read_sigs(design, inst, file_idx, else_stmts, guards, out);
                guards.truncate(save);
            }
            SeqStmt::Case { selector, alts, .. } => {
                let save = guards.len();
                collect_expr_read_sigs(design, inst, file_idx, *selector, guards);
                for (_, ab) in alts {
                    collect_var_assign_read_sigs(design, inst, file_idx, ab, guards, out);
                }
                guards.truncate(save);
            }
            SeqStmt::Loop { body, .. } => {
                collect_var_assign_read_sigs(design, inst, file_idx, body, guards, out);
            }
            _ => {}
        }
    }
}

fn collect_seq_dataflow_edges(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    stmts: &[SeqStmt],
    var_srcs: &[SigId],
    guards: &mut Vec<SigId>,
    add_edge: &mut dyn FnMut(SigId, SigId),
) {
    for st in stmts {
        match st {
            SeqStmt::SigAssign {
                target, waveforms, ..
            } => {
                if let Some(dst) = target_base_sig(design, inst, file_idx, *target) {
                    let mut srcs: Vec<SigId> = guards.clone();
                    collect_target_index_sigs(design, inst, file_idx, *target, &mut srcs);
                    for wf in waveforms {
                        if let Some(c) = wf.cond {
                            collect_expr_read_sigs(design, inst, file_idx, c, &mut srcs);
                        }
                        if let Some(v) = wf.value {
                            collect_expr_read_sigs(design, inst, file_idx, v, &mut srcs);
                        }
                    }
                    for &vs in var_srcs {
                        if !srcs.contains(&vs) {
                            srcs.push(vs);
                        }
                    }
                    for s in srcs {
                        add_edge(dst, s);
                    }
                }
            }
            SeqStmt::If {
                cond,
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                let save = guards.len();
                collect_expr_read_sigs(design, inst, file_idx, *cond, guards);
                collect_seq_dataflow_edges(
                    design, inst, file_idx, then_stmts, var_srcs, guards, add_edge,
                );
                for (ec, eb) in elsifs {
                    collect_expr_read_sigs(design, inst, file_idx, *ec, guards);
                    collect_seq_dataflow_edges(
                        design, inst, file_idx, eb, var_srcs, guards, add_edge,
                    );
                }
                collect_seq_dataflow_edges(
                    design, inst, file_idx, else_stmts, var_srcs, guards, add_edge,
                );
                guards.truncate(save);
            }
            SeqStmt::Case { selector, alts, .. } => {
                let save = guards.len();
                collect_expr_read_sigs(design, inst, file_idx, *selector, guards);
                for (_, ab) in alts {
                    collect_seq_dataflow_edges(
                        design, inst, file_idx, ab, var_srcs, guards, add_edge,
                    );
                }
                guards.truncate(save);
            }
            SeqStmt::Loop { body, .. } => {
                collect_seq_dataflow_edges(
                    design, inst, file_idx, body, var_srcs, guards, add_edge,
                );
            }
            _ => {}
        }
    }
}

fn collect_seq_assert_read_sigs(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    stmts: &[SeqStmt],
    in_guarded: bool,
    out: &mut Vec<SigId>,
) {
    for st in stmts {
        match st {
            SeqStmt::Assert { cond, report, .. } => {
                collect_expr_read_sigs(design, inst, file_idx, *cond, out);
                if let Some(r) = report {
                    collect_expr_read_sigs(design, inst, file_idx, *r, out);
                }
            }
            SeqStmt::Report { msg, .. } => {
                collect_expr_read_sigs(design, inst, file_idx, *msg, out);
            }
            SeqStmt::If {
                cond,
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                let has_ar = in_guarded
                    || stmts_contain_assert_or_report(then_stmts)
                    || elsifs.iter().any(|(_, b)| stmts_contain_assert_or_report(b))
                    || stmts_contain_assert_or_report(else_stmts);
                if has_ar {
                    collect_expr_read_sigs(design, inst, file_idx, *cond, out);
                    for (ec, eb) in elsifs {
                        collect_expr_read_sigs(design, inst, file_idx, *ec, out);
                        collect_seq_assert_read_sigs(design, inst, file_idx, eb, true, out);
                    }
                    collect_seq_assert_read_sigs(design, inst, file_idx, then_stmts, true, out);
                    collect_seq_assert_read_sigs(design, inst, file_idx, else_stmts, true, out);
                }
            }
            SeqStmt::Case { selector, alts, .. } => {
                if in_guarded || alts.iter().any(|(_, b)| stmts_contain_assert_or_report(b)) {
                    collect_expr_read_sigs(design, inst, file_idx, *selector, out);
                    for (_, ab) in alts {
                        collect_seq_assert_read_sigs(design, inst, file_idx, ab, true, out);
                    }
                }
            }
            SeqStmt::Loop { body, .. } if in_guarded || stmts_contain_assert_or_report(body) => {
                collect_seq_assert_read_sigs(design, inst, file_idx, body, true, out);
            }
            _ => {}
        }
    }
}

fn build_fault_clusters(rows: &[FaultRow]) -> Vec<FaultCluster> {
    type ClusterAccum = (usize, HashSet<usize>, u64, u64);
    let mut map: BTreeMap<(String, String, FaultClass), ClusterAccum> = BTreeMap::new();
    for r in rows {
        if !matches!(
            r.class,
            FaultClass::Undetected | FaultClass::Masked | FaultClass::PrunedCoi
        ) {
            continue;
        }
        let key = (r.path.clone(), r.model.as_str(), r.class);
        let entry = map
            .entry(key)
            .or_insert_with(|| (0, HashSet::new(), r.time_ns, r.time_ns));
        entry.0 += 1;
        entry.1.insert(r.bit);
        entry.2 = entry.2.min(r.time_ns);
        entry.3 = entry.3.max(r.time_ns);
    }
    map.into_iter()
        .map(|((path, model, class), (count, bits_set, min_t, max_t))| {
            let mut bits: Vec<usize> = bits_set.into_iter().collect();
            bits.sort_unstable();
            FaultCluster {
                path,
                model,
                class,
                count,
                bits,
                min_time_ns: min_t,
                max_time_ns: max_t,
            }
        })
        .collect()
}

/// Run an in-memory Copy-on-Write timeline-forking fault campaign (v2)!
pub fn run_cow_fault_campaign(
    design: &ElaboratedDesign,
    cfg: &FaultConfig,
) -> FaultCampaignReport {
    let plan = SimPlan::build(design);
    run_cow_fault_campaign_with_plan(design, plan, cfg)
}

#[derive(Clone, Debug)]
struct FaultLeafSite {
    sig_id: SigId,
    path: String,
    leaf_suffix: String,
    byte_offset: usize,
    leaf_kind: FaultLeafKind,
    vec_bounds: Option<(i64, Dir, i64)>,
    bit: usize,
}

#[allow(clippy::too_many_arguments)]
fn enumerate_leaf_sites(
    sig_id: SigId,
    root_path: &str,
    node: &VhdlTypeNode,
    suffix: &str,
    byte_offset: usize,
    cfg: &FaultConfig,
    rng: &mut u64,
    out: &mut Vec<FaultLeafSite>,
) {
    let mut push_leaf = |kind: FaultLeafKind, bounds: Option<(i64, Dir, i64)>| {
        let n_bits = kind.flippable_bits();
        let full_path = format!("{root_path}{suffix}");
        for bit in 0..n_bits {
            out.push(FaultLeafSite {
                sig_id,
                path: full_path.clone(),
                leaf_suffix: suffix.to_owned(),
                byte_offset,
                leaf_kind: kind.clone(),
                vec_bounds: bounds,
                bit,
            });
        }
    };

    match node {
        VhdlTypeNode::Logic { .. } => push_leaf(FaultLeafKind::Logic9, None),
        VhdlTypeNode::Bit => push_leaf(FaultLeafKind::Bit, None),
        VhdlTypeNode::Boolean => {
            if cfg.include_enums {
                push_leaf(FaultLeafKind::Boolean, None);
            }
        }
        VhdlTypeNode::Integer { lo, hi } => {
            if cfg.include_integers && *lo < *hi {
                push_leaf(FaultLeafKind::Integer { lo: *lo, hi: *hi }, None);
            }
        }
        VhdlTypeNode::Enum { variants, .. } => {
            if cfg.include_enums && variants.len() >= 2 {
                push_leaf(
                    FaultLeafKind::Enum {
                        variants: variants.clone(),
                    },
                    None,
                );
            }
        }
        VhdlTypeNode::LogicVec {
            kind,
            left,
            dir,
            right,
            ..
        } => {
            let n: i128 = match dir {
                Dir::To => (*right as i128) - (*left as i128) + 1,
                Dir::Downto => (*left as i128) - (*right as i128) + 1,
            };
            if n <= 0 {
                return;
            }
            let len = n as usize;
            let leaf_kind = if *kind == LogicVecKind::BitVector {
                FaultLeafKind::BitVec { len }
            } else {
                FaultLeafKind::Logic9Vec { len }
            };
            push_leaf(leaf_kind, Some((*left, *dir, *right)));
        }
        VhdlTypeNode::Record { fields, .. } => {
            for (fname, foff, fnode) in fields {
                let next_suf = format!("{suffix}.{fname}");
                enumerate_leaf_sites(
                    sig_id,
                    root_path,
                    fnode,
                    &next_suf,
                    byte_offset + *foff,
                    cfg,
                    rng,
                    out,
                );
            }
        }
        VhdlTypeNode::Array {
            left,
            dir,
            right,
            elem_bytes,
            elem,
            ..
        } => {
            let n: i128 = match dir {
                Dir::To => (*right as i128) - (*left as i128) + 1,
                Dir::Downto => (*left as i128) - (*right as i128) + 1,
            };
            if n <= 0 {
                return;
            }
            let len = n as usize;
            let mut elem_positions: Vec<usize> = (0..len).collect();
            if cfg.max_array_elems > 0 && len > cfg.max_array_elems {
                // Deterministic Fisher-Yates sampling of `max_array_elems` elements.
                for i in (1..elem_positions.len()).rev() {
                    *rng ^= *rng << 13;
                    *rng ^= *rng >> 7;
                    *rng ^= *rng << 17;
                    let j = (*rng as usize) % (i + 1);
                    elem_positions.swap(i, j);
                }
                elem_positions.truncate(cfg.max_array_elems);
                elem_positions.sort_unstable();
            }
            for pos in elem_positions {
                let vhdl_idx = match dir {
                    Dir::To => *left + pos as i64,
                    Dir::Downto => *left - pos as i64,
                };
                let next_suf = format!("{suffix}({vhdl_idx})");
                enumerate_leaf_sites(
                    sig_id,
                    root_path,
                    elem,
                    &next_suf,
                    byte_offset + pos * *elem_bytes,
                    cfg,
                    rng,
                    out,
                );
            }
        }
        VhdlTypeNode::Unsupported => {}
    }
}

/// Run a CoW fault campaign reusing a pre-built `Arc<SimPlan>` (avoids rebuilding
/// bytecode/fanout across multi-model certification campaigns).
pub fn run_cow_fault_campaign_with_plan(
    design: &ElaboratedDesign,
    plan: std::sync::Arc<SimPlan>,
    cfg: &FaultConfig,
) -> FaultCampaignReport {
    let t_golden = Instant::now();

    // 1. Collect target signals & recursively expand into concrete leaf (sig, suffix, byte_offset, bit) sites.
    let scope_low = cfg.scope.to_ascii_lowercase();
    let prefix_low = cfg.include_prefix.to_ascii_lowercase();
    let excludes: Vec<String> = cfg
        .exclude_substrings
        .iter()
        .map(|s| s.to_ascii_lowercase())
        .collect();
    let coi_obs = if cfg.coi_prune {
        Some(compute_structural_coi(design, &cfg.scope))
    } else {
        None
    };

    // For `target_mode == Registers`, collect all signals driven by a clocked sequential driver.
    let clocked_sigs: HashSet<SigId> = if cfg.target_mode == FaultTargetMode::Registers {
        design
            .drivers
            .iter()
            .filter(|d| d.seq && d.clk.is_some())
            .filter_map(|d| design.path_to_sig.get(&d.target_path).copied())
            .collect()
    } else {
        HashSet::new()
    };

    let mut sites: Vec<FaultLeafSite> = Vec::new();
    let mut pruned_sites: Vec<FaultLeafSite> = Vec::new();
    let mut sample_rng = if cfg.seed == 0 {
        0x9E37_79B9_7F4A_7C15
    } else {
        cfg.seed ^ 0xA5A5_5A5A_1234_5678
    };

    for sig in &design.signals {
        if !sig.path.starts_with(&scope_low) {
            continue;
        }
        let local = sig.path.rsplit('.').next().unwrap_or("");
        match cfg.target_mode {
            FaultTargetMode::Prefix => {
                if !prefix_low.is_empty() && !local.starts_with(&prefix_low) {
                    continue;
                }
            }
            FaultTargetMode::Registers => {
                if !clocked_sigs.contains(&sig.id) {
                    continue;
                }
            }
            FaultTargetMode::All => {
                if sig.is_port {
                    continue;
                }
            }
        }
        if excludes.iter().any(|ex| sig.path.contains(ex)) {
            continue;
        }
        let is_pruned = coi_obs
            .as_ref()
            .is_some_and(|obs| !obs.get(sig.id.0 as usize).copied().unwrap_or(true));
        let mut sig_leaves = Vec::new();
        enumerate_leaf_sites(
            sig.id,
            &sig.path,
            design.signal_type_node(sig.id),
            "",
            0,
            cfg,
            &mut sample_rng,
            &mut sig_leaves,
        );
        for leaf in sig_leaves {
            if excludes.iter().any(|ex| leaf.path.contains(ex)) {
                continue;
            }
            if is_pruned {
                pruned_sites.push(leaf);
            } else {
                sites.push(leaf);
            }
        }
    }

    // 2. Single golden run capturing CoW checkpoints at each sorted injection time
    let mut sorted_times = cfg.inject_times_ns.clone();
    sorted_times.sort_unstable();
    sorted_times.dedup();

    let mut golden_sim = Simulator::with_plan(design, plan.clone());
    golden_sim.set_quiet(true);
    if cfg.provenance {
        golden_sim.enable_provenance();
    }
    let mut checkpoints: Vec<(u64, SimState)> = Vec::with_capacity(sorted_times.len());
    for &t_ns in &sorted_times {
        golden_sim.run_until(t_ns * 1_000_000);
        checkpoints.push((t_ns, golden_sim.snapshot()));
    }
    let cow_reg_bytes = golden_sim.state.cow_register_bytes();
    golden_sim.run_until(cfg.stop_ns * 1_000_000);
    let golden_errors = golden_sim.state.errors;
    let golden_total_alarms = if cfg.detect_substr.is_empty() {
        0
    } else {
        golden_sim
            .state
            .output_lines
            .iter()
            .filter(|l| l.contains(&cfg.detect_substr))
            .count()
    };
    let golden_post_alarms: Vec<usize> = checkpoints
        .iter()
        .map(|(_, snap)| {
            if cfg.detect_substr.is_empty() {
                0
            } else {
                golden_sim
                    .state
                    .output_lines
                    .get(snap.output_lines.len()..)
                    .unwrap_or(&[])
                    .iter()
                    .filter(|l| l.contains(&cfg.detect_substr))
                    .count()
            }
        })
        .collect();
    let golden_out: Vec<String> = golden_sim
        .state
        .output_lines
        .iter()
        .filter(|l| cfg.out_substr.is_empty() || l.contains(&cfg.out_substr))
        .cloned()
        .collect();
    let golden_ms = t_golden.elapsed().as_secs_f64() * 1000.0;

    // 3. Build work items: (checkpoint_idx, site_idx)
    let mut jobs: Vec<(usize, usize)> = Vec::with_capacity(checkpoints.len() * sites.len());
    for ci in 0..checkpoints.len() {
        for si in 0..sites.len() {
            jobs.push((ci, si));
        }
    }

    // 4. Fan out CoW timeline clones across CPU cores with zero external dependencies
    let t_camp = Instant::now();
    let n_threads = if cfg.threads == 0 {
        crate::platform::available_parallelism_or(4)
    } else {
        cfg.threads
    }
    .min(jobs.len().max(1));

    let mut rows: Vec<FaultRow> =
        Vec::with_capacity(jobs.len() + checkpoints.len() * pruned_sites.len());

    // Emit structurally pruned COI rows directly (zero simulation cost!), capturing real
    // golden bit/literal values at each checkpoint so COI spot-checks replay validly!
    for (t_ns, snap) in &checkpoints {
        let mut probe_sim = (!pruned_sites.is_empty())
            .then(|| Simulator::from_snapshot_with_plan(design, plan.clone(), snap.clone()));
        for site in &pruned_sites {
            let vidx = vhdl_leaf_bit_index(
                site.vec_bounds,
                site.leaf_kind.flippable_bits(),
                site.bit,
            );
            let (class, old_bit, new_bit, old_lit, new_lit, reason) =
                if let Some(ref mut ps) = probe_sim {
                    ps.restore_snapshot_from(snap);
                    match ps.inject_leaf_fault_model(
                        site.sig_id,
                        site.byte_offset,
                        &site.leaf_kind,
                        site.bit,
                        cfg.model,
                    ) {
                        Some((ob, nb, ol, nl)) => (
                            FaultClass::PrunedCoi,
                            ob,
                            nb,
                            ol,
                            nl,
                            "structural COI: no fanout path to any output or observer".to_owned(),
                        ),
                        None => (
                            FaultClass::Skipped,
                            '-',
                            '-',
                            None,
                            None,
                            format!(
                                "bit/state not injectable under model {}",
                                cfg.model.as_str()
                            ),
                        ),
                    }
                } else {
                    (
                        FaultClass::PrunedCoi,
                        '0',
                        '1',
                        Some("0".to_owned()),
                        Some("1".to_owned()),
                        "structural COI: no fanout path to any output or observer".to_owned(),
                    )
                };
            rows.push(FaultRow {
                sig_id: site.sig_id,
                path: site.path.clone(),
                leaf_suffix: site.leaf_suffix.clone(),
                leaf_byte_offset: site.byte_offset,
                leaf_kind: site.leaf_kind.clone(),
                leaf_vec_bounds: site.vec_bounds,
                bit: site.bit,
                vhdl_index: vidx,
                time_ns: *t_ns,
                model: cfg.model,
                class,
                old_bit,
                new_bit,
                old_literal: old_lit,
                new_literal: new_lit,
                detect_time_fs: None,
                reason,
            });
        }
    }

    if !jobs.is_empty() {
        let next_job = AtomicUsize::new(0);
        let jobs_ref = &jobs;
        let sites_ref = &sites;
        let cps = &checkpoints;
        let g_out = &golden_out;
        let g_post_alarms = &golden_post_alarms;
        let stop_needle =
            if cfg.early_stop && !cfg.detect_substr.is_empty() && golden_total_alarms == 0 {
                Some(cfg.detect_substr.clone())
            } else {
                None
            };
        crate::platform::scope(|s| {
            let mut handles = Vec::with_capacity(n_threads);
            for _ in 0..n_threads {
                let thread_plan = plan.clone();
                let next_ref = &next_job;
                let needle_ref = &stop_needle;
                handles.push(s.spawn(move || {
                    let mut local_rows =
                        Vec::with_capacity((jobs_ref.len() / n_threads.max(1)) + 8);
                    let mut worker_sim: Option<Simulator<'_>> = None;
                    const BATCH: usize = 4;
                    loop {
                        let start = next_ref.fetch_add(BATCH, Ordering::Relaxed);
                        if start >= jobs_ref.len() {
                            break;
                        }
                        let end = (start + BATCH).min(jobs_ref.len());
                        for &(ci, si) in &jobs_ref[start..end] {
                            let (t_ns, ref snap) = cps[ci];
                            let site = &sites_ref[si];
                            let branch = match worker_sim.as_mut() {
                                Some(sim) => {
                                    sim.restore_snapshot_from(snap);
                                    sim
                                }
                                None => {
                                    let mut sim = Simulator::from_snapshot_with_plan(
                                        design,
                                        thread_plan.clone(),
                                        snap.clone(),
                                    );
                                    sim.set_quiet(true);
                                    if let Some(needle) = needle_ref {
                                        sim.set_stop_on_output(Some(needle.clone()));
                                    }
                                    worker_sim.insert(sim)
                                }
                            };
                            let vidx = vhdl_leaf_bit_index(
                                site.vec_bounds,
                                site.leaf_kind.flippable_bits(),
                                site.bit,
                            );
                            let eff_model = if cfg.force_mode && cfg.model == FaultModel::Seu {
                                // Legacy stuck-flip override
                                FaultModel::Set {
                                    duration_ns: cfg.stop_ns.saturating_sub(t_ns).max(1),
                                }
                            } else {
                                cfg.model
                            };
                            let inj = branch.inject_leaf_fault_model(
                                site.sig_id,
                                site.byte_offset,
                                &site.leaf_kind,
                                site.bit,
                                eff_model,
                            );
                            let Some((old_bit, new_bit, old_literal, new_literal)) = inj else {
                                local_rows.push(FaultRow {
                                    sig_id: site.sig_id,
                                    path: site.path.clone(),
                                    leaf_suffix: site.leaf_suffix.clone(),
                                    leaf_byte_offset: site.byte_offset,
                                    leaf_kind: site.leaf_kind.clone(),
                                    leaf_vec_bounds: site.vec_bounds,
                                    bit: site.bit,
                                    vhdl_index: vidx,
                                    time_ns: t_ns,
                                    model: cfg.model,
                                    class: FaultClass::Skipped,
                                    old_bit: '?',
                                    new_bit: '?',
                                    old_literal: None,
                                    new_literal: None,
                                    detect_time_fs: None,
                                    reason: "fault site inert or out-of-range at injection time"
                                        .to_owned(),
                                });
                                continue;
                            };
                            branch.run_until(cfg.stop_ns * 1_000_000);
                            let snap_out_len = snap.output_lines.len();
                            let branch_post_alarms = if cfg.detect_substr.is_empty() {
                                0
                            } else {
                                branch
                                    .state
                                    .output_lines
                                    .get(snap_out_len..)
                                    .unwrap_or(&[])
                                    .iter()
                                    .filter(|l| l.contains(&cfg.detect_substr))
                                    .count()
                            };
                            let alarm_hit =
                                branch_post_alarms > g_post_alarms[ci];
                            let b_out: Vec<&String> = branch
                                .state
                                .output_lines
                                .iter()
                                .filter(|l| cfg.out_substr.is_empty() || l.contains(&cfg.out_substr))
                                .collect();
                            let out_same = b_out.len() == g_out.len()
                                && b_out.iter().zip(g_out.iter()).all(|(a, b)| *a == b);
                            let (class, reason, detect_time_fs) = if alarm_hit {
                                (
                                    FaultClass::Detected,
                                    String::new(),
                                    Some(branch.state.now_fs),
                                )
                            } else if !out_same {
                                (
                                    FaultClass::Undetected,
                                    "output diverged without safety alarm".to_owned(),
                                    Some(branch.state.now_fs),
                                )
                            } else if branch.state.errors > golden_errors
                                && branch.state.errors > snap.errors
                            {
                                (
                                    FaultClass::Detected,
                                    "runtime/assertion error triggered".to_owned(),
                                    Some(branch.state.now_fs),
                                )
                            } else {
                                (
                                    FaultClass::Masked,
                                    "outputs identical to golden run".to_owned(),
                                    None,
                                )
                            };
                            local_rows.push(FaultRow {
                                sig_id: site.sig_id,
                                path: site.path.clone(),
                                leaf_suffix: site.leaf_suffix.clone(),
                                leaf_byte_offset: site.byte_offset,
                                leaf_kind: site.leaf_kind.clone(),
                                leaf_vec_bounds: site.vec_bounds,
                                bit: site.bit,
                                vhdl_index: vidx,
                                time_ns: t_ns,
                                model: cfg.model,
                                class,
                                old_bit,
                                new_bit,
                                old_literal,
                                new_literal,
                                detect_time_fs,
                                reason,
                            });
                        }
                    }
                    local_rows
                }));
            }
            let mut first_panic: Option<Box<dyn std::any::Any + Send>> = None;
            for h in handles {
                match h.join() {
                    Ok(local_rows) => rows.extend(local_rows),
                    Err(e) => {
                        if first_panic.is_none() {
                            first_panic = Some(e);
                        }
                    }
                }
            }
            if let Some(p) = first_panic {
                std::panic::resume_unwind(p);
            }
        });
    }

    // Guarantee bit-for-bit deterministic row order across thread counts (`-j 1 == -j N`)
    rows.sort_by(|a, b| {
        a.time_ns
            .cmp(&b.time_ns)
            .then_with(|| a.path.cmp(&b.path))
            .then_with(|| a.bit.cmp(&b.bit))
            .then_with(|| a.model.cmp(&b.model))
    });

    let campaign_ms = t_camp.elapsed().as_secs_f64() * 1000.0;
    let detected = rows
        .iter()
        .filter(|r| r.class == FaultClass::Detected)
        .count();
    let undetected = rows
        .iter()
        .filter(|r| r.class == FaultClass::Undetected)
        .count();
    let masked = rows.iter().filter(|r| r.class == FaultClass::Masked).count();
    let pruned_coi = rows
        .iter()
        .filter(|r| r.class == FaultClass::PrunedCoi)
        .count();
    let skipped = rows
        .iter()
        .filter(|r| r.class == FaultClass::Skipped)
        .count();
    let denom = detected + undetected;
    let coverage_pct = if denom > 0 {
        (detected as f64 / denom as f64) * 100.0
    } else {
        0.0
    };
    let clusters = build_fault_clusters(&rows);

    FaultCampaignReport {
        total_faults: rows.len(),
        detected,
        undetected,
        masked,
        pruned_coi,
        skipped,
        coverage_pct,
        golden_ms,
        campaign_ms,
        state_bytes: cow_reg_bytes,
        rows,
        clusters,
        golden_dirty: golden_errors > 0 || golden_total_alarms > 0,
        golden_errors,
        golden_alarms: golden_total_alarms,
    }
}

impl FaultCampaignReport {
    /// Export deterministic qualification-grade JSON manifest with SHA-256 source hashes.
    pub fn to_manifest_json(
        &self,
        design: &ElaboratedDesign,
        db: Option<&SourceDb>,
        cfg: &FaultConfig,
    ) -> Json {
        let mut sources = Vec::new();
        if let Some(sdb) = db {
            let mut file_hashes: Vec<(String, String)> = sdb
                .files()
                .iter()
                .map(|f| (f.path.display().to_string(), sha256_hex(f.text.as_bytes())))
                .collect();
            file_hashes.sort();
            for (path, hash) in file_hashes {
                sources.push(Json::obj(vec![
                    ("path", Json::from(path)),
                    ("sha256", Json::from(hash)),
                ]));
            }
        }
        let clusters_json: Vec<Json> = self
            .clusters
            .iter()
            .map(|c| {
                Json::obj(vec![
                    ("path", Json::from(c.path.clone())),
                    ("model", Json::from(c.model.clone())),
                    ("class", Json::from(c.class.as_str())),
                    ("count", Json::from(c.count)),
                    (
                        "bits",
                        Json::Array(c.bits.iter().map(|&b| Json::from(b)).collect()),
                    ),
                    ("min_time_ns", Json::UInt(c.min_time_ns)),
                    ("max_time_ns", Json::UInt(c.max_time_ns)),
                ])
            })
            .collect();
        let rows_json: Vec<Json> = self
            .rows
            .iter()
            .map(|r| {
                Json::obj(vec![
                    ("time_ns", Json::UInt(r.time_ns)),
                    ("path", Json::from(r.path.clone())),
                    ("bit", Json::from(r.bit)),
                    ("model", Json::from(r.model.as_str())),
                    ("old", Json::from(r.old_bit.to_string())),
                    ("new", Json::from(r.new_bit.to_string())),
                    ("class", Json::from(r.class.as_str())),
                    ("reason", Json::from(r.reason.clone())),
                ])
            })
            .collect();
        let mut times_sorted = cfg.inject_times_ns.clone();
        times_sorted.sort_unstable();
        times_sorted.dedup();

        Json::obj(vec![
            ("schema", Json::from("forkline-fault-manifest-v2")),
            ("tool_version", Json::from(env!("CARGO_PKG_VERSION"))),
            ("top", Json::from(design.top_name.clone())),
            ("scope", Json::from(cfg.scope.clone())),
            ("model", Json::from(cfg.model.as_str())),
            ("coi_prune", Json::from(cfg.coi_prune)),
            ("seed", Json::UInt(cfg.seed)),
            (
                "inject_times_ns",
                Json::Array(times_sorted.into_iter().map(Json::UInt).collect()),
            ),
            ("stop_ns", Json::UInt(cfg.stop_ns)),
            ("sources", Json::Array(sources)),
            (
                "summary",
                Json::obj(vec![
                    ("total_faults", Json::from(self.total_faults)),
                    ("detected", Json::from(self.detected)),
                    ("undetected", Json::from(self.undetected)),
                    ("masked", Json::from(self.masked)),
                    ("pruned_coi", Json::from(self.pruned_coi)),
                    ("skipped", Json::from(self.skipped)),
                    ("diagnostic_coverage_pct", Json::Float(self.coverage_pct)),
                ]),
            ),
            ("clusters", Json::Array(clusters_json)),
            ("rows", Json::Array(rows_json)),
        ])
    }

    /// Export deterministic RFC 4180 CSV fault table.
    pub fn to_csv(&self) -> String {
        let mut out = String::from("time_ns,path,bit,model,old_bit,new_bit,class,reason\n");
        for r in &self.rows {
            let escaped_reason = r.reason.replace('"', "\"\"");
            let _ = writeln!(
                out,
                "{},\"{}\",{},{},{},{},{},\"{}\"",
                r.time_ns,
                r.path,
                r.bit,
                r.model.as_str(),
                r.old_bit,
                r.new_bit,
                r.class.as_str(),
                escaped_reason
            );
        }
        out
    }

    /// Export self-contained safety-qualification HTML report (zero external assets).
    pub fn to_html(
        &self,
        design: &ElaboratedDesign,
        db: Option<&SourceDb>,
        cfg: &FaultConfig,
    ) -> String {
        let mut s = String::with_capacity(4096);
        let _ = writeln!(
            s,
            "<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\
             <title>Forkline Fault Campaign — {}</title>\
             <style>body{{font-family:system-ui,sans-serif;margin:2rem;color:#111}}\
             .cards{{display:flex;gap:1rem;flex-wrap:wrap;margin:1rem 0}}\
             .card{{border:1px solid #ddd;border-radius:8px;padding:.75rem 1.25rem;min-width:120px}}\
             .val{{font-size:1.5rem;font-weight:700}}table{{border-collapse:collapse;width:100%;margin:1rem 0}}\
             th,td{{border:1px solid #ddd;padding:.4rem .6rem;text-align:left;font-size:.9rem}}\
             th{{background:#f5f5f5}}.detected{{color:#0a7d2c;font-weight:600}}\
             .undetected{{color:#c62828;font-weight:700}}.masked{{color:#616161}}\
             .pruned_coi{{color:#1565c0}}code{{font-size:.85rem}}</style></head><body>",
            html_escape(&design.top_name)
        );
        let _ = writeln!(
            s,
            "<h1>Forkline Safety Fault Campaign Report</h1>\
             <p>Top: <code>{}</code> | Scope: <code>{}</code> | Model: <code>{}</code> | COI Prune: <code>{}</code> | Tool: <code>forkline {}</code></p>",
            html_escape(&design.top_name),
            html_escape(&cfg.scope),
            html_escape(&cfg.model.as_str()),
            cfg.coi_prune,
            env!("CARGO_PKG_VERSION")
        );
        let _ = writeln!(
            s,
            "<div class=\"cards\">\
             <div class=\"card\"><div>Diagnostic Coverage</div><div class=\"val\">{:.2}%</div></div>\
             <div class=\"card\"><div>Total Faults</div><div class=\"val\">{}</div></div>\
             <div class=\"card\"><div>Detected</div><div class=\"val detected\">{}</div></div>\
             <div class=\"card\"><div>Undetected</div><div class=\"val undetected\">{}</div></div>\
             <div class=\"card\"><div>Masked</div><div class=\"val masked\">{}</div></div>\
             <div class=\"card\"><div>COI Pruned</div><div class=\"val pruned_coi\">{}</div></div>\
             </div>",
            self.coverage_pct,
            self.total_faults,
            self.detected,
            self.undetected,
            self.masked,
            self.pruned_coi
        );
        if let Some(sdb) = db {
            s.push_str("<h2>Source Integrity (SHA-256)</h2><table><tr><th>File</th><th>SHA-256</th></tr>");
            let mut files: Vec<(String, String)> = sdb
                .files()
                .iter()
                .map(|f| (f.path.display().to_string(), sha256_hex(f.text.as_bytes())))
                .collect();
            files.sort();
            for (p, h) in files {
                let _ = writeln!(
                    s,
                    "<tr><td><code>{}</code></td><td><code>{}</code></td></tr>",
                    html_escape(&p),
                    h
                );
            }
            s.push_str("</table>");
        }
        if !self.clusters.is_empty() {
            s.push_str("<h2>Causal Fault Clusters (Undetected / Masked / COI Pruned)</h2>\
                <table><tr><th>Signal</th><th>Model</th><th>Class</th><th>Count</th><th>Bits</th><th>Window (ns)</th></tr>");
            for c in &self.clusters {
                let bits_str = c
                    .bits
                    .iter()
                    .map(|b| b.to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(
                    s,
                    "<tr><td><code>{}</code></td><td>{}</td><td class=\"{}\">{}</td><td>{}</td><td>{}</td><td>{}..{}</td></tr>",
                    html_escape(&c.path),
                    html_escape(&c.model),
                    c.class.as_str(),
                    c.class.as_str(),
                    c.count,
                    bits_str,
                    c.min_time_ns,
                    c.max_time_ns
                );
            }
            s.push_str("</table>");
        }
        s.push_str("<h2>Fault Table</h2>\
            <table><tr><th>Time (ns)</th><th>Signal</th><th>Bit</th><th>Model</th><th>Transition</th><th>Class</th><th>Justification</th></tr>");
        for r in &self.rows {
            let _ = writeln!(
                s,
                "<tr><td>{}</td><td><code>{}</code></td><td>{}</td><td>{}</td><td>{}&rarr;{}</td><td class=\"{}\">{}</td><td>{}</td></tr>",
                r.time_ns,
                html_escape(&r.path),
                r.bit,
                html_escape(&r.model.as_str()),
                r.old_bit,
                r.new_bit,
                r.class.as_str(),
                r.class.as_str(),
                html_escape(&r.reason)
            );
        }
        s.push_str("</table></body></html>\n");
        s
    }
}

fn html_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            _ => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fault_v2_models_coi_pruning_clustering_and_cross_thread_determinism() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dut_fi is
  port (
    i_clk   : in  std_logic;
    i_d     : in  std_logic_vector(3 downto 0);
    o_q     : out std_logic_vector(3 downto 0);
    o_alarm : out std_logic
  );
end entity dut_fi;

architecture rtl of dut_fi is
  type t_st is (S_IDLE, S_RUN);
  signal r_data  : std_logic_vector(3 downto 0) := "0000";
  signal r_par   : std_logic := '0';
  signal r_state : t_st := S_IDLE;
  signal r_dead  : std_logic_vector(1 downto 0) := "00"; -- never observed!
begin
  o_q     <= r_data;
  o_alarm <= (r_data(0) xor r_data(1) xor r_data(2) xor r_data(3)) xor r_par;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_data  <= i_d;
      r_par   <= i_d(0) xor i_d(1) xor i_d(2) xor i_d(3);
      r_dead  <= i_d(1 downto 0);
      if r_state = S_IDLE then
        r_state <= S_RUN;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity tb_fi_v2 is
end entity tb_fi_v2;

architecture sim of tb_fi_v2 is
  signal clk   : std_logic := '0';
  signal d     : std_logic_vector(3 downto 0) := "1010";
  signal q     : std_logic_vector(3 downto 0);
  signal alarm : std_logic;
  signal done  : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut_fi port map (i_clk => clk, i_d => d, o_q => q, o_alarm => alarm);
  process
  begin
    wait until rising_edge(clk);
    wait for 2 ns;
    wait until rising_edge(clk);
    wait for 2 ns;
    if alarm = '1' then
      report "FI_ALARM";
    end if;
    report "FI_OUT=" & to_string(q);
    done <= true;
    wait;
  end process;
end architecture sim;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("dut_fi.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors());
        let mut ws = forkline_sema::SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = forkline_elab::elaborate(
            &mut ws,
            &db,
            "tb_fi_v2",
            &forkline_elab::ElabOptions::new(),
        )
        .unwrap();

        // 1. COI pruning must prune `r_dead` (2 bits) and detect parity flips on `r_data` & `r_par`
        let mut cfg = FaultConfig {
            scope: ".tb_fi_v2.u_dut".to_owned(),
            include_prefix: "r_".to_owned(),
            inject_times_ns: vec![16],
            stop_ns: 40,
            detect_substr: "FI_ALARM".to_owned(),
            out_substr: "FI_OUT".to_owned(),
            model: FaultModel::Seu,
            coi_prune: true,
            include_enums: true,
            threads: 1,
            ..FaultConfig::default()
        };
        let rep1 = run_cow_fault_campaign(&design, &cfg);
        assert_eq!(rep1.pruned_coi, 3, "expected r_dead(2b) + r_state(1b) COI pruned, got {rep1:?}");
        assert!(rep1.detected >= 5, "expected r_data(4b)+r_par(1b) detected, got {rep1:?}");

        // 2. Bit-for-bit determinism across `-j 1` vs `-j 4`
        cfg.threads = 4;
        let rep4 = run_cow_fault_campaign(&design, &cfg);
        assert_eq!(
            rep1.to_manifest_json(&design, Some(&db), &cfg).to_string_compact(),
            rep4.to_manifest_json(&design, Some(&db), &cfg).to_string_compact()
        );
        assert_eq!(rep1.to_csv(), rep4.to_csv());
        assert!(rep1.to_html(&design, Some(&db), &cfg).contains("Diagnostic Coverage"));

        // 3. MBU (2-bit adjacent upset cancels single-bit parity!) -> undetected on r_data!
        cfg.model = FaultModel::Mbu { width: 2 };
        let rep_mbu = run_cow_fault_campaign(&design, &cfg);
        assert!(
            rep_mbu.undetected > 0,
            "expected 2-bit MBU to evade 1-bit parity: {rep_mbu:?}"
        );
        assert!(!rep_mbu.clusters.is_empty());

        // 4. SET (timed transient glitch) and StuckAt0/1 run cleanly
        cfg.model = FaultModel::Set { duration_ns: 4 };
        let rep_set = run_cow_fault_campaign(&design, &cfg);
        assert_eq!(rep_set.total_faults, rep1.total_faults);

        cfg.model = FaultModel::StuckAt1;
        let rep_sa1 = run_cow_fault_campaign(&design, &cfg);
        assert!(rep_sa1.detected > 0);
    }
}
