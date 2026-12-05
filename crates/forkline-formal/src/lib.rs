//! Clean-room, zero-dependency SMT-LIB2 (`QF_BV`) bounded reachability & BMC lowering
//! for elaborated VHDL-2008 RTL designs (`ElaboratedDesign`).
//!
//! Lowers registers, ports, FSM enums, combinational equations, clocked next-state
//! transition relations, `--target PATH=VAL` coverage-hole reachability queries, and
//! embedded `-- psl` assertions into standard SMT-LIB2 (`QF_BV`) scripts compatible with
//! `z3`, `bitwuzla`, `cvc5`, and `boolector`.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

use forkline_base::Symbol;
use forkline_elab::{
    ElabProcKind, ElabPslKind, ElabSensitivity, ElaboratedDesign, InstId, SigId, ValueLayout,
};
use forkline_hir::{
    BinaryOp, Choice, CondWaveform, Decl, Dir, Expr, ExprId, FileHir, LoopKind, RangeHir, SeqStmt,
    UnaryOp,
};
use forkline_sema::ConstVal;

pub mod atpg;
pub mod btor2;
pub mod prove;
pub use atpg::{
    AtpgConfig, AtpgFaultResult, AtpgOutcome, AtpgReport, check_fault_miter,
    emit_atpg_vhdl_testbench, run_atpg_campaign,
};
pub use btor2::{Btor2Lowering, lower_to_btor2};
pub use prove::{
    EquivConfig, EquivOutcome, EquivReport, KInductionReport, ProofOutcome, lower_equiv_to_smt2,
    run_equiv_check, run_kinduction_proof,
};

/// Symbolic hardware fault model for formal fault equivalence proving & ATPG.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FormalFaultKind {
    /// Permanent stuck-at-0 on `bit`.
    StuckAt0,
    /// Permanent stuck-at-1 on `bit`.
    StuckAt1,
    /// Single-Event Upset bit-flip at a fixed cycle `cycle`.
    SeuAtCycle(usize),
    /// Symbolic Single-Event Upset: solver may choose any single cycle `0..=cycles` to flip `bit`.
    SeuAnyCycle,
}

impl FormalFaultKind {
    pub fn as_str(&self) -> String {
        match self {
            FormalFaultKind::StuckAt0 => "sa0".to_owned(),
            FormalFaultKind::StuckAt1 => "sa1".to_owned(),
            FormalFaultKind::SeuAtCycle(c) => format!("seu@{c}"),
            FormalFaultKind::SeuAnyCycle => "seu".to_owned(),
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        let low = raw.trim().to_ascii_lowercase();
        match low.as_str() {
            "sa0" | "stuck0" | "stuck-at-0" => Ok(FormalFaultKind::StuckAt0),
            "sa1" | "stuck1" | "stuck-at-1" => Ok(FormalFaultKind::StuckAt1),
            "seu" | "flip" => Ok(FormalFaultKind::SeuAnyCycle),
            other => {
                if let Some(rest) = other.strip_prefix("seu@")
                    && let Ok(c) = rest.parse::<usize>()
                {
                    Ok(FormalFaultKind::SeuAtCycle(c))
                } else {
                    Err(format!(
                        "unknown formal fault model `{raw}` (expected: sa0, sa1, seu, seu@CYCLE)"
                    ))
                }
            }
        }
    }
}

/// Target signal and bit for symbolic fault injection during QF_BV lowering.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FormalFaultSpec {
    pub sig: SigId,
    /// Bit index from LSB (`0` = LSB, `width - 1` = MSB).
    pub bit: usize,
    pub kind: FormalFaultKind,
}

/// Configuration for SMT-LIB2 bounded unrolling & BTOR2 lowering.
#[derive(Clone, Debug)]
pub struct FormalConfig {
    /// Number of clock transitions to unroll (`k = 0..=cycles`).
    pub cycles: usize,
    /// Optional reachability target `(signal_path, value_str)` (e.g. `("r_cnt", "5")` or `("r_state", "ST_DONE")`).
    pub target: Option<(String, String)>,
    /// If true, emit negated `-- psl` BMC assertions (`SAT` = counterexample, `UNSAT` = proved to depth `cycles`).
    pub check_psl: bool,
    /// Emit `(get-model)` after `(check-sat)`.
    pub emit_model: bool,
    /// Optional primary clock signal filter for multi-clock designs (`--clock <SIG>`).
    /// Foreign clock domains are modeled with a free per-cycle clock-enable bit.
    pub clock: Option<String>,
    /// When true (the default), fail loudly with an explicit error whenever any signal layout,
    /// process, statement, or expression cannot be faithfully lowered to QF_BV/BTOR2.
    /// Set to `false` (`--allow-partial`) only when intentionally lowering an incomplete model.
    pub strict: bool,
    /// Omit cycle-0 register initializers so `s_0` is arbitrary (used by k-induction inductive step).
    pub unconstrained_init: bool,
    /// Freeze clocked registers at cycle 0 to concrete `(SigId, u64)` values from a live `SimState` snapshot
    /// (for concolic `sim/fuzz -> formal` teleportation).
    pub init_state_overrides: Vec<(SigId, u64)>,
    /// When true with `check_psl`, emit the k-induction inductive step: assume PSL properties hold at
    /// cycles `0..cycles` (with simple-path constraint) and assert a violation at cycle `cycles`.
    pub psl_inductive_step: bool,
    /// Optional SMT symbol prefix (e.g. `"ref__"` / `"impl__"`) for dual-design equivalence miters.
    pub smt_prefix: String,
    /// Optional symbolic fault injected into the lowered design (used by `forkline atpg` & `fault --formal-prove`).
    pub fault_injection: Option<FormalFaultSpec>,
}

impl Default for FormalConfig {
    fn default() -> Self {
        Self {
            cycles: 10,
            target: None,
            check_psl: false,
            emit_model: true,
            clock: None,
            strict: true,
            unconstrained_init: false,
            init_state_overrides: Vec::new(),
            psl_inductive_step: false,
            smt_prefix: String::new(),
            fault_injection: None,
        }
    }
}

/// Result of lowering a design into SMT-LIB2.
#[derive(Clone, Debug)]
pub struct SmtLowering {
    pub smt2: String,
    pub cycles: usize,
    pub num_signals: usize,
    pub num_state_regs: usize,
    pub num_psl_props: usize,
    pub target_resolved: Option<String>,
    pub warnings: Vec<String>,
}

impl SmtLowering {
    /// Returns `true` iff every signal, process, statement, and property in the design was
    /// lowered without silent omissions or approximations.
    pub fn is_complete(&self) -> bool {
        self.warnings.is_empty()
    }
}

pub(crate) fn push_unique_warning(warnings: &mut Vec<String>, msg: String) {
    if !warnings.iter().any(|w| w == &msg) {
        warnings.push(msg);
    }
}

/// Build an SMT-LIB2 `#b...` bit-vector literal of `width` bits with bit `bit` (0 = LSB) set
/// (when `invert == false`) or cleared (when `invert == true`). Works for arbitrary bit widths.
pub(crate) fn bv_single_bit_mask(width: usize, bit: usize, invert: bool) -> String {
    let mut s = String::with_capacity(width + 2);
    s.push_str("#b");
    let target_pos = width.saturating_sub(1).saturating_sub(bit);
    for pos in 0..width {
        let is_target = pos == target_pos;
        let one = if invert { !is_target } else { is_target };
        s.push(if one { '1' } else { '0' });
    }
    s
}

/// Apply an optional [`FormalFaultSpec`] to an SMT bit-vector RHS expression for signal `sid` at `cycle`.
pub(crate) fn apply_formal_fault(
    fault: Option<&FormalFaultSpec>,
    seu_cyc_var: Option<&str>,
    sid: SigId,
    cycle: usize,
    width: usize,
    rhs: String,
) -> String {
    let Some(f) = fault else {
        return rhs;
    };
    if f.sig != sid || f.bit >= width || width == 0 {
        return rhs;
    }
    match f.kind {
        FormalFaultKind::StuckAt0 => {
            if width == 1 {
                "#b0".to_owned()
            } else {
                let mask = bv_single_bit_mask(width, f.bit, true);
                format!("(bvand {rhs} {mask})")
            }
        }
        FormalFaultKind::StuckAt1 => {
            if width == 1 {
                "#b1".to_owned()
            } else {
                let mask = bv_single_bit_mask(width, f.bit, false);
                format!("(bvor {rhs} {mask})")
            }
        }
        FormalFaultKind::SeuAtCycle(c) => {
            if cycle == c {
                if width == 1 {
                    format!("(bvnot {rhs})")
                } else {
                    let mask = bv_single_bit_mask(width, f.bit, false);
                    format!("(bvxor {rhs} {mask})")
                }
            } else {
                rhs
            }
        }
        FormalFaultKind::SeuAnyCycle => {
            if let Some(sv) = seu_cyc_var {
                let flipped = if width == 1 {
                    format!("(bvnot {rhs})")
                } else {
                    let mask = bv_single_bit_mask(width, f.bit, false);
                    format!("(bvxor {rhs} {mask})")
                };
                format!("(ite (= {sv} (_ bv{cycle} 16)) {flipped} {rhs})")
            } else {
                rhs
            }
        }
    }
}

/// Result of optionally invoking an external SMT solver (`z3` or `bitwuzla`).
#[derive(Clone, Debug)]
pub struct SolveResult {
    pub solver: String,
    pub status: String,
    pub raw_output: String,
}

/// Metadata for a 2D bounded bit-vector array flattened into one `(_ BitVec (depth * elem_w))`.
#[derive(Copy, Clone, Debug)]
pub(crate) struct Array2dBv {
    pub(crate) depth: usize,
    pub(crate) elem_w: usize,
    pub(crate) left: i64,
    pub(crate) dir: Dir,
    pub(crate) right: i64,
    pub(crate) elem_signed: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct SigBv {
    pub(crate) smt_base: String,
    pub(crate) width: usize,
    pub(crate) signed: bool,
    pub(crate) variants: Vec<String>,
    pub(crate) arr2d: Option<Array2dBv>,
}

#[derive(Clone, Debug)]
pub(crate) struct BvExpr {
    pub(crate) term: String,
    pub(crate) width: usize,
    pub(crate) is_bool: bool,
    pub(crate) signed: bool,
}

impl BvExpr {
    fn as_bool(&self) -> String {
        if self.is_bool {
            self.term.clone()
        } else if self.width == 1 {
            format!("(= {} #b1)", self.term)
        } else {
            format!("(not (= {} {}))", self.term, bv_const(0, self.width))
        }
    }

    fn as_bv(&self, target_w: usize) -> String {
        if self.is_bool {
            let one = bv_const(1, target_w);
            let zero = bv_const(0, target_w);
            return format!("(ite {} {one} {zero})", self.term);
        }
        resize_bv(&self.term, self.width, target_w, self.signed)
    }
}

pub(crate) struct DesignBodyInfo {
    pub(crate) sig_bvs: Vec<Option<SigBv>>,
    pub(crate) clocked_sigs: HashSet<SigId>,
    pub(crate) foreign_clk_ens: BTreeMap<(String, usize), String>,
    pub(crate) num_signals: usize,
    pub(crate) num_psl_props: usize,
    pub(crate) target_resolved: Option<String>,
    pub(crate) warnings: Vec<String>,
}

/// Lower `design` into an unrolled `QF_BV` SMT-LIB2 bounded reachability / BMC script.
pub fn lower_to_smt2(design: &ElaboratedDesign, cfg: &FormalConfig) -> Result<SmtLowering, String> {
    let mut out = String::with_capacity(4096);
    writeln!(out, "; Generated by forkline-formal (clean-room QF_BV BMC/reachability/k-induction)").unwrap();
    writeln!(out, "; Top entity: {}, unrolled cycles: {}", design.top_name, cfg.cycles).unwrap();
    writeln!(out, "(set-logic QF_BV)").unwrap();
    if cfg.emit_model {
        writeln!(out, "(set-option :produce-models true)").unwrap();
    }
    writeln!(out).unwrap();

    let body = lower_design_body_into(&mut out, design, cfg)?;

    writeln!(out).unwrap();
    writeln!(out, "(check-sat)").unwrap();
    if cfg.emit_model {
        writeln!(out, "(get-model)").unwrap();
    }

    Ok(SmtLowering {
        smt2: out,
        cycles: cfg.cycles,
        num_signals: body.num_signals,
        num_state_regs: body.clocked_sigs.len(),
        num_psl_props: body.num_psl_props,
        target_resolved: body.target_resolved,
        warnings: body.warnings,
    })
}

pub(crate) fn lower_design_body_into(
    out: &mut String,
    design: &ElaboratedDesign,
    cfg: &FormalConfig,
) -> Result<DesignBodyInfo, String> {
    let mut warnings = Vec::new();
    let mut sig_bvs: Vec<Option<SigBv>> = Vec::with_capacity(design.signals.len());
    let mut num_signals = 0usize;
    for sig in &design.signals {
        let info = sig_layout_to_bv(&sig.layout, sig.is_signed, sig.is_boolean).map(
            |(width, signed, variants, arr2d)| {
                num_signals += 1;
                SigBv {
                    smt_base: format!("{}{}", cfg.smt_prefix, sanitize_smt_ident(&sig.path)),
                    width,
                    signed,
                    variants,
                    arr2d,
                }
            },
        );
        if info.is_none() {
            warnings.push(format!(
                "formal: signal `{}` has unsupported layout {:?} (omitted from QF_BV model)",
                sig.path, sig.layout
            ));
        }
        sig_bvs.push(info);
    }
    if cfg.strict && !warnings.is_empty() {
        return Err(warnings.join("; "));
    }

    // Validate symbolic fault injection up front (M27 1.4).
    if let Some(f) = &cfg.fault_injection {
        let Some(Some(bv)) = sig_bvs.get(f.sig.0 as usize) else {
            return Err(format!(
                "formal fault target signal {:?} is not modeled in QF_BV",
                f.sig
            ));
        };
        if f.bit >= bv.width {
            return Err(format!(
                "formal fault bit {} out of range for signal `{}` (width {})",
                f.bit,
                design.signals[f.sig.0 as usize].path,
                bv.width
            ));
        }
        if let FormalFaultKind::SeuAtCycle(c) = f.kind
            && c > cfg.cycles
        {
            return Err(format!(
                "formal fault `seu@{c}` exceeds unroll depth `--cycles {}`",
                cfg.cycles
            ));
        }
    }

    // Identify which signals are driven by clocked processes (state registers)
    // and which signals have any driver at all.
    let mut clocked_sigs: HashSet<SigId> = HashSet::new();
    let all_driven_sigs = collect_all_driven_sigs(design);
    let clk_filter = cfg.clock.as_ref().map(|c| c.trim().to_ascii_lowercase());
    let mut seen_root_clks: BTreeSet<String> = BTreeSet::new();
    let mut saw_clocked_proc = false;
    let mut matched_clock_filter = false;
    for proc in &design.processes {
        if let ElabProcKind::Sequential { body, .. } = &proc.kind
            && matches!(proc.sensitivity, ElabSensitivity::Signals(_) | ElabSensitivity::All)
        {
            let hir = &design.hir_files[proc.file_idx];
            match extract_clocked_body(design, proc.inst, hir, body) {
                ClockedExtract::Clocked(clk_info) => {
                    saw_clocked_proc = true;
                    if clk_info.edge == ClockEdge::Falling {
                        push_unique_warning(
                            &mut warnings,
                            format!(
                                "formal: falling-edge clocked process `{}` is not modeled in single-phase rising-edge QF_BV",
                                proc.name
                            ),
                        );
                    }
                    let dom_key = canonical_clock_domain_key(design, &clk_info);
                    seen_root_clks.insert(dom_key);
                    if let Some(want) = clk_filter.as_deref()
                        && clock_matches_filter(design, &clk_info, want)
                    {
                        matched_clock_filter = true;
                    }
                    for blk in &clk_info.blocks {
                        if let Some((_, rst_stmts)) = blk.async_reset {
                            collect_assigned_sigs(design, proc.inst, hir, rst_stmts, &mut clocked_sigs);
                        }
                        collect_assigned_sigs(design, proc.inst, hir, blk.sync_stmts, &mut clocked_sigs);
                    }
                }
                ClockedExtract::Unsupported(reason) => {
                    push_unique_warning(
                        &mut warnings,
                        format!("formal: process `{}`: {reason}", proc.name),
                    );
                }
                ClockedExtract::Combinational => {}
            }
        }
    }
    if clk_filter.is_none() && seen_root_clks.len() > 1 {
        let names: Vec<String> = seen_root_clks.iter().cloned().collect();
        push_unique_warning(
            &mut warnings,
            format!(
                "formal: multi-clock design ({}) requires `--clock <SIG>` to model asynchronous clock domains",
                names.join(", ")
            ),
        );
    }
    if let Some(want) = clk_filter.as_deref()
        && saw_clocked_proc
        && !matched_clock_filter
    {
        push_unique_warning(
            &mut warnings,
            format!("formal: `--clock {want}` did not match any clocked process"),
        );
    }
    if cfg.strict && !warnings.is_empty() {
        return Err(warnings.join("; "));
    }

    // 1. Declare state & wire bit-vector variables for every cycle k = 0..=cycles
    for k in 0..=cfg.cycles {
        writeln!(out, "; --- Cycle {k} signal declarations ({}) ---", design.top_name).unwrap();
        for (idx, sbv) in sig_bvs.iter().enumerate() {
            if let Some(bv) = sbv {
                writeln!(
                    out,
                    "(declare-const {}_{k} (_ BitVec {})) ; {}",
                    bv.smt_base, bv.width, design.signals[idx].path
                )
                .unwrap();
            }
        }
    }
    let arena = SmtArena::with_prefix(&cfg.smt_prefix);
    let seu_cyc_var = if matches!(
        cfg.fault_injection.as_ref().map(|f| &f.kind),
        Some(FormalFaultKind::SeuAnyCycle)
    ) {
        let name = format!("{}fault_seu_cyc", cfg.smt_prefix);
        writeln!(out, "(declare-const {name} (_ BitVec 16))").unwrap();
        writeln!(
            out,
            "(assert (bvule {name} (_ bv{} 16)))",
            cfg.cycles
        )
        .unwrap();
        Some(name)
    } else {
        None
    };
    let fault_ref = cfg.fault_injection.as_ref();
    writeln!(out).unwrap();

    // 2. Initial state constraints at k = 0 from explicit signal initializers (or snapshot overrides),
    //    plus all-cycle stability constraints for undriven initialized internal signals.
    let override_map: HashMap<SigId, u64> = cfg.init_state_overrides.iter().copied().collect();
    writeln!(out, "; --- Cycle 0 initializers & undriven constant signals ---").unwrap();
    for (idx, sig) in design.signals.iter().enumerate() {
        let Some(bv) = &sig_bvs[idx] else { continue };
        let sid = SigId(idx as u32);
        let is_top_input = sig.inst == design.top
            && sig.is_port
            && matches!(
                sig.port_mode,
                Some(forkline_hir::PortMode::In | forkline_hir::PortMode::InOut)
            );
        if is_top_input {
            // Top-level input/inout ports must remain free primary inputs at every cycle.
            continue;
        }
        let is_clocked = clocked_sigs.contains(&sid);
        let is_undriven = !all_driven_sigs.contains(&sid);
        if !is_clocked && !is_undriven {
            continue;
        }
        if is_clocked && cfg.unconstrained_init {
            // Unconstrained start state `s_0` for k-induction inductive step.
            // Permanent stuck-at faults still clamp the faulted bit at cycle 0.
            if let Some(f) = fault_ref
                && f.sig == sid
                && f.bit < bv.width
            {
                match f.kind {
                    FormalFaultKind::StuckAt0 => {
                        let mask = bv_single_bit_mask(bv.width, f.bit, true);
                        writeln!(
                            out,
                            "(assert (= (bvand {}_0 {mask}) {}_0)) ; stuck-at-0 s_0 clamp",
                            bv.smt_base, bv.smt_base
                        )
                        .unwrap();
                    }
                    FormalFaultKind::StuckAt1 => {
                        let mask = bv_single_bit_mask(bv.width, f.bit, false);
                        writeln!(
                            out,
                            "(assert (= (bvor {}_0 {mask}) {}_0)) ; stuck-at-1 s_0 clamp",
                            bv.smt_base, bv.smt_base
                        )
                        .unwrap();
                    }
                    FormalFaultKind::SeuAtCycle(_) | FormalFaultKind::SeuAnyCycle => {}
                }
            }
            continue;
        }
        if is_clocked
            && let Some(&ov) = override_map.get(&sid)
            && bv.width <= 64
        {
            // Concolic snapshot override freezes clocked register at cycle 0 to live SimState value!
            let rhs = apply_formal_fault(
                fault_ref,
                seu_cyc_var.as_deref(),
                sid,
                0,
                bv.width,
                bv_const(ov, bv.width),
            );
            writeln!(
                out,
                "(assert (= {}_0 {rhs})) ; snapshot override",
                bv.smt_base,
            )
            .unwrap();
            continue;
        }
        if let Some((fidx, init_e)) = sig.init_expr {
            let hir = &design.hir_files[fidx];
            let max_init_k = if is_undriven { cfg.cycles } else { 0 };
            for k in 0..=max_init_k {
                let ctx = SmtCtx {
                    design,
                    sig_bvs: &sig_bvs,
                    inst: sig.inst,
                    hir,
                    cycle: k,
                    locals: HashMap::new(),
                    local_bounds: HashMap::new(),
                    proc_var_written: HashMap::new(),
                    arena: &arena,
                    call_depth: 0,
                    in_function: false,
                    ret_val: None,
                    ret_guard: None,
                    warnings: &mut warnings,
                };
                if let Some(v) = ctx.lower_expr(init_e, Some(bv.width)) {
                    let rhs = apply_formal_fault(
                        fault_ref,
                        seu_cyc_var.as_deref(),
                        sid,
                        k,
                        bv.width,
                        v.as_bv(bv.width),
                    );
                    arena.flush_into(out);
                    writeln!(out, "(assert (= {}_{k} {rhs}))", bv.smt_base).unwrap();
                } else {
                    arena.flush_into(out);
                    push_unique_warning(
                        ctx.warnings,
                        format!("formal: signal `{}` initializer could not be lowered", sig.path),
                    );
                    break;
                }
            }
        }
    }
    writeln!(out).unwrap();

    // 3. Combinational equations & port links at every cycle k = 0..=cycles
    for k in 0..=cfg.cycles {
        writeln!(out, "; --- Cycle {k} combinational & port equations ---").unwrap();
        for (proc_idx, proc) in design.processes.iter().enumerate() {
            match &proc.kind {
                ElabProcKind::PortAssign {
                    dst_sig,
                    dst_sub: None,
                    src_inst,
                    src_file_idx,
                    src_expr,
                    ..
                } => {
                    let Some(dst_bv) = &sig_bvs[dst_sig.0 as usize] else {
                        continue;
                    };
                    let ctx = SmtCtx {
                        design,
                        sig_bvs: &sig_bvs,
                        inst: *src_inst,
                        hir: &design.hir_files[*src_file_idx],
                        cycle: k,
                        locals: HashMap::new(),
                        local_bounds: HashMap::new(),
                        proc_var_written: HashMap::new(),
                        arena: &arena,
                        call_depth: 0,
                        in_function: false,
                        ret_val: None,
                        ret_guard: None,
                        warnings: &mut warnings,
                    };
                    if let Some(val) = ctx.lower_expr(*src_expr, Some(dst_bv.width)) {
                        let rhs = apply_formal_fault(
                            fault_ref,
                            seu_cyc_var.as_deref(),
                            *dst_sig,
                            k,
                            dst_bv.width,
                            val.as_bv(dst_bv.width),
                        );
                        arena.flush_into(out);
                        writeln!(out, "(assert (= {}_{k} {rhs}))", dst_bv.smt_base).unwrap();
                    } else {
                        arena.flush_into(out);
                        push_unique_warning(
                            ctx.warnings,
                            format!(
                                "formal: port map to `{}` RHS could not be lowered",
                                design.signal(*dst_sig).path
                            ),
                        );
                    }
                }
                ElabProcKind::PortAssign { dst_sig, .. } => {
                    push_unique_warning(
                        &mut warnings,
                        format!(
                            "formal: sub-element port map to `{}` is not modeled in QF_BV",
                            design.signal(*dst_sig).path
                        ),
                    );
                }
                ElabProcKind::ConcSigAssign { target, waveforms } => {
                    let hir = &design.hir_files[proc.file_idx];
                    if let Some(sid) = resolve_target_sig(design, proc.inst, hir, *target) {
                        if let Some(dst_bv) = &sig_bvs[sid.0 as usize] {
                            let ctx = SmtCtx {
                                design,
                                sig_bvs: &sig_bvs,
                                inst: proc.inst,
                                hir,
                                cycle: k,
                                locals: HashMap::new(),
                                local_bounds: HashMap::new(),
                                proc_var_written: HashMap::new(),
                                arena: &arena,
                                call_depth: 0,
                                in_function: false,
                                ret_val: None,
                                ret_guard: None,
                                warnings: &mut warnings,
                            };
                            if let Some(rhs) = ctx.lower_waveforms(waveforms, dst_bv.width) {
                                let rhs = apply_formal_fault(
                                    fault_ref,
                                    seu_cyc_var.as_deref(),
                                    sid,
                                    k,
                                    dst_bv.width,
                                    rhs,
                                );
                                arena.flush_into(out);
                                writeln!(out, "(assert (= {}_{k} {rhs}))", dst_bv.smt_base).unwrap();
                            } else {
                                arena.flush_into(out);
                                push_unique_warning(
                                    ctx.warnings,
                                    format!(
                                        "formal: concurrent assignment to `{}` could not be lowered",
                                        design.signal(sid).path
                                    ),
                                );
                            }
                        }
                    } else {
                        push_unique_warning(
                            &mut warnings,
                            format!(
                                "formal: concurrent assignment target in process #{proc_idx} is not modeled in QF_BV"
                            ),
                        );
                    }
                }
                ElabProcKind::ConcSelectedAssign {
                    selector,
                    target,
                    alts,
                } => {
                    let hir = &design.hir_files[proc.file_idx];
                    if let Some(sid) = resolve_target_sig(design, proc.inst, hir, *target) {
                        if let Some(dst_bv) = &sig_bvs[sid.0 as usize] {
                            let ctx = SmtCtx {
                                design,
                                sig_bvs: &sig_bvs,
                                inst: proc.inst,
                                hir,
                                cycle: k,
                                locals: HashMap::new(),
                                local_bounds: HashMap::new(),
                                proc_var_written: HashMap::new(),
                                arena: &arena,
                                call_depth: 0,
                                in_function: false,
                                ret_val: None,
                                ret_guard: None,
                                warnings: &mut warnings,
                            };
                            if let Some(sel) = ctx.lower_expr(*selector, None) {
                                let sel = arena.intern_bv(sel);
                                let mut acc = bv_const(0, dst_bv.width);
                                let mut alt_ok = true;
                                for alt in alts.iter().rev() {
                                    let Some(ve) = alt.value else {
                                        alt_ok = false;
                                        continue;
                                    };
                                    let Some(v) = ctx.lower_expr(ve, Some(dst_bv.width)) else {
                                        alt_ok = false;
                                        continue;
                                    };
                                    let vbv = arena.intern_term(v.as_bv(dst_bv.width), dst_bv.width, false);
                                    if alt.choices.iter().any(|c| matches!(c, Choice::Others)) {
                                        acc = vbv;
                                    } else if let Some(cond) =
                                        ctx.lower_choices_cond(&sel, &alt.choices)
                                    {
                                        let cond = arena.intern_term(cond, 1, true);
                                        acc = arena.intern_term(format!("(ite {cond} {vbv} {acc})"), dst_bv.width, false);
                                    } else {
                                        alt_ok = false;
                                    }
                                }
                                arena.flush_into(out);
                                if !alt_ok {
                                    push_unique_warning(
                                        ctx.warnings,
                                        format!(
                                            "formal: selected assignment to `{}` has unmodeled alternative",
                                            design.signal(sid).path
                                        ),
                                    );
                                }
                                let acc = apply_formal_fault(
                                    fault_ref,
                                    seu_cyc_var.as_deref(),
                                    sid,
                                    k,
                                    dst_bv.width,
                                    acc,
                                );
                                writeln!(out, "(assert (= {}_{k} {acc}))", dst_bv.smt_base).unwrap();
                            } else {
                                arena.flush_into(out);
                                push_unique_warning(
                                    ctx.warnings,
                                    format!(
                                        "formal: selected assignment selector for `{}` could not be lowered",
                                        design.signal(sid).path
                                    ),
                                );
                            }
                        }
                    } else {
                        push_unique_warning(
                            &mut warnings,
                            format!(
                                "formal: selected assignment target in process #{proc_idx} is not modeled in QF_BV"
                            ),
                        );
                    }
                }
                ElabProcKind::Sequential { decls, body } => {
                    if !matches!(proc.sensitivity, ElabSensitivity::Signals(_) | ElabSensitivity::All) {
                        push_unique_warning(
                            &mut warnings,
                            format!(
                                "formal: wait-driven process `{}` is not modeled in RTL QF_BV",
                                proc.name
                            ),
                        );
                        continue;
                    }
                    let hir = &design.hir_files[proc.file_idx];
                    if !matches!(
                        extract_clocked_body(design, proc.inst, hir, body),
                        ClockedExtract::Combinational
                    ) {
                        continue; // handled in clocked transition section or warned as unsupported
                    }
                    let mut ctx = SmtCtx {
                        design,
                        sig_bvs: &sig_bvs,
                        inst: proc.inst,
                        hir,
                        cycle: k,
                        locals: HashMap::new(),
                        local_bounds: HashMap::new(),
                        proc_var_written: HashMap::new(),
                        arena: &arena,
                        call_depth: 0,
                        in_function: false,
                        ret_val: None,
                        ret_guard: None,
                        warnings: &mut warnings,
                    };
                    ctx.seed_proc_decls(decls);
                    let mut next_map: BTreeMap<u32, String> = BTreeMap::new();
                    ctx.sym_exec_stmts(body, None, &mut next_map);
                    arena.flush_into(out);
                    for (sid_raw, term) in next_map {
                        if let Some(bv) = &sig_bvs[sid_raw as usize] {
                            let term = apply_formal_fault(
                                fault_ref,
                                seu_cyc_var.as_deref(),
                                SigId(sid_raw),
                                k,
                                bv.width,
                                term,
                            );
                            writeln!(out, "(assert (= {}_{k} {term}))", bv.smt_base).unwrap();
                        }
                    }
                }
            }
        }
    }
    writeln!(out).unwrap();

    // 4. Clocked next-state transitions for k = 0..cycles -> k+1
    let mut foreign_clk_ens: BTreeMap<(String, usize), String> = BTreeMap::new();
    for k in 0..cfg.cycles {
        let kn = k + 1;
        writeln!(out, "; --- Transition k={k} -> k={kn} ---").unwrap();
        for (proc_idx, proc) in design.processes.iter().enumerate() {
            let ElabProcKind::Sequential { decls, body } = &proc.kind else {
                continue;
            };
            if !matches!(proc.sensitivity, ElabSensitivity::Signals(_) | ElabSensitivity::All) {
                continue;
            }
            let hir = &design.hir_files[proc.file_idx];
            let ClockedExtract::Clocked(clk_info) =
                extract_clocked_body(design, proc.inst, hir, body)
            else {
                continue;
            };
            // Multi-clock modeling: if `--clock <SIG>` is set and this process belongs to a
            // different clock domain, gate its synchronous update with a shared per-domain enable.
            let foreign_clk_en = clk_filter.as_ref().and_then(|want| {
                if clock_matches_filter(design, &clk_info, want) {
                    None
                } else {
                    let dom_key = canonical_clock_domain_key(design, &clk_info);
                    let key = if dom_key.is_empty() {
                        format!("p{proc_idx}")
                    } else {
                        dom_key
                    };
                    let en_name = foreign_clk_ens
                        .entry((key.clone(), k))
                        .or_insert_with(|| {
                            let name = format!(
                                "{}clk_en_{}_{k}",
                                cfg.smt_prefix,
                                sanitize_smt_ident(&key)
                            );
                            writeln!(out, "(declare-const {name} Bool)").unwrap();
                            name
                        })
                        .clone();
                    Some(en_name)
                }
            });
            let mut ctx = SmtCtx {
                design,
                sig_bvs: &sig_bvs,
                inst: proc.inst,
                hir,
                cycle: k,
                locals: HashMap::new(),
                local_bounds: HashMap::new(),
                proc_var_written: HashMap::new(),
                arena: &arena,
                call_depth: 0,
                in_function: false,
                ret_val: None,
                ret_guard: None,
                warnings: &mut warnings,
            };
            ctx.seed_proc_decls(decls);
            // Pre-populate every driven register with its hold value (`reg__k`)
            let mut driven = HashSet::new();
            for blk in &clk_info.blocks {
                if let Some((_, rst_stmts)) = blk.async_reset {
                    collect_assigned_sigs(design, proc.inst, hir, rst_stmts, &mut driven);
                }
                collect_assigned_sigs(design, proc.inst, hir, blk.sync_stmts, &mut driven);
            }
            let mut driven_sorted: Vec<SigId> = driven.into_iter().collect();
            driven_sorted.sort_by_key(|s| s.0);
            let mut next_map: BTreeMap<u32, String> = BTreeMap::new();
            for &sid in &driven_sorted {
                if let Some(bv) = &sig_bvs[sid.0 as usize] {
                    next_map.insert(sid.0, format!("{}_{k}", bv.smt_base));
                }
            }
            // Execute all same-edge clocked blocks in order (M27 1.1).
            let mut has_async_rst = false;
            for blk in &clk_info.blocks {
                if let Some((rst_cond, rst_stmts)) = blk.async_reset {
                    has_async_rst = true;
                    let mut rst_map = next_map.clone();
                    let saved_locals = ctx.locals.clone();
                    let saved_written = ctx.proc_var_written.clone();
                    ctx.sym_exec_stmts(rst_stmts, None, &mut rst_map);
                    ctx.locals = saved_locals;
                    ctx.proc_var_written = saved_written;
                    let mut clk_map = next_map.clone();
                    ctx.sym_exec_stmts(blk.sync_stmts, None, &mut clk_map);
                    if let Some(rc) = ctx.lower_expr(rst_cond, None) {
                        let rb = arena.intern_term(rc.as_bool(), 1, true);
                        for &sid in &driven_sorted {
                            if let Some(bv) = &sig_bvs[sid.0 as usize] {
                                let hold = next_map
                                    .get(&sid.0)
                                    .cloned()
                                    .unwrap_or_else(|| format!("{}_{k}", bv.smt_base));
                                let rt = rst_map.get(&sid.0).cloned().unwrap_or_else(|| hold.clone());
                                let raw_ct =
                                    clk_map.get(&sid.0).cloned().unwrap_or_else(|| hold.clone());
                                let ct = match &foreign_clk_en {
                                    Some(en) => format!("(ite {en} {raw_ct} {hold})"),
                                    None => raw_ct,
                                };
                                next_map.insert(sid.0, format!("(ite {rb} {rt} {ct})"));
                            }
                        }
                    } else {
                        push_unique_warning(
                            ctx.warnings,
                            format!(
                                "formal: async reset condition in process `{}` could not be lowered",
                                proc.name
                            ),
                        );
                    }
                } else {
                    ctx.sym_exec_stmts(blk.sync_stmts, None, &mut next_map);
                }
            }
            arena.flush_into(out);
            for (sid_raw, term) in next_map {
                if let Some(bv) = &sig_bvs[sid_raw as usize] {
                    let rhs = if has_async_rst {
                        term
                    } else {
                        match &foreign_clk_en {
                            Some(en) => format!("(ite {en} {term} {}_{k})", bv.smt_base),
                            None => term,
                        }
                    };
                    let rhs = apply_formal_fault(
                        fault_ref,
                        seu_cyc_var.as_deref(),
                        SigId(sid_raw),
                        kn,
                        bv.width,
                        rhs,
                    );
                    writeln!(out, "(assert (= {}_{kn} {rhs}))", bv.smt_base).unwrap();
                }
            }
        }
    }
    writeln!(out).unwrap();

    // 5. Reachability target (`--target PATH=VAL`)
    let mut target_resolved = None;
    if let Some((ref sig_pat, ref val_str)) = cfg.target {
        let sid = resolve_sig_path(design, sig_pat)
            .ok_or_else(|| format!("target signal `{sig_pat}` not found in design"))?;
        let bv = sig_bvs[sid.0 as usize]
            .as_ref()
            .ok_or_else(|| format!("target signal `{}` has unsupported layout", design.signal(sid).path))?;
        let val_bv = parse_target_value(val_str, bv)?;
        let mut disj = Vec::with_capacity(cfg.cycles + 1);
        for k in 0..=cfg.cycles {
            disj.push(format!("(= {}_{k} {val_bv})", bv.smt_base));
        }
        writeln!(
            out,
            "; --- Reachability goal: {} == {} within {} cycles ---",
            design.signal(sid).path, val_str, cfg.cycles
        )
        .unwrap();
        writeln!(out, "(assert (or {}))", disj.join(" ")).unwrap();
        target_resolved = Some(design.signal(sid).path.clone());
    }

    // 6. Optional `-- psl` BMC or k-induction inductive-step property query
    let mut num_psl_props = 0usize;
    if cfg.check_psl && !design.psl_asserts.is_empty() {
        let mut violations = Vec::new();
        let mut step_assumptions = Vec::new();
        let mut step_violations = Vec::new();
        for psl in &design.psl_asserts {
            if !matches!(psl.kind, ElabPslKind::Cover { .. }) {
                if !psl.rising {
                    push_unique_warning(
                        &mut warnings,
                        format!(
                            "formal: falling-edge PSL property `{}` is not modeled in rising-edge QF_BV",
                            psl.label
                        ),
                    );
                }
                if let Some(want) = clk_filter.as_deref() {
                    let root = resolve_root_clock_sig(design, psl.clk_sig);
                    let path = design.signals[root.0 as usize].path.to_ascii_lowercase();
                    let leaf = path.rsplit('.').next().unwrap_or(&path);
                    if leaf != want && !path.ends_with(&format!(".{want}")) && path != want {
                        push_unique_warning(
                            &mut warnings,
                            format!(
                                "formal: PSL property `{}` is clocked by `{}` (does not match `--clock {want}`)",
                                psl.label, design.signals[root.0 as usize].path
                            ),
                        );
                    }
                }
            }
            let hir = &design.hir_files[psl.file_idx];
            match &psl.kind {
                ElabPslKind::Always {
                    antecedent,
                    consequent,
                    next_cycle,
                } => {
                    num_psl_props += 1;
                    if *next_cycle && cfg.cycles == 0 {
                        push_unique_warning(
                            &mut warnings,
                            format!(
                                "formal: next-cycle PSL property `{}` requires `--cycles >= 1`",
                                psl.label
                            ),
                        );
                        continue;
                    }
                    let max_k = if *next_cycle {
                        cfg.cycles - 1
                    } else {
                        cfg.cycles
                    };
                    for k in 0..=max_k {
                        let c_opt = {
                            let ctx_c = SmtCtx {
                                design,
                                sig_bvs: &sig_bvs,
                                inst: psl.inst,
                                hir,
                                cycle: if *next_cycle { k + 1 } else { k },
                                locals: HashMap::new(),
                                local_bounds: HashMap::new(),
                                proc_var_written: HashMap::new(),
                                arena: &arena,
                                call_depth: 0,
                                in_function: false,
                                ret_val: None,
                                ret_guard: None,
                                warnings: &mut warnings,
                            };
                            ctx_c.lower_expr(*consequent, None)
                        };
                        if let Some(c_term) = c_opt {
                            let c_bool = c_term.as_bool();
                            let not_c = format!("(not {c_bool})");
                            let (hold, viol) = if let Some(ae) = antecedent {
                                let a_opt = {
                                    let ctx_k = SmtCtx {
                                        design,
                                        sig_bvs: &sig_bvs,
                                        inst: psl.inst,
                                        hir,
                                        cycle: k,
                                        locals: HashMap::new(),
                                        local_bounds: HashMap::new(),
                                        proc_var_written: HashMap::new(),
                                        arena: &arena,
                                        call_depth: 0,
                                        in_function: false,
                                        ret_val: None,
                                        ret_guard: None,
                                        warnings: &mut warnings,
                                    };
                                    ctx_k.lower_expr(*ae, None)
                                };
                                if let Some(a_term) = a_opt {
                                    let a_bool = a_term.as_bool();
                                    (format!("(=> {a_bool} {c_bool})"), format!("(and {a_bool} {not_c})"))
                                } else {
                                    push_unique_warning(
                                        &mut warnings,
                                        format!(
                                            "formal: PSL property `{}` antecedent could not be lowered",
                                            psl.label
                                        ),
                                    );
                                    continue;
                                }
                            } else {
                                (c_bool, not_c)
                            };
                            if cfg.psl_inductive_step {
                                if k < max_k {
                                    step_assumptions.push(hold);
                                } else {
                                    step_violations.push(viol);
                                }
                            } else {
                                violations.push(viol);
                            }
                        } else {
                            push_unique_warning(
                                &mut warnings,
                                format!(
                                    "formal: PSL property `{}` consequent could not be lowered",
                                    psl.label
                                ),
                            );
                        }
                    }
                }
                ElabPslKind::Never { expr } => {
                    num_psl_props += 1;
                    for k in 0..=cfg.cycles {
                        let ctx_k = SmtCtx {
                            design,
                            sig_bvs: &sig_bvs,
                            inst: psl.inst,
                            hir,
                            cycle: k,
                            locals: HashMap::new(),
                            local_bounds: HashMap::new(),
                            proc_var_written: HashMap::new(),
                            arena: &arena,
                            call_depth: 0,
                            in_function: false,
                            ret_val: None,
                            ret_guard: None,
                            warnings: &mut warnings,
                        };
                        if let Some(e_term) = ctx_k.lower_expr(*expr, None) {
                            let e_bool = e_term.as_bool();
                            if cfg.psl_inductive_step {
                                if k < cfg.cycles {
                                    step_assumptions.push(format!("(not {e_bool})"));
                                } else {
                                    step_violations.push(e_bool);
                                }
                            } else {
                                violations.push(e_bool);
                            }
                        } else {
                            push_unique_warning(
                                ctx_k.warnings,
                                format!(
                                    "formal: PSL never property `{}` expression could not be lowered",
                                    psl.label
                                ),
                            );
                        }
                    }
                }
                ElabPslKind::Cover { .. } => {}
            }
        }
        if cfg.psl_inductive_step {
            arena.flush_into(out);
            writeln!(out, "; --- PSL k-induction inductive step (UNSAT = PROVED FOR ALL TIME) ---").unwrap();
            for h in &step_assumptions {
                writeln!(out, "(assert {h})").unwrap();
            }
            // Simple-path constraint over clocked registers for k >= 2 (ensures completeness on finite-state RTL).
            if cfg.cycles >= 2 && !clocked_sigs.is_empty() {
                let mut reg_list: Vec<SigId> = clocked_sigs.iter().copied().collect();
                reg_list.sort_by_key(|s| s.0);
                writeln!(out, "; --- Simple-path constraint (states 0..{} pairwise distinct) ---", cfg.cycles).unwrap();
                for i in 0..cfg.cycles {
                    for j in (i + 1)..cfg.cycles {
                        let diffs: Vec<String> = reg_list
                            .iter()
                            .filter_map(|sid| sig_bvs[sid.0 as usize].as_ref())
                            .map(|bv| format!("(not (= {}_{i} {}_{j}))", bv.smt_base, bv.smt_base))
                            .collect();
                        if !diffs.is_empty() {
                            writeln!(out, "(assert (or {}))", diffs.join(" ")).unwrap();
                        }
                    }
                }
            }
            if !step_violations.is_empty() {
                writeln!(out, "(assert (or {}))", step_violations.join("\n            ")).unwrap();
            }
        } else if !violations.is_empty() {
            arena.flush_into(out);
            writeln!(out, "; --- PSL BMC falsification query (SAT = counterexample, UNSAT = proved) ---").unwrap();
            writeln!(out, "(assert (or {}))", violations.join("\n            ")).unwrap();
        }
    }

    if cfg.strict && !warnings.is_empty() {
        return Err(warnings.join("; "));
    }

    Ok(DesignBodyInfo {
        sig_bvs,
        clocked_sigs,
        foreign_clk_ens,
        num_signals,
        num_psl_props,
        target_resolved,
        warnings,
    })
}

/// Strict allowlist of SMT-LIB2 solver executable names accepted by [`solve_smt2`].
pub const ALLOWED_SOLVERS: &[&str] = &["z3", "bitwuzla", "cvc5"];

/// Default solver subprocess wall-clock timeout in milliseconds (30 seconds).
pub const DEFAULT_SOLVER_TIMEOUT_MS: u64 = 30_000;

/// Maximum bytes read from solver stdout before truncation (4 MiB).
const MAX_SOLVER_STDOUT_BYTES: usize = 4 * 1024 * 1024;

/// Return `true` iff `solver` is an explicitly allowlisted SMT-LIB2 solver name.
pub fn is_allowed_solver(solver: &str) -> bool {
    ALLOWED_SOLVERS.contains(&solver)
}

/// Pipe an SMT-LIB2 script into an allowlisted solver binary (`z3`, `bitwuzla`, or `cvc5`).
pub fn solve_smt2(smt2: &str, solver: &str) -> Result<SolveResult, String> {
    solve_smt2_with_timeout(smt2, solver, DEFAULT_SOLVER_TIMEOUT_MS)
}

/// Read from `pipe` until EOF, retaining at most `limit` bytes in memory while continuing to
/// drain and discard excess bytes so the child process never blocks on a full OS pipe.
fn drain_pipe_bounded<R: std::io::Read>(mut pipe: R, limit: usize) -> (Vec<u8>, bool) {
    let mut buf = Vec::new();
    let mut truncated = false;
    let mut chunk = [0u8; 8192];
    loop {
        match pipe.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                if !truncated {
                    let rem = limit.saturating_sub(buf.len());
                    if n <= rem {
                        buf.extend_from_slice(&chunk[..n]);
                    } else {
                        if rem > 0 {
                            buf.extend_from_slice(&chunk[..rem]);
                        }
                        truncated = true;
                    }
                }
            }
            Err(ref e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    (buf, truncated)
}

fn has_balanced_model_sexp(stdout: &str, expects_model: bool) -> bool {
    let mut depth = 0i64;
    let mut saw_paren = false;
    for line in stdout.lines().skip(1) {
        let code = line.split(';').next().unwrap_or("");
        for ch in code.chars() {
            match ch {
                '(' => {
                    saw_paren = true;
                    depth += 1;
                }
                ')' => {
                    depth -= 1;
                    if depth < 0 {
                        return false;
                    }
                }
                _ => {}
            }
        }
    }
    depth == 0 && (!expects_model || saw_paren)
}

/// Safely locate an allowlisted SMT solver binary (`z3`, `bitwuzla`, `cvc5`) without mutating
/// process environment variables: checks `FORKLINE_SOLVER_DIR`, `PATH`, and (on Windows)
/// `%LOCALAPPDATA%\Microsoft\WinGet\Packages\`.
pub fn resolve_solver_bin(solver: &str) -> Option<std::path::PathBuf> {
    if !is_allowed_solver(solver) {
        return None;
    }
    let exe_name = format!("{solver}{}", std::env::consts::EXE_SUFFIX);
    if let Ok(raw) = std::env::var("FORKLINE_SOLVER_DIR") {
        for dir in std::env::split_paths(&raw) {
            let cand = dir.join(&exe_name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let cand = dir.join(&exe_name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    if let Ok(local_app) = std::env::var("LOCALAPPDATA")
        && !local_app.is_empty()
    {
        let winget_pkgs = std::path::PathBuf::from(local_app)
            .join("Microsoft")
            .join("WinGet")
            .join("Packages");
        if let Ok(rd) = std::fs::read_dir(&winget_pkgs) {
            let mut pkg_dirs: Vec<std::path::PathBuf> = rd
                .flatten()
                .map(|e| e.path())
                .filter(|p| {
                    p.is_dir()
                        && p.file_name()
                            .and_then(|n| n.to_str())
                            .is_some_and(|n| n.to_ascii_lowercase().contains(solver))
                })
                .collect();
            pkg_dirs.sort();
            for pkg in pkg_dirs {
                if let Some(found) = find_bin_recursive(&pkg, &exe_name, 0) {
                    return Some(found);
                }
            }
        }
    }
    None
}

fn find_bin_recursive(
    dir: &std::path::Path,
    exe_name: &str,
    depth: usize,
) -> Option<std::path::PathBuf> {
    if depth > 3 {
        return None;
    }
    let cand = dir.join(exe_name);
    if cand.is_file() {
        return Some(cand);
    }
    if let Ok(rd) = std::fs::read_dir(dir) {
        let mut subdirs: Vec<std::path::PathBuf> = rd
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.is_dir())
            .collect();
        subdirs.sort();
        for sub in subdirs {
            if let Some(found) = find_bin_recursive(&sub, exe_name, depth + 1) {
                return Some(found);
            }
        }
    }
    None
}

/// Pipe an SMT-LIB2 script into an allowlisted solver binary with an explicit timeout.
pub fn solve_smt2_with_timeout(
    smt2: &str,
    solver: &str,
    timeout_ms: u64,
) -> Result<SolveResult, String> {
    if !is_allowed_solver(solver) {
        return Err(format!(
            "unsupported SMT solver `{solver}` (allowed: {})",
            ALLOWED_SOLVERS.join(", ")
        ));
    }
    let args: &[&str] = match solver {
        "z3" => &["-in"],
        "bitwuzla" => &["--smt2", "--produce-models"],
        "cvc5" => &["--lang", "smt2", "--produce-models"],
        _ => unreachable!(),
    };
    let bin = resolve_solver_bin(solver).unwrap_or_else(|| std::path::PathBuf::from(solver));
    let mut child = Command::new(&bin)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to launch SMT solver `{solver}`: {e}"))?;

    // Drain stdout/stderr on background threads (continuing to read & discard past the cap)
    // and feed stdin on its own background thread before entering the deadline wait loop so
    // neither a large (> 64 KiB) SMT2 input nor > 4 MiB solver output can block or deadlock.
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();
    let stdout_handle = std::thread::spawn(move || -> (Vec<u8>, bool) {
        match stdout_pipe {
            Some(pipe) => drain_pipe_bounded(pipe, MAX_SOLVER_STDOUT_BYTES),
            None => (Vec::new(), false),
        }
    });
    let stderr_handle = std::thread::spawn(move || -> (Vec<u8>, bool) {
        match stderr_pipe {
            Some(pipe) => drain_pipe_bounded(pipe, 64 * 1024),
            None => (Vec::new(), false),
        }
    });
    let stdin_handle = child.stdin.take().map(|mut stdin| {
        let smt2_bytes = smt2.as_bytes().to_vec();
        std::thread::spawn(move || {
            let _ = stdin.write_all(&smt2_bytes);
        })
    });

    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(timeout_ms.max(1));
    let mut timed_out = false;
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if std::time::Instant::now() >= deadline {
                    timed_out = true;
                    let _ = child.kill();
                    let _ = child.wait();
                    break;
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                if let Some(h) = stdin_handle {
                    let _ = h.join();
                }
                return Err(format!("wait for `{solver}` failed: {e}"));
            }
        }
    }

    if let Some(h) = stdin_handle {
        let _ = h.join();
    }
    let (out_bytes, stdout_truncated) = stdout_handle.join().unwrap_or_default();
    let _ = stderr_handle.join();
    if timed_out {
        return Err(format!("SMT solver `{solver}` timed out after {timeout_ms} ms"));
    }

    let stdout = String::from_utf8_lossy(&out_bytes).into_owned();
    let first_line = stdout.lines().next().unwrap_or("unknown").trim().to_owned();
    let status = match first_line.as_str() {
        "sat" | "unsat" | "unknown" => first_line,
        _ => "error".to_owned(),
    };
    if stdout_truncated {
        let expects_model = status == "sat" && smt2.contains("(get-model)");
        if status == "error" || !has_balanced_model_sexp(&stdout, expects_model) {
            return Err("solver stdout exceeded 4 MiB limit".to_owned());
        }
    }
    Ok(SolveResult {
        solver: solver.to_owned(),
        status,
        raw_output: stdout,
    })
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) enum ClockEdge {
    Rising,
    Falling,
}

pub(crate) struct ClockedBlock<'a> {
    pub(crate) async_reset: Option<(ExprId, &'a [SeqStmt])>,
    pub(crate) sync_stmts: &'a [SeqStmt],
}

pub(crate) struct ClockedBody<'a> {
    pub(crate) clk_sig: Option<SigId>,
    pub(crate) clk_name: Option<String>,
    pub(crate) edge: ClockEdge,
    pub(crate) blocks: Vec<ClockedBlock<'a>>,
}

pub(crate) enum ClockedExtract<'a> {
    Combinational,
    Clocked(ClockedBody<'a>),
    Unsupported(String),
}

enum EdgeParse {
    NotAnEdge,
    Valid {
        clk_sig: Option<SigId>,
        clk_name: String,
        edge: ClockEdge,
    },
    Unsupported(String),
}

pub(crate) fn resolve_root_clock_sig(design: &ElaboratedDesign, mut sid: SigId) -> SigId {
    let mut visited = 0usize;
    while visited < 32 {
        visited += 1;
        let mut next: Option<SigId> = None;
        for proc in &design.processes {
            if let ElabProcKind::PortAssign {
                dst_sig,
                dst_sub: None,
                src_inst,
                src_file_idx,
                src_expr,
                ..
            } = &proc.kind
                && *dst_sig == sid
            {
                let hir = &design.hir_files[*src_file_idx];
                let mut e = *src_expr;
                while let Expr::Paren(inner) = hir.expr(e).kind {
                    e = inner;
                }
                if let Some(src_sid) = resolve_target_sig(design, *src_inst, hir, e)
                    && src_sid != sid
                {
                    next = Some(src_sid);
                    break;
                }
            }
        }
        if let Some(n) = next {
            sid = n;
        } else {
            break;
        }
    }
    sid
}

pub(crate) fn canonical_clock_domain_key(
    design: &ElaboratedDesign,
    clk_info: &ClockedBody<'_>,
) -> String {
    if let Some(sid) = clk_info.clk_sig {
        let root = resolve_root_clock_sig(design, sid);
        let sig = &design.signals[root.0 as usize];
        if sig.is_port {
            return sig
                .path
                .rsplit('.')
                .next()
                .unwrap_or(&sig.path)
                .to_ascii_lowercase();
        }
        return sig.path.to_ascii_lowercase();
    }
    clk_info
        .clk_name
        .as_deref()
        .unwrap_or("")
        .to_ascii_lowercase()
}

pub(crate) fn clock_matches_filter(
    design: &ElaboratedDesign,
    clk_info: &ClockedBody<'_>,
    want: &str,
) -> bool {
    if let Some(sid) = clk_info.clk_sig {
        let root = resolve_root_clock_sig(design, sid);
        let path = design.signals[root.0 as usize].path.to_ascii_lowercase();
        let leaf = path.rsplit('.').next().unwrap_or(&path);
        if leaf == want || path == want || path.ends_with(&format!(".{want}")) {
            return true;
        }
    }
    clk_info.clk_name.as_ref().is_some_and(|actual| {
        actual.eq_ignore_ascii_case(want)
            || actual.to_ascii_lowercase().ends_with(&format!(".{want}"))
            || want.ends_with(&format!(".{}", actual.to_ascii_lowercase()))
    })
}

fn unwrap_paren(hir: &FileHir, mut expr: ExprId) -> ExprId {
    while let Expr::Paren(inner) = hir.expr(expr).kind {
        expr = inner;
    }
    expr
}

fn parse_event_prefix(design: &ElaboratedDesign, hir: &FileHir, expr: ExprId) -> Option<Symbol> {
    let e = unwrap_paren(hir, expr);
    if let Expr::Attr { prefix, attr, .. } = &hir.expr(e).kind
        && design.interner.resolve(*attr) == "event"
    {
        let p = unwrap_paren(hir, *prefix);
        if let Expr::Name(sym) = hir.expr(p).kind {
            return Some(sym);
        }
    }
    None
}

fn parse_level_check(
    _design: &ElaboratedDesign,
    hir: &FileHir,
    expr: ExprId,
    expected_sym: Symbol,
) -> Option<ClockEdge> {
    let e = unwrap_paren(hir, expr);
    if let Expr::Binary {
        op: BinaryOp::Eq,
        lhs,
        rhs,
    } = &hir.expr(e).kind
    {
        let l = unwrap_paren(hir, *lhs);
        let r = unwrap_paren(hir, *rhs);
        let check = |sig_e: ExprId, lit_e: ExprId| -> Option<ClockEdge> {
            if let Expr::Name(s) = hir.expr(sig_e).kind
                && s == expected_sym
                && let Expr::CharLit(ch) = hir.expr(lit_e).kind
            {
                match ch {
                    '1' => return Some(ClockEdge::Rising),
                    '0' => return Some(ClockEdge::Falling),
                    _ => {}
                }
            }
            None
        };
        return check(l, r).or_else(|| check(r, l));
    }
    None
}

fn parse_clock_edge(
    design: &ElaboratedDesign,
    inst: InstId,
    hir: &FileHir,
    expr: ExprId,
) -> EdgeParse {
    let e = unwrap_paren(hir, expr);
    match &hir.expr(e).kind {
        Expr::IndexedOrCall { prefix, args } => {
            if let Expr::Name(sym) = hir.expr(*prefix).kind {
                let n = design.interner.resolve(sym);
                if n == "rising_edge" || n == "falling_edge" {
                    let edge = if n == "rising_edge" {
                        ClockEdge::Rising
                    } else {
                        ClockEdge::Falling
                    };
                    if args.len() == 1
                        && let Some(ae) = args[0].actual
                        && let Expr::Name(csym) = hir.expr(unwrap_paren(hir, ae)).kind
                    {
                        let clk_sig = resolve_target_sig(design, inst, hir, unwrap_paren(hir, ae));
                        let clk_name = design.interner.resolve(csym).to_owned();
                        return EdgeParse::Valid {
                            clk_sig,
                            clk_name,
                            edge,
                        };
                    }
                    return EdgeParse::Unsupported(format!(
                        "`{n}` argument must be a simple clock signal name"
                    ));
                }
            }
            EdgeParse::NotAnEdge
        }
        Expr::Binary {
            op: BinaryOp::And,
            lhs,
            rhs,
        } => {
            if matches!(
                parse_clock_edge(design, inst, hir, *lhs),
                EdgeParse::Valid { .. } | EdgeParse::Unsupported(_)
            ) || matches!(
                parse_clock_edge(design, inst, hir, *rhs),
                EdgeParse::Valid { .. } | EdgeParse::Unsupported(_)
            ) {
                return EdgeParse::Unsupported(
                    "gated clock-edge expression is not modeled".to_owned(),
                );
            }
            if let Some(csym) = parse_event_prefix(design, hir, *lhs) {
                if let Some(edge) = parse_level_check(design, hir, *rhs, csym) {
                    let clk_sig = if let Expr::Attr { prefix, .. } = &hir.expr(unwrap_paren(hir, *lhs)).kind {
                        resolve_target_sig(design, inst, hir, unwrap_paren(hir, *prefix))
                    } else {
                        None
                    };
                    return EdgeParse::Valid {
                        clk_sig,
                        clk_name: design.interner.resolve(csym).to_owned(),
                        edge,
                    };
                }
                return EdgeParse::Unsupported(
                    "clock `'event` condition has unsupported conjunct".to_owned(),
                );
            }
            if let Some(csym) = parse_event_prefix(design, hir, *rhs) {
                if let Some(edge) = parse_level_check(design, hir, *lhs, csym) {
                    let clk_sig = if let Expr::Attr { prefix, .. } = &hir.expr(unwrap_paren(hir, *rhs)).kind {
                        resolve_target_sig(design, inst, hir, unwrap_paren(hir, *prefix))
                    } else {
                        None
                    };
                    return EdgeParse::Valid {
                        clk_sig,
                        clk_name: design.interner.resolve(csym).to_owned(),
                        edge,
                    };
                }
                return EdgeParse::Unsupported(
                    "clock `'event` condition has unsupported conjunct".to_owned(),
                );
            }
            EdgeParse::NotAnEdge
        }
        _ => EdgeParse::NotAnEdge,
    }
}

pub(crate) fn extract_clocked_body<'a>(
    design: &ElaboratedDesign,
    inst: InstId,
    hir: &FileHir,
    body: &'a [SeqStmt],
) -> ClockedExtract<'a> {
    let mut blocks: Vec<ClockedBlock<'a>> = Vec::new();
    let mut clk_sig: Option<SigId> = None;
    let mut clk_name: Option<String> = None;
    let mut clk_edge: Option<ClockEdge> = None;
    let mut has_non_clocked = false;

    for stmt in body {
        if matches!(
            stmt,
            SeqStmt::Null { .. } | SeqStmt::Assert { .. } | SeqStmt::Report { .. }
        ) {
            continue;
        }
        if let SeqStmt::If {
            cond,
            then_stmts,
            elsifs,
            else_stmts,
            ..
        } = stmt
        {
            match parse_clock_edge(design, inst, hir, *cond) {
                EdgeParse::Unsupported(r) => return ClockedExtract::Unsupported(r),
                EdgeParse::Valid {
                    clk_sig: cs,
                    clk_name: cn,
                    edge,
                } => {
                    if !elsifs.is_empty() || !else_stmts.is_empty() {
                        return ClockedExtract::Unsupported(
                            "clocked `if` with `elsif`/`else` branch is not modeled".to_owned(),
                        );
                    }
                    if let Some(prev_edge) = clk_edge {
                        if prev_edge != edge {
                            return ClockedExtract::Unsupported(
                                "mixed rising/falling edges in one process are not modeled"
                                    .to_owned(),
                            );
                        }
                        if clk_sig != cs && clk_name.as_deref() != Some(cn.as_str()) {
                            return ClockedExtract::Unsupported(
                                "multiple distinct clocks in one process are not modeled"
                                    .to_owned(),
                            );
                        }
                    } else {
                        clk_sig = cs;
                        clk_name = Some(cn);
                        clk_edge = Some(edge);
                    }
                    blocks.push(ClockedBlock {
                        async_reset: None,
                        sync_stmts: then_stmts,
                    });
                    continue;
                }
                EdgeParse::NotAnEdge => {}
            }
            // Check async-reset pattern: `if rst then ... elsif <edge> then ... end if;`
            let mut found_edge_idx: Option<usize> = None;
            let mut found_valid: Option<(Option<SigId>, String, ClockEdge)> = None;
            for (i, (ec, _)) in elsifs.iter().enumerate() {
                match parse_clock_edge(design, inst, hir, *ec) {
                    EdgeParse::Unsupported(r) => return ClockedExtract::Unsupported(r),
                    EdgeParse::Valid {
                        clk_sig: cs,
                        clk_name: cn,
                        edge,
                    } => {
                        if found_edge_idx.is_some() {
                            return ClockedExtract::Unsupported(
                                "multiple clock-edge `elsif` branches are not modeled".to_owned(),
                            );
                        }
                        found_edge_idx = Some(i);
                        found_valid = Some((cs, cn, edge));
                    }
                    EdgeParse::NotAnEdge => {}
                }
            }
            if let Some(idx) = found_edge_idx {
                if elsifs.len() != 1 || idx != 0 || !else_stmts.is_empty() {
                    return ClockedExtract::Unsupported(
                        "async-reset clocked `if` with extra `elsif`/`else` branches is not modeled"
                            .to_owned(),
                    );
                }
                let (cs, cn, edge) = found_valid.unwrap();
                if let Some(prev_edge) = clk_edge {
                    if prev_edge != edge {
                        return ClockedExtract::Unsupported(
                            "mixed rising/falling edges in one process are not modeled".to_owned(),
                        );
                    }
                    if clk_sig != cs && clk_name.as_deref() != Some(cn.as_str()) {
                        return ClockedExtract::Unsupported(
                            "multiple distinct clocks in one process are not modeled".to_owned(),
                        );
                    }
                } else {
                    clk_sig = cs;
                    clk_name = Some(cn);
                    clk_edge = Some(edge);
                }
                blocks.push(ClockedBlock {
                    async_reset: Some((*cond, then_stmts)),
                    sync_stmts: &elsifs[0].1,
                });
                continue;
            }
        }
        has_non_clocked = true;
    }

    if blocks.is_empty() {
        ClockedExtract::Combinational
    } else if has_non_clocked {
        ClockedExtract::Unsupported(
            "clocked process has non-clocked sibling statements outside clock-edge `if`".to_owned(),
        )
    } else {
        ClockedExtract::Clocked(ClockedBody {
            clk_sig,
            clk_name,
            edge: clk_edge.unwrap_or(ClockEdge::Rising),
            blocks,
        })
    }
}

pub(crate) fn collect_assigned_sigs(
    design: &ElaboratedDesign,
    inst: InstId,
    hir: &FileHir,
    stmts: &[SeqStmt],
    out: &mut HashSet<SigId>,
) {
    for s in stmts {
        match s {
            SeqStmt::SigAssign { target, .. } => {
                if let Some(sid) = resolve_base_sig(design, inst, hir, *target) {
                    out.insert(sid);
                }
            }
            SeqStmt::If {
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                collect_assigned_sigs(design, inst, hir, then_stmts, out);
                for (_, eb) in elsifs {
                    collect_assigned_sigs(design, inst, hir, eb, out);
                }
                collect_assigned_sigs(design, inst, hir, else_stmts, out);
            }
            SeqStmt::Case { alts, .. } => {
                for (_, ab) in alts {
                    collect_assigned_sigs(design, inst, hir, ab, out);
                }
            }
            SeqStmt::Loop { body, .. } => collect_assigned_sigs(design, inst, hir, body, out),
            _ => {}
        }
    }
}

pub(crate) fn resolve_target_sig(
    design: &ElaboratedDesign,
    inst: InstId,
    hir: &FileHir,
    target: ExprId,
) -> Option<SigId> {
    match &hir.expr(target).kind {
        Expr::Name(sym) => design.resolve_signal(inst, *sym),
        Expr::Paren(inner) => resolve_target_sig(design, inst, hir, *inner),
        _ => None,
    }
}

pub(crate) fn resolve_base_sig(
    design: &ElaboratedDesign,
    inst: InstId,
    hir: &FileHir,
    target: ExprId,
) -> Option<SigId> {
    match &hir.expr(target).kind {
        Expr::Name(sym) => design.resolve_signal(inst, *sym),
        Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } => {
            resolve_base_sig(design, inst, hir, *inner)
        }
        Expr::IndexedOrCall { prefix, .. } | Expr::Slice { prefix, .. } => {
            resolve_base_sig(design, inst, hir, *prefix)
        }
        _ => None,
    }
}

fn collect_assigned_base_sigs(
    design: &ElaboratedDesign,
    inst: InstId,
    hir: &FileHir,
    stmts: &[SeqStmt],
    out: &mut HashSet<SigId>,
) {
    for s in stmts {
        match s {
            SeqStmt::SigAssign { target, .. } => {
                if let Some(sid) = resolve_base_sig(design, inst, hir, *target) {
                    out.insert(sid);
                }
            }
            SeqStmt::If {
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                collect_assigned_base_sigs(design, inst, hir, then_stmts, out);
                for (_, eb) in elsifs {
                    collect_assigned_base_sigs(design, inst, hir, eb, out);
                }
                collect_assigned_base_sigs(design, inst, hir, else_stmts, out);
            }
            SeqStmt::Case { alts, .. } => {
                for (_, ab) in alts {
                    collect_assigned_base_sigs(design, inst, hir, ab, out);
                }
            }
            SeqStmt::Loop { body, .. } => {
                collect_assigned_base_sigs(design, inst, hir, body, out);
            }
            _ => {}
        }
    }
}

pub(crate) fn collect_all_driven_sigs(design: &ElaboratedDesign) -> HashSet<SigId> {
    let mut out = HashSet::new();
    for proc in &design.processes {
        match &proc.kind {
            ElabProcKind::PortAssign { dst_sig, .. } => {
                out.insert(*dst_sig);
            }
            ElabProcKind::ConcSigAssign { target, .. }
            | ElabProcKind::ConcSelectedAssign { target, .. } => {
                let hir = &design.hir_files[proc.file_idx];
                if let Some(sid) = resolve_base_sig(design, proc.inst, hir, *target) {
                    out.insert(sid);
                }
            }
            ElabProcKind::Sequential { body, .. } => {
                let hir = &design.hir_files[proc.file_idx];
                collect_assigned_base_sigs(design, proc.inst, hir, body, &mut out);
            }
        }
    }
    out
}

pub(crate) fn map_vhdl_bit_index(
    idx: i64,
    dir: Dir,
    right: i64,
    width: usize,
) -> Option<usize> {
    let offset = match dir {
        Dir::Downto => idx.checked_sub(right)?,
        Dir::To => right.checked_sub(idx)?,
    };
    if offset >= 0 && (offset as usize) < width {
        Some(offset as usize)
    } else {
        None
    }
}

struct SmtArena {
    prefix: String,
    decls: RefCell<String>,
    next_id: Cell<usize>,
}

impl SmtArena {
    fn with_prefix(prefix: &str) -> Self {
        Self {
            prefix: prefix.to_owned(),
            decls: RefCell::new(String::new()),
            next_id: Cell::new(0),
        }
    }

    fn intern_term(&self, term: String, width: usize, is_bool: bool) -> String {
        if term.len() <= 160 {
            return term;
        }
        let id = self.next_id.get();
        self.next_id.set(id + 1);
        let mut d = self.decls.borrow_mut();
        if is_bool {
            let sym = format!("{}_b{id}", self.prefix);
            let _ = writeln!(d, "(declare-const {sym} Bool)");
            let _ = writeln!(d, "(assert (= {sym} {term}))");
            sym
        } else {
            let sym = format!("{}_t{id}", self.prefix);
            let _ = writeln!(d, "(declare-const {sym} (_ BitVec {}))", width.max(1));
            let _ = writeln!(d, "(assert (= {sym} {term}))");
            sym
        }
    }

    fn intern_bv(&self, mut expr: BvExpr) -> BvExpr {
        expr.term = self.intern_term(expr.term, expr.width, expr.is_bool);
        expr
    }

    fn flush_into(&self, out: &mut String) {
        let mut d = self.decls.borrow_mut();
        if !d.is_empty() {
            out.push_str(&d);
            d.clear();
        }
    }
}

struct SmtCtx<'a> {
    design: &'a ElaboratedDesign,
    sig_bvs: &'a [Option<SigBv>],
    inst: InstId,
    hir: &'a FileHir,
    cycle: usize,
    locals: HashMap<Symbol, BvExpr>,
    local_bounds: HashMap<Symbol, (i64, Dir, i64)>,
    proc_var_written: HashMap<Symbol, Vec<bool>>,
    arena: &'a SmtArena,
    call_depth: usize,
    in_function: bool,
    ret_val: Option<BvExpr>,
    ret_guard: Option<String>,
    warnings: &'a mut Vec<String>,
}

fn bv_bit_splice(orig: &str, total_w: usize, hi: usize, lo: usize, new_val: &str) -> String {
    if lo == 0 && hi + 1 >= total_w {
        return new_val.to_owned();
    }
    let mut parts: Vec<String> = Vec::with_capacity(3);
    if hi + 1 < total_w {
        parts.push(format!("((_ extract {} {}) {orig})", total_w - 1, hi + 1));
    }
    parts.push(new_val.to_owned());
    if lo > 0 {
        parts.push(format!("((_ extract {} 0) {orig})", lo - 1));
    }
    if parts.len() == 1 {
        parts.pop().unwrap()
    } else {
        let mut acc = parts.pop().unwrap();
        while let Some(p) = parts.pop() {
            acc = format!("(concat {p} {acc})");
        }
        acc
    }
}

fn eval_const_bv_literal(term: &str, signed: bool) -> Option<i128> {
    let bits = term.strip_prefix("#b")?;
    if bits.is_empty() || bits.len() > 64 {
        return None;
    }
    let mut u = 0u64;
    for ch in bits.chars() {
        u = (u << 1) | match ch {
            '0' => 0,
            '1' => 1,
            _ => return None,
        };
    }
    if signed && bits.starts_with('1') && bits.len() < 64 {
        let mask = !0u64 << bits.len();
        Some((u | mask) as i64 as i128)
    } else if signed && bits.len() == 64 {
        Some(u as i64 as i128)
    } else {
        Some(u as i128)
    }
}

impl<'a> SmtCtx<'a> {
    fn seed_proc_decls(&mut self, decls: &[Decl]) {
        for d in decls {
            match d {
                Decl::Variable {
                    names,
                    subtype,
                    init,
                    ..
                }
                | Decl::Constant {
                    names,
                    subtype,
                    init,
                    ..
                } => {
                    let tname = subtype
                        .type_mark
                        .last()
                        .map(|s| self.design.interner.resolve(*s))
                        .unwrap_or("");
                    let mut is_bool = tname == "boolean";
                    let mut signed = matches!(tname, "signed" | "integer");
                    let mut bounds: Option<(i64, Dir, i64)> = None;
                    let width = if let Some(first_dim) = subtype.index_constraints.first()
                        && let Some(r0) = first_dim.first()
                        && let Some((l, dir, r)) = self.resolve_range_bounds(r0)
                    {
                        bounds = Some((l, dir, r));
                        match dir {
                            Dir::To => (r - l + 1).max(1) as usize,
                            Dir::Downto => (l - r + 1).max(1) as usize,
                        }
                    } else if let Some(RangeHir::Bounds { lhs, rhs, .. }) = &subtype.range
                        && let (Some(l), Some(r)) =
                            (self.eval_static_int(*lhs), self.eval_static_int(*rhs))
                    {
                        let lo = l.min(r) as i128;
                        let hi = l.max(r) as i128;
                        signed = lo < 0;
                        min_int_bits(lo, signed).max(min_int_bits(hi, signed)).max(1)
                    } else if matches!(tname, "std_logic" | "std_ulogic" | "bit" | "boolean") {
                        is_bool = tname == "boolean";
                        1
                    } else if matches!(tname, "natural" | "positive") {
                        signed = false;
                        32
                    } else {
                        32
                    };
                    let is_var = matches!(d, Decl::Variable { .. });
                    let val = if let Some(ie) = init {
                        if let Some(v) = self.lower_expr(*ie, Some(width)) {
                            v
                        } else {
                            for &nm in names {
                                push_unique_warning(
                                    self.warnings,
                                    format!(
                                        "formal: initializer for `{}` could not be lowered in QF_BV",
                                        self.design.interner.resolve(nm)
                                    ),
                                );
                            }
                            BvExpr {
                                term: if is_bool {
                                    "false".to_owned()
                                } else {
                                    bv_const(0, width)
                                },
                                width,
                                is_bool,
                                signed,
                            }
                        }
                    } else {
                        BvExpr {
                            term: if is_bool {
                                "false".to_owned()
                            } else {
                                bv_const(0, width)
                            },
                            width,
                            is_bool,
                            signed,
                        }
                    };
                    for &nm in names {
                        self.locals.insert(nm, val.clone());
                        if let Some(b) = bounds {
                            self.local_bounds.insert(nm, b);
                        }
                        if is_var && !self.in_function {
                            self.proc_var_written
                                .insert(nm, vec![false; width.max(1)]);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn resolve_range_bounds(&self, range: &RangeHir) -> Option<(i64, Dir, i64)> {
        match range {
            RangeHir::Bounds { lhs, dir, rhs, .. } => {
                Some((self.eval_static_int(*lhs)?, *dir, self.eval_static_int(*rhs)?))
            }
            RangeHir::Attr { expr, .. } => {
                if let Expr::Attr { prefix, attr, .. } = &self.hir.expr(*expr).kind {
                    let b = self.lower_expr(*prefix, None)?;
                    let (l, d, r) = self.prefix_array_bounds(*prefix, b.width)?;
                    let is_rev = self.design.interner.resolve(*attr) == "reverse_range";
                    if is_rev {
                        let nd = match d {
                            Dir::To => Dir::Downto,
                            Dir::Downto => Dir::To,
                        };
                        return Some((r, nd, l));
                    }
                    return Some((l, d, r));
                }
                None
            }
            RangeHir::Unconstrained { .. } => None,
        }
    }

    fn update_indexed_bv_target(
        &self,
        orig: &str,
        total_w: usize,
        arr2d: Option<Array2dBv>,
        arr_bounds: Option<(i64, Dir, i64)>,
        idx_e: ExprId,
        val_expr: &BvExpr,
    ) -> Option<String> {
        if let Some(a2) = arr2d {
            let new_word = val_expr.as_bv(a2.elem_w);
            if let Some(idx_i) = self.eval_static_int(idx_e) {
                let elem_off = map_vhdl_bit_index(idx_i, a2.dir, a2.right, a2.depth)?;
                let lo = elem_off * a2.elem_w;
                let hi = lo + a2.elem_w - 1;
                return Some(bv_bit_splice(orig, total_w, hi, lo, &new_word));
            }
            let idx_bv = self.arena.intern_bv(self.lower_expr(idx_e, None)?);
            let new_word = self.arena.intern_term(new_word, a2.elem_w, false);
            let iw = idx_bv.width.max(min_int_bits(a2.left as i128, a2.left < 0))
                .max(min_int_bits(a2.right as i128, a2.right < 0));
            let idx_term = self.arena.intern_term(idx_bv.as_bv(iw), iw, false);
            let mut words: Vec<String> = Vec::with_capacity(a2.depth);
            for elem_off in (0..a2.depth).rev() {
                let vhdl_i = match a2.dir {
                    Dir::Downto => a2.right + (elem_off as i64),
                    Dir::To => a2.right - (elem_off as i64),
                };
                let lo = elem_off * a2.elem_w;
                let hi = lo + a2.elem_w - 1;
                let old_w = format!("((_ extract {hi} {lo}) {orig})");
                let eq = format!("(= {idx_term} {})", bv_const_i128(vhdl_i as i128, iw));
                words.push(format!("(ite {eq} {new_word} {old_w})"));
            }
            let mut acc = words.pop()?;
            while let Some(w) = words.pop() {
                acc = format!("(concat {w} {acc})");
            }
            return Some(self.arena.intern_term(acc, total_w, false));
        }
        let (_left, arr_dir, right) = arr_bounds?;
        let new_bit = self.arena.intern_term(val_expr.as_bv(1), 1, false);
        if let Some(bit_i) = self.eval_static_int(idx_e) {
            let bit_u = map_vhdl_bit_index(bit_i, arr_dir, right, total_w)?;
            return Some(self.arena.intern_term(
                bv_bit_splice(orig, total_w, bit_u, bit_u, &new_bit),
                total_w,
                false,
            ));
        }
        let idx_bv = self.arena.intern_bv(self.lower_expr(idx_e, None)?);
        let iw = idx_bv.width.max(8);
        let idx_term = self.arena.intern_term(idx_bv.as_bv(iw), iw, false);
        let mut bits: Vec<String> = Vec::with_capacity(total_w);
        for bit_u in (0..total_w).rev() {
            let vhdl_i = match arr_dir {
                Dir::Downto => right + (bit_u as i64),
                Dir::To => right - (bit_u as i64),
            };
            let old_b = format!("((_ extract {bit_u} {bit_u}) {orig})");
            let eq = format!("(= {idx_term} {})", bv_const_i128(vhdl_i as i128, iw));
            bits.push(format!("(ite {eq} {new_bit} {old_b})"));
        }
        let mut acc = bits.pop()?;
        while let Some(b) = bits.pop() {
            acc = format!("(concat {b} {acc})");
        }
        Some(self.arena.intern_term(acc, total_w, false))
    }

    fn warn_unwritten_proc_var(&mut self, sym: Symbol) {
        push_unique_warning(
            self.warnings,
            format!(
                "formal: process variable `{}` is read before assignment (stateful process variables are not modeled in QF_BV)",
                self.design.interner.resolve(sym)
            ),
        );
    }

    fn check_expr_reads_unwritten(&mut self, expr_id: ExprId) {
        if self.proc_var_written.is_empty() {
            return;
        }
        match &self.hir.expr(expr_id).kind {
            Expr::Name(sym) => {
                if let Some(bits) = self.proc_var_written.get(sym)
                    && bits.iter().any(|&w| !w)
                {
                    self.warn_unwritten_proc_var(*sym);
                }
            }
            Expr::Paren(inner) | Expr::Unary { rhs: inner, .. } => {
                self.check_expr_reads_unwritten(*inner);
            }
            Expr::Qualified { expr: inner, .. } => {
                self.check_expr_reads_unwritten(*inner);
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.check_expr_reads_unwritten(*lhs);
                self.check_expr_reads_unwritten(*rhs);
            }
            Expr::IndexedOrCall { prefix, args } => {
                for a in args {
                    if let Some(ae) = a.actual {
                        self.check_expr_reads_unwritten(ae);
                    }
                }
                let p = unwrap_paren(self.hir, *prefix);
                if let Expr::Name(sym) = self.hir.expr(p).kind
                    && let Some(bits) = self.proc_var_written.get(&sym).cloned()
                {
                    if args.len() == 1
                        && let Some(idx_e) = args[0].actual
                        && let Some(iv) = self.eval_static_int(idx_e)
                        && let Some((_, dir, r)) = self.prefix_array_bounds(p, bits.len())
                        && let Some(bit_u) = map_vhdl_bit_index(iv, dir, r, bits.len())
                    {
                        if !bits[bit_u] {
                            self.warn_unwritten_proc_var(sym);
                        }
                    } else if bits.iter().any(|&w| !w) {
                        self.warn_unwritten_proc_var(sym);
                    }
                } else {
                    self.check_expr_reads_unwritten(*prefix);
                }
            }
            Expr::Slice { prefix, range } => {
                if let RangeHir::Bounds { lhs, rhs, .. } = range {
                    self.check_expr_reads_unwritten(*lhs);
                    self.check_expr_reads_unwritten(*rhs);
                }
                let p = unwrap_paren(self.hir, *prefix);
                if let Expr::Name(sym) = self.hir.expr(p).kind
                    && let Some(bits) = self.proc_var_written.get(&sym).cloned()
                {
                    if let Some((_, arr_dir, arr_r)) = self.prefix_array_bounds(p, bits.len())
                        && let Some((sl, sdir, sr)) = self.resolve_range_bounds(range)
                        && sdir == arr_dir
                        && let (Some(hi), Some(lo)) = (
                            map_vhdl_bit_index(sl, arr_dir, arr_r, bits.len()),
                            map_vhdl_bit_index(sr, arr_dir, arr_r, bits.len()),
                        )
                        && hi >= lo
                    {
                        if bits[lo..=hi].iter().any(|&w| !w) {
                            self.warn_unwritten_proc_var(sym);
                        }
                    } else if bits.iter().any(|&w| !w) {
                        self.warn_unwritten_proc_var(sym);
                    }
                } else {
                    self.check_expr_reads_unwritten(*prefix);
                }
            }
            Expr::Attr { .. } => {
                // Static metadata attributes (e.g. `v'high`, `v'range`, `v'length`) do not read runtime values.
            }
            Expr::Selected { prefix, .. } => {
                self.check_expr_reads_unwritten(*prefix);
            }
            Expr::Aggregate(elems) => {
                for el in elems {
                    self.check_expr_reads_unwritten(el.value);
                }
            }
            _ => {}
        }
    }

    fn intersect_proc_var_written(
        branches: &[HashMap<Symbol, Vec<bool>>],
    ) -> HashMap<Symbol, Vec<bool>> {
        let Some(first) = branches.first() else {
            return HashMap::new();
        };
        let mut out = first.clone();
        for b in &branches[1..] {
            for (sym, bits) in out.iter_mut() {
                if let Some(other) = b.get(sym) {
                    for (dst, &src) in bits.iter_mut().zip(other.iter()) {
                        *dst &= src;
                    }
                } else {
                    for dst in bits.iter_mut() {
                        *dst = false;
                    }
                }
            }
        }
        out
    }

    fn sym_exec_stmts(
        &mut self,
        stmts: &[SeqStmt],
        guard: Option<&str>,
        next_map: &mut BTreeMap<u32, String>,
    ) {
        for stmt in stmts {
            match stmt {
                SeqStmt::SigAssign {
                    target, waveforms, ..
                } => {
                    for wf in waveforms {
                        if let Some(ve) = wf.value {
                            self.check_expr_reads_unwritten(ve);
                        }
                    }
                    if let Expr::IndexedOrCall { args, .. } = &self.hir.expr(*target).kind {
                        for a in args {
                            if let Some(ae) = a.actual {
                                self.check_expr_reads_unwritten(ae);
                            }
                        }
                    }
                    if let Some(sid) = resolve_target_sig(self.design, self.inst, self.hir, *target)
                    {
                        if let Some(bv) = &self.sig_bvs[sid.0 as usize] {
                            if let Some(val_term) = self.lower_waveforms(waveforms, bv.width) {
                                let merged = self.arena.intern_term(
                                    match guard {
                                        Some(g) => {
                                            let prev = next_map
                                                .get(&sid.0)
                                                .cloned()
                                                .unwrap_or_else(|| format!("{}_{}", bv.smt_base, self.cycle));
                                            format!("(ite {g} {val_term} {prev})")
                                        }
                                        None => val_term,
                                    },
                                    bv.width,
                                    false,
                                );
                                next_map.insert(sid.0, merged);
                            } else {
                                push_unique_warning(
                                    self.warnings,
                                    format!(
                                        "formal: signal assignment RHS to `{}` could not be lowered",
                                        self.design.signal(sid).path
                                    ),
                                );
                            }
                        }
                    } else if let Expr::IndexedOrCall { prefix, args } = &self.hir.expr(*target).kind
                        && args.len() == 1
                        && let Some(idx_e) = args[0].actual
                        && let Some(sid) = resolve_target_sig(self.design, self.inst, self.hir, *prefix)
                        && let Some(bv) = &self.sig_bvs[sid.0 as usize]
                    {
                        let elem_w = bv.arr2d.map(|a| a.elem_w).unwrap_or(1);
                        let prev = next_map
                            .get(&sid.0)
                            .cloned()
                            .unwrap_or_else(|| format!("{}_{}", bv.smt_base, self.cycle));
                        let bounds = self.prefix_array_bounds(*prefix, bv.width);
                        if let Some(rhs_term) = self.lower_waveforms(waveforms, elem_w) {
                            let rhs_bv = BvExpr {
                                term: rhs_term,
                                width: elem_w,
                                is_bool: false,
                                signed: bv.arr2d.map(|a| a.elem_signed).unwrap_or(false),
                            };
                            if let Some(updated) = self.update_indexed_bv_target(
                                &prev, bv.width, bv.arr2d, bounds, idx_e, &rhs_bv,
                            ) {
                                let merged = self.arena.intern_term(
                                    match guard {
                                        Some(g) => format!("(ite {g} {updated} {prev})"),
                                        None => updated,
                                    },
                                    bv.width,
                                    false,
                                );
                                next_map.insert(sid.0, merged);
                            } else {
                                push_unique_warning(
                                    self.warnings,
                                    format!(
                                        "formal: indexed signal assignment to `{}` could not be lowered",
                                        self.design.signal(sid).path
                                    ),
                                );
                            }
                        } else {
                            push_unique_warning(
                                self.warnings,
                                format!(
                                    "formal: indexed signal assignment RHS to `{}` could not be lowered",
                                    self.design.signal(sid).path
                                ),
                            );
                        }
                    } else if let Expr::Slice { prefix, range } = &self.hir.expr(*target).kind
                        && let Some(sid) = resolve_target_sig(self.design, self.inst, self.hir, *prefix)
                        && let Some(bv) = &self.sig_bvs[sid.0 as usize]
                        && let Some((_al, arr_dir, arr_r)) = self.prefix_array_bounds(*prefix, bv.width)
                        && let Some((sl, sdir, sr)) = self.resolve_range_bounds(range)
                        && sdir == arr_dir
                        && let (Some(hi), Some(lo)) = (
                            map_vhdl_bit_index(sl, arr_dir, arr_r, bv.width),
                            map_vhdl_bit_index(sr, arr_dir, arr_r, bv.width),
                        )
                        && hi >= lo
                    {
                        let slice_w = hi - lo + 1;
                        let prev = next_map
                            .get(&sid.0)
                            .cloned()
                            .unwrap_or_else(|| format!("{}_{}", bv.smt_base, self.cycle));
                        if let Some(rhs_term) = self.lower_waveforms(waveforms, slice_w) {
                            let updated = bv_bit_splice(&prev, bv.width, hi, lo, &rhs_term);
                            let merged = self.arena.intern_term(
                                match guard {
                                    Some(g) => format!("(ite {g} {updated} {prev})"),
                                    None => updated,
                                },
                                bv.width,
                                false,
                            );
                            next_map.insert(sid.0, merged);
                        } else {
                            push_unique_warning(
                                self.warnings,
                                format!(
                                    "formal: sliced signal assignment RHS to `{}` could not be lowered",
                                    self.design.signal(sid).path
                                ),
                            );
                        }
                    } else {
                        push_unique_warning(
                            self.warnings,
                            "formal: non-scalar/indexed signal assignment target is not modeled in QF_BV"
                                .to_owned(),
                        );
                    }
                }
                SeqStmt::VarAssign {
                    target,
                    value,
                    cond_else,
                    ..
                } => {
                    self.check_expr_reads_unwritten(*value);
                    for (c, alt) in cond_else {
                        self.check_expr_reads_unwritten(*c);
                        self.check_expr_reads_unwritten(*alt);
                    }
                    let lower_var_rhs = |ctx: &SmtCtx<'_>, width_hint: Option<usize>| -> Option<BvExpr> {
                        if cond_else.is_empty() {
                            return ctx.lower_expr(*value, width_hint);
                        }
                        let mut acc = ctx.lower_expr(*value, width_hint)?;
                        for (c, alt) in cond_else.iter().rev() {
                            let cb = ctx.lower_expr(*c, None)?.as_bool();
                            let av = ctx.lower_expr(*alt, Some(acc.width))?;
                            let w = acc.width.max(av.width);
                            acc = BvExpr {
                                term: format!("(ite {cb} {} {})", acc.as_bv(w), av.as_bv(w)),
                                width: w,
                                is_bool: false,
                                signed: acc.signed || av.signed,
                            };
                        }
                        Some(acc)
                    };
                    if let Expr::Name(sym) = self.hir.expr(*target).kind {
                        let w_hint = self.locals.get(&sym).map(|v| v.width);
                            if let Some(val) = lower_var_rhs(self, w_hint) {
                            let merged = match (guard, self.locals.get(&sym)) {
                                (Some(g), Some(prev)) => BvExpr {
                                    term: format!(
                                        "(ite {g} {} {})",
                                        val.as_bv(prev.width),
                                        prev.as_bv(prev.width)
                                    ),
                                    width: prev.width,
                                    is_bool: false,
                                    signed: prev.signed,
                                },
                                (None, Some(prev)) if prev.width > 0 && !prev.is_bool => BvExpr {
                                    term: val.as_bv(prev.width),
                                    width: prev.width,
                                    is_bool: false,
                                    signed: prev.signed,
                                },
                                _ => val,
                            };
                            self.locals.insert(sym, self.arena.intern_bv(merged));
                            if let Some(bits) = self.proc_var_written.get_mut(&sym) {
                                for b in bits.iter_mut() {
                                    *b = true;
                                }
                            }
                        } else {
                            push_unique_warning(
                                self.warnings,
                                format!(
                                    "formal: variable assignment RHS to `{}` could not be lowered",
                                    self.design.interner.resolve(sym)
                                ),
                            );
                        }
                    } else if let Expr::IndexedOrCall { prefix, args } = &self.hir.expr(*target).kind
                        && args.len() == 1
                        && let Some(idx_e) = args[0].actual
                        && let Expr::Name(sym) = self.hir.expr(*prefix).kind
                        && let Some(prev) = self.locals.get(&sym).cloned()
                    {
                        self.check_expr_reads_unwritten(idx_e);
                        let bounds = self.prefix_array_bounds(*prefix, prev.width);
                        let static_bit = self
                            .eval_static_int(idx_e)
                            .and_then(|iv| bounds.and_then(|(_, d, r)| map_vhdl_bit_index(iv, d, r, prev.width)));
                        if static_bit.is_none()
                            && let Some(bits) = self.proc_var_written.get(&sym)
                            && bits.iter().any(|&w| !w)
                        {
                            self.warn_unwritten_proc_var(sym);
                        }
                        if let Some(val) = lower_var_rhs(self, Some(1))
                            && let Some(updated) = self.update_indexed_bv_target(
                                &prev.term, prev.width, None, bounds, idx_e, &val,
                            )
                        {
                            let merged = self.arena.intern_term(
                                match guard {
                                    Some(g) => format!("(ite {g} {updated} {})", prev.term),
                                    None => updated,
                                },
                                prev.width,
                                false,
                            );
                            self.locals.insert(
                                sym,
                                BvExpr {
                                    term: merged,
                                    width: prev.width,
                                    is_bool: false,
                                    signed: prev.signed,
                                },
                            );
                            if let Some(bit_u) = static_bit
                                && let Some(bits) = self.proc_var_written.get_mut(&sym)
                                && bit_u < bits.len()
                            {
                                bits[bit_u] = true;
                            }
                        } else {
                            push_unique_warning(
                                self.warnings,
                                format!(
                                    "formal: indexed variable assignment to `{}` could not be lowered",
                                    self.design.interner.resolve(sym)
                                ),
                            );
                        }
                    } else if let Expr::Slice { prefix, range } = &self.hir.expr(*target).kind
                        && let Expr::Name(sym) = self.hir.expr(*prefix).kind
                        && let Some(prev) = self.locals.get(&sym).cloned()
                        && let Some((_al, arr_dir, arr_r)) = self.prefix_array_bounds(*prefix, prev.width)
                        && let Some((sl, sdir, sr)) = self.resolve_range_bounds(range)
                        && sdir == arr_dir
                        && let (Some(hi), Some(lo)) = (
                            map_vhdl_bit_index(sl, arr_dir, arr_r, prev.width),
                            map_vhdl_bit_index(sr, arr_dir, arr_r, prev.width),
                        )
                        && hi >= lo
                    {
                        let slice_w = hi - lo + 1;
                        if let Some(val) = lower_var_rhs(self, Some(slice_w)) {
                            let updated =
                                bv_bit_splice(&prev.term, prev.width, hi, lo, &val.as_bv(slice_w));
                            let merged = self.arena.intern_term(
                                match guard {
                                    Some(g) => format!("(ite {g} {updated} {})", prev.term),
                                    None => updated,
                                },
                                prev.width,
                                false,
                            );
                            self.locals.insert(
                                sym,
                                BvExpr {
                                    term: merged,
                                    width: prev.width,
                                    is_bool: false,
                                    signed: prev.signed,
                                },
                            );
                            if let Some(bits) = self.proc_var_written.get_mut(&sym) {
                                let end = hi.min(bits.len().saturating_sub(1));
                                for b in &mut bits[lo..=end] {
                                    *b = true;
                                }
                            }
                        } else {
                            push_unique_warning(
                                self.warnings,
                                format!(
                                    "formal: sliced variable assignment to `{}` could not be lowered",
                                    self.design.interner.resolve(sym)
                                ),
                            );
                        }
                    } else {
                        push_unique_warning(
                            self.warnings,
                            "formal: indexed/field variable assignment is not modeled in QF_BV"
                                .to_owned(),
                        );
                    }
                }
                SeqStmt::Loop {
                    kind: LoopKind::For { var, range },
                    body,
                    ..
                } => {
                    if let Some((l, dir, r)) = self.resolve_range_bounds(range) {
                        let count = match dir {
                            Dir::To => (r - l + 1).max(0) as usize,
                            Dir::Downto => (l - r + 1).max(0) as usize,
                        };
                        if count <= 1024 {
                            let saved = self.locals.get(var).cloned();
                            let saved_w = self.proc_var_written.remove(var);
                            for step in 0..count {
                                let iv = match dir {
                                    Dir::To => l + (step as i64),
                                    Dir::Downto => l - (step as i64),
                                };
                                self.locals.insert(
                                    *var,
                                    BvExpr {
                                        term: bv_const_i128(iv as i128, 32),
                                        width: 32,
                                        is_bool: false,
                                        signed: iv < 0,
                                    },
                                );
                                self.sym_exec_stmts(body, guard, next_map);
                            }
                            if let Some(prev) = saved {
                                self.locals.insert(*var, prev);
                            } else {
                                self.locals.remove(var);
                            }
                            if let Some(pw) = saved_w {
                                self.proc_var_written.insert(*var, pw);
                            }
                        } else {
                            push_unique_warning(
                                self.warnings,
                                format!(
                                    "formal: `for` loop with {count} iterations exceeds static unroll cap (1024)"
                                ),
                            );
                        }
                    } else {
                        push_unique_warning(
                            self.warnings,
                            "formal: `for` loop bounds could not be statically resolved in QF_BV"
                                .to_owned(),
                        );
                    }
                }
                SeqStmt::If {
                    cond,
                    then_stmts,
                    elsifs,
                    else_stmts,
                    ..
                } => {
                    if let Some(sb) = self.eval_static_bool(*cond) {
                        if sb {
                            self.sym_exec_stmts(then_stmts, guard, next_map);
                            continue;
                        }
                        let mut matched = false;
                        let mut rem_elsifs: Vec<(ExprId, &[SeqStmt])> = Vec::new();
                        for (ec, eb) in elsifs {
                            match self.eval_static_bool(*ec) {
                                Some(true) if rem_elsifs.is_empty() => {
                                    self.sym_exec_stmts(eb, guard, next_map);
                                    matched = true;
                                    break;
                                }
                                Some(false) => {}
                                _ => rem_elsifs.push((*ec, eb.as_slice())),
                            }
                        }
                        if matched {
                            continue;
                        }
                        if rem_elsifs.is_empty() {
                            if !else_stmts.is_empty() {
                                self.sym_exec_stmts(else_stmts, guard, next_map);
                            }
                            continue;
                        }
                    }
                    self.check_expr_reads_unwritten(*cond);
                    let Some(c0_raw) = self.lower_expr(*cond, None).map(|e| e.as_bool()) else {
                        push_unique_warning(
                            self.warnings,
                            "formal: `if` condition could not be lowered in QF_BV".to_owned(),
                        );
                        continue;
                    };
                    let base_w = self.proc_var_written.clone();
                    let mut branch_ws: Vec<HashMap<Symbol, Vec<bool>>> = Vec::new();
                    let c0 = self.arena.intern_term(c0_raw, 1, true);
                    let g_then = self.arena.intern_term(combine_guard(guard, &c0), 1, true);
                    self.sym_exec_stmts(then_stmts, Some(&g_then), next_map);
                    branch_ws.push(self.proc_var_written.clone());

                    let mut neg_prefix = self.arena.intern_term(format!("(not {c0})"), 1, true);
                    for (ec, eb) in elsifs {
                        self.proc_var_written = base_w.clone();
                        self.check_expr_reads_unwritten(*ec);
                        if let Some(ce_raw) = self.lower_expr(*ec, None).map(|e| e.as_bool()) {
                            let ce = self.arena.intern_term(ce_raw, 1, true);
                            let branch_c =
                                self.arena.intern_term(format!("(and {neg_prefix} {ce})"), 1, true);
                            let g_el = self.arena.intern_term(combine_guard(guard, &branch_c), 1, true);
                            self.sym_exec_stmts(eb, Some(&g_el), next_map);
                            branch_ws.push(self.proc_var_written.clone());
                            neg_prefix = self
                                .arena
                                .intern_term(format!("(and {neg_prefix} (not {ce}))"), 1, true);
                        } else {
                            push_unique_warning(
                                self.warnings,
                                "formal: `elsif` condition could not be lowered in QF_BV".to_owned(),
                            );
                        }
                    }
                    if !else_stmts.is_empty() {
                        self.proc_var_written = base_w.clone();
                        let g_else = self.arena.intern_term(combine_guard(guard, &neg_prefix), 1, true);
                        self.sym_exec_stmts(else_stmts, Some(&g_else), next_map);
                        branch_ws.push(self.proc_var_written.clone());
                        self.proc_var_written = Self::intersect_proc_var_written(&branch_ws);
                    } else {
                        self.proc_var_written = base_w;
                    }
                }
                SeqStmt::Case { selector, alts, .. } => {
                    self.check_expr_reads_unwritten(*selector);
                    let Some(sel_raw) = self.lower_expr(*selector, None) else {
                        push_unique_warning(
                            self.warnings,
                            "formal: `case` selector could not be lowered in QF_BV".to_owned(),
                        );
                        continue;
                    };
                    let sel = self.arena.intern_bv(sel_raw);
                    let base_w = self.proc_var_written.clone();
                    let mut branch_ws: Vec<HashMap<Symbol, Vec<bool>>> = Vec::new();
                    let mut has_others = false;
                    let mut prior_conds: Vec<String> = Vec::new();
                    for (choices, abody) in alts {
                        let is_others = choices.iter().any(|c| matches!(c, Choice::Others));
                        if is_others {
                            has_others = true;
                        }
                        let cond_opt = if is_others {
                            if prior_conds.is_empty() {
                                Some("true".to_owned())
                            } else {
                                Some(
                                    self.arena
                                        .intern_term(format!("(not (or {}))", prior_conds.join(" ")), 1, true),
                                )
                            }
                        } else {
                            let c = self
                                .lower_choices_cond(&sel, choices)
                                .map(|cs| self.arena.intern_term(cs, 1, true));
                            if let Some(ref cs) = c {
                                prior_conds.push(cs.clone());
                            } else {
                                push_unique_warning(
                                    self.warnings,
                                    "formal: `case` choice could not be lowered in QF_BV".to_owned(),
                                );
                            }
                            c
                        };
                        if let Some(cs) = cond_opt {
                            self.proc_var_written = base_w.clone();
                            let g_alt = self.arena.intern_term(combine_guard(guard, &cs), 1, true);
                            self.sym_exec_stmts(abody, Some(&g_alt), next_map);
                            branch_ws.push(self.proc_var_written.clone());
                        }
                    }
                    if has_others && !branch_ws.is_empty() {
                        self.proc_var_written = Self::intersect_proc_var_written(&branch_ws);
                    } else {
                        self.proc_var_written = base_w;
                    }
                }
                SeqStmt::Return { expr: Some(re), .. } if self.in_function => {
                    if self.ret_guard.as_deref() == Some("true") {
                        continue;
                    }
                    if let Some(val_raw) = self.lower_expr(*re, None) {
                        let val = self.arena.intern_bv(val_raw);
                        match (self.ret_val.take(), self.ret_guard.take()) {
                            (None, _) => {
                                self.ret_val = Some(val);
                                self.ret_guard = Some(match guard {
                                    Some(g) => g.to_owned(),
                                    None => "true".to_owned(),
                                });
                            }
                            (Some(prev_v), Some(prev_g)) => {
                                let w = prev_v.width.max(val.width);
                                let cond = match guard {
                                    Some(g) => self
                                        .arena
                                        .intern_term(format!("(and (not {prev_g}) {g})"), 1, true),
                                    None => self
                                        .arena
                                        .intern_term(format!("(not {prev_g})"), 1, true),
                                };
                                let merged = BvExpr {
                                    term: self.arena.intern_term(
                                        format!("(ite {cond} {} {})", val.as_bv(w), prev_v.as_bv(w)),
                                        w,
                                        false,
                                    ),
                                    width: w,
                                    is_bool: false,
                                    signed: prev_v.signed || val.signed,
                                };
                                let new_g = match guard {
                                    Some(g) => self
                                        .arena
                                        .intern_term(format!("(or {prev_g} {g})"), 1, true),
                                    None => "true".to_owned(),
                                };
                                self.ret_val = Some(merged);
                                self.ret_guard = Some(new_g);
                            }
                            (Some(prev_v), None) => {
                                self.ret_val = Some(prev_v);
                                self.ret_guard = Some("true".to_owned());
                            }
                        }
                    } else {
                        push_unique_warning(
                            self.warnings,
                            "formal: function `return` expression could not be lowered in QF_BV"
                                .to_owned(),
                        );
                    }
                }
                SeqStmt::Null { .. } | SeqStmt::Assert { .. } | SeqStmt::Report { .. } => {}
                other => {
                    push_unique_warning(
                        self.warnings,
                        format!(
                            "formal: unsupported sequential statement `{}` is not modeled in QF_BV",
                            seq_stmt_tag(other)
                        ),
                    );
                }
            }
        }
    }

    fn lower_waveforms(&self, waveforms: &[CondWaveform], target_w: usize) -> Option<String> {
        let mut acc: Option<String> = None;
        for wf in waveforms.iter().rev() {
            let ve = wf.value?;
            let val = self.lower_expr(ve, Some(target_w))?.as_bv(target_w);
            match (&wf.cond, acc) {
                (None, _) => acc = Some(val),
                (Some(c), Some(else_t)) => {
                    let cb = self.lower_expr(*c, None)?.as_bool();
                    acc = Some(format!("(ite {cb} {val} {else_t})"));
                }
                (Some(_), None) => acc = Some(val),
            }
        }
        acc
    }

    fn lower_choices_cond(&self, sel: &BvExpr, choices: &[Choice]) -> Option<String> {
        let mut parts = Vec::new();
        for ch in choices {
            match ch {
                Choice::Others => return Some("true".to_owned()),
                Choice::Expr(ce) => {
                    if let Some(iv) = self.eval_const_int(*ce) {
                        let signed_cmp = sel.signed || iv < 0;
                        let l_req = if signed_cmp && !sel.signed {
                            sel.width + 1
                        } else {
                            sel.width
                        };
                        let r_req = min_int_bits(iv, signed_cmp);
                        let w = l_req.max(r_req).max(1);
                        parts.push(format!("(= {} {})", sel.as_bv(w), bv_const_i128(iv, w)));
                    } else if let Some(cv) = self.lower_expr(*ce, Some(sel.width)) {
                        let w = sel.width.max(cv.width);
                        parts.push(format!("(= {} {})", sel.as_bv(w), cv.as_bv(w)));
                    }
                }
                Choice::Range(rng) => {
                    if let Some((l, _, r)) = self.resolve_range_bounds(rng) {
                        let lo = l.min(r) as i128;
                        let hi = l.max(r) as i128;
                        let signed_cmp = sel.signed || lo < 0;
                        let w = sel
                            .width
                            .max(min_int_bits(lo, signed_cmp))
                            .max(min_int_bits(hi, signed_cmp))
                            .max(1);
                        let (ge, le) = if signed_cmp {
                            ("bvsge", "bvsle")
                        } else {
                            ("bvuge", "bvule")
                        };
                        let s_bv = sel.as_bv(w);
                        parts.push(format!(
                            "(and ({ge} {s_bv} {}) ({le} {s_bv} {}))",
                            bv_const_i128(lo, w),
                            bv_const_i128(hi, w)
                        ));
                    }
                }
            }
        }
        match parts.len() {
            0 => None,
            1 => Some(parts.remove(0)),
            _ => Some(format!("(or {})", parts.join(" "))),
        }
    }

    fn lower_rel_op(&self, op: BinaryOp, lhs: ExprId, rhs: ExprId) -> Option<BvExpr> {
        let l_int = self.eval_const_int(lhs);
        let r_int = self.eval_const_int(rhs);

        let (lt, rt, signed_cmp) = match (l_int, r_int) {
            (None, Some(rv)) => {
                let l = self.lower_expr(lhs, None)?;
                let signed_cmp = l.signed || rv < 0;
                let l_req = if signed_cmp && !l.signed {
                    l.width + 1
                } else {
                    l.width
                };
                let r_req = min_int_bits(rv, signed_cmp);
                let w = l_req.max(r_req).max(1);
                (l.as_bv(w), bv_const_i128(rv, w), signed_cmp)
            }
            (Some(lv), None) => {
                let r = self.lower_expr(rhs, None)?;
                let signed_cmp = r.signed || lv < 0;
                let r_req = if signed_cmp && !r.signed {
                    r.width + 1
                } else {
                    r.width
                };
                let l_req = min_int_bits(lv, signed_cmp);
                let w = l_req.max(r_req).max(1);
                (bv_const_i128(lv, w), r.as_bv(w), signed_cmp)
            }
            (Some(lv), Some(rv)) => {
                let signed_cmp = lv < 0 || rv < 0;
                let w = min_int_bits(lv, signed_cmp)
                    .max(min_int_bits(rv, signed_cmp))
                    .max(1);
                (bv_const_i128(lv, w), bv_const_i128(rv, w), signed_cmp)
            }
            (None, None) => {
                let l_raw = self.lower_expr(lhs, None);
                let l_w = l_raw.as_ref().map(|x| x.width);
                let r_raw = self.lower_expr(rhs, l_w);
                let r_w = r_raw.as_ref().map(|x| x.width);
                let l = l_raw.or_else(|| self.lower_expr(lhs, r_w))?;
                let r = r_raw?;
                if l.is_bool && r.is_bool {
                    let term = match op {
                        BinaryOp::Eq | BinaryOp::QEq => format!("(= {} {})", l.term, r.term),
                        BinaryOp::Neq | BinaryOp::QNeq => {
                            format!("(not (= {} {}))", l.term, r.term)
                        }
                        _ => {
                            let lb = l.as_bv(1);
                            let rb = r.as_bv(1);
                            let sop = match op {
                                BinaryOp::Lt => "bvult",
                                BinaryOp::Le => "bvule",
                                BinaryOp::Gt => "bvugt",
                                BinaryOp::Ge => "bvuge",
                                _ => "bvult",
                            };
                            format!("({sop} {lb} {rb})")
                        }
                    };
                    return Some(BvExpr {
                        term,
                        width: 1,
                        is_bool: true,
                        signed: false,
                    });
                }
                let signed_cmp = l.signed || r.signed;
                let w = l.width.max(r.width).max(1);
                (l.as_bv(w), r.as_bv(w), signed_cmp)
            }
        };

        let term = match op {
            BinaryOp::Eq | BinaryOp::QEq => format!("(= {lt} {rt})"),
            BinaryOp::Neq | BinaryOp::QNeq => format!("(not (= {lt} {rt}))"),
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let sop = match (op, signed_cmp) {
                    (BinaryOp::Lt, false) => "bvult",
                    (BinaryOp::Le, false) => "bvule",
                    (BinaryOp::Gt, false) => "bvugt",
                    (BinaryOp::Ge, false) => "bvuge",
                    (BinaryOp::Lt, true) => "bvslt",
                    (BinaryOp::Le, true) => "bvsle",
                    (BinaryOp::Gt, true) => "bvsgt",
                    (BinaryOp::Ge, true) => "bvsge",
                    _ => "bvult",
                };
                format!("({sop} {lt} {rt})")
            }
            _ => return None,
        };
        Some(BvExpr {
            term,
            width: 1,
            is_bool: true,
            signed: false,
        })
    }

    fn lower_expr(&self, expr_id: ExprId, width_hint: Option<usize>) -> Option<BvExpr> {
        match &self.hir.expr(expr_id).kind {
            Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } => {
                self.lower_expr(*inner, width_hint)
            }
            Expr::IntLit(n) => {
                let iv = *n as i128;
                let signed = iv < 0;
                let req_w = min_int_bits(iv, signed);
                let w = width_hint.unwrap_or(32).max(req_w).max(1);
                Some(BvExpr {
                    term: bv_const_i128(iv, w),
                    width: w,
                    is_bool: false,
                    signed,
                })
            }
            Expr::CharLit(c) => {
                let b = if *c == '1' || *c == 'H' { 1u64 } else { 0u64 };
                Some(BvExpr {
                    term: bv_const(b, 1),
                    width: 1,
                    is_bool: false,
                    signed: false,
                })
            }
            Expr::StringLit(s) => {
                if s.chars().all(|c| matches!(c, '0' | '1' | '_')) {
                    let bits: String = s.chars().filter(|&c| c != '_').collect();
                    if !bits.is_empty() {
                        return Some(BvExpr {
                            term: format!("#b{bits}"),
                            width: bits.len(),
                            is_bool: false,
                            signed: false,
                        });
                    }
                }
                None
            }
            Expr::BitStringLit(s) => parse_vhdl_bitstring_bv(s),
            Expr::Name(sym) => {
                if let Some(lv) = self.locals.get(sym) {
                    return Some(lv.clone());
                }
                if let Some(sid) = self.design.resolve_signal(self.inst, *sym)
                    && let Some(bv) = &self.sig_bvs[sid.0 as usize]
                {
                    return Some(BvExpr {
                        term: format!("{}_{}", bv.smt_base, self.cycle),
                        width: bv.width,
                        is_bool: false,
                        signed: bv.signed,
                    });
                }
                if let Some(cv) = self.design.resolve_const(self.inst, *sym) {
                    let w = width_hint.unwrap_or(32).max(1);
                    return match cv {
                        ConstVal::Int(n) => {
                            let iv = *n as i128;
                            let signed = iv < 0;
                            let req_w = min_int_bits(iv, signed);
                            let cw = w.max(req_w);
                            Some(BvExpr {
                                term: bv_const_i128(iv, cw),
                                width: cw,
                                is_bool: false,
                                signed,
                            })
                        }
                        ConstVal::Bool(b) => Some(BvExpr {
                            term: if *b { "true" } else { "false" }.to_owned(),
                            width: 1,
                            is_bool: true,
                            signed: false,
                        }),
                        ConstVal::Enum { idx, .. } => {
                            let ew = width_hint.unwrap_or(1).max(1);
                            // For std_logic/std_ulogic ('0' => 2, '1' => 3), map cleanly to 1-bit #b0/#b1!
                            let val_u = if ew == 1 && matches!(*idx, 2 | 3) {
                                (*idx - 2) as u64
                            } else {
                                *idx as u64
                            };
                            Some(BvExpr {
                                term: bv_const(val_u, ew),
                                width: ew,
                                is_bool: false,
                                signed: false,
                            })
                        }
                        ConstVal::Logic(c) => {
                            let b = if matches!(c, '1' | 'H' | 'h') { 1u64 } else { 0u64 };
                            Some(BvExpr {
                                term: bv_const(b, 1),
                                width: 1,
                                is_bool: false,
                                signed: false,
                            })
                        }
                        ConstVal::Bits(s) | ConstVal::Str(s) => {
                            let clean: String = s
                                .chars()
                                .filter(|&c| c != '_')
                                .map(|c| match c {
                                    '1' | 'H' | 'h' => '1',
                                    '0' | 'L' | 'l' => '0',
                                    other => other,
                                })
                                .collect();
                            if !clean.is_empty() && clean.chars().all(|c| c == '0' || c == '1') {
                                Some(BvExpr {
                                    width: clean.len(),
                                    term: format!("#b{clean}"),
                                    is_bool: false,
                                    signed: false,
                                })
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                }
                if let Some((idx, _)) = self.design.resolve_enum(self.inst, *sym) {
                    let w = width_hint.unwrap_or(8).max(1);
                    return Some(BvExpr {
                        term: bv_const(*idx as u64, w),
                        width: w,
                        is_bool: false,
                        signed: false,
                    });
                }
                match self.design.interner.resolve(*sym) {
                    "true" => Some(BvExpr {
                        term: "true".to_owned(),
                        width: 1,
                        is_bool: true,
                        signed: false,
                    }),
                    "false" => Some(BvExpr {
                        term: "false".to_owned(),
                        width: 1,
                        is_bool: true,
                        signed: false,
                    }),
                    _ => None,
                }
            }
            Expr::Aggregate(elems) => {
                if elems.len() == 1 && elems[0].choices.iter().any(|c| matches!(c, Choice::Others))
                {
                    let w = width_hint.unwrap_or(1).max(1);
                    let ev = self.lower_expr(elems[0].value, Some(1))?;
                    if ev.width == 1 && (ev.term == "#b1" || ev.term == "#b0" || ev.term == "true" || ev.term == "false") {
                        let fill_one = ev.term == "#b1" || ev.term == "true";
                        let bits = if fill_one {
                            "1".repeat(w)
                        } else {
                            "0".repeat(w)
                        };
                        return Some(BvExpr {
                            term: format!("#b{bits}"),
                            width: w,
                            is_bool: false,
                            signed: false,
                        });
                    }
                    // Dynamic fill `(others => i_din)` or nested `(others => (others => '0'))`!
                    if ev.width == 1 {
                        let b = ev.as_bv(1);
                        let mut acc = b.clone();
                        for _ in 1..w {
                            acc = format!("(concat {b} {acc})");
                        }
                        return Some(BvExpr {
                            term: acc,
                            width: w,
                            is_bool: false,
                            signed: false,
                        });
                    }
                    if w.is_multiple_of(ev.width) {
                        let reps = w / ev.width;
                        let chunk = ev.as_bv(ev.width);
                        let mut acc = chunk.clone();
                        for _ in 1..reps {
                            acc = format!("(concat {chunk} {acc})");
                        }
                        return Some(BvExpr {
                            term: acc,
                            width: w,
                            is_bool: false,
                            signed: false,
                        });
                    }
                }
                // Pure positional aggregate `(a, b, c)` -> concat
                if !elems.is_empty() && elems.iter().all(|e| e.choices.is_empty()) {
                    let mut parts = Vec::with_capacity(elems.len());
                    let mut total_w = 0usize;
                    for e in elems {
                        let v = self.lower_expr(e.value, Some(1))?;
                        total_w += v.width;
                        parts.push(v.as_bv(v.width));
                    }
                    let mut acc = parts.pop()?;
                    while let Some(p) = parts.pop() {
                        acc = format!("(concat {p} {acc})");
                    }
                    return Some(BvExpr {
                        term: acc,
                        width: total_w,
                        is_bool: false,
                        signed: false,
                    });
                }
                // Mixed positional + `others` (`('1', others => '0')`)
                if elems.len() >= 2
                    && let Some(w) = width_hint
                    && elems.last().is_some_and(|e| e.choices.iter().any(|c| matches!(c, Choice::Others)))
                    && elems[..elems.len() - 1].iter().all(|e| e.choices.is_empty())
                {
                    let mut parts = Vec::new();
                    let mut used = 0usize;
                    for e in &elems[..elems.len() - 1] {
                        let v = self.lower_expr(e.value, Some(1))?;
                        used += v.width;
                        parts.push(v.as_bv(v.width));
                    }
                    if used <= w {
                        let rem = w - used;
                        if rem > 0 {
                            let fill = self.lower_expr(elems.last().unwrap().value, Some(1))?;
                            let fb = fill.as_bv(1);
                            for _ in 0..rem {
                                parts.push(fb.clone());
                            }
                        }
                        let mut acc = parts.pop()?;
                        while let Some(p) = parts.pop() {
                            acc = format!("(concat {p} {acc})");
                        }
                        return Some(BvExpr {
                            term: acc,
                            width: w,
                            is_bool: false,
                            signed: false,
                        });
                    }
                }
                None
            }
            Expr::Unary { op, rhs } => {
                if matches!(op, UnaryOp::Minus | UnaryOp::Plus)
                    && let Some(iv) = self.eval_const_int(expr_id)
                {
                    let signed = iv < 0 || matches!(op, UnaryOp::Minus);
                    let req_w = min_int_bits(iv, signed);
                    let w = width_hint.unwrap_or(32).max(req_w).max(1);
                    return Some(BvExpr {
                        term: bv_const_i128(iv, w),
                        width: w,
                        is_bool: false,
                        signed,
                    });
                }
                let r = self.lower_expr(*rhs, width_hint)?;
                match op {
                    UnaryOp::Not => {
                        if r.is_bool {
                            Some(BvExpr {
                                term: format!("(not {})", r.term),
                                width: 1,
                                is_bool: true,
                                signed: false,
                            })
                        } else {
                            Some(BvExpr {
                                term: format!("(bvnot {})", r.term),
                                width: r.width,
                                is_bool: false,
                                signed: r.signed,
                            })
                        }
                    }
                    UnaryOp::Minus => Some(BvExpr {
                        term: format!("(bvneg {})", r.term),
                        width: r.width,
                        is_bool: false,
                        signed: true,
                    }),
                    UnaryOp::RedAnd
                    | UnaryOp::RedOr
                    | UnaryOp::RedXor
                    | UnaryOp::RedNand
                    | UnaryOp::RedNor
                    | UnaryOp::RedXnor => {
                        let rb = r.as_bv(r.width);
                        let mut acc = format!("((_ extract 0 0) {rb})");
                        let bop = match op {
                            UnaryOp::RedAnd | UnaryOp::RedNand => "bvand",
                            UnaryOp::RedOr | UnaryOp::RedNor => "bvor",
                            _ => "bvxor",
                        };
                        for k in 1..r.width {
                            acc = format!("({bop} {acc} ((_ extract {k} {k}) {rb}))");
                        }
                        if matches!(op, UnaryOp::RedNand | UnaryOp::RedNor | UnaryOp::RedXnor) {
                            acc = format!("(bvnot {acc})");
                        }
                        Some(BvExpr {
                            term: acc,
                            width: 1,
                            is_bool: false,
                            signed: false,
                        })
                    }
                    _ => Some(r),
                }
            }
            Expr::Binary { op, lhs, rhs } => match op {
                BinaryOp::Eq
                | BinaryOp::QEq
                | BinaryOp::Neq
                | BinaryOp::QNeq
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge => self.lower_rel_op(*op, *lhs, *rhs),
                BinaryOp::Concat => {
                    let l = self.lower_expr(*lhs, None)?;
                    let r = self.lower_expr(*rhs, None)?;
                    let w = l.width + r.width;
                    Some(self.arena.intern_bv(BvExpr {
                        term: format!("(concat {} {})", l.as_bv(l.width), r.as_bv(r.width)),
                        width: w,
                        is_bool: false,
                        signed: false,
                    }))
                }
                BinaryOp::Mul => {
                    let l_int = self.eval_const_int(*lhs);
                    let r_int = self.eval_const_int(*rhs);
                    let (l, r) = match (l_int.is_some(), r_int.is_some()) {
                        (false, true) => {
                            let l = self.lower_expr(*lhs, None)?;
                            let r = self.lower_expr(*rhs, Some(l.width))?;
                            (l, r)
                        }
                        (true, false) => {
                            let r = self.lower_expr(*rhs, None)?;
                            let l = self.lower_expr(*lhs, Some(r.width))?;
                            (l, r)
                        }
                        _ => {
                            let l = self.lower_expr(*lhs, None)?;
                            let r = self.lower_expr(*rhs, Some(l.width))?;
                            (l, r)
                        }
                    };
                    let w = l.width + r.width;
                    let signed = l.signed || r.signed;
                    Some(self.arena.intern_bv(BvExpr {
                        term: format!("(bvmul {} {})", l.as_bv(w), r.as_bv(w)),
                        width: w,
                        is_bool: false,
                        signed,
                    }))
                }
                BinaryOp::And
                | BinaryOp::Or
                | BinaryOp::Xor
                | BinaryOp::Nand
                | BinaryOp::Nor
                | BinaryOp::Xnor => {
                    let l_raw = self.lower_expr(*lhs, width_hint);
                    let l_w = l_raw.as_ref().map(|x| x.width).or(width_hint);
                    let r_raw = self.lower_expr(*rhs, l_w);
                    let r_w = r_raw.as_ref().map(|x| x.width).or(width_hint);
                    let l = l_raw.or_else(|| self.lower_expr(*lhs, r_w))?;
                    let r = r_raw?;
                    if l.is_bool || r.is_bool {
                        let lb = self.arena.intern_term(l.as_bool(), 1, true);
                        let rb = self.arena.intern_term(r.as_bool(), 1, true);
                        let term = match op {
                            BinaryOp::And => format!("(and {lb} {rb})"),
                            BinaryOp::Or => format!("(or {lb} {rb})"),
                            BinaryOp::Xor => format!("(xor {lb} {rb})"),
                            BinaryOp::Nand => format!("(not (and {lb} {rb}))"),
                            BinaryOp::Nor => format!("(not (or {lb} {rb}))"),
                            BinaryOp::Xnor => format!("(= {lb} {rb})"),
                            _ => format!("(and {lb} {rb})"),
                        };
                        Some(self.arena.intern_bv(BvExpr {
                            term,
                            width: 1,
                            is_bool: true,
                            signed: false,
                        }))
                    } else {
                        let w = l.width.max(r.width);
                        let lb = self.arena.intern_term(l.as_bv(w), w, false);
                        let rb = self.arena.intern_term(r.as_bv(w), w, false);
                        let term = match op {
                            BinaryOp::And => format!("(bvand {lb} {rb})"),
                            BinaryOp::Or => format!("(bvor {lb} {rb})"),
                            BinaryOp::Xor => format!("(bvxor {lb} {rb})"),
                            BinaryOp::Nand => format!("(bvnot (bvand {lb} {rb}))"),
                            BinaryOp::Nor => format!("(bvnot (bvor {lb} {rb}))"),
                            BinaryOp::Xnor => format!("(bvnot (bvxor {lb} {rb}))"),
                            _ => format!("(bvand {lb} {rb})"),
                        };
                        Some(self.arena.intern_bv(BvExpr {
                            term,
                            width: w,
                            is_bool: false,
                            signed: l.signed,
                        }))
                    }
                }
                BinaryOp::Add | BinaryOp::Sub => {
                    let l_raw = self.lower_expr(*lhs, width_hint);
                    let l_w = l_raw.as_ref().map(|x| x.width).or(width_hint);
                    let r_raw = self.lower_expr(*rhs, l_w);
                    let r_w = r_raw.as_ref().map(|x| x.width).or(width_hint);
                    let l = l_raw.or_else(|| self.lower_expr(*lhs, r_w))?;
                    let r = r_raw?;
                    let w = l.width.max(r.width);
                    let sop = match op {
                        BinaryOp::Add => "bvadd",
                        BinaryOp::Sub => "bvsub",
                        _ => "bvadd",
                    };
                    Some(self.arena.intern_bv(BvExpr {
                        term: format!("({sop} {} {})", l.as_bv(w), r.as_bv(w)),
                        width: w,
                        is_bool: false,
                        signed: l.signed || r.signed,
                    }))
                }
                BinaryOp::Sll | BinaryOp::Srl | BinaryOp::Sla | BinaryOp::Sra => {
                    let l = self.lower_expr(*lhs, width_hint)?;
                    let r = self.lower_expr(*rhs, Some(l.width))?;
                    let sop = match op {
                        BinaryOp::Sll | BinaryOp::Sla => "bvshl",
                        BinaryOp::Srl => "bvlshr",
                        BinaryOp::Sra => if l.signed { "bvashr" } else { "bvlshr" },
                        _ => "bvshl",
                    };
                    Some(BvExpr {
                        term: format!("({sop} {} {})", l.as_bv(l.width), r.as_bv(l.width)),
                        width: l.width,
                        is_bool: false,
                        signed: l.signed,
                    })
                }
                _ => None,
            },
            Expr::IndexedOrCall { prefix, args } => {
                if let Expr::Name(sym) = self.hir.expr(*prefix).kind {
                    let fname = self.design.interner.resolve(sym);
                    match fname {
                        "std_logic_vector" | "std_ulogic_vector" | "unsigned" | "to_x01"
                        | "to_ux01" | "to_01" | "to_stdlogicvector" => {
                            let ae = args.first()?.actual?;
                            let mut v = self.lower_expr(ae, width_hint)?;
                            if fname != "to_x01" && fname != "to_ux01" && fname != "to_01" {
                                v.signed = false;
                            }
                            return Some(v);
                        }
                        "shift_left" | "shift_right" if args.len() >= 2 => {
                            let v_e = args[0].actual?;
                            let sh_e = args[1].actual?;
                            let inner = self.lower_expr(v_e, width_hint)?;
                            let sh = self.lower_expr(sh_e, Some(inner.width))?;
                            let sop = if fname == "shift_left" {
                                "bvshl"
                            } else if inner.signed {
                                "bvashr"
                            } else {
                                "bvlshr"
                            };
                            return Some(BvExpr {
                                term: format!(
                                    "({sop} {} {})",
                                    inner.as_bv(inner.width),
                                    sh.as_bv(inner.width)
                                ),
                                width: inner.width,
                                is_bool: false,
                                signed: inner.signed,
                            });
                        }
                        "to_integer" => {
                            let ae = args.first()?.actual?;
                            return self.lower_expr(ae, None);
                        }
                        "signed" => {
                            let ae = args.first()?.actual?;
                            let mut v = self.lower_expr(ae, width_hint)?;
                            v.signed = true;
                            return Some(v);
                        }
                        "integer" | "natural" | "positive" => {
                            let ae = args.first()?.actual?;
                            let v = self.lower_expr(ae, None)?;
                            let target_w = v.width.max(32);
                            return Some(BvExpr {
                                term: v.as_bv(target_w),
                                width: target_w,
                                is_bool: false,
                                signed: fname == "integer",
                            });
                        }
                        "to_unsigned" | "to_signed" | "resize" if args.len() >= 2 => {
                            let v_e = args[0].actual?;
                            let w_e = args[1].actual?;
                            let target_w = self.eval_static_int(w_e)?.max(1) as usize;
                            let hint = if fname == "resize" {
                                None
                            } else {
                                Some(target_w)
                            };
                            let inner = self.lower_expr(v_e, hint)?;
                            let res_signed = if fname == "resize" {
                                inner.signed
                            } else {
                                fname == "to_signed"
                            };
                            return Some(BvExpr {
                                term: inner.as_bv(target_w),
                                width: target_w,
                                is_bool: false,
                                signed: res_signed,
                            });
                        }
                        _ => {}
                    }
                }
                // 2D bounded memory word read (`r_mem(addr)`) OR 1D bit read (`sig(k)` static or dynamic)
                let is_array_prefix = match &self.hir.expr(*prefix).kind {
                    Expr::Name(sym) => {
                        self.locals.contains_key(sym)
                            || self.design.resolve_signal(self.inst, *sym).is_some()
                    }
                    _ => true,
                };
                if args.len() == 1 && is_array_prefix {
                    let idx_e = args[0].actual?;
                    if let Some(sid) = resolve_target_sig(self.design, self.inst, self.hir, *prefix)
                        && let Some(bv) = &self.sig_bvs[sid.0 as usize]
                        && let Some(a2) = bv.arr2d
                    {
                        let base_term = format!("{}_{}", bv.smt_base, self.cycle);
                        if let Some(idx_i) = self.eval_static_int(idx_e) {
                            let elem_off = map_vhdl_bit_index(idx_i, a2.dir, a2.right, a2.depth)?;
                            let lo = elem_off * a2.elem_w;
                            let hi = lo + a2.elem_w - 1;
                            return Some(BvExpr {
                                term: format!("((_ extract {hi} {lo}) {base_term})"),
                                width: a2.elem_w,
                                is_bool: false,
                                signed: a2.elem_signed,
                            });
                        }
                        let idx_bv = self.arena.intern_bv(self.lower_expr(idx_e, None)?);
                        let iw = idx_bv
                            .width
                            .max(min_int_bits(a2.left as i128, a2.left < 0))
                            .max(min_int_bits(a2.right as i128, a2.right < 0));
                        let idx_term = self.arena.intern_term(idx_bv.as_bv(iw), iw, false);
                        let mut acc = format!("((_ extract {} 0) {base_term})", a2.elem_w - 1);
                        for elem_off in 1..a2.depth {
                            let vhdl_i = match a2.dir {
                                Dir::Downto => a2.right + (elem_off as i64),
                                Dir::To => a2.right - (elem_off as i64),
                            };
                            let lo = elem_off * a2.elem_w;
                            let hi = lo + a2.elem_w - 1;
                            let word = format!("((_ extract {hi} {lo}) {base_term})");
                            acc = format!(
                                "(ite (= {idx_term} {}) {word} {acc})",
                                bv_const_i128(vhdl_i as i128, iw)
                            );
                        }
                        return Some(self.arena.intern_bv(BvExpr {
                            term: acc,
                            width: a2.elem_w,
                            is_bool: false,
                            signed: a2.elem_signed,
                        }));
                    }
                    let base = self.arena.intern_bv(self.lower_expr(*prefix, None)?);
                    let (_left, arr_dir, right) = self.prefix_array_bounds(*prefix, base.width)?;
                    if let Some(bit_i) = self.eval_static_int(idx_e) {
                        let bit_u = map_vhdl_bit_index(bit_i, arr_dir, right, base.width)?;
                        return Some(BvExpr {
                            term: format!("((_ extract {bit_u} {bit_u}) {})", base.term),
                            width: 1,
                            is_bool: false,
                            signed: false,
                        });
                    }
                    // Dynamic single-bit index read `sig(to_integer(idx))`
                    let idx_bv = self.arena.intern_bv(self.lower_expr(idx_e, None)?);
                    let iw = idx_bv.width.max(8);
                    let idx_term = self.arena.intern_term(idx_bv.as_bv(iw), iw, false);
                    let mut acc = format!("((_ extract 0 0) {})", base.term);
                    for bit_u in 1..base.width {
                        let vhdl_i = match arr_dir {
                            Dir::Downto => right + (bit_u as i64),
                            Dir::To => right - (bit_u as i64),
                        };
                        let eq = format!("(= {idx_term} {})", bv_const_i128(vhdl_i as i128, iw));
                        acc = format!("(ite {eq} ((_ extract {bit_u} {bit_u}) {}) {acc})", base.term);
                    }
                    return Some(self.arena.intern_bv(BvExpr {
                        term: acc,
                        width: 1,
                        is_bool: false,
                        signed: false,
                    }));
                }
                if let Expr::Name(sym) = self.hir.expr(*prefix).kind
                    && let Some(ret) = self.call_user_function(sym, args, width_hint)
                {
                    return Some(ret);
                }
                None
            }
            Expr::Attr { prefix, attr, .. } => {
                let aname = self.design.interner.resolve(*attr);
                let base = self.lower_expr(*prefix, None)?;
                let (l, _d, r) = self.prefix_array_bounds(*prefix, base.width)?;
                let v = match aname {
                    "length" => base.width as i128,
                    "left" => l as i128,
                    "right" => r as i128,
                    "high" => l.max(r) as i128,
                    "low" => l.min(r) as i128,
                    _ => return None,
                };
                let w = width_hint.unwrap_or(32).max(min_int_bits(v, v < 0)).max(1);
                Some(BvExpr {
                    term: bv_const_i128(v, w),
                    width: w,
                    is_bool: false,
                    signed: v < 0,
                })
            }
            Expr::Slice { prefix, range } => {
                let base = self.lower_expr(*prefix, None)?;
                let (_left, arr_dir, right) = self.prefix_array_bounds(*prefix, base.width)?;
                if let forkline_hir::RangeHir::Bounds { lhs, dir, rhs, .. } = range {
                    if *dir != arr_dir {
                        return None;
                    }
                    let l = self.eval_static_int(*lhs)?;
                    let r = self.eval_static_int(*rhs)?;
                    let hi = map_vhdl_bit_index(l, arr_dir, right, base.width)?;
                    let lo = map_vhdl_bit_index(r, arr_dir, right, base.width)?;
                    if hi >= lo {
                        return Some(BvExpr {
                            term: format!("((_ extract {hi} {lo}) {})", base.term),
                            width: hi - lo + 1,
                            is_bool: false,
                            signed: base.signed,
                        });
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn prefix_array_bounds(&self, expr_id: ExprId, width: usize) -> Option<(i64, Dir, i64)> {
        match &self.hir.expr(expr_id).kind {
            Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } => {
                self.prefix_array_bounds(*inner, width)
            }
            Expr::Name(sym) => {
                if let Some(&b) = self.local_bounds.get(sym) {
                    return Some(b);
                }
                if self.locals.contains_key(sym) {
                    return Some((width.saturating_sub(1) as i64, Dir::Downto, 0));
                }
                if let Some(sid) = self.design.resolve_signal(self.inst, *sym) {
                    return match self.design.signal(sid).layout {
                        ValueLayout::Array {
                            left, dir, right, ..
                        } => Some((left, dir, right)),
                        _ => None,
                    };
                }
                None
            }
            Expr::IndexedOrCall { prefix, args } if args.len() == 1 => {
                if let Expr::Name(sym) = self.hir.expr(*prefix).kind {
                    let fname = self.design.interner.resolve(sym);
                    if matches!(
                        fname,
                        "unsigned" | "signed" | "std_logic_vector" | "std_ulogic_vector"
                    ) && let Some(ae) = args[0].actual
                    {
                        return self.prefix_array_bounds(ae, width);
                    }
                }
                Some((width.saturating_sub(1) as i64, Dir::Downto, 0))
            }
            _ => Some((width.saturating_sub(1) as i64, Dir::Downto, 0)),
        }
    }

    fn eval_static_bool(&self, expr_id: ExprId) -> Option<bool> {
        match &self.hir.expr(expr_id).kind {
            Expr::Paren(e) | Expr::Qualified { expr: e, .. } => self.eval_static_bool(*e),
            Expr::Name(sym) => {
                if let Some(lv) = self.locals.get(sym) {
                    if lv.is_bool && lv.term == "true" {
                        return Some(true);
                    }
                    if lv.is_bool && lv.term == "false" {
                        return Some(false);
                    }
                }
                if let Some(ConstVal::Bool(b)) = self.design.resolve_const(self.inst, *sym) {
                    return Some(*b);
                }
                match self.design.interner.resolve(*sym) {
                    "true" => Some(true),
                    "false" => Some(false),
                    _ => None,
                }
            }
            Expr::Unary {
                op: UnaryOp::Not,
                rhs,
            } => Some(!self.eval_static_bool(*rhs)?),
            Expr::Binary { op, lhs, rhs } => match op {
                BinaryOp::And => Some(self.eval_static_bool(*lhs)? && self.eval_static_bool(*rhs)?),
                BinaryOp::Or => Some(self.eval_static_bool(*lhs)? || self.eval_static_bool(*rhs)?),
                BinaryOp::Eq | BinaryOp::Neq | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                    let a = self.eval_const_int(*lhs)?;
                    let b = self.eval_const_int(*rhs)?;
                    Some(match op {
                        BinaryOp::Eq => a == b,
                        BinaryOp::Neq => a != b,
                        BinaryOp::Lt => a < b,
                        BinaryOp::Le => a <= b,
                        BinaryOp::Gt => a > b,
                        BinaryOp::Ge => a >= b,
                        _ => unreachable!(),
                    })
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn eval_const_int(&self, expr_id: ExprId) -> Option<i128> {
        match &self.hir.expr(expr_id).kind {
            Expr::IntLit(n) => Some(*n as i128),
            Expr::Paren(inner) | Expr::Qualified { expr: inner, .. } => self.eval_const_int(*inner),
            Expr::Unary {
                op: UnaryOp::Minus,
                rhs,
            } => Some(-self.eval_const_int(*rhs)?),
            Expr::Unary {
                op: UnaryOp::Plus,
                rhs,
            } => self.eval_const_int(*rhs),
            Expr::Name(sym) => {
                if let Some(lv) = self.locals.get(sym) {
                    return eval_const_bv_literal(&lv.term, lv.signed);
                }
                if self.design.resolve_signal(self.inst, *sym).is_some() {
                    return None;
                }
                match self.design.resolve_const(self.inst, *sym) {
                    Some(ConstVal::Int(n)) => Some(*n as i128),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn eval_static_int(&self, expr_id: ExprId) -> Option<i64> {
        match &self.hir.expr(expr_id).kind {
            Expr::IntLit(n) => Some(*n),
            Expr::Paren(e) | Expr::Qualified { expr: e, .. } => self.eval_static_int(*e),
            Expr::Unary {
                op: UnaryOp::Minus,
                rhs,
            } => self.eval_static_int(*rhs)?.checked_neg(),
            Expr::Unary {
                op: UnaryOp::Plus,
                rhs,
            } => self.eval_static_int(*rhs),
            Expr::Name(sym) => {
                if let Some(lv) = self.locals.get(sym) {
                    return eval_const_bv_literal(&lv.term, lv.signed)
                        .and_then(|v| i64::try_from(v).ok());
                }
                match self.design.resolve_const(self.inst, *sym) {
                    Some(ConstVal::Int(n)) => Some(*n),
                    _ => None,
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                let a = self.eval_static_int(*lhs)?;
                let b = self.eval_static_int(*rhs)?;
                match op {
                    BinaryOp::Add => a.checked_add(b),
                    BinaryOp::Sub => a.checked_sub(b),
                    BinaryOp::Mul => a.checked_mul(b),
                    BinaryOp::Div if b != 0 => a.checked_div(b),
                    _ => None,
                }
            }
            Expr::Attr { prefix, attr, .. } => {
                let aname = self.design.interner.resolve(*attr);
                let base_w = self.lower_expr(*prefix, None)?.width;
                let (l, _d, r) = self.prefix_array_bounds(*prefix, base_w)?;
                match aname {
                    "length" => Some(base_w as i64),
                    "left" => Some(l),
                    "right" => Some(r),
                    "high" => Some(l.max(r)),
                    "low" => Some(l.min(r)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn call_user_function(
        &self,
        func_sym: Symbol,
        args: &[forkline_hir::Assoc],
        _width_hint: Option<usize>,
    ) -> Option<BvExpr> {
        if self.call_depth >= 8 {
            return None;
        }
        let mut candidates: Vec<(usize, &Decl)> = Vec::new();
        let mut cur = self.inst;
        loop {
            let inst_obj = &self.design.instances[cur.0 as usize];
            if let Some(list) = inst_obj.local_funcs.get(&func_sym) {
                for (fidx, decl) in list {
                    candidates.push((*fidx, decl));
                }
            }
            if !inst_obj.is_generate_scope {
                break;
            }
            let Some(p) = inst_obj.parent else {
                break;
            };
            cur = p;
        }
        if let Some(list) = self.design.pkg_subprograms.get(&func_sym) {
            for (fidx, decl) in list {
                candidates.push((*fidx, decl));
            }
        }

        for (fn_fidx, decl) in candidates {
            let Decl::Subprogram {
                params,
                ret,
                decls,
                body: Some(body_stmts),
                ..
            } = decl
            else {
                continue;
            };
            let mut flat_params = Vec::new();
            for p in params {
                for &nm in &p.names {
                    flat_params.push((nm, &p.subtype, p.default));
                }
            }
            if args.len() > flat_params.len() {
                continue;
            }
            let mut child_locals: HashMap<Symbol, BvExpr> = HashMap::new();
            let mut child_bounds: HashMap<Symbol, (i64, Dir, i64)> = HashMap::new();
            let mut bound_count = 0usize;
            for (idx, a) in args.iter().enumerate() {
                let target_idx = if let Some(fe) = a.formal
                    && let Expr::Name(fsym) = self.hir.expr(fe).kind
                {
                    flat_params.iter().position(|(nm, _, _)| *nm == fsym)
                } else {
                    Some(idx)
                };
                let Some(ti) = target_idx else { continue };
                let Some(ae) = a.actual else { continue };
                let (p_sym, p_sub, _) = flat_params[ti];
                let formal_bounds = p_sub
                    .index_constraints
                    .first()
                    .and_then(|d| d.first())
                    .and_then(|r| match r {
                        RangeHir::Bounds { lhs, dir, rhs, .. } => {
                            let fn_hir = &self.design.hir_files[fn_fidx];
                            let tmp_ctx = SmtCtx {
                                design: self.design,
                                sig_bvs: self.sig_bvs,
                                inst: self.inst,
                                hir: fn_hir,
                                cycle: self.cycle,
                                locals: HashMap::new(),
                                local_bounds: HashMap::new(),
                                proc_var_written: HashMap::new(),
                                arena: self.arena,
                                call_depth: self.call_depth + 1,
                                in_function: true,
                                ret_val: None,
                                ret_guard: None,
                                warnings: &mut Vec::new(),
                            };
                            Some((
                                tmp_ctx.eval_static_int(*lhs)?,
                                *dir,
                                tmp_ctx.eval_static_int(*rhs)?,
                            ))
                        }
                        _ => None,
                    });
                let hint_w = formal_bounds.map(|(l, d, r)| match d {
                    Dir::To => (r - l + 1).max(1) as usize,
                    Dir::Downto => (l - r + 1).max(1) as usize,
                });
                let Some(val) = self.lower_expr(ae, hint_w) else {
                    break;
                };
                let actual_b = formal_bounds
                    .or_else(|| self.prefix_array_bounds(ae, val.width))
                    .unwrap_or((val.width.saturating_sub(1) as i64, Dir::Downto, 0));
                child_locals.insert(p_sym, self.arena.intern_bv(val));
                child_bounds.insert(p_sym, actual_b);
                bound_count += 1;
            }
            if bound_count != args.len() || args.len() < flat_params.len() {
                continue;
            }

            let mut fn_warnings = Vec::new();
            let fn_hir = &self.design.hir_files[fn_fidx];
            let ret_opt = {
                let mut child = SmtCtx {
                    design: self.design,
                    sig_bvs: self.sig_bvs,
                    inst: self.inst,
                    hir: fn_hir,
                    cycle: self.cycle,
                    locals: child_locals,
                    local_bounds: child_bounds,
                proc_var_written: HashMap::new(),
                    arena: self.arena,
                    call_depth: self.call_depth + 1,
                    in_function: true,
                    ret_val: None,
                    ret_guard: None,
                    warnings: &mut fn_warnings,
                };
                child.seed_proc_decls(decls);
                let mut dummy_sigs = BTreeMap::new();
                child.sym_exec_stmts(body_stmts, None, &mut dummy_sigs);
                child.ret_val
            };
            if fn_warnings.is_empty()
                && let Some(mut rv) = ret_opt
            {
                if let Some(rt_sym) = ret.as_ref().and_then(|v| v.last()) {
                    let rtn = self.design.interner.resolve(*rt_sym);
                    if matches!(rtn, "natural" | "positive" | "unsigned") {
                        rv.signed = false;
                    } else if matches!(rtn, "integer" | "signed") {
                        rv.signed = true;
                    }
                }
                return Some(self.arena.intern_bv(rv));
            }
        }
        None
    }
}

fn combine_guard(outer: Option<&str>, inner: &str) -> String {
    match outer {
        Some(o) => format!("(and {o} {inner})"),
        None => inner.to_owned(),
    }
}

pub(crate) fn seq_stmt_tag(s: &SeqStmt) -> &'static str {
    match s {
        SeqStmt::SigAssign { .. } => "signal_assign",
        SeqStmt::VarAssign { .. } => "var_assign",
        SeqStmt::If { .. } => "if",
        SeqStmt::Case { .. } => "case",
        SeqStmt::Loop { .. } => "loop",
        SeqStmt::Wait { .. } => "wait",
        SeqStmt::Return { .. } => "return",
        SeqStmt::Exit { .. } => "exit",
        SeqStmt::Next { .. } => "next",
        SeqStmt::Assert { .. } => "assert",
        SeqStmt::Report { .. } => "report",
        SeqStmt::Null { .. } => "null",
        _ => "proc_call",
    }
}

#[allow(clippy::type_complexity)]
pub(crate) fn sig_layout_to_bv(
    layout: &ValueLayout,
    is_signed: bool,
    is_boolean: bool,
) -> Option<(usize, bool, Vec<String>, Option<Array2dBv>)> {
    match layout {
        ValueLayout::Logic9 => Some((1, false, Vec::new(), None)),
        ValueLayout::Scalar { bits, .. } => {
            if is_boolean {
                Some((1, false, Vec::new(), None))
            } else if *bits >= 1 && *bits <= 64 {
                Some((*bits, true, Vec::new(), None))
            } else {
                None
            }
        }
        ValueLayout::Enum { variants } => {
            let n = variants.len().max(2);
            let w = (usize::BITS - (n - 1).leading_zeros()).max(1) as usize;
            Some((w, false, variants.clone(), None))
        }
        ValueLayout::Array {
            left,
            dir,
            right,
            elem,
            ..
        } if matches!(**elem, ValueLayout::Logic9) => {
            let len = match dir {
                Dir::To => (right - left + 1).max(1) as usize,
                Dir::Downto => (left - right + 1).max(1) as usize,
            };
            if len <= 256 {
                Some((len, is_signed, Vec::new(), None))
            } else {
                None
            }
        }
        ValueLayout::Array {
            left,
            dir,
            right,
            elem,
            ..
        } => {
            if let ValueLayout::Array {
                left: il,
                dir: idir,
                right: ir,
                elem: inner,
                ..
            } = elem.as_ref()
                && matches!(**inner, ValueLayout::Logic9)
            {
                let depth = match dir {
                    Dir::To => (right - left + 1).max(1) as usize,
                    Dir::Downto => (left - right + 1).max(1) as usize,
                };
                let elem_w = match idir {
                    Dir::To => (ir - il + 1).max(1) as usize,
                    Dir::Downto => (il - ir + 1).max(1) as usize,
                };
                if let Some(total) = depth.checked_mul(elem_w)
                    && total <= 4096
                {
                    return Some((
                        total,
                        false,
                        Vec::new(),
                        Some(Array2dBv {
                            depth,
                            elem_w,
                            left: *left,
                            dir: *dir,
                            right: *right,
                            elem_signed: is_signed,
                        }),
                    ));
                }
            }
            None
        }
        _ => None,
    }
}

/// Collision-free injective mapping from an elaborated VHDL hierarchical path to a valid
/// SMT-LIB2 / BTOR2 simple identifier (`_` -> `__`, `.` -> `_d_`, other chars -> `_x{hex}_`).
pub(crate) fn sanitize_smt_ident(path: &str) -> String {
    let mut s = String::with_capacity(path.len() + 8);
    s.push('s');
    for ch in path.chars() {
        if ch.is_ascii_alphanumeric() {
            s.push(ch);
        } else if ch == '_' {
            s.push_str("__");
        } else if ch == '.' {
            s.push_str("_d_");
        } else {
            let _ = write!(s, "_x{:x}_", ch as u32);
        }
    }
    s
}

fn legacy_sanitize_smt_ident(path: &str) -> String {
    let mut s = String::from("s");
    for ch in path.chars() {
        if ch.is_ascii_alphanumeric() {
            s.push(ch);
        } else {
            s.push('_');
        }
    }
    s
}

pub(crate) fn min_int_bits(val: i128, signed: bool) -> usize {
    if signed {
        let mag = if val < 0 {
            (!val) as u128
        } else {
            val as u128
        };
        if mag == 0 {
            1
        } else {
            (128 - mag.leading_zeros() + 1) as usize
        }
    } else {
        let u = val.max(0) as u128;
        if u <= 1 {
            1
        } else {
            (128 - u.leading_zeros()) as usize
        }
    }
}

pub(crate) fn bits_i128(val: i128, width: usize) -> String {
    let w = width.max(1);
    let mut bits = String::with_capacity(w);
    let fill = if val < 0 { '1' } else { '0' };
    for i in (0..w).rev() {
        if i < 128 {
            let bit = ((val as u128) >> i) & 1;
            bits.push(if bit == 1 { '1' } else { '0' });
        } else {
            bits.push(fill);
        }
    }
    bits
}

pub(crate) fn bv_const_i128(val: i128, width: usize) -> String {
    format!("#b{}", bits_i128(val, width))
}

fn bv_const(val: u64, width: usize) -> String {
    bv_const_i128(val as i128, width)
}

fn resize_bv(term: &str, from_w: usize, to_w: usize, signed: bool) -> String {
    let to_w = to_w.max(1);
    if from_w == to_w {
        term.to_owned()
    } else if to_w > from_w {
        let diff = to_w - from_w;
        let op = if signed { "sign_extend" } else { "zero_extend" };
        format!("((_ {op} {diff}) {term})")
    } else if signed {
        let sign_idx = from_w - 1;
        if to_w == 1 {
            format!("((_ extract {sign_idx} {sign_idx}) {term})")
        } else {
            let low_hi = to_w - 2;
            format!(
                "(concat ((_ extract {sign_idx} {sign_idx}) {term}) ((_ extract {low_hi} 0) {term}))"
            )
        }
    } else {
        format!("((_ extract {} 0) {term})", to_w - 1)
    }
}

pub(crate) fn parse_vhdl_bitstring_bv(raw: &str) -> Option<BvExpr> {
    let low = raw.trim().to_ascii_lowercase();
    let q = low.find('"')?;
    let base_prefix = &low[..q];
    let body = low[q + 1..].strip_suffix('"')?;
    let mut bits = String::new();
    let radix = if base_prefix.contains('x') {
        16
    } else if base_prefix.contains('o') {
        8
    } else {
        2
    };
    for ch in body.chars() {
        if ch == '_' {
            continue;
        }
        let d = ch.to_digit(radix)?;
        let nb = match radix {
            16 => 4,
            8 => 3,
            _ => 1,
        };
        for b in (0..nb).rev() {
            bits.push(if ((d >> b) & 1) == 1 { '1' } else { '0' });
        }
    }
    if bits.is_empty() {
        return None;
    }
    Some(BvExpr {
        width: bits.len(),
        term: format!("#b{bits}"),
        is_bool: false,
        signed: base_prefix.starts_with('s'),
    })
}

pub(crate) fn resolve_sig_path(design: &ElaboratedDesign, raw: &str) -> Option<SigId> {
    let low = raw.trim().to_ascii_lowercase();
    if let Some(&sid) = design.path_to_sig.get(&low) {
        return Some(sid);
    }
    let dotted = if low.starts_with('.') {
        low.clone()
    } else {
        format!(".{low}")
    };
    if let Some(&sid) = design.path_to_sig.get(&dotted) {
        return Some(sid);
    }
    let mut hits: Vec<(&String, SigId)> = design
        .path_to_sig
        .iter()
        .filter(|(k, _)| k.ends_with(&dotted))
        .map(|(k, &id)| (k, id))
        .collect();
    hits.sort_by(|a, b| a.0.cmp(b.0));
    hits.first().map(|(_, id)| *id)
}

pub(crate) fn parse_target_value(val_str: &str, bv: &SigBv) -> Result<String, String> {
    let t = val_str.trim();
    let w = bv.width.max(1);
    // 1. Enum variant match
    if let Some(pos) = bv
        .variants
        .iter()
        .position(|v| v.eq_ignore_ascii_case(t))
    {
        return Ok(bv_const(pos as u64, w));
    }
    // 2. Hex (`0x...`)
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        let clean: String = hex.chars().filter(|&c| c != '_').collect();
        let v = u128::from_str_radix(&clean, 16)
            .map_err(|_| format!("invalid hex target value `{t}`"))?;
        if !bv.variants.is_empty() && (v as usize) >= bv.variants.len() {
            return Err(format!(
                "target value `{t}` out of range for enum with {} variants",
                bv.variants.len()
            ));
        }
        if w < 128 && v >= (1u128 << w) {
            return Err(format!(
                "hex target value `{t}` out of range for {w}-bit signal"
            ));
        }
        return Ok(bv_const_i128(v as i128, w));
    }
    // 3. Binary (`0b...`)
    if let Some(b) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
        let clean: String = b.chars().filter(|&c| c != '_').collect();
        let v = u128::from_str_radix(&clean, 2)
            .map_err(|_| format!("invalid binary target value `{t}`"))?;
        if !bv.variants.is_empty() && (v as usize) >= bv.variants.len() {
            return Err(format!(
                "target value `{t}` out of range for enum with {} variants",
                bv.variants.len()
            ));
        }
        if w < 128 && v >= (1u128 << w) {
            return Err(format!(
                "binary target value `{t}` out of range for {w}-bit signal"
            ));
        }
        return Ok(bv_const_i128(v as i128, w));
    }
    // 4. Signed/unsigned decimal integer with strict representable-range validation
    if let Ok(v) = t.parse::<i128>() {
        if !bv.variants.is_empty() {
            if v < 0 || (v as usize) >= bv.variants.len() {
                return Err(format!(
                    "target value `{t}` out of range for enum with {} variants",
                    bv.variants.len()
                ));
            }
            return Ok(bv_const_i128(v, w));
        }
        if bv.signed {
            if w < 128 {
                let min_v = -(1i128 << (w - 1));
                let max_v = (1i128 << (w - 1)) - 1;
                if v < min_v || v > max_v {
                    return Err(format!(
                        "target value `{t}` out of range for signed {w}-bit signal (valid range: {min_v}..={max_v})"
                    ));
                }
            }
        } else {
            if v < 0 {
                return Err(format!(
                    "negative target value `{t}` out of range for unsigned {w}-bit signal"
                ));
            }
            if w < 128 && (v as u128) >= (1u128 << w) {
                let max_v = (1u128 << w) - 1;
                return Err(format!(
                    "target value `{t}` out of range for unsigned {w}-bit signal (valid range: 0..={max_v})"
                ));
            }
        }
        return Ok(bv_const_i128(v, w));
    }
    Err(format!("cannot parse target value `{t}`"))
}

/// A single cycle of a synthesized formal witness / counterexample trace.
#[derive(Clone, Debug, Default)]
pub struct WitnessCycle {
    pub cycle: usize,
    /// Top-level `in` port assignments `(port_name, bit_string)` for driving a testbench.
    pub inputs: Vec<(String, String)>,
    /// All resolved signal assignments `(signal_path, bit_string)` at this cycle.
    pub signals: Vec<(String, String)>,
}

/// Cycle-by-cycle formal witness synthesized from a SAT `z3` / `bitwuzla` `(get-model)` response.
#[derive(Clone, Debug, Default)]
pub struct WitnessTrace {
    pub cycles: Vec<WitnessCycle>,
}

/// Parse SMT-LIB2 `(get-model)` output (from `z3` or `bitwuzla`) into a structured [`WitnessTrace`].
pub fn parse_smt2_model(model_text: &str, design: &ElaboratedDesign) -> WitnessTrace {
    let mut base_to_sig: HashMap<String, usize> = HashMap::new();
    let mut legacy_base_to_sig: HashMap<String, Option<usize>> = HashMap::new();
    for (idx, sig) in design.signals.iter().enumerate() {
        base_to_sig.insert(sanitize_smt_ident(&sig.path), idx);
        let leg = legacy_sanitize_smt_ident(&sig.path);
        legacy_base_to_sig
            .entry(leg)
            .and_modify(|e| *e = None)
            .or_insert(Some(idx));
    }

    // Tokenize S-expression atoms while skipping comments
    let mut tokens: Vec<String> = Vec::new();
    for line in model_text.lines() {
        let code = line.split(';').next().unwrap_or("");
        let mut cur = String::new();
        for ch in code.chars() {
            match ch {
                '(' | ')' => {
                    if !cur.is_empty() {
                        tokens.push(std::mem::take(&mut cur));
                    }
                    tokens.push(ch.to_string());
                }
                c if c.is_whitespace() => {
                    if !cur.is_empty() {
                        tokens.push(std::mem::take(&mut cur));
                    }
                }
                c => cur.push(c),
            }
        }
        if !cur.is_empty() {
            tokens.push(cur);
        }
    }

    type CycleAssigns = (Vec<(String, String)>, Vec<(String, String)>);
    let mut by_cycle: BTreeMap<usize, CycleAssigns> = BTreeMap::new();

    let mut i = 0;
    while i + 2 < tokens.len() {
        if tokens[i] == "(" && tokens[i + 1] == "define-fun" {
            let sym = &tokens[i + 2];
            // Scan forward to find the value literal (`#b...`, `#x...`, `true`, `false`) before closing `)`
            let mut depth = 1usize;
            let mut j = i + 3;
            let mut val_bits: Option<String> = None;
            while j < tokens.len() && depth > 0 {
                match tokens[j].as_str() {
                    "(" => {
                        // Handle indexed bitvector literal `(_ bv<N> <W>)` used by cvc5 / z3
                        if depth == 1
                            && j + 4 < tokens.len()
                            && tokens[j + 1] == "_"
                            && tokens[j + 2].starts_with("bv")
                            && tokens[j + 4] == ")"
                            && let (Ok(val), Ok(w)) = (
                                tokens[j + 2][2..].parse::<u128>(),
                                tokens[j + 3].parse::<usize>(),
                            )
                        {
                            let w = w.max(1);
                            let mut bits = String::with_capacity(w);
                            for bit_i in (0..w).rev() {
                                let bit = if bit_i < 128 { (val >> bit_i) & 1 } else { 0 };
                                bits.push(if bit == 1 { '1' } else { '0' });
                            }
                            val_bits = Some(bits);
                            j += 5;
                            continue;
                        }
                        depth += 1;
                    }
                    ")" => depth -= 1,
                    tok if depth == 1 => {
                        if let Some(b) = tok.strip_prefix("#b") {
                            val_bits = Some(b.to_owned());
                        } else if let Some(h) = tok.strip_prefix("#x") {
                            let mut bits = String::with_capacity(h.len() * 4);
                            for ch in h.chars() {
                                if let Some(d) = ch.to_digit(16) {
                                    for b in (0..4).rev() {
                                        bits.push(if ((d >> b) & 1) == 1 { '1' } else { '0' });
                                    }
                                }
                            }
                            val_bits = Some(bits);
                        } else if tok == "true" {
                            val_bits = Some("1".to_owned());
                        } else if tok == "false" {
                            val_bits = Some("0".to_owned());
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            if let (Some(bits), Some(us)) = (val_bits, sym.rfind('_'))
                && let Ok(cyc) = sym[us + 1..].parse::<usize>()
            {
                let base = &sym[..us];
                let resolved_sidx = base_to_sig
                    .get(base)
                    .copied()
                    .or_else(|| legacy_base_to_sig.get(base).and_then(|&x| x));
                if let Some(sidx) = resolved_sidx {
                    let sig = &design.signals[sidx];
                    let entry = by_cycle.entry(cyc).or_default();
                    let width = sig.width.unwrap_or(bits.len());
                    let norm = if bits.len() > width && width > 0 {
                        bits[bits.len() - width..].to_owned()
                    } else if bits.len() < width {
                        format!("{}{bits}", "0".repeat(width - bits.len()))
                    } else {
                        bits
                    };
                    entry.1.push((sig.path.clone(), norm.clone()));
                    if sig.inst == design.top
                        && sig.is_port
                        && matches!(sig.port_mode, Some(forkline_hir::PortMode::In))
                    {
                        entry.0.push((sig.display_name.clone(), norm));
                    }
                }
            }
            i = j;
        } else {
            i += 1;
        }
    }

    let cycles = by_cycle
        .into_iter()
        .map(|(cycle, (mut inputs, mut signals))| {
            inputs.sort_by(|a, b| a.0.cmp(&b.0));
            signals.sort_by(|a, b| a.0.cmp(&b.0));
            WitnessCycle {
                cycle,
                inputs,
                signals,
            }
        })
        .collect();
    WitnessTrace { cycles }
}

/// Convert a [`WitnessTrace`] into compact JSON (`forkline-base::Json`).
pub fn witness_to_json(w: &WitnessTrace) -> forkline_base::Json {
    use forkline_base::Json;
    let cycs: Vec<Json> = w
        .cycles
        .iter()
        .map(|c| {
            let ins = Json::obj(
                c.inputs
                    .iter()
                    .map(|(k, v)| (k.as_str(), Json::from(v.as_str())))
                    .collect(),
            );
            let sigs = Json::obj(
                c.signals
                    .iter()
                    .map(|(k, v)| (k.as_str(), Json::from(v.as_str())))
                    .collect(),
            );
            Json::obj(vec![
                ("cycle", Json::UInt(c.cycle as u64)),
                ("inputs", ins),
                ("signals", sigs),
            ])
        })
        .collect();
    Json::obj(vec![
        ("num_cycles", Json::UInt(w.cycles.len() as u64)),
        ("cycles", Json::Array(cycs)),
    ])
}

/// Emit a runnable VHDL stimulus snippet reproducing a synthesized [`WitnessTrace`].
pub fn witness_to_vhdl_stimulus(w: &WitnessTrace, design: &ElaboratedDesign) -> String {
    let mut out = String::new();
    writeln!(
        out,
        "-- Auto-synthesized formal witness stimulus for `{}` ({} cycles)",
        design.top_name,
        w.cycles.len()
    )
    .unwrap();
    writeln!(out, "p_formal_witness : process").unwrap();
    writeln!(out, "begin").unwrap();
    for c in &w.cycles {
        writeln!(out, "  -- Cycle {}", c.cycle).unwrap();
        for (pname, bits) in &c.inputs {
            if pname.to_ascii_lowercase().contains("clk") {
                continue;
            }
            if bits.len() == 1 {
                writeln!(out, "  {pname} <= '{bits}';").unwrap();
            } else {
                writeln!(out, "  {pname} <= \"{bits}\";").unwrap();
            }
        }
        writeln!(out, "  wait for 10 ns;").unwrap();
    }
    writeln!(out, "  wait;").unwrap();
    writeln!(out, "end process p_formal_witness;").unwrap();
    out
}

fn is_py_keyword(s: &str) -> bool {
    matches!(
        s,
        "False"
            | "None"
            | "True"
            | "and"
            | "as"
            | "assert"
            | "async"
            | "await"
            | "break"
            | "class"
            | "continue"
            | "def"
            | "del"
            | "elif"
            | "else"
            | "except"
            | "finally"
            | "for"
            | "from"
            | "global"
            | "if"
            | "import"
            | "in"
            | "is"
            | "lambda"
            | "nonlocal"
            | "not"
            | "or"
            | "pass"
            | "raise"
            | "return"
            | "try"
            | "while"
            | "with"
            | "yield"
    )
}

fn is_valid_py_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return false;
    }
    !is_py_keyword(s)
}

fn sanitize_py_ident(s: &str) -> String {
    let mut out = String::with_capacity(s.len().max(1));
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() {
        out.insert(0, '_');
    }
    if is_py_keyword(&out) {
        out.push('_');
    }
    out
}

fn escape_py_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\'' => out.push_str("\\'"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_ascii_graphic() || c == ' ' => out.push(c),
            c => {
                let cp = c as u32;
                if cp <= 0xFF {
                    let _ = write!(out, "\\x{cp:02x}");
                } else if cp <= 0xFFFF {
                    let _ = write!(out, "\\u{cp:04x}");
                } else {
                    let _ = write!(out, "\\U{cp:08x}");
                }
            }
        }
    }
    out
}

fn py_attr_expr(obj: &str, attr: &str) -> String {
    if is_valid_py_ident(attr) {
        format!("{obj}.{attr}")
    } else {
        format!("getattr({obj}, \"{}\")", escape_py_str(attr))
    }
}

fn sanitize_py_bits(bits: &str) -> String {
    let clean: String = bits.chars().filter(|&c| c == '0' || c == '1').collect();
    if clean.is_empty() {
        "0".to_owned()
    } else {
        clean
    }
}

/// Emit a runnable `cocotb` `@cocotb.test()` coroutine reproducing a synthesized [`WitnessTrace`].
pub fn witness_to_cocotb_py(w: &WitnessTrace, design: &ElaboratedDesign, clk_port: &str) -> String {
    let mut out = String::new();
    let top_doc = escape_py_str(&design.top_name);
    let top_fn = sanitize_py_ident(&design.top_name);
    let clk_ref = py_attr_expr("dut", clk_port);
    writeln!(
        out,
        "\"\"\"Auto-synthesized cocotb witness regression for `{top_doc}` ({} cycles).\"\"\"\n\
         import cocotb\n\
         from cocotb.clock import Clock\n\
         from cocotb.triggers import RisingEdge\n\n\
         @cocotb.test()\n\
         async def test_formal_witness_{top_fn}(dut):\n\
         \x20\x20\x20\x20cocotb.start_soon(Clock({clk_ref}, 10, unit=\"ns\").start())",
        w.cycles.len(),
    )
    .unwrap();
    for c in &w.cycles {
        writeln!(out, "    # Cycle {}", c.cycle).unwrap();
        for (pname, bits) in &c.inputs {
            if pname.eq_ignore_ascii_case(clk_port) {
                continue;
            }
            let sig_ref = py_attr_expr("dut", pname);
            let clean_bits = sanitize_py_bits(bits);
            writeln!(out, "    {sig_ref}.value = int(\"{clean_bits}\", 2)").unwrap();
        }
        writeln!(out, "    await RisingEdge({clk_ref})").unwrap();
    }
    out
}

/// Emit a runnable `forkline_tb` Custom TB Python snippet reproducing a synthesized [`WitnessTrace`].
pub fn witness_to_custom_tb_py(
    w: &WitnessTrace,
    design: &ElaboratedDesign,
    clk_port: &str,
) -> String {
    let mut out = String::new();
    let top_doc = escape_py_str(&design.top_name);
    let clk_escaped = escape_py_str(clk_port);
    writeln!(
        out,
        "\"\"\"Auto-synthesized forkline_tb witness regression for `{top_doc}` ({} cycles).\"\"\"\n\
         from forkline_tb import Session\n\n\
         def replay_witness(sim: Session) -> None:",
        w.cycles.len()
    )
    .unwrap();
    for c in &w.cycles {
        writeln!(out, "    # Cycle {}", c.cycle).unwrap();
        for (pname, bits) in &c.inputs {
            if pname.eq_ignore_ascii_case(clk_port) {
                continue;
            }
            let sig_ref = py_attr_expr("sim", pname);
            let clean_bits = sanitize_py_bits(bits);
            writeln!(out, "    {sig_ref}.deposit(\"{clean_bits}\")").unwrap();
        }
        writeln!(out, "    sim.tick_clock(\"{clk_escaped}\", 1)").unwrap();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_base::SourceDb;
    use forkline_elab::{ElabOptions, elaborate};
    use forkline_sema::SemaWorkspace;

    #[test]
    fn lowers_counter_fsm_and_psl_to_valid_qf_bv_smt2() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity counter_fsm is
  port (
    i_clk  : in  std_logic;
    i_rst  : in  std_logic;
    i_go   : in  std_logic;
    o_done : out std_logic
  );
end entity counter_fsm;

architecture rtl of counter_fsm is
  type t_state is (ST_IDLE, ST_RUN, ST_DONE);
  signal r_state : t_state := ST_IDLE;
  signal r_cnt   : unsigned(3 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_state <= ST_IDLE;
        r_cnt   <= (others => '0');
      else
        case r_state is
          when ST_IDLE =>
            if i_go = '1' then
              r_state <= ST_RUN;
              r_cnt   <= (others => '0');
            end if;
          when ST_RUN =>
            if r_cnt = x"3" then
              r_state <= ST_DONE;
            else
              r_cnt <= r_cnt + 1;
            end if;
          when ST_DONE =>
            r_state <= ST_IDLE;
        end case;
      end if;
    end if;
  end process;

  o_done <= '1' when r_state = ST_DONE else '0';

  -- psl default clock is rising_edge(i_clk);
  -- psl a_cnt_bound : assert always r_cnt <= x"3";
end architecture rtl;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("counter_fsm.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "counter_fsm", &ElabOptions::new()).unwrap();

        let cfg = FormalConfig {
            cycles: 6,
            target: Some(("r_state".to_owned(), "ST_DONE".to_owned())),
            check_psl: true,
            emit_model: true,
            ..FormalConfig::default()
        };
        let res = lower_to_smt2(&design, &cfg).expect("SMT lowering succeeds");
        assert_eq!(res.num_state_regs, 2);
        assert_eq!(res.num_psl_props, 1);
        assert_eq!(res.target_resolved.as_deref(), Some(".counter_fsm.r_state"));
        assert!(res.smt2.contains("(set-logic QF_BV)"));
        assert!(res.smt2.contains("bvadd"));
        assert!(res.smt2.contains("(check-sat)"));
        // Verify balanced parentheses in emitted SMT-LIB2!
        let opens = res.smt2.chars().filter(|&c| c == '(').count();
        let closes = res.smt2.chars().filter(|&c| c == ')').count();
        assert_eq!(opens, closes, "SMT-LIB2 parentheses must balance:\n{}", res.smt2);

        // Verify SMT-LIB2 `(get-model)` witness parsing & VHDL stimulus synthesis!
        let fake_model = r#"
sat
(model
  (define-fun s_counter_fsm_i_rst_0 () (_ BitVec 1) #b0)
  (define-fun s_counter_fsm_i_go_0 () (_ BitVec 1) #b1)
  (define-fun s_counter_fsm_r_state_0 () (_ BitVec 2) #b00)
  (define-fun s_counter_fsm_i_rst_1 () (_ BitVec 1) #b0)
  (define-fun s_counter_fsm_i_go_1 () (_ BitVec 1) #b0)
  (define-fun s_counter_fsm_r_state_1 () (_ BitVec 2) #b01)
)
"#;
        let trace = parse_smt2_model(fake_model, &design);
        assert_eq!(trace.cycles.len(), 2);
        assert!(trace.cycles[0]
            .inputs
            .iter()
            .any(|(k, v)| k == "i_go" && v == "1"));
        let vhdl = witness_to_vhdl_stimulus(&trace, &design);
        assert!(vhdl.contains("i_go <= '1';"), "vhdl:\n{vhdl}");
        let j = witness_to_json(&trace);
        assert!(j.to_string_compact().contains("\"num_cycles\":2"));

        // Verify CVC5-style `(_ bvN W)` literals are parsed identically!
        let cvc5_model = r#"
sat
(
  (define-fun s_counter_fsm_i_go_0 () (_ BitVec 1) (_ bv1 1))
  (define-fun s_counter_fsm_r_state_0 () (_ BitVec 2) (_ bv2 2))
)
"#;
        let trace2 = parse_smt2_model(cvc5_model, &design);
        assert_eq!(trace2.cycles.len(), 1);
        assert!(trace2.cycles[0]
            .inputs
            .iter()
            .any(|(k, v)| k == "i_go" && v == "1"));
        assert!(trace2.cycles[0]
            .signals
            .iter()
            .any(|(k, v)| k == ".counter_fsm.r_state" && v == "10"));
    }

    #[test]
    fn solve_smt2_rejects_non_allowlisted_binaries() {
        for bad in ["powershell", "cmd", "/bin/sh", "z3;rm", "../z3", "python3"] {
            let err = solve_smt2("(check-sat)", bad).unwrap_err();
            assert!(
                err.contains("unsupported SMT solver"),
                "expected allowlist rejection for {bad}, got: {err}"
            );
        }
        assert!(is_allowed_solver("z3"));
        assert!(is_allowed_solver("bitwuzla"));
        assert!(is_allowed_solver("cvc5"));
    }

    #[test]
    fn formal_v2_btor2_multiclock_strict_and_python_witness_emitters() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity dual_clk_dut is
  port (
    i_clk_a : in  std_logic;
    i_clk_b : in  std_logic;
    i_en    : in  std_logic;
    o_cnt   : out unsigned(3 downto 0)
  );
end entity dual_clk_dut;

architecture rtl of dual_clk_dut is
  signal r_a : unsigned(3 downto 0) := (others => '0');
  signal r_b : unsigned(3 downto 0) := (others => '0');
begin
  o_cnt <= r_a;
  process(i_clk_a)
  begin
    if rising_edge(i_clk_a) then
      if i_en = '1' then
        r_a <= r_a + 1;
      end if;
    end if;
  end process;
  process(i_clk_b)
  begin
    if rising_edge(i_clk_b) then
      r_b <= r_b + 1;
    end if;
  end process;
  -- psl default clock is rising_edge(i_clk_a);
  -- psl a_never_ff : assert never r_a = x"F";
end architecture rtl;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("dual_clk.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "dual_clk_dut", &ElabOptions::new()).unwrap();

        // 1. Multi-clock domain filtering: `i_clk_a` active, `i_clk_b` gets free clock-enable
        let cfg = FormalConfig {
            cycles: 4,
            target: Some(("r_a".to_owned(), "3".to_owned())),
            check_psl: true,
            clock: Some("i_clk_a".to_owned()),
            strict: true,
            ..FormalConfig::default()
        };
        let smt = lower_to_smt2(&design, &cfg).expect("strict SMT lowering succeeds");
        assert!(smt.warnings.is_empty());
        assert!(smt.smt2.contains("(declare-const clk_en_"));

        // 2. BTOR2 export emits sorts, inputs, states, init, next, and bad properties
        let bt = lower_to_btor2(&design, &cfg).expect("BTOR2 lowering succeeds");
        assert_eq!(bt.num_states, 2);
        assert!(bt.num_bad >= 2, "expected target + PSL bad props, got {}", bt.num_bad);
        assert!(bt.btor2.contains(" sort bitvec 4"));
        assert!(bt.btor2.contains(" state "));
        assert!(bt.btor2.contains(" init "));
        assert!(bt.btor2.contains(" next "));
        assert!(bt.btor2.contains(" bad "));

        // 3. Python cocotb & forkline_tb witness emitters
        let trace = WitnessTrace {
            cycles: vec![WitnessCycle {
                cycle: 0,
                inputs: vec![("i_en".to_owned(), "1".to_owned())],
                signals: vec![],
            }],
        };
        let coco = witness_to_cocotb_py(&trace, &design, "i_clk_a");
        assert!(coco.contains("@cocotb.test()"));
        assert!(coco.contains("dut.i_en.value = int(\"1\", 2)"));
        let ctb = witness_to_custom_tb_py(&trace, &design, "i_clk_a");
        assert!(ctb.contains("sim.i_en.deposit(\"1\")"));
        assert!(ctb.contains("sim.tick_clock(\"i_clk_a\", 1)"));

        // 4. Bit-for-bit determinism across repeated SMT2 and BTOR2 lowerings
        let smt2_again = lower_to_smt2(&design, &cfg).unwrap();
        assert_eq!(smt.smt2, smt2_again.smt2, "SMT2 output must be deterministic");
        let bt_again = lower_to_btor2(&design, &cfg).unwrap();
        assert_eq!(bt.btor2, bt_again.btor2, "BTOR2 output must be deterministic");
    }

    #[test]
    fn formal_strict_default_rejects_unmodeled_constructs_and_flags_partial() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity unmodeled_loop_dut is
  port (
    i_clk : in  std_logic;
    o_val : out unsigned(3 downto 0)
  );
end entity;

architecture rtl of unmodeled_loop_dut is
  signal r_val : unsigned(3 downto 0) := (others => '0');
begin
  o_val <= r_val;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      while r_val < 2 loop
        r_val <= r_val + 1;
      end loop;
    end if;
  end process;
end architecture;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("unmodeled.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "unmodeled_loop_dut", &ElabOptions::new()).unwrap();

        // Default config has strict=true -> must reject unmodeled `loop` rather than silently omitting!
        let strict_cfg = FormalConfig::default();
        assert!(strict_cfg.strict, "FormalConfig::default() must be strict");
        let err_smt = lower_to_smt2(&design, &strict_cfg).unwrap_err();
        assert!(err_smt.contains("loop"), "expected loop omission error, got: {err_smt}");
        let err_bt = lower_to_btor2(&design, &strict_cfg).unwrap_err();
        assert!(err_bt.contains("loop"), "expected BTOR2 loop omission error, got: {err_bt}");

        // Explicit partial mode (`strict: false`) succeeds but flags `is_complete() == false`
        let partial_cfg = FormalConfig {
            strict: false,
            ..FormalConfig::default()
        };
        let smt_p = lower_to_smt2(&design, &partial_cfg).expect("partial SMT2 should emit");
        assert!(!smt_p.is_complete(), "partial SMT2 must report is_complete() == false");
        assert!(!smt_p.warnings.is_empty());
        let bt_p = lower_to_btor2(&design, &partial_cfg).expect("partial BTOR2 should emit");
        assert!(!bt_p.is_complete(), "partial BTOR2 must report is_complete() == false");
    }

    fn elab_vhdl(src: &str, top: &str) -> ElaboratedDesign {
        let mut db = SourceDb::new();
        let fid = db.add_file("test.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elaboration succeeds")
    }

    #[test]
    fn frm1_mul_4x4_full_8bit_product_smt2_and_btor2() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity mul_dut is
  port (
    i_ua  : in  unsigned(3 downto 0);
    i_ub  : in  unsigned(3 downto 0);
    i_sa  : in  signed(3 downto 0);
    i_sb  : in  signed(3 downto 0);
    o_up  : out unsigned(7 downto 0);
    o_sp  : out signed(7 downto 0)
  );
end entity mul_dut;

architecture rtl of mul_dut is
begin
  o_up <= i_ua * i_ub;
  o_sp <= i_sa * i_sb;
end architecture rtl;
"#;
        let design = elab_vhdl(src, "mul_dut");
        let cfg = FormalConfig {
            cycles: 0,
            ..FormalConfig::default()
        };
        let smt = lower_to_smt2(&design, &cfg).expect("SMT2 lowering succeeds");
        let ua = sanitize_smt_ident(".mul_dut.i_ua");
        let ub = sanitize_smt_ident(".mul_dut.i_ub");
        let sa = sanitize_smt_ident(".mul_dut.i_sa");
        let sb = sanitize_smt_ident(".mul_dut.i_sb");
        let up = sanitize_smt_ident(".mul_dut.o_up");
        let sp = sanitize_smt_ident(".mul_dut.o_sp");

        assert!(
            smt.smt2.contains(&format!(
                "(assert (= {up}_0 (bvmul ((_ zero_extend 4) {ua}_0) ((_ zero_extend 4) {ub}_0))))"
            )),
            "expected full 8-bit unsigned product in SMT2:\n{}",
            smt.smt2
        );
        assert!(
            smt.smt2.contains(&format!(
                "(assert (= {sp}_0 (bvmul ((_ sign_extend 4) {sa}_0) ((_ sign_extend 4) {sb}_0))))"
            )),
            "expected full 8-bit signed product in SMT2:\n{}",
            smt.smt2
        );

        // Verify BTOR2 emits 8-bit `uext`/`sext` before `mul` on an 8-bit sort (never 4-bit mul!)
        let bt = lower_to_btor2(&design, &FormalConfig {
            target: Some(("o_up".to_owned(), "225".to_owned())),
            ..cfg
        })
        .expect("BTOR2 lowering succeeds");
        assert!(bt.btor2.contains(" sort bitvec 8"), "BTOR2:\n{}", bt.btor2);
        assert!(bt.btor2.contains(" uext "), "BTOR2:\n{}", bt.btor2);
        assert!(bt.btor2.contains(" sext "), "BTOR2:\n{}", bt.btor2);
        // Find the 8-bit sort ID and ensure every `mul` uses the 8-bit sort
        let sort8_id = bt
            .btor2
            .lines()
            .find_map(|l| l.strip_suffix(" sort bitvec 8"))
            .expect("8-bit sort exists");
        let mul_lines: Vec<&str> = bt.btor2.lines().filter(|l| l.contains(" mul ")).collect();
        assert_eq!(mul_lines.len(), 2, "expected 2 mul nodes:\n{}", bt.btor2);
        for ml in mul_lines {
            assert!(
                ml.contains(&format!(" mul {sort8_id} ")),
                "expected mul on 8-bit sort {sort8_id}, got: {ml}"
            );
        }
    }

    #[test]
    fn frm2_out_of_range_integer_comparisons_unsigned_and_signed() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cmp_dut is
  port (
    i_u4      : in  unsigned(3 downto 0);
    i_s4      : in  signed(3 downto 0);
    o_lt16    : out std_logic;
    o_eq16    : out std_logic;
    o_lt_neg1 : out std_logic;
    o_ge0     : out std_logic;
    o_eq_neg1 : out std_logic;
    o_s_eq8   : out std_logic;
    o_s_gt_n9 : out std_logic
  );
end entity cmp_dut;

architecture rtl of cmp_dut is
begin
  o_lt16    <= '1' when i_u4 < 16  else '0';
  o_eq16    <= '1' when i_u4 = 16  else '0';
  o_lt_neg1 <= '1' when i_u4 < -1  else '0';
  o_ge0     <= '1' when i_u4 >= 0  else '0';
  o_eq_neg1 <= '1' when i_u4 = -1  else '0';
  o_s_eq8   <= '1' when i_s4 = 8   else '0';
  o_s_gt_n9 <= '1' when i_s4 > -9  else '0';
end architecture rtl;
"#;
        let design = elab_vhdl(src, "cmp_dut");
        let cfg = FormalConfig {
            cycles: 0,
            ..FormalConfig::default()
        };
        let smt = lower_to_smt2(&design, &cfg).expect("SMT2 lowering succeeds");
        let u4 = sanitize_smt_ident(".cmp_dut.i_u4");
        let s4 = sanitize_smt_ident(".cmp_dut.i_s4");

        // Unsigned 4-bit < 16 and = 16 must widen to 5 bits (`#b10000`), NEVER mask to `#b0000`!
        assert!(
            smt.smt2.contains(&format!("(bvult ((_ zero_extend 1) {u4}_0) #b10000)")),
            "expected 5-bit bvult for i_u4 < 16:\n{}",
            smt.smt2
        );
        assert!(
            smt.smt2.contains(&format!("(= ((_ zero_extend 1) {u4}_0) #b10000)")),
            "expected 5-bit equality for i_u4 = 16:\n{}",
            smt.smt2
        );
        assert!(
            !smt.smt2.contains(&format!("(bvult {u4}_0 #b0000)")),
            "must not mask 16 to #b0000:\n{}",
            smt.smt2
        );
        // Unsigned 4-bit vs negative -1 must zero-extend u4 to 5 bits (`0xxxx`) vs `#b11111` (`-1`)
        assert!(
            smt.smt2.contains(&format!("(bvslt ((_ zero_extend 1) {u4}_0) #b11111)")),
            "expected 5-bit signed comparison for i_u4 < -1:\n{}",
            smt.smt2
        );
        assert!(
            smt.smt2.contains(&format!("(= ((_ zero_extend 1) {u4}_0) #b11111)")),
            "expected 5-bit equality for i_u4 = -1:\n{}",
            smt.smt2
        );
        assert!(
            smt.smt2.contains(&format!("(bvuge {u4}_0 #b0000)")),
            "expected i_u4 >= 0:\n{}",
            smt.smt2
        );
        // Signed 4-bit (`-8..7`) vs `8` and `-9` must sign-extend to 5 bits (`#b01000` and `#b10111`)
        assert!(
            smt.smt2.contains(&format!("(= ((_ sign_extend 1) {s4}_0) #b01000)")),
            "expected 5-bit sign-extended comparison for i_s4 = 8:\n{}",
            smt.smt2
        );
        assert!(
            smt.smt2.contains(&format!("(bvsgt ((_ sign_extend 1) {s4}_0) #b10111)")),
            "expected 5-bit sign-extended comparison for i_s4 > -9:\n{}",
            smt.smt2
        );

        // BTOR2 must also widen to 5-bit constants `10000`, `11111`, `01000`, `10111`
        let bt = lower_to_btor2(&design, &cfg).expect("BTOR2 lowering succeeds");
        assert!(bt.btor2.contains(" sort bitvec 5"), "BTOR2:\n{}", bt.btor2);
        assert!(bt.btor2.contains(" 10000\n"), "BTOR2:\n{}", bt.btor2);
        assert!(bt.btor2.contains(" 11111\n"), "BTOR2:\n{}", bt.btor2);
        assert!(bt.btor2.contains(" 01000\n"), "BTOR2:\n{}", bt.btor2);
        assert!(bt.btor2.contains(" 10111\n"), "BTOR2:\n{}", bt.btor2);
    }

    #[test]
    fn frm2_parse_target_value_rejects_out_of_range_integers() {
        let u4 = SigBv {
            smt_base: "s_u4".to_owned(),
            width: 4,
            signed: false,
            variants: Vec::new(),
            arr2d: None,
        };
        assert_eq!(parse_target_value("0", &u4).unwrap(), "#b0000");
        assert_eq!(parse_target_value("15", &u4).unwrap(), "#b1111");
        assert_eq!(parse_target_value("0xF", &u4).unwrap(), "#b1111");
        assert_eq!(parse_target_value("0b1010", &u4).unwrap(), "#b1010");
        assert!(parse_target_value("16", &u4).unwrap_err().contains("out of range"));
        assert!(parse_target_value("-1", &u4).unwrap_err().contains("out of range"));
        assert!(parse_target_value("0x10", &u4).unwrap_err().contains("out of range"));
        assert!(parse_target_value("0b10000", &u4).unwrap_err().contains("out of range"));

        let s4 = SigBv {
            smt_base: "s_s4".to_owned(),
            width: 4,
            signed: true,
            variants: Vec::new(),
            arr2d: None,
        };
        assert_eq!(parse_target_value("-8", &s4).unwrap(), "#b1000");
        assert_eq!(parse_target_value("-1", &s4).unwrap(), "#b1111");
        assert_eq!(parse_target_value("7", &s4).unwrap(), "#b0111");
        assert!(parse_target_value("8", &s4).unwrap_err().contains("out of range"));
        assert!(parse_target_value("-9", &s4).unwrap_err().contains("out of range"));

        let fsm = SigBv {
            smt_base: "s_fsm".to_owned(),
            width: 2,
            signed: false,
            variants: vec!["ST_A".to_owned(), "ST_B".to_owned(), "ST_C".to_owned()],
            arr2d: None,
        };
        assert_eq!(parse_target_value("ST_C", &fsm).unwrap(), "#b10");
        assert_eq!(parse_target_value("2", &fsm).unwrap(), "#b10");
        assert!(parse_target_value("3", &fsm).unwrap_err().contains("out of range"));
        assert!(parse_target_value("-1", &fsm).unwrap_err().contains("out of range"));

        // End-to-end check: `--target r_cnt=16` on a 4-bit unsigned signal fails cleanly
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity cnt4 is
  port (i_clk : in std_logic; o_cnt : out unsigned(3 downto 0));
end entity;
architecture rtl of cnt4 is
  signal r_cnt : unsigned(3 downto 0) := (others => '0');
begin
  o_cnt <= r_cnt;
  process(i_clk) begin
    if rising_edge(i_clk) then r_cnt <= r_cnt + 1; end if;
  end process;
end architecture;
"#;
        let design = elab_vhdl(src, "cnt4");
        let bad_cfg = FormalConfig {
            cycles: 4,
            target: Some(("r_cnt".to_owned(), "16".to_owned())),
            ..FormalConfig::default()
        };
        assert!(lower_to_smt2(&design, &bad_cfg).unwrap_err().contains("out of range"));
        assert!(lower_to_btor2(&design, &bad_cfg).unwrap_err().contains("out of range"));
    }

    #[test]
    fn frm3_resize_signed_growing_and_shrinking_preserves_msb_smt2_and_btor2() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity resize_dut is
  port (
    i_s8     : in  signed(7 downto 0);
    i_s4     : in  signed(3 downto 0);
    i_u8     : in  unsigned(7 downto 0);
    o_grow   : out signed(7 downto 0);
    o_shrink : out signed(3 downto 0);
    o_s1     : out signed(0 downto 0);
    o_ushrk  : out unsigned(3 downto 0);
    o_is_neg : out std_logic;
    o_to_int : out signed(7 downto 0)
  );
end entity resize_dut;

architecture rtl of resize_dut is
begin
  o_grow   <= resize(i_s4, 8);
  o_shrink <= resize(i_s8, 4);
  o_s1     <= resize(i_s8, 1);
  o_ushrk  <= resize(i_u8, 4);
  o_is_neg <= '1' when resize(i_s4, 8) < 0 else '0';
  o_to_int <= to_signed(to_integer(i_s4), 8);
end architecture rtl;
"#;
        let design = elab_vhdl(src, "resize_dut");
        let cfg = FormalConfig {
            cycles: 0,
            ..FormalConfig::default()
        };
        let smt = lower_to_smt2(&design, &cfg).expect("SMT2 lowering succeeds");
        let s8 = sanitize_smt_ident(".resize_dut.i_s8");
        let s4 = sanitize_smt_ident(".resize_dut.i_s4");
        let u8s = sanitize_smt_ident(".resize_dut.i_u8");

        // Growing signed: sign_extend 4, and `resize(i_s4, 8) < 0` uses signed `bvslt`!
        assert!(
            smt.smt2.contains(&format!("((_ sign_extend 4) {s4}_0)")),
            "SMT2:\n{}",
            smt.smt2
        );
        assert!(
            smt.smt2.contains(&format!("(bvslt ((_ sign_extend 4) {s4}_0) #b00000000)")),
            "resize(signed) must preserve signedness:\n{}",
            smt.smt2
        );
        // Shrinking signed 8 -> 4: sign bit 7 concatenated with low bits 2..0
        assert!(
            smt.smt2.contains(&format!(
                "(concat ((_ extract 7 7) {s8}_0) ((_ extract 2 0) {s8}_0))"
            )),
            "signed shrinking 8->4 must preserve MSB sign bit:\n{}",
            smt.smt2
        );
        // Shrinking signed 8 -> 1: sign bit 7..7
        assert!(
            smt.smt2.contains(&format!("((_ extract 7 7) {s8}_0)")),
            "signed shrinking 8->1 must extract sign bit 7:\n{}",
            smt.smt2
        );
        // Shrinking unsigned 8 -> 4: plain low slice 3..0
        assert!(
            smt.smt2.contains(&format!("((_ extract 3 0) {u8s}_0)")),
            "unsigned shrinking 8->4 must extract 3..0:\n{}",
            smt.smt2
        );

        // BTOR2 must also support `resize` and `to_integer`, emitting `slice ... 7 7` + `2 0` + `concat`
        let bt = lower_to_btor2(&design, &cfg).expect("BTOR2 lowering succeeds");
        assert!(bt.btor2.contains(" sext "), "BTOR2:\n{}", bt.btor2);
        assert!(bt.btor2.contains(" 7 7\n"), "BTOR2:\n{}", bt.btor2);
        assert!(bt.btor2.contains(" 2 0\n"), "BTOR2:\n{}", bt.btor2);
        assert!(bt.btor2.contains(" concat "), "BTOR2:\n{}", bt.btor2);
        assert!(bt.btor2.contains(" slt "), "BTOR2:\n{}", bt.btor2);
    }

    #[test]
    fn frm4_dir_to_and_nonzero_downto_bit_index_and_slice_smt2_and_btor2() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity slice_dir_dut is
  port (
    i_asc     : in  std_logic_vector(0 to 7);
    i_hi      : in  std_logic_vector(15 downto 8);
    o_asc_msb : out std_logic;
    o_asc_lsb : out std_logic;
    o_asc_mid : out std_logic_vector(0 to 3);
    o_hi_msb  : out std_logic;
    o_hi_lsb  : out std_logic;
    o_hi_mid  : out std_logic_vector(3 downto 0)
  );
end entity slice_dir_dut;

architecture rtl of slice_dir_dut is
begin
  o_asc_msb <= i_asc(0);
  o_asc_lsb <= i_asc(7);
  o_asc_mid <= i_asc(2 to 5);
  o_hi_msb  <= i_hi(15);
  o_hi_lsb  <= i_hi(8);
  o_hi_mid  <= i_hi(13 downto 10);
end architecture rtl;
"#;
        let design = elab_vhdl(src, "slice_dir_dut");
        let cfg = FormalConfig {
            cycles: 0,
            ..FormalConfig::default()
        };
        let smt = lower_to_smt2(&design, &cfg).expect("SMT2 lowering succeeds");
        let asc = sanitize_smt_ident(".slice_dir_dut.i_asc");
        let hi = sanitize_smt_ident(".slice_dir_dut.i_hi");
        let o_asc_msb = sanitize_smt_ident(".slice_dir_dut.o_asc_msb");
        let o_asc_lsb = sanitize_smt_ident(".slice_dir_dut.o_asc_lsb");
        let o_asc_mid = sanitize_smt_ident(".slice_dir_dut.o_asc_mid");
        let o_hi_msb = sanitize_smt_ident(".slice_dir_dut.o_hi_msb");
        let o_hi_lsb = sanitize_smt_ident(".slice_dir_dut.o_hi_lsb");
        let o_hi_mid = sanitize_smt_ident(".slice_dir_dut.o_hi_mid");

        assert!(smt.smt2.contains(&format!("(assert (= {o_asc_msb}_0 ((_ extract 7 7) {asc}_0)))")));
        assert!(smt.smt2.contains(&format!("(assert (= {o_asc_lsb}_0 ((_ extract 0 0) {asc}_0)))")));
        assert!(smt.smt2.contains(&format!("(assert (= {o_asc_mid}_0 ((_ extract 5 2) {asc}_0)))")));
        assert!(smt.smt2.contains(&format!("(assert (= {o_hi_msb}_0 ((_ extract 7 7) {hi}_0)))")));
        assert!(smt.smt2.contains(&format!("(assert (= {o_hi_lsb}_0 ((_ extract 0 0) {hi}_0)))")));
        assert!(smt.smt2.contains(&format!("(assert (= {o_hi_mid}_0 ((_ extract 5 2) {hi}_0)))")));

        let bt = lower_to_btor2(&design, &cfg).expect("BTOR2 lowering succeeds");
        let slice_5_2 = bt.btor2.lines().filter(|l| l.contains(" slice ") && l.ends_with(" 5 2")).count();
        assert_eq!(slice_5_2, 2, "expected two `slice ... 5 2` nodes in BTOR2:\n{}", bt.btor2);
    }

    #[test]
    fn frm4_out_of_bounds_bit_index_returns_none_and_fails_strict() {
        assert_eq!(map_vhdl_bit_index(8, Dir::Downto, 8, 8), Some(0));
        assert_eq!(map_vhdl_bit_index(15, Dir::Downto, 8, 8), Some(7));
        assert_eq!(map_vhdl_bit_index(7, Dir::Downto, 8, 8), None);
        assert_eq!(map_vhdl_bit_index(16, Dir::Downto, 8, 8), None);

        assert_eq!(map_vhdl_bit_index(0, Dir::To, 7, 8), Some(7));
        assert_eq!(map_vhdl_bit_index(7, Dir::To, 7, 8), Some(0));
        assert_eq!(map_vhdl_bit_index(-1, Dir::To, 7, 8), None);
        assert_eq!(map_vhdl_bit_index(8, Dir::To, 7, 8), None);

        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
entity oob_idx_dut is
  port (
    i_hi : in  std_logic_vector(15 downto 8);
    o_b  : out std_logic
  );
end entity;
architecture rtl of oob_idx_dut is
begin
  o_b <= i_hi(0);
end architecture;
"#;
        let design = elab_vhdl(src, "oob_idx_dut");
        let cfg = FormalConfig {
            cycles: 0,
            strict: true,
            ..FormalConfig::default()
        };
        assert!(lower_to_smt2(&design, &cfg).is_err());
        assert!(lower_to_btor2(&design, &cfg).is_err());
    }

    #[test]
    fn frm5_collision_free_sanitize_smt_ident_and_witness_roundtrip() {
        let id1 = sanitize_smt_ident(".top.u_a.b");
        let id2 = sanitize_smt_ident(".top.u.a_b");
        let id3 = sanitize_smt_ident(".top.\\u.a\\.b");
        assert_ne!(id1, id2, "identifiers must not collide: {id1} vs {id2}");
        assert_ne!(id1, id3);
        assert_ne!(id2, id3);

        // Elaborate a real hierarchical design containing BOTH `.top.u_a.b` and `.top.u.a_b`!
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity leaf_a is
  port (i_x : in std_logic_vector(3 downto 0); o_y : out std_logic_vector(3 downto 0));
end entity leaf_a;
architecture rtl of leaf_a is
  signal b : std_logic_vector(3 downto 0);
begin
  b   <= i_x;
  o_y <= b;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
entity leaf_b is
  port (i_x : in std_logic_vector(3 downto 0); o_y : out std_logic_vector(3 downto 0));
end entity leaf_b;
architecture rtl of leaf_b is
  signal a_b : std_logic_vector(3 downto 0);
begin
  a_b <= i_x;
  o_y <= a_b;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
entity top is
  port (
    i_p1 : in  std_logic_vector(3 downto 0);
    i_p2 : in  std_logic_vector(3 downto 0);
    o_y1 : out std_logic_vector(3 downto 0);
    o_y2 : out std_logic_vector(3 downto 0)
  );
end entity top;
architecture rtl of top is
begin
  u_a : entity work.leaf_a port map (i_x => i_p1, o_y => o_y1);
  u   : entity work.leaf_b port map (i_x => i_p2, o_y => o_y2);
end architecture rtl;
"#;
        let design = elab_vhdl(src, "top");
        let cfg = FormalConfig {
            cycles: 1,
            ..FormalConfig::default()
        };
        let smt = lower_to_smt2(&design, &cfg).expect("SMT2 lowering succeeds");
        let smt_ua_b = sanitize_smt_ident(".top.u_a.b");
        let smt_u_ab = sanitize_smt_ident(".top.u.a_b");
        assert_ne!(smt_ua_b, smt_u_ab);
        assert!(
            smt.smt2.contains(&format!("(declare-const {smt_ua_b}_0 (_ BitVec 4))")),
            "missing {smt_ua_b}:\n{}",
            smt.smt2
        );
        assert!(
            smt.smt2.contains(&format!("(declare-const {smt_u_ab}_0 (_ BitVec 4))")),
            "missing {smt_u_ab}:\n{}",
            smt.smt2
        );

        let model = format!(
            "sat\n(model\n  (define-fun {smt_ua_b}_0 () (_ BitVec 4) #b1010)\n  (define-fun {smt_u_ab}_0 () (_ BitVec 4) #b0101)\n)\n"
        );
        let trace = parse_smt2_model(&model, &design);
        assert_eq!(trace.cycles.len(), 1);
        assert!(trace.cycles[0]
            .signals
            .iter()
            .any(|(k, v)| k == ".top.u_a.b" && v == "1010"));
        assert!(trace.cycles[0]
            .signals
            .iter()
            .any(|(k, v)| k == ".top.u.a_b" && v == "0101"));
    }

    #[test]
    fn frm5_undriven_initialized_internal_signal_held_across_all_cycles() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity cfg_const_dut is
  port (
    i_clk : in  std_logic;
    i_din : in  std_logic;
    o_out : out std_logic
  );
end entity cfg_const_dut;

architecture rtl of cfg_const_dut is
  signal c_cfg : std_logic := '1';
begin
  o_out <= i_din and c_cfg;
end architecture rtl;
"#;
        let design = elab_vhdl(src, "cfg_const_dut");
        let cfg = FormalConfig {
            cycles: 3,
            ..FormalConfig::default()
        };
        let smt = lower_to_smt2(&design, &cfg).expect("SMT2 lowering succeeds");
        let c_cfg = sanitize_smt_ident(".cfg_const_dut.c_cfg");
        let i_din = sanitize_smt_ident(".cfg_const_dut.i_din");

        // Undriven initialized `c_cfg` must be constrained to `#b1` at ALL cycles k = 0..=3!
        for k in 0..=3 {
            assert!(
                smt.smt2.contains(&format!("(assert (= {c_cfg}_{k} #b1))")),
                "missing cycle {k} constraint for undriven initialized signal c_cfg:\n{}",
                smt.smt2
            );
            assert!(
                !smt.smt2.contains(&format!("(assert (= {i_din}_{k} ")),
                "top-level input port i_din must remain unconstrained at cycle {k}"
            );
        }

        // In BTOR2, `c_cfg` must NOT become an unconstrained `input` (only `i_clk` and `i_din` are inputs)
        let bt = lower_to_btor2(&design, &cfg).expect("BTOR2 lowering succeeds");
        assert_eq!(bt.num_inputs, 2, "only i_clk and i_din should be BTOR2 inputs:\n{}", bt.btor2);
        assert!(!bt.btor2.contains(&format!(" input 1 {c_cfg}")), "BTOR2:\n{}", bt.btor2);
    }

    #[test]
    fn frm5_btor2_reverse_ordered_5hop_combinational_chain_has_no_duplicate_nodes() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity rev_chain_dut is
  port (
    i_x : in  unsigned(7 downto 0);
    o_y : out unsigned(7 downto 0)
  );
end entity rev_chain_dut;

architecture rtl of rev_chain_dut is
  signal w1, w2, w3, w4 : unsigned(7 downto 0);
begin
  o_y <= w4 + 1;
  w4  <= w3 + 1;
  w3  <= w2 + 1;
  w2  <= w1 + 1;
  w1  <= i_x + 1;
end architecture rtl;
"#;
        let design = elab_vhdl(src, "rev_chain_dut");
        let cfg = FormalConfig {
            cycles: 0,
            strict: true,
            target: Some(("o_y".to_owned(), "10".to_owned())),
            ..FormalConfig::default()
        };
        let bt = lower_to_btor2(&design, &cfg).expect("5-hop reverse chain lowers cleanly");
        assert!(bt.is_complete());
        assert_eq!(bt.num_inputs, 1, "only i_x should be an input:\n{}", bt.btor2);
        let add_count = bt.btor2.lines().filter(|l| l.contains(" add ")).count();
        assert_eq!(
            add_count, 5,
            "each of the 5 combinational additions must be emitted exactly once:\n{}",
            bt.btor2
        );
    }

    #[test]
    fn sec5_drain_pipe_bounded_caps_buffer_and_drains_writer_to_eof() {
        let limit = 1024usize;
        let total = 64 * 1024usize;
        let payload = vec![b'A'; total];
        let cursor = std::io::Cursor::new(payload);
        let (buf, truncated) = drain_pipe_bounded(cursor, limit);
        assert!(truncated, "expected truncated=true when input > limit");
        assert_eq!(buf.len(), limit);

        let exact = vec![b'B'; limit];
        let (buf2, truncated2) = drain_pipe_bounded(std::io::Cursor::new(exact), limit);
        assert!(!truncated2, "expected truncated=false when input == limit");
        assert_eq!(buf2.len(), limit);

        assert!(has_balanced_model_sexp("sat\n(model\n  (define-fun x () Bool true)\n)\n", true));
        assert!(!has_balanced_model_sexp("sat\n(model\n  (define-fun x () Bool true\n", true));
        assert!(!has_balanced_model_sexp("sat\n", true));
        assert!(has_balanced_model_sexp("unsat\n", false));
    }

    #[test]
    fn sec5_python_witness_emitters_escape_extended_identifiers_and_block_injection() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity \ext"top\ is
  port (
    \clk\ : in  std_logic;
    \foo\ : in  std_logic;
    o_q   : out std_logic
  );
end entity \ext"top\;

architecture rtl of \ext"top\ is
begin
  o_q <= \foo\;
end architecture rtl;
"#;
        let design = elab_vhdl(src, "\\ext\"top\\");
        let trace = WitnessTrace {
            cycles: vec![WitnessCycle {
                cycle: 0,
                inputs: vec![
                    ("\\foo\\".to_owned(), "1".to_owned()),
                    ("def".to_owned(), "0".to_owned()),
                    ("bad\" ); import os #".to_owned(), "1\"; evil() #".to_owned()),
                ],
                signals: Vec::new(),
            }],
        };

        let coco = witness_to_cocotb_py(&trace, &design, "\\clk\\");
        assert!(
            coco.contains("async def test_formal_witness__ext_top_(dut):"),
            "cocotb:\n{coco}"
        );
        assert!(
            coco.contains("getattr(dut, \"\\\\clk\\\\\")"),
            "extended clk must use escaped getattr:\n{coco}"
        );
        assert!(
            coco.contains("getattr(dut, \"\\\\foo\\\\\").value = int(\"1\", 2)"),
            "extended input \\foo\\ must use escaped getattr:\n{coco}"
        );
        assert!(
            coco.contains("getattr(dut, \"def\").value = int(\"0\", 2)"),
            "Python keyword port must use getattr:\n{coco}"
        );
        assert!(
            !coco.contains("evil()"),
            "malicious bitstring payload must be stripped:\n{coco}"
        );
        assert!(
            coco.contains("getattr(dut, \"bad\\\" ); import os #\").value = int(\"1\", 2)"),
            "quotes in identifier must be escaped inside string literal:\n{coco}"
        );

        let ctb = witness_to_custom_tb_py(&trace, &design, "\\clk\\");
        assert!(
            ctb.contains("getattr(sim, \"\\\\foo\\\\\").deposit(\"1\")"),
            "custom_tb:\n{ctb}"
        );
        assert!(
            ctb.contains("sim.tick_clock(\"\\\\clk\\\\\", 1)"),
            "custom_tb:\n{ctb}"
        );
        assert!(!ctb.contains("evil()"), "custom_tb:\n{ctb}");
    }

    #[test]
    fn lowers_idiomatic_rtl_loops_local_vars_generic_reset_and_2d_mem_strictly() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity rtl_idioms is
  generic (g_RESET : std_logic := '0');
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_we    : in  std_logic;
    i_waddr : in  unsigned(1 downto 0);
    i_raddr : in  unsigned(1 downto 0);
    i_din   : in  std_logic_vector(7 downto 0);
    o_pop   : out unsigned(3 downto 0);
    o_q     : out std_logic_vector(7 downto 0);
    o_bit   : out std_logic
  );
end entity rtl_idioms;

architecture rtl of rtl_idioms is
  type t_mem is array (0 to 3) of std_logic_vector(7 downto 0);
  signal r_mem : t_mem := (others => (others => '0'));
  signal r_ff  : std_logic := g_RESET;
  signal r_pop : unsigned(3 downto 0) := (others => '0');
begin
  process (i_clk, i_rst)
    variable v_ones : unsigned(3 downto 0);
    variable v_xor  : std_logic_vector(7 downto 0);
  begin
    if i_rst = '1' then
      r_ff  <= g_RESET;
      r_pop <= (others => '0');
    elsif rising_edge(i_clk) then
      v_ones := (others => '0');
      v_xor(0) := i_din(0);
      for i in 0 to 7 loop
        if i_din(i) = '1' then
          v_ones := v_ones + 1;
        end if;
        if i > 0 then
          v_xor(i) := v_xor(i - 1) xor i_din(i);
        end if;
      end loop;
      r_pop <= v_ones;
      r_ff  <= v_xor(7);
      if i_we = '1' then
        r_mem(to_integer(i_waddr)) <= i_din;
      end if;
    end if;
  end process;

  o_pop <= r_pop;
  o_q   <= r_mem(to_integer(i_raddr));
  o_bit <= i_din(to_integer(i_raddr)) xor r_ff;
end architecture rtl;
"#;
        let design = elab_vhdl(src, "rtl_idioms");
        let cfg = FormalConfig {
            cycles: 3,
            target: Some(("o_pop".to_owned(), "4".to_owned())),
            check_psl: false,
            emit_model: true,
            clock: None,
            strict: true,
            ..FormalConfig::default()
        };
        let lowered = lower_to_smt2(&design, &cfg)
            .expect("idiomatic RTL with vars, for-loop, g_RESET, 2D t_mem, and dynamic indexing must lower strictly");
        assert!(
            lowered.is_complete(),
            "expected 0 formal warnings, got: {:?}",
            lowered.warnings
        );
        assert!(lowered.smt2.contains("(_ BitVec 32)"), "expected 4x8=32-bit flattened 2D mem");
        if resolve_solver_bin("z3").is_some() {
            let sr = solve_smt2(&lowered.smt2, "z3").expect("z3 solve");
            assert_eq!(sr.status, "sat", "expected SAT reachability for popcount=4");
        }
    }

    #[test]
    fn tmds_like_loops_and_pure_functions_lower_compactly_without_oom() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package enc_pkg is
  function f_popcount8(v : std_logic_vector(7 downto 0)) return natural;
end package enc_pkg;

package body enc_pkg is
  function f_popcount8(v : std_logic_vector(7 downto 0)) return natural is
    variable v_cnt : natural := 0;
  begin
    for i in 0 to 7 loop
      if v(i) = '1' then
        v_cnt := v_cnt + 1;
      end if;
    end loop;
    return v_cnt;
  end function f_popcount8;
end package body enc_pkg;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.enc_pkg.all;

entity mini_tmds_and_gray is
  port (
    i_clk  : in  std_logic;
    i_rst  : in  std_logic;
    i_de   : in  std_logic;
    i_data : in  std_logic_vector(7 downto 0);
    o_disp : out signed(4 downto 0);
    o_tmds : out std_logic_vector(9 downto 0);
    o_bin  : out unsigned(4 downto 0)
  );
end entity mini_tmds_and_gray;

architecture rtl of mini_tmds_and_gray is
  function f_bin2gray(b : unsigned) return unsigned is
  begin
    return b xor shift_right(b, 1);
  end function f_bin2gray;

  function f_gray2bin(g : unsigned) return unsigned is
    variable v_b : unsigned(g'range);
  begin
    v_b(v_b'high) := g(g'high);
    for i in v_b'high - 1 downto 0 loop
      v_b(i) := v_b(i + 1) xor g(i);
    end loop;
    return v_b;
  end function f_gray2bin;

  signal r_disp : signed(4 downto 0) := (others => '0');
  signal r_tmds : std_logic_vector(9 downto 0) := (others => '0');
  signal r_cnt  : unsigned(4 downto 0) := (others => '0');
  signal r_gray : unsigned(4 downto 0) := (others => '0');
begin
  process (i_clk)
    variable v_n1d  : natural range 0 to 8;
    variable v_qm   : std_logic_vector(8 downto 0);
    variable v_n1q  : natural range 0 to 8;
    variable v_n0q  : natural range 0 to 8;
    variable v_diff : signed(4 downto 0);
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_disp <= (others => '0');
        r_tmds <= (others => '0');
        r_cnt  <= (others => '0');
        r_gray <= (others => '0');
      elsif i_de = '1' then
        r_cnt  <= r_cnt + 1;
        r_gray <= f_bin2gray(r_cnt + 1);
        v_n1d := f_popcount8(i_data);
        v_qm(0) := i_data(0);
        if (v_n1d > 4) or (v_n1d = 4 and i_data(0) = '0') then
          for i in 1 to 7 loop
            v_qm(i) := not (v_qm(i - 1) xor i_data(i));
          end loop;
          v_qm(8) := '0';
        else
          for i in 1 to 7 loop
            v_qm(i) := v_qm(i - 1) xor i_data(i);
          end loop;
          v_qm(8) := '1';
        end if;
        v_n1q  := f_popcount8(v_qm(7 downto 0));
        v_n0q  := 8 - v_n1q;
        v_diff := to_signed(integer(v_n1q) - integer(v_n0q), 5);
        r_tmds <= (not v_qm(8)) & v_qm;
        if (r_disp > 0 and v_diff > 0) or (r_disp < 0 and v_diff < 0) then
          r_disp <= r_disp - v_diff;
        else
          r_disp <= r_disp + v_diff;
        end if;
      end if;
    end if;
  end process;

  o_disp <= r_disp;
  o_tmds <= r_tmds;
  o_bin  <= f_gray2bin(r_gray);

  -- psl default clock is rising_edge(i_clk);
  -- psl a_disp_bound : assert always (r_disp >= to_signed(-16, 5) and r_disp <= to_signed(15, 5));
end architecture rtl;
"#;
        let design = elab_vhdl(src, "mini_tmds_and_gray");
        let cfg = FormalConfig {
            cycles: 3,
            target: None,
            check_psl: true,
            emit_model: true,
            clock: None,
            strict: true,
            ..FormalConfig::default()
        };
        let lowered = lower_to_smt2(&design, &cfg)
            .expect("tmds-like encoder + gray/bin pure functions must lower strictly without OOM");
        assert!(
            lowered.is_complete(),
            "expected 0 formal warnings, got: {:?}",
            lowered.warnings
        );
        assert!(
            lowered.smt2.len() < 512 * 1024,
            "expected compact SSA-shared SMT2 (<512 KB), got {} bytes",
            lowered.smt2.len()
        );
        if resolve_solver_bin("z3").is_some() {
            let sr = solve_smt2(&lowered.smt2, "z3").expect("z3 solve");
            assert_eq!(sr.status, "unsat", "expected UNSAT (disp invariant holds)");
        }
    }
}
