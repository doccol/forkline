//! Formal Fault Equivalence Prover & Symbolic ATPG (`forkline atpg` / `forkline fault --formal-prove`).
//!
//! For any target hardware fault (`StuckAt0`, `StuckAt1`, `SeuAtCycle(c)`, or `SeuAnyCycle`) on a
//! signal bit `(SigId, bit)`, builds a unified `QF_BV` golden-vs-faulty miter (`gold__` vs `fault__`)
//! sharing all symbolic primary inputs across `k = 0..=cycles`:
//!
//! - **SAT (`Detectable`)**: Synthesizes a minimal concrete input stimulus sequence (`WitnessTrace`,
//!   plus exact injection cycle for `SeuAnyCycle`) that activates the fault and propagates it to an
//!   observable top-level output — true symbolic Automatic Test Pattern Generation (ATPG).
//! - **UNSAT + k-Induction (`ProvedSafe`)**: Mathematically proves that **no input sequence for all
//!   time ($0 \dots \infty$)** can ever make this fault observable at any monitored output (e.g. TMR
//!   majority-voted registers, ECC-protected bits, dead/masked bits) — producing a formal safety
//!   certificate suitable for ISO 26262 ASIL-D / DO-254 DAL-A residual fault elimination.
//! - **UNSAT bounded (`BoundedSafe`)**: Proved unobservable up to `cycles` clock transitions.

use std::fmt::Write as _;
use std::time::Instant;

use forkline_base::Json;
use forkline_elab::{ElaboratedDesign, SigId};
use forkline_hir::PortMode;

use crate::{
    DEFAULT_SOLVER_TIMEOUT_MS, FormalConfig, FormalFaultKind, FormalFaultSpec, SigBv, WitnessTrace,
    apply_formal_fault, lower_design_body_into, parse_smt2_model, solve_smt2_with_timeout,
    witness_to_json,
};

/// Outcome of formally analyzing a single hardware fault site.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AtpgOutcome {
    /// Solver synthesized a concrete killer input sequence propagating the fault to an output.
    Detectable {
        cycles: usize,
        seu_cycle: Option<usize>,
    },
    /// Unbounded k-induction proved the fault is unobservable for ALL time ($0 \dots \infty$).
    ProvedSafe { k: usize },
    /// Bounded BMC proved no input sequence within `cycles` can observe the fault.
    BoundedSafe { cycles: usize },
    /// Solver returned `unknown` or timed out.
    Unknown { reason: String },
}

impl AtpgOutcome {
    pub fn as_str(&self) -> &'static str {
        match self {
            AtpgOutcome::Detectable { .. } => "detectable",
            AtpgOutcome::ProvedSafe { .. } => "proved_safe",
            AtpgOutcome::BoundedSafe { .. } => "bounded_safe",
            AtpgOutcome::Unknown { .. } => "unknown",
        }
    }
}

/// Configuration for [`run_atpg_campaign`] and [`check_fault_miter`].
#[derive(Clone, Debug)]
pub struct AtpgConfig {
    /// Maximum BMC unroll depth (or max `k` when `prove == true`).
    pub cycles: usize,
    /// Attempt unbounded k-induction (`--prove`) to mathematically prove unobservability for all time.
    pub prove: bool,
    /// Fault models to evaluate on each target bit (default: `[StuckAt0, StuckAt1]`).
    pub models: Vec<FormalFaultKind>,
    /// Optional primary clock port name filter.
    pub clock: Option<String>,
    /// Strict QF_BV lowering (fail loudly on unmodeled constructs).
    pub strict: bool,
    /// Optional subset of observable top-level output ports (empty = all top-level outputs).
    pub outputs: Vec<String>,
    /// Optional signal path substring / exact filter for target signals (empty = all clocked registers).
    pub target_signals: Vec<String>,
    /// Optional prefix filter on signal leaf name (e.g. `"r_"`). Empty = all clocked registers.
    pub include_prefix: String,
    /// Substrings to exclude from target signal paths.
    pub exclude_substrings: Vec<String>,
    /// Maximum number of fault sites `(sig, bit, model)` to evaluate (`0` = unlimited).
    pub max_faults: usize,
    /// Per-query solver timeout in milliseconds.
    pub timeout_ms: u64,
}

impl Default for AtpgConfig {
    fn default() -> Self {
        Self {
            cycles: 6,
            prove: false,
            models: vec![FormalFaultKind::StuckAt0, FormalFaultKind::StuckAt1],
            clock: None,
            strict: true,
            outputs: Vec::new(),
            target_signals: Vec::new(),
            include_prefix: String::new(),
            exclude_substrings: Vec::new(),
            max_faults: 0,
            timeout_ms: DEFAULT_SOLVER_TIMEOUT_MS,
        }
    }
}

/// Result for a single `(signal, bit, model)` fault query.
#[derive(Clone, Debug)]
pub struct AtpgFaultResult {
    pub signal_path: String,
    pub sig_id: SigId,
    pub bit: usize,
    pub width: usize,
    pub model: FormalFaultKind,
    pub outcome: AtpgOutcome,
    pub witness: Option<WitnessTrace>,
    pub wall_ms: u64,
}

impl AtpgFaultResult {
    pub fn to_json(&self) -> Json {
        let mut fields = vec![
            ("signal", Json::from(self.signal_path.as_str())),
            ("bit", Json::from(self.bit)),
            ("width", Json::from(self.width)),
            ("model", Json::from(self.model.as_str())),
            ("status", Json::from(self.outcome.as_str())),
            ("wall_ms", Json::UInt(self.wall_ms)),
        ];
        match &self.outcome {
            AtpgOutcome::Detectable { cycles, seu_cycle } => {
                fields.push(("cycles", Json::from(*cycles)));
                if let Some(sc) = seu_cycle {
                    fields.push(("seu_inject_cycle", Json::from(*sc)));
                }
            }
            AtpgOutcome::ProvedSafe { k } => {
                fields.push(("k", Json::from(*k)));
            }
            AtpgOutcome::BoundedSafe { cycles } => {
                fields.push(("cycles", Json::from(*cycles)));
            }
            AtpgOutcome::Unknown { reason } => {
                fields.push(("reason", Json::from(reason.as_str())));
            }
        }
        if let Some(ref wt) = self.witness {
            fields.push(("witness", witness_to_json(wt)));
        }
        Json::obj(fields)
    }
}

/// Aggregate report from [`run_atpg_campaign`].
#[derive(Clone, Debug)]
pub struct AtpgReport {
    pub top: String,
    pub solver: String,
    pub cycles: usize,
    pub prove_mode: bool,
    pub total_faults: usize,
    pub detectable: usize,
    pub proved_safe: usize,
    pub bounded_safe: usize,
    pub unknown: usize,
    /// Percentage of faults that are either formally proved safe or have a synthesized ATPG vector.
    pub resolved_pct: f64,
    pub wall_ms: u64,
    pub results: Vec<AtpgFaultResult>,
}

impl AtpgReport {
    pub fn to_json(&self) -> Json {
        Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("top", Json::from(self.top.as_str())),
            ("solver", Json::from(self.solver.as_str())),
            ("cycles", Json::from(self.cycles)),
            ("prove", Json::Bool(self.prove_mode)),
            ("total_faults", Json::from(self.total_faults)),
            ("detectable", Json::from(self.detectable)),
            ("proved_safe", Json::from(self.proved_safe)),
            ("bounded_safe", Json::from(self.bounded_safe)),
            ("unknown", Json::from(self.unknown)),
            ("resolved_pct", Json::Float(self.resolved_pct)),
            ("wall_ms", Json::UInt(self.wall_ms)),
            (
                "results",
                Json::Array(self.results.iter().map(AtpgFaultResult::to_json).collect()),
            ),
        ])
    }
}

fn collect_top_ports<'a>(
    design: &'a ElaboratedDesign,
    sig_bvs: &'a [Option<SigBv>],
    inputs: bool,
) -> Vec<(String, SigId, &'a SigBv)> {
    let mut out = Vec::new();
    for (idx, sig) in design.signals.iter().enumerate() {
        if sig.inst != design.top || !sig.is_port {
            continue;
        }
        let matches = if inputs {
            matches!(sig.port_mode, Some(PortMode::In | PortMode::InOut))
        } else {
            matches!(sig.port_mode, Some(PortMode::Out | PortMode::InOut))
        };
        if !matches {
            continue;
        }
        if let Some(bv) = &sig_bvs[idx] {
            let leaf = sig
                .path
                .rsplit('.')
                .next()
                .unwrap_or(&sig.path)
                .to_ascii_lowercase();
            out.push((leaf, SigId(idx as u32), bv));
        }
    }
    out
}

/// Lower a golden-vs-faulty `QF_BV` miter for `fault` at unroll depth `cycles`.
pub fn lower_fault_miter_to_smt2(
    design: &ElaboratedDesign,
    fault: &FormalFaultSpec,
    cfg: &AtpgConfig,
    cycles: usize,
    emit_model: bool,
    inductive_step: bool,
) -> Result<String, String> {
    let outputs_filter = &cfg.outputs;
    let clock = cfg.clock.as_deref();
    let strict = cfg.strict;
    let mut out = String::with_capacity(8192);
    writeln!(
        out,
        "; Forkline formal fault miter (QF_BV): {} ({}[{}] {}) cycles={} inductive={}",
        design.top_name,
        design.signal(fault.sig).path,
        fault.bit,
        fault.kind.as_str(),
        cycles,
        inductive_step
    )
    .unwrap();
    writeln!(out, "(set-logic QF_BV)").unwrap();
    if emit_model {
        writeln!(out, "(set-option :produce-models true)").unwrap();
    }
    writeln!(out).unwrap();

    let gold_cfg = FormalConfig {
        cycles,
        target: None,
        check_psl: false,
        emit_model: false,
        clock: clock.map(str::to_owned),
        strict,
        unconstrained_init: inductive_step,
        init_state_overrides: Vec::new(),
        psl_inductive_step: false,
        smt_prefix: "gold__".to_owned(),
        fault_injection: None,
    };
    let fault_cfg = FormalConfig {
        smt_prefix: "fault__".to_owned(),
        fault_injection: if inductive_step && matches!(fault.kind, FormalFaultKind::SeuAtCycle(_)) {
            None
        } else {
            Some(fault.clone())
        },
        ..gold_cfg.clone()
    };

    let gold_body = lower_design_body_into(&mut out, design, &gold_cfg)?;
    writeln!(out).unwrap();
    let fault_body = lower_design_body_into(&mut out, design, &fault_cfg)?;
    writeln!(out).unwrap();

    // 1. Tie all primary inputs (gold == fault) at every cycle 0..=cycles.
    let gold_ins = collect_top_ports(design, &gold_body.sig_bvs, true);
    let fault_ins = collect_top_ports(design, &fault_body.sig_bvs, true);
    writeln!(out, "; --- Shared symbolic inputs (gold == fault) ---").unwrap();
    for ((_, _, gbv), (_, _, fbv)) in gold_ins.iter().zip(fault_ins.iter()) {
        for c in 0..=cycles {
            writeln!(out, "(assert (= {}_{c} {}_{c}))", gbv.smt_base, fbv.smt_base).unwrap();
        }
    }
    for (key, gold_en) in &gold_body.foreign_clk_ens {
        if let Some(fault_en) = fault_body.foreign_clk_ens.get(key) {
            writeln!(out, "(assert (= {gold_en} {fault_en}))").unwrap();
        }
    }
    writeln!(out).unwrap();

    // 2. Base case: tie cycle-0 state of all clocked registers so uninitialized registers
    //    cannot spuriously disagree between golden and faulty copies.
    if !inductive_step {
        let seu_var = if matches!(fault.kind, FormalFaultKind::SeuAnyCycle) {
            Some("fault__fault_seu_cyc")
        } else {
            None
        };
        let mut regs_sorted: Vec<SigId> = gold_body.clocked_sigs.iter().copied().collect();
        regs_sorted.sort_by_key(|s| s.0);
        writeln!(out, "; --- Base-case cycle-0 register tie (gold == fault, modulo fault site) ---")
            .unwrap();
        for sid in regs_sorted {
            if let (Some(gbv), Some(fbv)) = (
                &gold_body.sig_bvs[sid.0 as usize],
                &fault_body.sig_bvs[sid.0 as usize],
            ) {
                let gold_0 = format!("{}_0", gbv.smt_base);
                let expected_fault_0 =
                    apply_formal_fault(Some(fault), seu_var, sid, 0, gbv.width, gold_0);
                writeln!(out, "(assert (= {}_0 {expected_fault_0}))", fbv.smt_base).unwrap();
            }
        }
        writeln!(out).unwrap();
    }

    // 3. Collect observable top-level output pairs.
    let gold_outs = collect_top_ports(design, &gold_body.sig_bvs, false);
    let fault_outs = collect_top_ports(design, &fault_body.sig_bvs, false);
    let mut matched_outs = Vec::new();
    for ((name, _, gbv), (_, _, fbv)) in gold_outs.iter().zip(fault_outs.iter()) {
        if !outputs_filter.is_empty()
            && !outputs_filter
                .iter()
                .any(|want| want.eq_ignore_ascii_case(name))
        {
            continue;
        }
        matched_outs.push((name.clone(), gbv.smt_base.clone(), fbv.smt_base.clone()));
    }
    if matched_outs.is_empty() {
        return Err(format!(
            "formal fault miter: entity `{}` has no matching observable top-level output ports",
            design.top_name
        ));
    }

    let eq_at = |c: usize| -> String {
        let parts: Vec<String> = matched_outs
            .iter()
            .map(|(_, g, f)| format!("(= {g}_{c} {f}_{c})"))
            .collect();
        if parts.len() == 1 {
            parts[0].clone()
        } else {
            format!("(and {})", parts.join(" "))
        }
    };
    let diff_at = |c: usize| -> String {
        let parts: Vec<String> = matched_outs
            .iter()
            .map(|(_, g, f)| format!("(not (= {g}_{c} {f}_{c}))"))
            .collect();
        if parts.len() == 1 {
            parts[0].clone()
        } else {
            format!("(or {})", parts.join(" "))
        }
    };

    if inductive_step {
        writeln!(
            out,
            "; --- k-Induction step: outputs equal on 0..{cycles}, simple-path, diverge at {cycles} ---"
        )
        .unwrap();
        for c in 0..cycles {
            writeln!(out, "(assert {})", eq_at(c)).unwrap();
        }
        // Sheeran-Singh-Stålmarck simple-path constraint over joint (gold, fault) state registers.
        let mut joint_regs: Vec<String> = Vec::new();
        let mut g_sorted: Vec<SigId> = gold_body.clocked_sigs.iter().copied().collect();
        g_sorted.sort_by_key(|s| s.0);
        for sid in g_sorted {
            if let Some(bv) = &gold_body.sig_bvs[sid.0 as usize] {
                joint_regs.push(bv.smt_base.clone());
            }
            if let Some(bv) = &fault_body.sig_bvs[sid.0 as usize] {
                joint_regs.push(bv.smt_base.clone());
            }
        }
        if !joint_regs.is_empty() && cycles > 1 {
            for i in 0..cycles {
                for j in (i + 1)..cycles {
                    let diffs: Vec<String> = joint_regs
                        .iter()
                        .map(|r| format!("(not (= {r}_{i} {r}_{j}))"))
                        .collect();
                    if diffs.len() == 1 {
                        writeln!(out, "(assert {})", diffs[0]).unwrap();
                    } else {
                        writeln!(out, "(assert (or {}))", diffs.join(" ")).unwrap();
                    }
                }
            }
        }
        writeln!(out, "(assert {})", diff_at(cycles)).unwrap();
    } else {
        writeln!(
            out,
            "; --- Bounded ATPG / fault-observability miter (cycles 0..={cycles}) ---"
        )
        .unwrap();
        let all_diffs: Vec<String> = (0..=cycles).map(diff_at).collect();
        if all_diffs.len() == 1 {
            writeln!(out, "(assert {})", all_diffs[0]).unwrap();
        } else {
            writeln!(out, "(assert (or {}))", all_diffs.join(" ")).unwrap();
        }
    }

    writeln!(out, "(check-sat)").unwrap();
    if emit_model {
        writeln!(out, "(get-model)").unwrap();
    }
    Ok(out)
}

/// Extract a clean golden-side [`WitnessTrace`] and optional `fault__fault_seu_cyc` from a miter model.
fn parse_miter_witness(
    raw_model: &str,
    design: &ElaboratedDesign,
) -> (WitnessTrace, Option<usize>) {
    // Parse optional `fault__fault_seu_cyc` value if present.
    let mut seu_cycle = None;
    if let Some(pos) = raw_model.find("fault__fault_seu_cyc") {
        let rest = &raw_model[pos..];
        if let Some(hpos) = rest.find("#x") {
            let hex: String = rest[hpos + 2..]
                .chars()
                .take_while(|c| c.is_ascii_hexdigit())
                .collect();
            if let Ok(v) = usize::from_str_radix(&hex, 16) {
                seu_cycle = Some(v);
            }
        } else if let Some(bpos) = rest.find("#b") {
            let bin: String = rest[bpos + 2..]
                .chars()
                .take_while(|c| *c == '0' || *c == '1')
                .collect();
            if let Ok(v) = usize::from_str_radix(&bin, 2) {
                seu_cycle = Some(v);
            }
        }
    }

    // Strip `gold__` prefix so standard `parse_smt2_model` binds golden primary inputs cleanly
    // while leaving `fault__` definitions un-matched (they have `fault__` prefix).
    let cleaned = raw_model.replace("gold__", "");
    let wt = parse_smt2_model(&cleaned, design);
    (wt, seu_cycle)
}

/// Formally check a single fault `(sig, bit, model)` on `design` using bounded BMC or unbounded
/// k-induction (`cfg.prove == true`).
pub fn check_fault_miter(
    design: &ElaboratedDesign,
    fault: &FormalFaultSpec,
    cfg: &AtpgConfig,
    solver: &str,
) -> Result<AtpgFaultResult, String> {
    let t0 = Instant::now();
    let max_k = cfg.cycles.max(1);
    let sig_info = design.signal(fault.sig);
    let width = sig_width_bits(sig_info).max(1);

    if let FormalFaultKind::SeuAtCycle(c) = fault.kind
        && c > max_k
    {
        return Err(format!(
            "formal fault `seu@{c}` exceeds `--cycles {}` bound",
            cfg.cycles
        ));
    }

    if !cfg.prove {
        let smt2 = lower_fault_miter_to_smt2(design, fault, cfg, max_k, true, false)?;
        let sr = solve_smt2_with_timeout(&smt2, solver, cfg.timeout_ms)?;
        let (outcome, witness) = match sr.status.as_str() {
            "sat" => {
                let (wt, seu_cyc) = parse_miter_witness(&sr.raw_output, design);
                let seu_cycle = match fault.kind {
                    FormalFaultKind::SeuAtCycle(c) => Some(c),
                    FormalFaultKind::SeuAnyCycle => seu_cyc,
                    _ => None,
                };
                (
                    AtpgOutcome::Detectable {
                        cycles: max_k,
                        seu_cycle,
                    },
                    Some(wt),
                )
            }
            "unsat" => (AtpgOutcome::BoundedSafe { cycles: max_k }, None),
            other => (
                AtpgOutcome::Unknown {
                    reason: format!("solver returned `{other}`"),
                },
                None,
            ),
        };
        return Ok(AtpgFaultResult {
            signal_path: sig_info.path.clone(),
            sig_id: fault.sig,
            bit: fault.bit,
            width,
            model: fault.kind.clone(),
            outcome,
            witness,
            wall_ms: t0.elapsed().as_millis() as u64,
        });
    }

    // Incremental k-induction (`k = 1..=max_k`)
    // For time-dependent `SeuAtCycle(c)`, base case must cover `0..=(c + k)` so the fault actually
    // fires and propagates for `k` post-fault cycles, while the inductive step is fault-free.
    let (k_upper, base_offset) = match fault.kind {
        FormalFaultKind::SeuAtCycle(c) => {
            if c == max_k {
                let base_smt = lower_fault_miter_to_smt2(design, fault, cfg, max_k, true, false)?;
                let base_sr = solve_smt2_with_timeout(&base_smt, solver, cfg.timeout_ms)?;
                let (outcome, witness) = match base_sr.status.as_str() {
                    "sat" => {
                        let (wt, _) = parse_miter_witness(&base_sr.raw_output, design);
                        (
                            AtpgOutcome::Detectable {
                                cycles: max_k,
                                seu_cycle: Some(c),
                            },
                            Some(wt),
                        )
                    }
                    "unsat" => (AtpgOutcome::BoundedSafe { cycles: max_k }, None),
                    other => (
                        AtpgOutcome::Unknown {
                            reason: format!("base case k={max_k} returned `{other}`"),
                        },
                        None,
                    ),
                };
                return Ok(AtpgFaultResult {
                    signal_path: sig_info.path.clone(),
                    sig_id: fault.sig,
                    bit: fault.bit,
                    width,
                    model: fault.kind.clone(),
                    outcome,
                    witness,
                    wall_ms: t0.elapsed().as_millis() as u64,
                });
            }
            (max_k - c, c)
        }
        _ => (max_k, 0),
    };
    for k in 1..=k_upper {
        let base_cycles = base_offset + k;
        let base_smt = lower_fault_miter_to_smt2(design, fault, cfg, base_cycles, true, false)?;
        let base_sr = solve_smt2_with_timeout(&base_smt, solver, cfg.timeout_ms)?;
        match base_sr.status.as_str() {
            "sat" => {
                let (wt, seu_cyc) = parse_miter_witness(&base_sr.raw_output, design);
                let seu_cycle = match fault.kind {
                    FormalFaultKind::SeuAtCycle(c) => Some(c),
                    FormalFaultKind::SeuAnyCycle => seu_cyc,
                    _ => None,
                };
                return Ok(AtpgFaultResult {
                    signal_path: sig_info.path.clone(),
                    sig_id: fault.sig,
                    bit: fault.bit,
                    width,
                    model: fault.kind.clone(),
                    outcome: AtpgOutcome::Detectable {
                        cycles: k,
                        seu_cycle,
                    },
                    witness: Some(wt),
                    wall_ms: t0.elapsed().as_millis() as u64,
                });
            }
            "unsat" => {}
            other => {
                return Ok(AtpgFaultResult {
                    signal_path: sig_info.path.clone(),
                    sig_id: fault.sig,
                    bit: fault.bit,
                    width,
                    model: fault.kind.clone(),
                    outcome: AtpgOutcome::Unknown {
                        reason: format!("base case k={k} returned `{other}`"),
                    },
                    witness: None,
                    wall_ms: t0.elapsed().as_millis() as u64,
                });
            }
        }

        let step_smt = lower_fault_miter_to_smt2(design, fault, cfg, k, false, true)?;
        let step_sr = solve_smt2_with_timeout(&step_smt, solver, cfg.timeout_ms)?;
        match step_sr.status.as_str() {
            "unsat" => {
                return Ok(AtpgFaultResult {
                    signal_path: sig_info.path.clone(),
                    sig_id: fault.sig,
                    bit: fault.bit,
                    width,
                    model: fault.kind.clone(),
                    outcome: AtpgOutcome::ProvedSafe { k },
                    witness: None,
                    wall_ms: t0.elapsed().as_millis() as u64,
                });
            }
            "sat" => {
                // Spurious inductive counterexample; increment k and retry.
            }
            other => {
                return Ok(AtpgFaultResult {
                    signal_path: sig_info.path.clone(),
                    sig_id: fault.sig,
                    bit: fault.bit,
                    width,
                    model: fault.kind.clone(),
                    outcome: AtpgOutcome::Unknown {
                        reason: format!("inductive step k={k} returned `{other}`"),
                    },
                    witness: None,
                    wall_ms: t0.elapsed().as_millis() as u64,
                });
            }
        }
    }

    Ok(AtpgFaultResult {
        signal_path: sig_info.path.clone(),
        sig_id: fault.sig,
        bit: fault.bit,
        width,
        model: fault.kind.clone(),
        outcome: AtpgOutcome::BoundedSafe { cycles: max_k },
        witness: None,
        wall_ms: t0.elapsed().as_millis() as u64,
    })
}

fn sig_width_bits(sig: &forkline_elab::SignalInfo) -> usize {
    match &sig.layout {
        forkline_elab::ValueLayout::Logic9 => 1,
        forkline_elab::ValueLayout::Array {
            left, right, elem, ..
        } if matches!(**elem, forkline_elab::ValueLayout::Logic9) => {
            (left - right).unsigned_abs() as usize + 1
        }
        forkline_elab::ValueLayout::Scalar { bits, .. } => (*bits).clamp(1, 64),
        forkline_elab::ValueLayout::Enum { variants } => {
            let n = variants.len().max(2);
            (usize::BITS - (n - 1).leading_zeros()).max(1) as usize
        }
        _ => 0,
    }
}

/// Discover target `(SigId, width)` signals for an ATPG campaign.
pub fn discover_atpg_targets(
    design: &ElaboratedDesign,
    cfg: &AtpgConfig,
) -> Result<Vec<(SigId, usize)>, String> {
    // Run a lightweight 1-cycle probe body to collect exact clocked registers if no explicit targets.
    let mut probe = String::new();
    let probe_cfg = FormalConfig {
        cycles: 1,
        strict: false,
        emit_model: false,
        clock: cfg.clock.clone(),
        ..FormalConfig::default()
    };
    let body = lower_design_body_into(&mut probe, design, &probe_cfg)?;

    let mut targets = Vec::new();
    for (idx, sig) in design.signals.iter().enumerate() {
        let sid = SigId(idx as u32);
        let Some(bv) = &body.sig_bvs[idx] else {
            continue;
        };
        if bv.width == 0 {
            continue;
        }
        let path_low = sig.path.to_ascii_lowercase();
        let leaf = sig
            .path
            .rsplit('.')
            .next()
            .unwrap_or(&sig.path)
            .to_ascii_lowercase();

        if !cfg.exclude_substrings.is_empty()
            && cfg
                .exclude_substrings
                .iter()
                .any(|ex| path_low.contains(&ex.to_ascii_lowercase()))
        {
            continue;
        }

        if !cfg.target_signals.is_empty() {
            let hit = cfg.target_signals.iter().any(|want| {
                let w = want.trim().to_ascii_lowercase();
                path_low == w || leaf == w || path_low.ends_with(&format!(".{w}"))
            });
            if !hit {
                continue;
            }
        } else {
            // Default: all clocked registers (optionally filtered by include_prefix).
            if !body.clocked_sigs.contains(&sid) {
                continue;
            }
            if !cfg.include_prefix.is_empty()
                && !leaf.starts_with(&cfg.include_prefix.to_ascii_lowercase())
            {
                continue;
            }
        }
        targets.push((sid, bv.width));
    }
    Ok(targets)
}

/// Run a complete formal fault equivalence & ATPG campaign over all selected target register bits.
pub fn run_atpg_campaign(
    design: &ElaboratedDesign,
    cfg: &AtpgConfig,
    solver: &str,
) -> Result<AtpgReport, String> {
    let t0 = Instant::now();
    let targets = discover_atpg_targets(design, cfg)?;
    let models = if cfg.models.is_empty() {
        vec![FormalFaultKind::StuckAt0, FormalFaultKind::StuckAt1]
    } else {
        cfg.models.clone()
    };

    let mut fault_list = Vec::new();
    'outer: for (sid, width) in targets {
        for bit in 0..width {
            for model in &models {
                fault_list.push(FormalFaultSpec {
                    sig: sid,
                    bit,
                    kind: model.clone(),
                });
                if cfg.max_faults > 0 && fault_list.len() >= cfg.max_faults {
                    break 'outer;
                }
            }
        }
    }

    let mut results = Vec::with_capacity(fault_list.len());
    let mut detectable = 0usize;
    let mut proved_safe = 0usize;
    let mut bounded_safe = 0usize;
    let mut unknown = 0usize;

    for f in &fault_list {
        let r = check_fault_miter(design, f, cfg, solver)?;
        match &r.outcome {
            AtpgOutcome::Detectable { .. } => detectable += 1,
            AtpgOutcome::ProvedSafe { .. } => proved_safe += 1,
            AtpgOutcome::BoundedSafe { .. } => bounded_safe += 1,
            AtpgOutcome::Unknown { .. } => unknown += 1,
        }
        results.push(r);
    }

    let total_faults = results.len();
    let resolved = detectable + proved_safe;
    let resolved_pct = if total_faults == 0 {
        100.0
    } else {
        (resolved as f64 / total_faults as f64) * 100.0
    };

    Ok(AtpgReport {
        top: design.top_name.clone(),
        solver: solver.to_owned(),
        cycles: cfg.cycles,
        prove_mode: cfg.prove,
        total_faults,
        detectable,
        proved_safe,
        bounded_safe,
        unknown,
        resolved_pct,
        wall_ms: t0.elapsed().as_millis() as u64,
        results,
    })
}

/// Emit a standalone VHDL-2008 ATPG regression testbench exercising every synthesized killer vector.
pub fn emit_atpg_vhdl_testbench(
    design: &ElaboratedDesign,
    report: &AtpgReport,
    clock_port: &str,
) -> String {
    let mut out = String::with_capacity(4096);
    let top = &design.top_name;
    let tb_name = format!("tb_{top}_atpg");
    writeln!(out, "-- Auto-generated by `forkline atpg`").unwrap();
    writeln!(
        out,
        "-- Top: {top} | Faults: {} | Detectable: {} | Proved Safe: {} | Bounded Safe: {}",
        report.total_faults, report.detectable, report.proved_safe, report.bounded_safe
    )
    .unwrap();
    writeln!(out, "library ieee;").unwrap();
    writeln!(out, "use ieee.std_logic_1164.all;").unwrap();
    writeln!(out, "use ieee.numeric_std.all;").unwrap();
    writeln!(out).unwrap();
    writeln!(out, "entity {tb_name} is").unwrap();
    writeln!(out, "end entity {tb_name};").unwrap();
    writeln!(out).unwrap();
    writeln!(out, "architecture sim of {tb_name} is").unwrap();

    // Declare signals for top-level ports.
    let mut top_ports = Vec::new();
    for sig in &design.signals {
        if sig.inst != design.top || !sig.is_port {
            continue;
        }
        let leaf = sig.path.rsplit('.').next().unwrap_or(&sig.path).to_owned();
        let ty = match &sig.layout {
            forkline_elab::ValueLayout::Logic9 => "std_logic".to_owned(),
            forkline_elab::ValueLayout::Array {
                left,
                right,
                dir,
                elem,
                ..
            } if matches!(**elem, forkline_elab::ValueLayout::Logic9) => {
                let base = if sig.is_unsigned {
                    "unsigned"
                } else if sig.is_signed {
                    "signed"
                } else {
                    "std_logic_vector"
                };
                let dkw = if *dir == forkline_hir::Dir::To {
                    "to"
                } else {
                    "downto"
                };
                format!("{base}({left} {dkw} {right})")
            }
            _ => continue,
        };
        let init = match &sig.layout {
            forkline_elab::ValueLayout::Logic9 => "'0'",
            _ => "(others => '0')",
        };
        writeln!(out, "  signal s_{leaf} : {ty} := {init};").unwrap();
        top_ports.push((leaf, sig.layout.clone(), sig.port_mode));
    }
    writeln!(out, "  signal s_done : boolean := false;").unwrap();
    writeln!(out, "begin").unwrap();

    // Clock generator if clock port exists.
    if top_ports
        .iter()
        .any(|(n, _, _)| n.eq_ignore_ascii_case(clock_port))
    {
        writeln!(out, "  p_clk : process").unwrap();
        writeln!(out, "  begin").unwrap();
        writeln!(out, "    while not s_done loop").unwrap();
        writeln!(
            out,
            "      s_{clock_port} <= '0'; wait for 5 ns; s_{clock_port} <= '1'; wait for 5 ns;"
        )
        .unwrap();
        writeln!(out, "    end loop;").unwrap();
        writeln!(out, "    wait;").unwrap();
        writeln!(out, "  end process;").unwrap();
    }

    // DUT instantiation.
    writeln!(out, "  u_dut : entity work.{top}").unwrap();
    writeln!(out, "    port map (").unwrap();
    for (idx, (leaf, _, _)) in top_ports.iter().enumerate() {
        let comma = if idx + 1 == top_ports.len() { "" } else { "," };
        writeln!(out, "      {leaf} => s_{leaf}{comma}").unwrap();
    }
    writeln!(out, "    );").unwrap();
    writeln!(out).unwrap();

    // Stimulus process replaying every synthesized ATPG killer vector.
    writeln!(out, "  p_atpg : process").unwrap();
    writeln!(out, "  begin").unwrap();
    let mut vec_idx = 0usize;
    for r in &report.results {
        let Some(ref wt) = r.witness else { continue };
        vec_idx += 1;
        writeln!(
            out,
            "    -- Pattern #{vec_idx}: {}[{}] ({})",
            r.signal_path,
            r.bit,
            r.model.as_str()
        )
        .unwrap();
        for cyc in &wt.cycles {
            for (pname, bits) in &cyc.inputs {
                if pname.eq_ignore_ascii_case(clock_port) {
                    continue;
                }
                if let Some((leaf, layout, _)) = top_ports
                    .iter()
                    .find(|(n, _, _)| n.eq_ignore_ascii_case(pname))
                {
                    match layout {
                        forkline_elab::ValueLayout::Logic9 => {
                            let ch = bits.chars().next().unwrap_or('0');
                            writeln!(out, "    s_{leaf} <= '{ch}';").unwrap();
                        }
                        forkline_elab::ValueLayout::Array {
                            left, right, elem, ..
                        } if matches!(**elem, forkline_elab::ValueLayout::Logic9) => {
                            let len = (left - right).unsigned_abs() as usize + 1;
                            let mut padded = bits.clone();
                            while padded.len() < len {
                                padded.insert(0, '0');
                            }
                            padded.truncate(len);
                            writeln!(out, "    s_{leaf} <= \"{padded}\";").unwrap();
                        }
                        _ => {}
                    }
                }
            }
            writeln!(out, "    wait for 10 ns;").unwrap();
        }
    }
    writeln!(
        out,
        "    report \"ATPG_SUITE_DONE patterns={vec_idx}\" severity note;"
    )
    .unwrap();
    writeln!(out, "    s_done <= true;").unwrap();
    writeln!(out, "    wait;").unwrap();
    writeln!(out, "  end process;").unwrap();
    writeln!(out, "end architecture sim;").unwrap();
    out
}
