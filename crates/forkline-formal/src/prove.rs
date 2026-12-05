//! Unbounded k-Induction (`forkline formal --prove`) and Sequential Equivalence Checking (`forkline eq`).
//!
//! - **k-Induction**: Proves embedded `-- psl` properties for **all time ($0 \dots \infty$)** by
//!   iteratively solving a Base Case (from cycle-0 initial state or a live CoW snapshot) and an
//!   Inductive Step (from an arbitrary unconstrained state with Sheeran-Singh-Stålmarck simple-path
//!   constraints). Stops immediately on `PROVED (k=...)` or `FALSIFIED (k=...)` with a concrete model.
//! - **Equivalence Checking (`forkline eq`)**: Builds a unified `QF_BV` miter combining `ref` and
//!   `impl` VHDL-2008 entities under shared symbolic inputs, checking bounded equivalence or
//!   unbounded k-induction equivalence (`--prove`).

use std::fmt::Write as _;
use std::time::Instant;

use forkline_base::Json;
use forkline_elab::{ElaboratedDesign, SigId};
use forkline_hir::PortMode;

use crate::{
    DEFAULT_SOLVER_TIMEOUT_MS, FormalConfig, SigBv, lower_design_body_into, lower_to_smt2,
    solve_smt2_with_timeout,
};

/// Outcome of an unbounded k-induction proof attempt.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofOutcome {
    /// Mathematically proved for all cycles $0 \dots \infty$ at induction depth `k`.
    Proved { k: usize },
    /// Counterexample found in base case at cycle depth `k`.
    Falsified { k: usize },
    /// No counterexample up to `max_k`, but inductive step remained SAT (strengthen invariants or raise `--cycles`).
    BoundedSafe { max_k: usize },
    /// Solver returned `unknown` or timed out at depth `k`.
    Unknown { k: usize, reason: String },
}

impl ProofOutcome {
    pub fn as_str(&self) -> &'static str {
        match self {
            ProofOutcome::Proved { .. } => "proved",
            ProofOutcome::Falsified { .. } => "falsified",
            ProofOutcome::BoundedSafe { .. } => "bounded_safe",
            ProofOutcome::Unknown { .. } => "unknown",
        }
    }
}

/// Complete report from [`run_kinduction_proof`].
#[derive(Clone, Debug)]
pub struct KInductionReport {
    pub top: String,
    pub solver: String,
    pub outcome: ProofOutcome,
    pub num_psl_props: usize,
    pub num_state_regs: usize,
    pub base_checks: usize,
    pub step_checks: usize,
    pub wall_ms: u64,
    pub counterexample_model: Option<String>,
    pub last_smt2: String,
}

impl KInductionReport {
    pub fn to_json(&self) -> Json {
        let k_val = match &self.outcome {
            ProofOutcome::Proved { k }
            | ProofOutcome::Falsified { k }
            | ProofOutcome::Unknown { k, .. } => *k,
            ProofOutcome::BoundedSafe { max_k } => *max_k,
        };
        let mut fields = vec![
            ("top", Json::from(self.top.as_str())),
            ("solver", Json::from(self.solver.as_str())),
            ("status", Json::from(self.outcome.as_str())),
            ("k", Json::from(k_val)),
            ("psl_props", Json::from(self.num_psl_props)),
            ("state_regs", Json::from(self.num_state_regs)),
            ("base_checks", Json::from(self.base_checks)),
            ("step_checks", Json::from(self.step_checks)),
            ("wall_ms", Json::UInt(self.wall_ms)),
        ];
        if let ProofOutcome::Unknown { ref reason, .. } = self.outcome {
            fields.push(("reason", Json::from(reason.as_str())));
        }
        Json::obj(fields)
    }
}

/// Run incremental k-induction (`k = 1..=cfg.cycles`) to prove all `-- psl` properties on `design`
/// for all time ($0 \dots \infty$).
pub fn run_kinduction_proof(
    design: &ElaboratedDesign,
    cfg: &FormalConfig,
    solver: &str,
    timeout_ms: u64,
) -> Result<KInductionReport, String> {
    let t0 = Instant::now();
    let max_k = cfg.cycles.max(1);
    let mut base_checks = 0usize;
    let mut step_checks = 0usize;
    let mut num_psl_props = 0usize;
    let mut num_state_regs = 0usize;
    let mut last_smt2 = String::new();

    for k in 1..=max_k {
        // 1. Base case at depth k (from cycle-0 initializers or snapshot overrides)
        let mut base_cfg = cfg.clone();
        base_cfg.cycles = k;
        base_cfg.check_psl = true;
        base_cfg.unconstrained_init = false;
        base_cfg.psl_inductive_step = false;
        base_cfg.emit_model = true;
        let base_low = lower_to_smt2(design, &base_cfg)?;
        num_psl_props = base_low.num_psl_props;
        num_state_regs = base_low.num_state_regs;
        if num_psl_props == 0 {
            return Err(format!(
                "no `-- psl` assertions found on `{}` to prove with k-induction",
                design.top_name
            ));
        }
        last_smt2 = base_low.smt2.clone();
        base_checks += 1;
        let base_res = solve_smt2_with_timeout(&base_low.smt2, solver, timeout_ms)?;
        match base_res.status.as_str() {
            "sat" => {
                return Ok(KInductionReport {
                    top: design.top_name.clone(),
                    solver: solver.to_owned(),
                    outcome: ProofOutcome::Falsified { k },
                    num_psl_props,
                    num_state_regs,
                    base_checks,
                    step_checks,
                    wall_ms: t0.elapsed().as_millis() as u64,
                    counterexample_model: Some(base_res.raw_output),
                    last_smt2,
                });
            }
            "unsat" => {}
            other => {
                return Ok(KInductionReport {
                    top: design.top_name.clone(),
                    solver: solver.to_owned(),
                    outcome: ProofOutcome::Unknown {
                        k,
                        reason: format!("base case returned `{other}`"),
                    },
                    num_psl_props,
                    num_state_regs,
                    base_checks,
                    step_checks,
                    wall_ms: t0.elapsed().as_millis() as u64,
                    counterexample_model: None,
                    last_smt2,
                });
            }
        }

        // 2. Inductive step at depth k (unconstrained arbitrary s_0 + simple-path constraint)
        let mut step_cfg = cfg.clone();
        step_cfg.cycles = k;
        step_cfg.check_psl = true;
        step_cfg.unconstrained_init = true;
        step_cfg.init_state_overrides.clear();
        step_cfg.psl_inductive_step = true;
        step_cfg.emit_model = false;
        let step_low = lower_to_smt2(design, &step_cfg)?;
        last_smt2 = step_low.smt2.clone();
        step_checks += 1;
        let step_res = solve_smt2_with_timeout(&step_low.smt2, solver, timeout_ms)?;
        match step_res.status.as_str() {
            "unsat" => {
                return Ok(KInductionReport {
                    top: design.top_name.clone(),
                    solver: solver.to_owned(),
                    outcome: ProofOutcome::Proved { k },
                    num_psl_props,
                    num_state_regs,
                    base_checks,
                    step_checks,
                    wall_ms: t0.elapsed().as_millis() as u64,
                    counterexample_model: None,
                    last_smt2,
                });
            }
            "sat" => {
                // Spurious inductive counterexample — increase k and continue!
            }
            other => {
                return Ok(KInductionReport {
                    top: design.top_name.clone(),
                    solver: solver.to_owned(),
                    outcome: ProofOutcome::Unknown {
                        k,
                        reason: format!("inductive step returned `{other}`"),
                    },
                    num_psl_props,
                    num_state_regs,
                    base_checks,
                    step_checks,
                    wall_ms: t0.elapsed().as_millis() as u64,
                    counterexample_model: None,
                    last_smt2,
                });
            }
        }
    }

    Ok(KInductionReport {
        top: design.top_name.clone(),
        solver: solver.to_owned(),
        outcome: ProofOutcome::BoundedSafe { max_k },
        num_psl_props,
        num_state_regs,
        base_checks,
        step_checks,
        wall_ms: t0.elapsed().as_millis() as u64,
        counterexample_model: None,
        last_smt2,
    })
}

/// Configuration for formal equivalence checking (`forkline eq`).
#[derive(Clone, Debug)]
pub struct EquivConfig {
    /// Bounded unroll depth (or max `k` when `prove == true`).
    pub cycles: usize,
    /// Run unbounded k-induction equivalence proof (`--prove`).
    pub prove: bool,
    /// Optional primary clock filter.
    pub clock: Option<String>,
    /// Strict QF_BV lowering (default: true).
    pub strict: bool,
    /// Emit `(get-model)` on SAT.
    pub emit_model: bool,
    /// Optional output port subset filter (empty = check all common top-level outputs).
    pub outputs: Vec<String>,
    /// Solver timeout in milliseconds.
    pub timeout_ms: u64,
}

impl Default for EquivConfig {
    fn default() -> Self {
        Self {
            cycles: 10,
            prove: false,
            clock: None,
            strict: true,
            emit_model: true,
            outputs: Vec::new(),
            timeout_ms: DEFAULT_SOLVER_TIMEOUT_MS,
        }
    }
}

/// Result of lowering a dual-design equivalence miter to SMT-LIB2.
#[derive(Clone, Debug)]
pub struct EquivLowering {
    pub smt2: String,
    pub cycles: usize,
    pub matched_inputs: Vec<String>,
    pub matched_outputs: Vec<String>,
}

/// Outcome of formal equivalence checking.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EquivOutcome {
    /// Unboundedly equivalent for all cycles $0 \dots \infty$ (via k-induction at depth `k`).
    ProvedEquivalent { k: usize },
    /// Equivalent for all cycles `0..=cycles` (bounded BMC).
    BoundedEquivalent { cycles: usize },
    /// Distinguishing input sequence found where `ref` and `impl` outputs differ!
    NotEquivalent { k: usize },
    /// Solver returned `unknown` or timed out.
    Unknown { k: usize, reason: String },
}

impl EquivOutcome {
    pub fn as_str(&self) -> &'static str {
        match self {
            EquivOutcome::ProvedEquivalent { .. } => "proved_equivalent",
            EquivOutcome::BoundedEquivalent { .. } => "bounded_equivalent",
            EquivOutcome::NotEquivalent { .. } => "not_equivalent",
            EquivOutcome::Unknown { .. } => "unknown",
        }
    }
}

/// Complete report from [`run_equiv_check`].
#[derive(Clone, Debug)]
pub struct EquivReport {
    pub ref_top: String,
    pub impl_top: String,
    pub solver: String,
    pub outcome: EquivOutcome,
    pub matched_inputs: Vec<String>,
    pub matched_outputs: Vec<String>,
    pub wall_ms: u64,
    pub counterexample_model: Option<String>,
    pub smt2: String,
}

impl EquivReport {
    pub fn to_json(&self) -> Json {
        let depth = match &self.outcome {
            EquivOutcome::ProvedEquivalent { k }
            | EquivOutcome::NotEquivalent { k }
            | EquivOutcome::Unknown { k, .. } => *k,
            EquivOutcome::BoundedEquivalent { cycles } => *cycles,
        };
        let mut fields = vec![
            ("ref", Json::from(self.ref_top.as_str())),
            ("impl", Json::from(self.impl_top.as_str())),
            ("solver", Json::from(self.solver.as_str())),
            ("status", Json::from(self.outcome.as_str())),
            ("cycles", Json::from(depth)),
            (
                "matched_inputs",
                Json::Array(self.matched_inputs.iter().map(|s| Json::from(s.as_str())).collect()),
            ),
            (
                "matched_outputs",
                Json::Array(self.matched_outputs.iter().map(|s| Json::from(s.as_str())).collect()),
            ),
            ("wall_ms", Json::UInt(self.wall_ms)),
        ];
        if let EquivOutcome::Unknown { ref reason, .. } = self.outcome {
            fields.push(("reason", Json::from(reason.as_str())));
        }
        Json::obj(fields)
    }
}

fn collect_top_ports(
    design: &ElaboratedDesign,
    sig_bvs: &[Option<SigBv>],
    want_in: bool,
) -> Vec<(String, SigId, SigBv)> {
    let mut out = Vec::new();
    for (idx, sig) in design.signals.iter().enumerate() {
        if sig.inst != design.top || !sig.is_port {
            continue;
        }
        let matches_dir = if want_in {
            matches!(sig.port_mode, Some(PortMode::In | PortMode::InOut))
        } else {
            matches!(sig.port_mode, Some(PortMode::Out | PortMode::InOut))
        };
        if !matches_dir {
            continue;
        }
        if let Some(bv) = &sig_bvs[idx] {
            out.push((sig.display_name.clone(), SigId(idx as u32), bv.clone()));
        }
    }
    out
}

/// Lower a `ref` vs `impl` sequential/combinational equivalence miter to a single `QF_BV` SMT-LIB2 script.
pub fn lower_equiv_to_smt2(
    ref_design: &ElaboratedDesign,
    impl_design: &ElaboratedDesign,
    cfg: &EquivConfig,
    inductive_step: bool,
) -> Result<EquivLowering, String> {
    let mut out = String::with_capacity(8192);
    writeln!(
        out,
        "; Generated by forkline eq (QF_BV formal equivalence miter: ref=`{}` vs impl=`{}`)",
        ref_design.top_name, impl_design.top_name
    )
    .unwrap();
    writeln!(out, "(set-logic QF_BV)").unwrap();
    if cfg.emit_model && !inductive_step {
        writeln!(out, "(set-option :produce-models true)").unwrap();
    }
    writeln!(out).unwrap();

    let ref_cfg = FormalConfig {
        cycles: cfg.cycles,
        target: None,
        check_psl: false,
        emit_model: false,
        clock: cfg.clock.clone(),
        strict: cfg.strict,
        unconstrained_init: inductive_step,
        init_state_overrides: Vec::new(),
        psl_inductive_step: false,
        smt_prefix: "ref__".to_owned(),
        fault_injection: None,
    };
    let impl_cfg = FormalConfig {
        smt_prefix: "impl__".to_owned(),
        ..ref_cfg.clone()
    };

    let ref_body = lower_design_body_into(&mut out, ref_design, &ref_cfg)?;
    writeln!(out).unwrap();
    let impl_body = lower_design_body_into(&mut out, impl_design, &impl_cfg)?;
    writeln!(out).unwrap();

    // Match top-level inputs and tie them across every cycle 0..=cycles
    let ref_ins = collect_top_ports(ref_design, &ref_body.sig_bvs, true);
    let impl_ins = collect_top_ports(impl_design, &impl_body.sig_bvs, true);
    let mut matched_inputs = Vec::new();
    writeln!(out, "; --- Shared symbolic inputs (ref == impl) ---").unwrap();
    for (rname, _, rbv) in &ref_ins {
        if let Some((_, _, ibv)) = impl_ins
            .iter()
            .find(|(iname, _, _)| iname.eq_ignore_ascii_case(rname))
        {
            if rbv.width != ibv.width {
                return Err(format!(
                    "input port `{rname}` width mismatch: ref is {} bits, impl is {} bits",
                    rbv.width, ibv.width
                ));
            }
            matched_inputs.push(rname.clone());
            for k in 0..=cfg.cycles {
                writeln!(out, "(assert (= {}_{k} {}_{k}))", rbv.smt_base, ibv.smt_base).unwrap();
            }
        }
    }
    for (key, ref_en) in &ref_body.foreign_clk_ens {
        if let Some(impl_en) = impl_body.foreign_clk_ens.get(key) {
            writeln!(out, "(assert (= {ref_en} {impl_en}))").unwrap();
        }
    }

    // Match top-level outputs
    let ref_outs = collect_top_ports(ref_design, &ref_body.sig_bvs, false);
    let impl_outs = collect_top_ports(impl_design, &impl_body.sig_bvs, false);
    let mut matched_outputs = Vec::new();
    let mut out_pairs: Vec<(String, SigBv, SigBv)> = Vec::new();
    for (rname, _, rbv) in &ref_outs {
        if !cfg.outputs.is_empty()
            && !cfg
                .outputs
                .iter()
                .any(|f| f.eq_ignore_ascii_case(rname))
        {
            continue;
        }
        if let Some((_, _, ibv)) = impl_outs
            .iter()
            .find(|(iname, _, _)| iname.eq_ignore_ascii_case(rname))
        {
            if rbv.width != ibv.width {
                return Err(format!(
                    "output port `{rname}` width mismatch: ref is {} bits, impl is {} bits",
                    rbv.width, ibv.width
                ));
            }
            matched_outputs.push(rname.clone());
            out_pairs.push((rname.clone(), rbv.clone(), ibv.clone()));
        }
    }
    if out_pairs.is_empty() {
        return Err(format!(
            "no matching top-level output ports found between `{}` and `{}`",
            ref_design.top_name, impl_design.top_name
        ));
    }

    writeln!(out).unwrap();
    if inductive_step {
        writeln!(
            out,
            "; --- Equivalence k-induction step: equal on 0..{}, differ at {} ---",
            cfg.cycles, cfg.cycles
        )
        .unwrap();
        for k in 0..cfg.cycles {
            for (_, rbv, ibv) in &out_pairs {
                writeln!(out, "(assert (= {}_{k} {}_{k}))", rbv.smt_base, ibv.smt_base).unwrap();
            }
        }
        // Simple-path constraint over combined (ref, impl) clocked state registers for k >= 2
        if cfg.cycles >= 2 {
            let mut reg_bases: Vec<String> = Vec::new();
            let mut ref_regs: Vec<SigId> = ref_body.clocked_sigs.iter().copied().collect();
            ref_regs.sort_by_key(|s| s.0);
            for sid in ref_regs {
                if let Some(bv) = &ref_body.sig_bvs[sid.0 as usize] {
                    reg_bases.push(bv.smt_base.clone());
                }
            }
            let mut impl_regs: Vec<SigId> = impl_body.clocked_sigs.iter().copied().collect();
            impl_regs.sort_by_key(|s| s.0);
            for sid in impl_regs {
                if let Some(bv) = &impl_body.sig_bvs[sid.0 as usize] {
                    reg_bases.push(bv.smt_base.clone());
                }
            }
            if !reg_bases.is_empty() {
                for i in 0..cfg.cycles {
                    for j in (i + 1)..cfg.cycles {
                        let diffs: Vec<String> = reg_bases
                            .iter()
                            .map(|b| format!("(not (= {b}_{i} {b}_{j}))"))
                            .collect();
                        writeln!(out, "(assert (or {}))", diffs.join(" ")).unwrap();
                    }
                }
            }
        }
        let k_last = cfg.cycles;
        let diffs: Vec<String> = out_pairs
            .iter()
            .map(|(_, rbv, ibv)| format!("(not (= {}_{k_last} {}_{k_last}))", rbv.smt_base, ibv.smt_base))
            .collect();
        writeln!(out, "(assert (or {}))", diffs.join(" ")).unwrap();
    } else {
        writeln!(
            out,
            "; --- Miter goal: exists cycle k in 0..={} where ref.out != impl.out ---",
            cfg.cycles
        )
        .unwrap();
        let mut diffs = Vec::new();
        for k in 0..=cfg.cycles {
            for (_, rbv, ibv) in &out_pairs {
                diffs.push(format!("(not (= {}_{k} {}_{k}))", rbv.smt_base, ibv.smt_base));
            }
        }
        writeln!(out, "(assert (or {}))", diffs.join("\n            ")).unwrap();
    }

    writeln!(out).unwrap();
    writeln!(out, "(check-sat)").unwrap();
    if cfg.emit_model && !inductive_step {
        writeln!(out, "(get-model)").unwrap();
    }

    Ok(EquivLowering {
        smt2: out,
        cycles: cfg.cycles,
        matched_inputs,
        matched_outputs,
    })
}

/// Run bounded or unbounded (`--prove` k-induction) equivalence checking between `ref_design` and `impl_design`.
pub fn run_equiv_check(
    ref_design: &ElaboratedDesign,
    impl_design: &ElaboratedDesign,
    cfg: &EquivConfig,
    solver: &str,
) -> Result<EquivReport, String> {
    let t0 = Instant::now();
    if !cfg.prove {
        let low = lower_equiv_to_smt2(ref_design, impl_design, cfg, false)?;
        let res = solve_smt2_with_timeout(&low.smt2, solver, cfg.timeout_ms)?;
        let (outcome, model) = match res.status.as_str() {
            "unsat" => (EquivOutcome::BoundedEquivalent { cycles: cfg.cycles }, None),
            "sat" => (
                EquivOutcome::NotEquivalent { k: cfg.cycles },
                Some(res.raw_output),
            ),
            other => (
                EquivOutcome::Unknown {
                    k: cfg.cycles,
                    reason: format!("solver returned `{other}`"),
                },
                None,
            ),
        };
        return Ok(EquivReport {
            ref_top: ref_design.top_name.clone(),
            impl_top: impl_design.top_name.clone(),
            solver: solver.to_owned(),
            outcome,
            matched_inputs: low.matched_inputs,
            matched_outputs: low.matched_outputs,
            wall_ms: t0.elapsed().as_millis() as u64,
            counterexample_model: model,
            smt2: low.smt2,
        });
    }

    // Unbounded k-induction equivalence check (`k = 1..=cfg.cycles`)
    let max_k = cfg.cycles.max(1);
    let mut last_low = None;
    for k in 1..=max_k {
        let mut kcfg = cfg.clone();
        kcfg.cycles = k;
        let base_low = lower_equiv_to_smt2(ref_design, impl_design, &kcfg, false)?;
        let base_res = solve_smt2_with_timeout(&base_low.smt2, solver, cfg.timeout_ms)?;
        match base_res.status.as_str() {
            "sat" => {
                return Ok(EquivReport {
                    ref_top: ref_design.top_name.clone(),
                    impl_top: impl_design.top_name.clone(),
                    solver: solver.to_owned(),
                    outcome: EquivOutcome::NotEquivalent { k },
                    matched_inputs: base_low.matched_inputs,
                    matched_outputs: base_low.matched_outputs,
                    wall_ms: t0.elapsed().as_millis() as u64,
                    counterexample_model: Some(base_res.raw_output),
                    smt2: base_low.smt2,
                });
            }
            "unsat" => {}
            other => {
                return Ok(EquivReport {
                    ref_top: ref_design.top_name.clone(),
                    impl_top: impl_design.top_name.clone(),
                    solver: solver.to_owned(),
                    outcome: EquivOutcome::Unknown {
                        k,
                        reason: format!("base case returned `{other}`"),
                    },
                    matched_inputs: base_low.matched_inputs,
                    matched_outputs: base_low.matched_outputs,
                    wall_ms: t0.elapsed().as_millis() as u64,
                    counterexample_model: None,
                    smt2: base_low.smt2,
                });
            }
        }

        let step_low = lower_equiv_to_smt2(ref_design, impl_design, &kcfg, true)?;
        let step_res = solve_smt2_with_timeout(&step_low.smt2, solver, cfg.timeout_ms)?;
        match step_res.status.as_str() {
            "unsat" => {
                return Ok(EquivReport {
                    ref_top: ref_design.top_name.clone(),
                    impl_top: impl_design.top_name.clone(),
                    solver: solver.to_owned(),
                    outcome: EquivOutcome::ProvedEquivalent { k },
                    matched_inputs: step_low.matched_inputs,
                    matched_outputs: step_low.matched_outputs,
                    wall_ms: t0.elapsed().as_millis() as u64,
                    counterexample_model: None,
                    smt2: step_low.smt2,
                });
            }
            "sat" => {
                last_low = Some(base_low);
            }
            other => {
                return Ok(EquivReport {
                    ref_top: ref_design.top_name.clone(),
                    impl_top: impl_design.top_name.clone(),
                    solver: solver.to_owned(),
                    outcome: EquivOutcome::Unknown {
                        k,
                        reason: format!("inductive step returned `{other}`"),
                    },
                    matched_inputs: step_low.matched_inputs,
                    matched_outputs: step_low.matched_outputs,
                    wall_ms: t0.elapsed().as_millis() as u64,
                    counterexample_model: None,
                    smt2: step_low.smt2,
                });
            }
        }
    }

    let low = last_low.unwrap();
    Ok(EquivReport {
        ref_top: ref_design.top_name.clone(),
        impl_top: impl_design.top_name.clone(),
        solver: solver.to_owned(),
        outcome: EquivOutcome::BoundedEquivalent { cycles: max_k },
        matched_inputs: low.matched_inputs,
        matched_outputs: low.matched_outputs,
        wall_ms: t0.elapsed().as_millis() as u64,
        counterexample_model: None,
        smt2: low.smt2,
    })
}
