use std::cmp::Reverse;
use forkline_base::FastHashMap as HashMap;
use std::sync::{Arc, OnceLock};

fn default_verify_vm() -> bool {
    static VERIFY_VM: OnceLock<bool> = OnceLock::new();
    *VERIFY_VM.get_or_init(|| {
        std::env::var("FORKLINE_VERIFY_VM")
            .ok()
            .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
    })
}

use forkline_elab::{
    AssignId, ElabProcKind, ElabSensitivity, ElaboratedDesign, ImplicitAttrKind, InstId, ProcId, SigId,
    ValueLayout,
};

use crate::bytecode::{CompiledProgram, ProcCompileOutcome, VmScratch, VmStats, run_compiled_proc};
use crate::eval::EvalCtx;
use crate::fst::{FstWriter, WaveRingBuffer, WaveSink};
use crate::provenance::{WriteKind, NO_ASSIGN};
use crate::state::{
    DeltaUpdate, EventKind, ForceEntry, PackedDeltaUpdate, PackedKind, SimState, WaitCond,
    encode_packed_to_bytes,
};
use crate::value::{
    Logic9, SmallBytes, UNDRIVEN_DRV_BYTE, decode_signal, encode_signal,
    encode_signal_with_interner, resolve_logic_drivers_with_fallback,
};
use crate::wave::VcdWriter;

/// Zero-delta collapsed port connection (supports both full-signal and sub-element array ports).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct PortLink {
    pub dst: SigId,
    pub dst_off: usize,
    pub len: usize,
}

/// Immutable, pre-compiled execution plan shared across all CoW timeline branches via `Arc`.
pub struct SimPlan {
    pub sig_fanout: Vec<Vec<ProcId>>,
    /// Clock-domain edge-filtered fanout: processes whose entire body is `if rising_edge(clk) then ... end if;`.
    pub rising_fanout: Vec<Vec<ProcId>>,
    /// Clock-domain edge-filtered fanout: processes whose entire body is `if falling_edge(clk) then ... end if;`.
    pub falling_fanout: Vec<Vec<ProcId>>,
    pub port_links: Vec<Vec<PortLink>>,
    pub port_assign_fanout: Vec<Vec<ProcId>>,
    pub wait_procs: Vec<ProcId>,
    pub collapsed_port_procs: Vec<bool>,
    pub is_multi_driver: Vec<bool>,
    pub multi_driver_procs: HashMap<SigId, Vec<(u32, bool)>>,
    /// Every signal's driving processes and whether each drives the whole object.
    /// Used for `'driving` / `'driving_value` (including single-driver unresolved signals).
    pub all_drivers: Vec<Vec<(u32, bool)>>,
    pub bytecode: CompiledProgram,
}

impl SimPlan {
    pub fn build(design: &ElaboratedDesign) -> Arc<Self> {
        let (
            sig_fanout,
            rising_fanout,
            falling_fanout,
            port_links,
            port_assign_fanout,
            wait_procs,
            collapsed_port_procs,
            is_multi_driver,
            multi_driver_procs,
            all_drivers,
        ) = build_fanout(design);
        let bytecode = CompiledProgram::compile(design, &is_multi_driver);
        Arc::new(Self {
            sig_fanout,
            rising_fanout,
            falling_fanout,
            port_links,
            port_assign_fanout,
            wait_procs,
            collapsed_port_procs,
            is_multi_driver,
            multi_driver_procs,
            all_drivers,
            bytecode,
        })
    }

    /// Aggregate VM fast-path vs `EvalCtx` fallback telemetry across all elaborated processes.
    pub fn vm_stats(&self) -> VmStats {
        let total_procs = self.bytecode.outcomes.len();
        let mut compiled_vm = 0usize;
        let mut collapsed_ports = 0usize;
        let mut fallback_eval = 0usize;
        let mut reasons: HashMap<&'static str, usize> = HashMap::default();
        for (idx, outcome) in self.bytecode.outcomes.iter().enumerate() {
            if self.collapsed_port_procs.get(idx).copied().unwrap_or(false) {
                collapsed_ports += 1;
            } else {
                match *outcome {
                    ProcCompileOutcome::CompiledVm => compiled_vm += 1,
                    ProcCompileOutcome::CollapsedPort => collapsed_ports += 1,
                    ProcCompileOutcome::FallbackEvalCtx(reason) => {
                        fallback_eval += 1;
                        *reasons.entry(reason).or_insert(0) += 1;
                    }
                }
            }
        }
        let mut fallback_reasons: Vec<(&'static str, usize)> = reasons.into_iter().collect();
        fallback_reasons.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(b.0)));
        VmStats {
            total_procs,
            compiled_vm,
            collapsed_ports,
            fallback_eval,
            fallback_reasons,
        }
    }
}

/// Reusable execution scratch buffers for [`Simulator`], allowing harnesses like
/// [`crate::tb::ForklineTb`] to move [`SimState`] in and out with zero cloning and
/// zero per-call heap allocations.
pub struct SimScratch {
    vm: VmScratch,
    ready_buf: Vec<ProcId>,
    changed_buf: Vec<SigId>,
    updates_buf: Vec<DeltaUpdate>,
    packed_updates_buf: Vec<PackedDeltaUpdate>,
}

impl SimScratch {
    pub fn new() -> Self {
        Self {
            vm: VmScratch::new(),
            ready_buf: Vec::with_capacity(32),
            changed_buf: Vec::with_capacity(32),
            updates_buf: Vec::with_capacity(32),
            packed_updates_buf: Vec::with_capacity(64),
        }
    }
}

impl Default for SimScratch {
    fn default() -> Self {
        Self::new()
    }
}

/// High-performance IEEE 1076 delta-cycle simulator over a flat, cloneable `SimState`.
pub struct Simulator<'a> {
    pub design: &'a ElaboratedDesign,
    pub plan: Arc<SimPlan>,
    pub state: SimState,
    pub quiet: bool,
    /// Optional early-stop substring for fault campaigns: halts immediately on first matching line!
    pub stop_on_output: Option<String>,
    /// Dual-execution translation validation (`FORKLINE_VERIFY_VM=1` / `--verify-vm`):
    /// cross-checks every compiled bytecode process against `EvalCtx` on identical pre-state.
    pub verify_vm: bool,
    /// Number of process executions verified by `verify_vm`.
    pub verify_vm_checks: u64,
    /// When true, bypasses the bytecode VM fast path and executes all processes via `EvalCtx`.
    pub force_eval_only: bool,
    vm: VmScratch,
    ready_buf: Vec<ProcId>,
    changed_buf: Vec<SigId>,
    updates_buf: Vec<DeltaUpdate>,
    packed_updates_buf: Vec<PackedDeltaUpdate>,
    wave: Option<WaveSink>,
    cov_plan: Option<Arc<crate::coverage::CoveragePlan>>,
    cov_bytecode: Option<Arc<CompiledProgram>>,
    /// Predictable false when the design has no postponed processes (tb_rp hot path).
    has_postponed: bool,
    postponed_buf: Vec<ProcId>,
    need_init_postponed: bool,
}

impl<'a> Simulator<'a> {
    pub fn new(design: &'a ElaboratedDesign) -> Self {
        let plan = SimPlan::build(design);
        Self::with_plan(design, plan)
    }

    pub fn new_eval_only(design: &'a ElaboratedDesign) -> Self {
        let plan = SimPlan::build(design);
        Self::with_plan_opts(design, plan, true, true)
    }

    pub fn new_with_strict(design: &'a ElaboratedDesign, strict_runtime: bool) -> Self {
        let plan = SimPlan::build(design);
        Self::with_plan_strict(design, plan, strict_runtime)
    }

    pub fn with_plan(design: &'a ElaboratedDesign, plan: Arc<SimPlan>) -> Self {
        Self::with_plan_strict(design, plan, true)
    }

    pub fn with_plan_strict(
        design: &'a ElaboratedDesign,
        plan: Arc<SimPlan>,
        strict_runtime: bool,
    ) -> Self {
        Self::with_plan_opts(design, plan, strict_runtime, false)
    }

    pub fn with_plan_opts(
        design: &'a ElaboratedDesign,
        plan: Arc<SimPlan>,
        strict_runtime: bool,
        force_eval_only: bool,
    ) -> Self {
        Self::with_plan_opts_confined(design, plan, strict_runtime, force_eval_only, None)
    }

    pub fn new_confined(
        design: &'a ElaboratedDesign,
        confine: impl Into<Option<crate::state::PathConfineFn>>,
    ) -> Self {
        let plan = SimPlan::build(design);
        Self::with_plan_opts_confined(design, plan, true, false, confine)
    }

    pub fn with_plan_confined(
        design: &'a ElaboratedDesign,
        plan: Arc<SimPlan>,
        strict_runtime: bool,
        confine: impl Into<Option<crate::state::PathConfineFn>>,
    ) -> Self {
        Self::with_plan_opts_confined(design, plan, strict_runtime, false, confine)
    }

    pub fn with_plan_opts_confined(
        design: &'a ElaboratedDesign,
        plan: Arc<SimPlan>,
        strict_runtime: bool,
        force_eval_only: bool,
        confine: impl Into<Option<crate::state::PathConfineFn>>,
    ) -> Self {
        let force_eval_only = force_eval_only
            || std::env::var("FORKLINE_EVAL_ONLY").is_ok_and(|v| v == "1");
        let mut state = SimState::new(design);
        state.strict_runtime = strict_runtime;
        state.all_drivers = plan.all_drivers.clone();
        if !force_eval_only {
            state.vm_plan = Some(plan.clone());
        }
        if let Some(c) = confine.into() {
            state.set_path_confine(Some(c));
        }
        let mut ready_buf = Vec::with_capacity(design.processes.len());
        for (i, &collapsed) in plan.collapsed_port_procs.iter().enumerate() {
            if collapsed {
                state.procs[i].ready = false;
            } else {
                ready_buf.push(ProcId(i as u32));
            }
        }
        let verify_vm = default_verify_vm();
        let mut sim = Self {
            design,
            plan,
            state,
            quiet: false,
            stop_on_output: None,
            verify_vm,
            verify_vm_checks: 0,
            force_eval_only,
            vm: VmScratch::new(),
            ready_buf,
            changed_buf: Vec::with_capacity(32),
            updates_buf: Vec::with_capacity(32),
            packed_updates_buf: Vec::with_capacity(64),
            wave: None,
            cov_plan: None,
            cov_bytecode: None,
            has_postponed: false,
            postponed_buf: Vec::new(),
            need_init_postponed: false,
        };
        sim.state.in_init = true;
        sim.initialize();
        sim.state.in_init = false;
        sim.install_postponed_scheduling(true);
        sim
    }

    /// Resume a simulation from a previously captured CoW `SimState` snapshot (reuses shared `SimPlan`!).
    pub fn from_snapshot(design: &'a ElaboratedDesign, state: SimState) -> Self {
        let plan = SimPlan::build(design);
        Self::from_snapshot_with_plan(design, plan, state)
    }

    pub fn from_snapshot_with_plan(
        design: &'a ElaboratedDesign,
        plan: Arc<SimPlan>,
        state: SimState,
    ) -> Self {
        Self::from_state_with_scratch(design, plan, state, SimScratch::new())
    }

    /// Construct a [`Simulator`] by moving an owned [`SimState`] and reusable [`SimScratch`]
    /// in with zero `SimState::clone()` and zero scratch reallocations.
    pub fn from_state_with_scratch(
        design: &'a ElaboratedDesign,
        plan: Arc<SimPlan>,
        state: SimState,
        mut scratch: SimScratch,
    ) -> Self {
        scratch.ready_buf.clear();
        for (i, pr) in state.procs.iter().enumerate() {
            if pr.ready {
                scratch.ready_buf.push(ProcId(i as u32));
            }
        }
        scratch.changed_buf.clear();
        scratch.updates_buf.clear();
        scratch.packed_updates_buf.clear();
        let verify_vm = default_verify_vm();
        let mut sim = Self {
            design,
            plan,
            state,
            quiet: false,
            stop_on_output: None,
            verify_vm,
            verify_vm_checks: 0,
            force_eval_only: false,
            vm: scratch.vm,
            ready_buf: scratch.ready_buf,
            changed_buf: scratch.changed_buf,
            updates_buf: scratch.updates_buf,
            packed_updates_buf: scratch.packed_updates_buf,
            wave: None,
            cov_plan: None,
            cov_bytecode: None,
            has_postponed: false,
            postponed_buf: Vec::new(),
            need_init_postponed: false,
        };
        sim.install_postponed_scheduling(false);
        sim
    }

    /// Consume this [`Simulator`], moving its [`SimState`] and [`SimScratch`] back out with zero clones.
    pub fn into_state_and_scratch(self) -> (SimState, SimScratch) {
        (
            self.state,
            SimScratch {
                vm: self.vm,
                ready_buf: self.ready_buf,
                changed_buf: self.changed_buf,
                updates_buf: self.updates_buf,
                packed_updates_buf: self.packed_updates_buf,
            },
        )
    }

    /// Reset this simulator's state to a cloned CoW snapshot while reusing its `SimPlan` and
    /// pre-allocated scratch buffers (`VmScratch`, `ready_buf`, `changed_buf`, `updates_buf`).
    /// Eliminates per-fault `Arc` refcount contention and heap reallocations in worker threads.
    pub fn restore_snapshot(&mut self, state: SimState) {
        self.state = state;
        self.ready_buf.clear();
        for (i, pr) in self.state.procs.iter().enumerate() {
            if pr.ready {
                self.ready_buf.push(ProcId(i as u32));
            }
        }
        self.changed_buf.clear();
        self.updates_buf.clear();
        self.packed_updates_buf.clear();
        self.verify_vm_checks = 0;
    }

    /// Zero-allocation in-place restore from a borrowed CoW snapshot (`&SimState`).
    pub fn restore_snapshot_from(&mut self, snap: &SimState) {
        self.state.restore_from(snap);
        self.ready_buf.clear();
        for (i, pr) in self.state.procs.iter().enumerate() {
            if pr.ready {
                self.ready_buf.push(ProcId(i as u32));
            }
        }
        self.changed_buf.clear();
        self.updates_buf.clear();
        self.packed_updates_buf.clear();
        self.verify_vm_checks = 0;
    }

    pub fn set_stop_on_output(&mut self, substr: Option<String>) {
        self.stop_on_output = substr;
    }

    pub fn set_verify_vm(&mut self, enable: bool) {
        self.verify_vm = enable;
    }

    pub fn set_force_eval_only(&mut self, enable: bool) {
        self.force_eval_only = enable;
        self.state.vm_plan = if enable { None } else { Some(self.plan.clone()) };
    }

    pub fn attach_vcd(&mut self, mut writer: VcdWriter) {
        writer.record_changes(self.design, &self.state, &[]);
        self.wave = Some(WaveSink::Vcd(writer));
    }

    pub fn attach_fst(&mut self, mut writer: FstWriter) {
        writer.record_changes(self.design, &self.state, &[]);
        self.wave = Some(WaveSink::Fst(writer));
    }

    pub fn attach_wave_on_error(&mut self, mut ring: WaveRingBuffer) {
        ring.seed_initial_state(self.design, &self.state);
        self.wave = Some(WaveSink::Ring(ring));
    }

    pub fn finish_vcd(&mut self) {
        self.finish_wave();
    }

    /// Finalize any attached VCD, FST, or `--wave-on-error` ring buffer.
    /// Returns `true` if a waveform file was written.
    pub fn finish_wave(&mut self) -> bool {
        let had_error = self.state.errors > 0 || self.state.exit_code != 0;
        if let Some(ref mut w) = self.wave {
            w.finish(self.design, self.state.now_fs, had_error)
        } else {
            false
        }
    }

    /// Capture an instant, pointer-free timeline snapshot (`SimState::clone()`).
    pub fn snapshot(&self) -> SimState {
        self.state.clone()
    }

    pub fn set_quiet(&mut self, quiet: bool) {
        self.quiet = quiet;
    }

    pub fn set_path_confine(&mut self, confine: impl Into<Option<crate::state::PathConfineFn>>) {
        self.state.set_path_confine(confine);
    }

    /// Allocate causal provenance for this simulator. A snapshot copies the box.
    pub fn enable_provenance(&mut self) {
        if self.state.provenance.is_none() {
            self.state.provenance = Some(Box::new(crate::provenance::ProvenanceState::new(
                self.design.signals.len(),
            )));
        }
    }

    /// Enable native statement, branch, toggle, and FSM-edge coverage for this simulator.
    /// Zero-cost when not called (default bytecode has no coverage instructions).
    pub fn enable_coverage(
        &mut self,
        db: Option<&forkline_base::SourceDb>,
    ) -> Arc<crate::coverage::CoveragePlan> {
        let plan = Arc::new(crate::coverage::CoveragePlan::build(self.design, db));
        self.enable_coverage_with_plan(plan.clone());
        plan
    }

    pub fn enable_coverage_with_plan(&mut self, plan: Arc<crate::coverage::CoveragePlan>) {
        let cov_bc = Arc::new(CompiledProgram::compile_with_coverage(
            self.design,
            &plan,
            &self.plan.is_multi_driver,
        ));
        self.attach_precompiled_coverage(plan, cov_bc);
    }

    /// Attach a pre-compiled coverage plan & instrumented bytecode in O(1) (no recompilation).
    pub fn attach_precompiled_coverage(
        &mut self,
        plan: Arc<crate::coverage::CoveragePlan>,
        cov_bc: Arc<CompiledProgram>,
    ) {
        if self.state.coverage.is_none() {
            let mut cov = Box::new(crate::coverage::CoverageState::new(
                &plan,
                self.design.fsms.len(),
            ));
            // Seed initial FSM states so the very first transition records an edge!
            for (si, slot) in plan.sig_fsm.iter().enumerate() {
                if let Some(meta) = slot {
                    let bytes = self.state.sig_bytes(self.design, SigId(si as u32));
                    if !bytes.is_empty() {
                        let cur = if bytes.len() == 1 {
                            bytes[0] as u16
                        } else if bytes.len() == 2 {
                            u16::from_le_bytes([bytes[0], bytes[1]])
                        } else {
                            u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as u16
                        };
                        if cur < meta.n_states {
                            cov.fsm_prev_state[meta.fsm_idx as usize] = cur;
                            let sidx = meta.state_base as usize + cur as usize;
                            if let Some(c) = cov.fsm_state_hits.get_mut(sidx) {
                                *c = c.saturating_add(1);
                            }
                        }
                    }
                }
            }
            self.state.coverage = Some(cov);
        }
        self.cov_plan = Some(plan);
        self.cov_bytecode = Some(cov_bc);
    }

    pub fn coverage_plan(&self) -> Option<&Arc<crate::coverage::CoveragePlan>> {
        self.cov_plan.as_ref()
    }

    pub fn coverage_bytecode(&self) -> Option<&Arc<CompiledProgram>> {
        self.cov_bytecode.as_ref()
    }

    fn initialize(&mut self) {
        // 0. Initialize shared variables of VHDL-2008 protected types (`tbf_ctrl`, VUnit loggers, etc.)
        for &(var_sym, type_sym, _fidx) in &self.design.shared_vars {
            if self.state.protected.shared_vars.contains_key(&var_sym) {
                continue;
            }
            if let Some((body_fidx, body_decls)) = self.design.protected_bodies.get(&type_sym) {
                let qpkg = self.design.shared_var_pkg.get(&var_sym).copied();
                let mut fields = HashMap::default();
                let mut ctx = EvalCtx {
                    design: self.design,
                    state: &mut self.state,
                    proc_id: ProcId(0),
                    inst_id: self.design.top,
                    file_idx: *body_fidx,
                    quiet: self.quiet,
                    active_prot_type: Some(type_sym),
                    nested_decls: if body_decls.is_empty() {
                        Vec::new()
                    } else {
                        vec![(*body_fidx, std::borrow::Cow::Borrowed(body_decls.as_slice()), 3u8)]
                    },
                    cov_plan: None,
                };
                if let Some(pkg) = qpkg {
                    ctx.inject_pkg_inst_bindings(pkg, &mut fields);
                    ctx.inject_pkg_scoped_consts(pkg, &mut fields);
                }
                for d in body_decls {
                    ctx.init_local_decl(*body_fidx, d, &mut fields);
                    if ctx.state.stopped {
                        return;
                    }
                }
                let oid = if let Some(pkg) = qpkg {
                    self.state.protected.alloc_in_pkg(type_sym, *body_fidx, Some(pkg), fields)
                } else {
                    self.state.protected.alloc(type_sym, *body_fidx, fields)
                };
                self.state.protected.shared_vars.insert(var_sym, oid);
            }
        }
        // 0a. Package-instance shared variables (`int_counter.var` vs `real_counter.var`).
        {
            let inst_vars: Vec<_> = self
                .design
                .inst_pkg_shared_vars
                .iter()
                .map(|(k, v)| (*k, v.clone()))
                .collect();
            for ((scope, pkg), vars) in inst_vars {
                let host = scope.unwrap_or(self.design.top);
                for (var_sym, type_sym, _fidx) in vars {
                    if self
                        .state
                        .protected
                        .inst_shared_vars
                        .contains_key(&(scope, pkg, var_sym))
                    {
                        continue;
                    }
                    let Some((body_fidx, body_decls)) = self.design.protected_bodies.get(&type_sym) else {
                        continue;
                    };
                    let body_fidx = *body_fidx;
                    let body_decls = body_decls.clone();
                    let mut fields = HashMap::default();
                    let mut ctx = EvalCtx {
                        design: self.design,
                        state: &mut self.state,
                        proc_id: ProcId(0),
                        inst_id: host,
                        file_idx: body_fidx,
                        quiet: self.quiet,
                        active_prot_type: Some(type_sym),
                        nested_decls: if body_decls.is_empty() {
                            Vec::new()
                        } else {
                            vec![(body_fidx, std::borrow::Cow::Borrowed(body_decls.as_slice()), 3u8)]
                        },
                        cov_plan: None,
                    };
                    ctx.inject_pkg_inst_bindings(pkg, &mut fields);
                    ctx.inject_pkg_scoped_consts(pkg, &mut fields);
                    for d in &body_decls {
                        ctx.init_local_decl(body_fidx, d, &mut fields);
                        if ctx.state.stopped {
                            return;
                        }
                    }
                    let oid = self
                        .state
                        .protected
                        .alloc_in_pkg(type_sym, body_fidx, Some(pkg), fields);
                    self.state
                        .protected
                        .inst_shared_vars
                        .insert((scope, pkg, var_sym), oid);
                    self.state.protected.shared_vars.entry(var_sym).or_insert(oid);
                }
            }
        }
        // 0b. Initialize VHDL-93 non-protected architecture `shared variable`s (e.g. FPGA BRAM arrays).
        for (inst_id, fidx, decl) in &self.design.shared_var_decls {
            if let forkline_hir::Decl::Variable { subtype, .. } = decl
                && let Some(&tsym) = subtype.type_mark.last()
                && self.design.protected_bodies.contains_key(&tsym)
            {
                continue;
            }
            let mut tmp_locals = HashMap::default();
            let mut ctx = EvalCtx {
                design: self.design,
                state: &mut self.state,
                proc_id: ProcId(0),
                inst_id: *inst_id,
                file_idx: *fidx,
                quiet: self.quiet,
                active_prot_type: None,
                nested_decls: Vec::new(),
                cov_plan: self.cov_plan.as_deref(),
            };
            ctx.init_local_decl(*fidx, decl, &mut tmp_locals);
            for (sym, val) in tmp_locals {
                self.state.arch_shared_vars.insert((*inst_id, sym), val);
            }
        }

        // 1. Evaluate explicit signal initializers (`signal r_x : ... := ...`)
        let mut empty_locals = HashMap::default();
        for sid in 0..self.design.signals.len() {
            if self.state.stopped {
                return;
            }
            let sig = &self.design.signals[sid];
            if let Some((fidx, expr_id)) = sig.init_expr {
                let mut ctx = EvalCtx {
                    design: self.design,
                    state: &mut self.state,
                    proc_id: ProcId(0),
                    inst_id: sig.inst,
                    file_idx: fidx,
                    quiet: self.quiet,
                    active_prot_type: None,
                    nested_decls: Vec::new(),
                    cov_plan: None,
                };
                let val = if let forkline_elab::ValueLayout::Array {
                    left,
                    dir,
                    right,
                    elem,
                    ..
                } = &sig.layout
                {
                    if matches!(**elem, forkline_elab::ValueLayout::Logic9)
                        || matches!(
                            elem.as_ref(),
                            forkline_elab::ValueLayout::Enum { variants }
                                if crate::value::is_bit_enum(variants)
                        )
                    {
                        ctx.eval_expr_for_vec_target(
                            fidx,
                            expr_id,
                            *left,
                            *dir,
                            *right,
                            sig.is_signed,
                            &mut empty_locals,
                        )
                    } else {
                        ctx.eval_expr_for_array_target(
                            fidx,
                            expr_id,
                            *left,
                            *dir,
                            *right,
                            &mut empty_locals,
                        )
                    }
                } else {
                    ctx.eval_expr(expr_id, &mut empty_locals)
                };
                if self.state.stopped {
                    return;
                }
                crate::eval::check_simval_for_sig(&mut self.state, sig, &val);
                if self.state.stopped {
                    return;
                }
                let bytes = encode_signal_with_interner(sig, &val, &self.design.interner);
                self.state.write_init_bytes(self.design, sig.id, &bytes);
            }
        }

        // 1b. Initialize implicit GUARD signals from their guard expressions.
        self.init_implicit_guards();
        // 1c. Implicit `S'TRANSACTION` signals start at '1' (as GHDL and NVC).
        self.init_implicit_transactions();

        // 2. Initialize process local variable declarations
        for pid in 0..self.design.processes.len() {
            if self.state.stopped {
                return;
            }
            let proc = &self.design.processes[pid];
            if let ElabProcKind::Sequential { decls, .. } = &proc.kind
                && !decls.is_empty() {
                    let mut locals = HashMap::default();
                    let mut local_ranges = HashMap::default();
                    let mut local_vec_lens = HashMap::default();
                    let mut real_ranges = forkline_base::FastHashMap::default();
                    let mut time_ranges = forkline_base::FastHashMap::default();
                    let mut ctx = EvalCtx {
                        design: self.design,
                        state: &mut self.state,
                        proc_id: ProcId(pid as u32),
                        inst_id: proc.inst,
                        file_idx: proc.file_idx,
                        quiet: self.quiet,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan: None,
                    };
                    for d in decls {
                        ctx.init_local_decl_with_meta(
                            proc.file_idx,
                            d,
                            &mut locals,
                            Some(&mut local_ranges),
                            Some(&mut local_vec_lens),
                        );
                        ctx.note_real_ranges(proc.file_idx, d, &mut locals, &mut real_ranges);
                        ctx.note_time_ranges(proc.file_idx, d, &mut locals, &mut time_ranges);
                        if ctx.state.stopped {
                            break;
                        }
                    }
                    self.state.procs[pid].real_ranges = real_ranges;
                    self.state.procs[pid].time_ranges = time_ranges;
                    self.state.procs[pid].locals = locals;
                    self.state.procs[pid].local_ranges = local_ranges;
                    self.state.procs[pid].local_vec_lens = local_vec_lens;
                    if self.state.stopped {
                        return;
                    }
                }
        }

        // Declarations are elaborated; port propagation and the initial process runs are
        // `0ms+0` in NVC, not `(init)`.
        self.state.in_init = false;
        // Propagate initial signal values across zero-delta `port_links` AND `PortAssign`
        // processes to a fixed point so multi-hop constant -> port -> indexed-subport chains
        // (`i_Word => c_PAT` feeding `D0 => i_Word(0)`) settle regardless of elaboration order
        // before t = 0 processes run (IEEE 1076 §14.7.2).
        for _pass in 0..32 {
            let mut changed = false;

            loop {
                let mut link_changed = false;
                for src_idx in 0..self.design.signals.len() {
                    let src = SigId(src_idx as u32);
                    if self.plan.port_links[src_idx].is_empty() {
                        continue;
                    }
                    let src_bytes = SmallBytes::from_slice(self.state.sig_bytes(self.design, src));
                    for &link in &self.plan.port_links[src_idx] {
                        let dst = link.dst;
                        let dinfo = self.design.signal(dst);
                        if src_bytes.len() == link.len
                            && link.dst_off + link.len <= dinfo.state_bytes
                            && &self.state.sig_bytes(self.design, dst)
                                [link.dst_off..link.dst_off + link.len]
                                != src_bytes.as_slice()
                        {
                            self.state
                                .write_init_sub_bytes(self.design, dst, link.dst_off, &src_bytes);
                            link_changed = true;
                            changed = true;
                        }
                    }
                }
                if !link_changed {
                    break;
                }
            }

            for pid_usize in 0..self.design.processes.len() {
                let pid = ProcId(pid_usize as u32);
                let proc = &self.design.processes[pid_usize];
                if self
                    .plan
                    .collapsed_port_procs
                    .get(pid_usize)
                    .copied()
                    .unwrap_or(false)
                {
                    continue;
                }
                if let ElabProcKind::PortAssign {
                    dst_sig,
                    ref dst_sub,
                    src_inst,
                    src_file_idx,
                    src_expr,
                    ..
                } = proc.kind
                {
                    let mut locals = HashMap::default();
                    let val = if proc.name.ends_with("<=port_out")
                        && proc.inst != src_inst
                        && let forkline_hir::Expr::IndexedOrCall { prefix, args } =
                            &self.design.hir_files[src_file_idx].expr(src_expr).kind
                        && args.len() == 1
                        && let Some(arg_e) = args[0].actual
                        && match self.design.hir_files[src_file_idx].expr(*prefix).kind {
                            forkline_hir::Expr::Name(psym) => {
                                self.design.resolve_signal(src_inst, psym).is_none()
                            }
                            _ => false,
                        }
                    {
                        let mut child_ctx = EvalCtx {
                            design: self.design,
                            state: &mut self.state,
                            proc_id: pid,
                            inst_id: src_inst,
                            file_idx: src_file_idx,
                            quiet: true,
                            active_prot_type: None,
                            nested_decls: Vec::new(),
                            cov_plan: None,
                        };
                        let arg_val = child_ctx.eval_expr(arg_e, &mut locals);
                        let mut parent_ctx = EvalCtx {
                            design: self.design,
                            state: &mut self.state,
                            proc_id: pid,
                            inst_id: proc.inst,
                            file_idx: src_file_idx,
                            quiet: true,
                            active_prot_type: None,
                            nested_decls: Vec::new(),
                            cov_plan: None,
                        };
                        if let forkline_hir::Expr::Name(fn_sym) =
                            self.design.hir_files[src_file_idx].expr(*prefix).kind
                        {
                            parent_ctx.eval_unary_port_conv(fn_sym, arg_val, &mut locals)
                        } else {
                            arg_val
                        }
                    } else {
                        let mut ctx = EvalCtx {
                            design: self.design,
                            state: &mut self.state,
                            proc_id: pid,
                            inst_id: src_inst,
                            file_idx: src_file_idx,
                            quiet: true,
                            active_prot_type: None,
                            nested_decls: Vec::new(),
                            cov_plan: None,
                        };
                        ctx.eval_expr(src_expr, &mut locals)
                    };
                    if self.state.stopped {
                        return;
                    }
                    let dst_info = self.design.signal(dst_sig);
                    if let Some((sub_off, fl)) = dst_sub {
                        let mut tmp_sig = dst_info.clone();
                        tmp_sig.layout = fl.clone();
                        tmp_sig.state_bytes = fl.byte_size().max(1);
                        tmp_sig.scalar_range = None;
                        let bytes =
                            encode_signal_with_interner(&tmp_sig, &val, &self.design.interner);
                        let n = bytes.len().min(dst_info.state_bytes.saturating_sub(*sub_off));
                        if n > 0
                            && self.state.sig_bytes(self.design, dst_sig)[*sub_off..*sub_off + n]
                                != bytes[..n]
                        {
                            self.state.write_init_sub_bytes(
                                self.design,
                                dst_sig,
                                *sub_off,
                                &bytes[..n],
                            );
                            changed = true;
                        }
                    } else {
                        let bytes =
                            encode_signal_with_interner(dst_info, &val, &self.design.interner);
                        let n = bytes.len().min(dst_info.state_bytes);
                        if n > 0
                            && self.state.sig_bytes(self.design, dst_sig)[..n] != bytes[..n]
                        {
                            self.state.write_init_bytes(self.design, dst_sig, &bytes);
                            changed = true;
                        }
                    }
                }
            }

            if !changed {
                break;
            }
        }

        self.init_implicit_attr_signals();

        // Validate settled PortAssign initial values (strict_runtime bounds/vector lengths)
        // and retire PortAssign procs from the initial `ready_buf` (they run in the
        // source's update phase via port_assign_fanout, including multi-driver dests).
        for pid_usize in 0..self.design.processes.len() {
            let pid = ProcId(pid_usize as u32);
            let proc = &self.design.processes[pid_usize];
            if self
                .plan
                .collapsed_port_procs
                .get(pid_usize)
                .copied()
                .unwrap_or(false)
            {
                continue;
            }
            if let ElabProcKind::PortAssign {
                dst_sig,
                ref dst_sub,
                src_inst,
                src_file_idx,
                src_expr,
                formal_span,
            } = proc.kind
            {
                let mut locals = HashMap::default();
                let val = if proc.name.ends_with("<=port_out")
                    && proc.inst != src_inst
                    && let forkline_hir::Expr::IndexedOrCall { prefix, args } =
                        &self.design.hir_files[src_file_idx].expr(src_expr).kind
                    && args.len() == 1
                    && let Some(arg_e) = args[0].actual
                    && match self.design.hir_files[src_file_idx].expr(*prefix).kind {
                        forkline_hir::Expr::Name(psym) => {
                            self.design.resolve_signal(src_inst, psym).is_none()
                        }
                        _ => false,
                    }
                {
                    let mut child_ctx = EvalCtx {
                        design: self.design,
                        state: &mut self.state,
                        proc_id: pid,
                        inst_id: src_inst,
                        file_idx: src_file_idx,
                        quiet: true,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan: None,
                    };
                    let arg_val = child_ctx.eval_expr(arg_e, &mut locals);
                    let mut parent_ctx = EvalCtx {
                        design: self.design,
                        state: &mut self.state,
                        proc_id: pid,
                        inst_id: proc.inst,
                        file_idx: src_file_idx,
                        quiet: true,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan: None,
                    };
                    if let forkline_hir::Expr::Name(fn_sym) =
                        self.design.hir_files[src_file_idx].expr(*prefix).kind
                    {
                        parent_ctx.eval_unary_port_conv(fn_sym, arg_val, &mut locals)
                    } else {
                        arg_val
                    }
                } else {
                    let mut ctx = EvalCtx {
                        design: self.design,
                        state: &mut self.state,
                        proc_id: pid,
                        inst_id: src_inst,
                        file_idx: src_file_idx,
                        quiet: true,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan: None,
                    };
                    ctx.eval_expr(src_expr, &mut locals)
                };
                if self.state.stopped {
                    return;
                }
                let dst_info = self.design.signal(dst_sig);
                if let Some((_, fl)) = dst_sub {
                    let mut tmp_sig = dst_info.clone();
                    tmp_sig.layout = fl.clone();
                    tmp_sig.state_bytes = fl.byte_size().max(1);
                    tmp_sig.scalar_range = None;
                    crate::eval::check_simval_for_sig(&mut self.state, &tmp_sig, &val);
                } else {
                    crate::eval::check_simval_for_sig(&mut self.state, dst_info, &val);
                }
                if self.state.stopped {
                    port_assoc_len_error_cold(&mut self.state, self.design, &proc.name, src_file_idx, src_inst, src_expr, formal_span);
                    return;
                }
                self.state.procs[pid_usize].ready = false;
                self.ready_buf.retain(|&p| p != pid);
            }
        }

        // IEEE 1076 §14.7.5: each driver starts at the signal's initial value and
        // the effective value is already resolved before processes run at t = 0
        // (driver5: `assert s = 2` before the first wait).
        // NVC reports from that resolution as `(init):` (driver15), not `0ms+0`.
        self.state.in_init = true;
        self.init_resolved_driver_values();
        self.state.in_init = false;

        // 3. Initial t = 0 elaboration execution of all processes & port bindings
        self.run_delta_cycles();
        self.state.sync_dirty_bytes(self.design);
        self.state.files.flush_all();
    }

    fn init_resolved_driver_values(&mut self) {
        let keys: Vec<SigId> = self.plan.multi_driver_procs.keys().copied().collect();
        for sig in keys {
            if self.state.multi_drivers.contains_key(&sig) {
                continue;
            }
            let width = self.design.signal(sig).state_bytes;
            let init = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
            let whole_res = self.design.signal(sig).resolution_fn.is_some();
            let undriven = SmallBytes::from_slice(&vec![UNDRIVEN_DRV_BYTE; width]);
            let entry: Vec<(u32, SmallBytes)> = self.plan.multi_driver_procs[&sig]
                .iter()
                .map(|&(p, is_whole)| {
                    (
                        p,
                        if is_whole || whole_res {
                            init.clone()
                        } else {
                            undriven.clone()
                        },
                    )
                })
                .collect();
            self.state.multi_drivers.insert(sig, entry);
            if let Some(resolved) = self.resolve_any_drivers(sig, init.as_slice(), width)
                && resolved.as_slice() != self.state.sig_bytes(self.design, sig)
            {
                self.state.write_init_bytes(self.design, sig, &resolved);
            }
        }
    }

    /// Advance simulation until `stop_fs` (or `std.env.stop`/`finish` or event queue empty).
    pub fn run_until(&mut self, stop_fs: u64) {
        if stop_fs < self.state.now_fs {
            if !self.state.stopped {
                self.state.stop_reason = crate::state::StopReason::TimeLimit;
            }
            self.state.sync_dirty_bytes(self.design);
            return;
        }
        if !self.state.stopped {
            self.state.stop_reason = crate::state::StopReason::NotRun;
        }
        while !self.state.stopped {
            self.run_delta_cycles();
            if self.state.stopped {
                break;
            }
            self.drop_stale_proc_wakes();
            let Some(Reverse(next_ev)) = self.state.queue.peek() else {
                self.state.stop_reason = crate::state::StopReason::Quiescent;
                break;
            };
            let next_time = next_ev.time_fs;
            if next_time > stop_fs {
                if stop_fs > self.state.now_fs {
                    self.state.now_fs = stop_fs;
                }
                self.state.stop_reason = crate::state::StopReason::TimeLimit;
                break;
            }
            self.state.now_fs = next_time;
            self.state.delta = 0;

            // Pop all events scheduled for `next_time`
            while let Some(Reverse(ev)) = self.state.queue.peek() {
                if ev.time_fs != next_time {
                    break;
                }
                let Reverse(ev) = self.state.queue.pop().unwrap();
                match ev.kind {
                    EventKind::SigAssign { sig, bytes, assign } => {
                        self.state.push_delta_assign(
                            sig,
                            bytes,
                            false,
                            assign,
                            crate::provenance::WriteKind::Normal,
                        );
                    }
                    EventKind::WaveformTick { sig, driver } => {
                        self.drain_waveform_tick(sig, driver, next_time);
                    }
                    EventKind::ForceRelease { sig } => {
                        let due = self.state.forces[sig.0 as usize]
                            .as_ref()
                            .is_some_and(|f| f.release_at_fs == Some(next_time));
                        if due {
                            self.release_signal(sig);
                        }
                    }
                    EventKind::ProcWake { proc } => {
                        let pr = &mut self.state.procs[proc.0 as usize];
                        let woke = match &pr.wait {
                            WaitCond::UntilTime(t) if *t == next_time => true,
                            WaitCond::OnEdge {
                                timeout_fs: Some(t),
                                ..
                            }
                            | WaitCond::OnSignals {
                                timeout_fs: Some(t),
                                ..
                            } if *t == next_time => true,
                            _ => false,
                        };
                        if woke {
                            pr.wait = WaitCond::None;
                            if !pr.ready {
                                if self.has_postponed {
                                    self.enqueue_woken_cold(proc);
                                } else {
                                    pr.ready = true;
                                    self.ready_buf.push(proc);
                                }
                            }
                        }
                    }
                }
            }
        }
        if self.state.errors > 0 || self.state.exit_code != 0 {
            self.state.stop_reason = crate::state::StopReason::Fatal;
        } else if self.state.stopped && self.state.stop_reason == crate::state::StopReason::NotRun {
            self.state.stop_reason = crate::state::StopReason::Finished;
        }
        self.state.sync_dirty_bytes(self.design);
        self.state.files.flush_all();
    }

    /// Advance simulation by a single distinct timestamp (settling all deltas at the current time
    /// first, then popping and settling the next scheduled timestamp `<= stop_fs`).
    /// Returns `Some(now_fs)` if time advanced, or `None` if stopped/quiescent/reached `stop_fs`.
    pub fn step_next_time(&mut self, stop_fs: u64) -> Option<u64> {
        if self.state.stopped || stop_fs < self.state.now_fs {
            if !self.state.stopped {
                self.state.stop_reason = crate::state::StopReason::TimeLimit;
            }
            self.state.sync_dirty_bytes(self.design);
            return None;
        }
        self.run_delta_cycles();
        if self.state.stopped {
            self.state.sync_dirty_bytes(self.design);
            return None;
        }
        self.drop_stale_proc_wakes();
        let Some(Reverse(next_ev)) = self.state.queue.peek() else {
            self.state.stop_reason = crate::state::StopReason::Quiescent;
            self.state.sync_dirty_bytes(self.design);
            return None;
        };
        let next_time = next_ev.time_fs;
        if next_time > stop_fs {
            if stop_fs > self.state.now_fs {
                self.state.now_fs = stop_fs;
            }
            self.state.stop_reason = crate::state::StopReason::TimeLimit;
            self.state.sync_dirty_bytes(self.design);
            return None;
        }
        self.state.now_fs = next_time;
        self.state.delta = 0;

        while let Some(Reverse(ev)) = self.state.queue.peek() {
            if ev.time_fs != next_time {
                break;
            }
            let Reverse(ev) = self.state.queue.pop().unwrap();
            match ev.kind {
                EventKind::SigAssign { sig, bytes, assign } => {
                    self.state.push_delta_assign(
                        sig,
                        bytes,
                        false,
                        assign,
                        crate::provenance::WriteKind::Normal,
                    );
                }
                EventKind::WaveformTick { sig, driver } => {
                    self.drain_waveform_tick(sig, driver, next_time);
                }
                EventKind::ForceRelease { sig } => {
                    let due = self.state.forces[sig.0 as usize]
                        .as_ref()
                        .is_some_and(|f| f.release_at_fs == Some(next_time));
                    if due {
                        self.release_signal(sig);
                    }
                }
                EventKind::ProcWake { proc } => {
                    let pr = &mut self.state.procs[proc.0 as usize];
                    let woke = match &pr.wait {
                        WaitCond::UntilTime(t) if *t == next_time => true,
                        WaitCond::OnEdge {
                            timeout_fs: Some(t),
                            ..
                        }
                        | WaitCond::OnSignals {
                            timeout_fs: Some(t),
                            ..
                        } if *t == next_time => true,
                        _ => false,
                    };
                    if woke {
                        pr.wait = WaitCond::None;
                        if !pr.ready {
                            if self.has_postponed {
                                self.enqueue_woken_cold(proc);
                            } else {
                                pr.ready = true;
                                self.ready_buf.push(proc);
                            }
                        }
                    }
                }
            }
        }
        self.run_delta_cycles();
        self.state.sync_dirty_bytes(self.design);
        Some(self.state.now_fs)
    }

    /// Run until the first assertion/PSL/runtime error occurs (returning `Some(t_fail_fs)`),
    /// or until `stop_fs` / quiescence / finish with zero errors (`None`).
    pub fn run_until_first_error(&mut self, stop_fs: u64) -> Option<u64> {
        self.run_delta_cycles();
        if self.state.errors > 0 || self.state.exit_code != 0 {
            self.state.stop_reason = crate::state::StopReason::Fatal;
            self.state.sync_dirty_bytes(self.design);
            return Some(self.state.now_fs);
        }
        while self.step_next_time(stop_fs).is_some() {
            if self.state.errors > 0 || self.state.exit_code != 0 {
                self.state.stop_reason = crate::state::StopReason::Fatal;
                return Some(self.state.now_fs);
            }
        }
        if self.state.errors > 0 || self.state.exit_code != 0 {
            self.state.stop_reason = crate::state::StopReason::Fatal;
            Some(self.state.now_fs)
        } else {
            None
        }
    }

    /// Flip a single bit (`bit_lsb`: 0 = rightmost/LSB) via deposit or force on the current state!
    /// Supports `Logic9`, `Logic9` vectors, and `Enum` FSM state registers.
    /// Returns `(old_bit_char, new_bit_char)` or `None` if the bit is not flippable.
    pub fn inject_bit_flip(&mut self, sig: SigId, bit_lsb: usize, force: bool) -> Option<(char, char)> {
        self.state.sync_one_sig(self.design, sig);
        let info = self.design.signal(sig);
        if let ValueLayout::Enum { variants } = &info.layout {
            if variants.len() < 2 {
                return None;
            }
            let n_bits = (usize::BITS - (variants.len() - 1).leading_zeros()).max(1) as usize;
            if bit_lsb >= n_bits {
                return None;
            }
            let mut bytes = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
            let old_ord = bytes[0] as usize;
            let flipped = old_ord ^ (1usize << bit_lsb);
            let new_ord = if flipped < variants.len() {
                flipped
            } else {
                (old_ord + 1) % variants.len()
            };
            if new_ord == old_ord {
                return None;
            }
            let old_ch = if ((old_ord >> bit_lsb) & 1) != 0 { '1' } else { '0' };
            let new_ch = if ((new_ord >> bit_lsb) & 1) != 0 { '1' } else { '0' };
            let saved = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
            bytes[0] = new_ord as u8;
            let kind = if force {
                self.state.forces[sig.0 as usize] = Some(ForceEntry {
                    bytes: bytes.clone(),
                    saved_bytes: saved,
                    release_at_fs: None,
                    mask: None,
                });
                WriteKind::Force
            } else {
                WriteKind::Deposit
            };
            self.state
                .push_delta_assign(sig, bytes, true, NO_ASSIGN, kind);
            return Some((old_ch, new_ch));
        }
        let is_logic = matches!(&info.layout, ValueLayout::Logic9)
            || matches!(&info.layout, ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9));
        if !is_logic {
            return None;
        }
        let len = info.state_bytes;
        if bit_lsb >= len {
            return None;
        }
        let byte_idx = len - 1 - bit_lsb;
        let mut bytes = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
        let old_l = Logic9::from_byte(bytes[byte_idx]);
        let new_l = old_l.flip_01();
        if new_l == old_l {
            return None;
        }
        let saved = bytes.clone();
        bytes[byte_idx] = new_l as u8;
        let kind = if force {
            let mut mask = SmallBytes::zeroed(len);
            mask[byte_idx] = 0xFF;
            self.state.forces[sig.0 as usize] = Some(ForceEntry {
                bytes: bytes.clone(),
                saved_bytes: saved,
                release_at_fs: None,
                mask: if len > 1 { Some(mask) } else { None },
            });
            WriteKind::Force
        } else {
            WriteKind::Deposit
        };
        self.state
            .push_delta_assign(sig, bytes, true, NO_ASSIGN, kind);
        Some((old_l.to_char(), new_l.to_char()))
    }

    /// Inject a structured fault model (`Seu`, `Mbu`, `Set`, `StuckAt0`, `StuckAt1`) at `(sig, bit_lsb)`.
    pub fn inject_fault_model(
        &mut self,
        sig: SigId,
        bit_lsb: usize,
        model: crate::fault::FaultModel,
    ) -> Option<(char, char)> {
        self.state.sync_one_sig(self.design, sig);
        use crate::fault::FaultModel;
        match model {
            FaultModel::Seu => self.inject_bit_flip(sig, bit_lsb, false),
            FaultModel::Set { duration_ns } => {
                let (old_ch, new_ch) = self.inject_bit_flip(sig, bit_lsb, false)?;
                // Upgrade the just-pushed delta into a timed bit-masked force with automatic release!
                let cur_bytes = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
                let flipped_bytes = self
                    .state
                    .delta_updates
                    .pop()
                    .map(|u| u.bytes)
                    .unwrap_or_else(|| cur_bytes.clone());
                let rel_at = self
                    .state
                    .now_fs
                    .saturating_add(duration_ns.saturating_mul(1_000_000));
                let mask = if flipped_bytes.len() > 1 && bit_lsb < flipped_bytes.len() {
                    let mut m = SmallBytes::zeroed(flipped_bytes.len());
                    m[flipped_bytes.len() - 1 - bit_lsb] = 0xFF;
                    Some(m)
                } else {
                    None
                };
                self.force_signal_masked(sig, flipped_bytes, mask, Some(rel_at));
                Some((old_ch, new_ch))
            }
            FaultModel::StuckAt0 | FaultModel::StuckAt1 => {
                let target_one = matches!(model, FaultModel::StuckAt1);
                let info = self.design.signal(sig);
                if let ValueLayout::Enum { variants } = &info.layout {
                    let n_vars = variants.len();
                    if n_vars < 2 || bit_lsb >= 8 {
                        return None;
                    }
                    let mut bytes = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
                    let old_ord = bytes[0] as usize;
                    let new_ord = if target_one {
                        old_ord | (1usize << bit_lsb)
                    } else {
                        old_ord & !(1usize << bit_lsb)
                    };
                    if new_ord >= n_vars || new_ord == old_ord {
                        return None;
                    }
                    let old_ch = if ((old_ord >> bit_lsb) & 1) != 0 { '1' } else { '0' };
                    let new_ch = if target_one { '1' } else { '0' };
                    bytes[0] = new_ord as u8;
                    self.force_signal(sig, bytes, None);
                    return Some((old_ch, new_ch));
                }
                let is_logic = matches!(&info.layout, ValueLayout::Logic9)
                    || matches!(&info.layout, ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9));
                if !is_logic || bit_lsb >= info.state_bytes {
                    return None;
                }
                let len = info.state_bytes;
                let byte_idx = len - 1 - bit_lsb;
                let mut bytes = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
                let old_l = Logic9::from_byte(bytes[byte_idx]);
                let new_l = if target_one { Logic9::One } else { Logic9::Zero };
                if old_l == new_l {
                    return None;
                }
                bytes[byte_idx] = new_l as u8;
                let mask = if len > 1 {
                    let mut m = SmallBytes::zeroed(len);
                    m[byte_idx] = 0xFF;
                    Some(m)
                } else {
                    None
                };
                self.force_signal_masked(sig, bytes, mask, None);
                Some((old_l.to_char(), new_l.to_char()))
            }
            FaultModel::Mbu { width } => {
                let info = self.design.signal(sig);
                let is_logic = matches!(&info.layout, ValueLayout::Logic9)
                    || matches!(&info.layout, ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9));
                if !is_logic || width < 2 || bit_lsb + width > info.state_bytes {
                    return None;
                }
                let mut bytes = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
                let mut first_pair = None;
                for offset in 0..width {
                    let byte_idx = info.state_bytes - 1 - (bit_lsb + offset);
                    let old_l = Logic9::from_byte(bytes[byte_idx]);
                    let new_l = old_l.flip_01();
                    if new_l == old_l {
                        return None;
                    }
                    if first_pair.is_none() {
                        first_pair = Some((old_l.to_char(), new_l.to_char()));
                    }
                    bytes[byte_idx] = new_l as u8;
                }
                self.state
                    .push_delta_assign(sig, bytes, true, NO_ASSIGN, WriteKind::Deposit);
                first_pair
            }
        }
    }

    /// Unified sub-slice fault injector supporting arbitrarily nested composite leaves
    /// (records, nested records, 2D/3D arrays, `std_logic(_vector)`, `unsigned`/`signed`,
    /// `bit`/`bit_vector`, `boolean`, custom `enum`, `integer`/`natural`, and `>64`-bit vectors).
    ///
    /// Returns `Some((old_bit, new_bit, old_literal, new_literal))` when the fault flips/changes state.
    pub fn inject_leaf_fault_model(
        &mut self,
        sig: SigId,
        byte_offset: usize,
        leaf: &FaultLeafKind,
        bit_lsb: usize,
        model: crate::fault::FaultModel,
    ) -> Option<(char, char, Option<String>, Option<String>)> {
        use crate::fault::FaultModel;
        self.state.sync_one_sig(self.design, sig);
        let cur_slice = self.state.sig_bytes(self.design, sig);
        let total_len = cur_slice.len();
        if byte_offset >= total_len {
            return None;
        }
        let mut bytes = SmallBytes::from_slice(cur_slice);

        let apply_commit = |sim: &mut Self,
                            new_bytes: SmallBytes,
                            mask_start: usize,
                            mask_len: usize,
                            model: FaultModel| {
            let need_mask = mask_start > 0 || mask_len < total_len;
            let mk_mask = || {
                if need_mask {
                    let mut m = SmallBytes::zeroed(total_len);
                    let end = (mask_start + mask_len).min(total_len);
                    for b in &mut m[mask_start..end] {
                        *b = 0xFF;
                    }
                    Some(m)
                } else {
                    None
                }
            };
            match model {
                FaultModel::Seu | FaultModel::Mbu { .. } => {
                    sim.state
                        .push_delta_assign(sig, new_bytes, true, NO_ASSIGN, WriteKind::Deposit);
                }
                FaultModel::Set { duration_ns } => {
                    let rel_at = sim
                        .state
                        .now_fs
                        .saturating_add(duration_ns.saturating_mul(1_000_000));
                    sim.force_signal_masked(sig, new_bytes, mk_mask(), Some(rel_at));
                }
                FaultModel::StuckAt0 | FaultModel::StuckAt1 => {
                    sim.force_signal_masked(sig, new_bytes, mk_mask(), None);
                }
            }
        };

        match leaf {
            FaultLeafKind::Logic9 | FaultLeafKind::Logic9Vec { .. } => {
                let len = match *leaf {
                    FaultLeafKind::Logic9 => 1,
                    FaultLeafKind::Logic9Vec { len } => len,
                    _ => unreachable!(),
                };
                if byte_offset + len > total_len || bit_lsb >= len {
                    return None;
                }
                match model {
                    FaultModel::Mbu { width } => {
                        if width < 2 || bit_lsb + width > len {
                            return None;
                        }
                        let mut first: Option<(char, char)> = None;
                        for off in 0..width {
                            let idx = byte_offset + (len - 1 - (bit_lsb + off));
                            let old_l = Logic9::from_byte(bytes[idx]);
                            let new_l = old_l.flip_01();
                            if new_l == old_l {
                                return None;
                            }
                            if first.is_none() {
                                first = Some((old_l.to_char(), new_l.to_char()));
                            }
                            bytes[idx] = new_l as u8;
                        }
                        let (oc, nc) = first?;
                        apply_commit(self, bytes, byte_offset, len, model);
                        Some((oc, nc, Some(oc.to_string()), Some(nc.to_string())))
                    }
                    FaultModel::Seu | FaultModel::Set { .. } => {
                        let idx = byte_offset + (len - 1 - bit_lsb);
                        let old_l = Logic9::from_byte(bytes[idx]);
                        let new_l = old_l.flip_01();
                        if new_l == old_l {
                            return None;
                        }
                        bytes[idx] = new_l as u8;
                        apply_commit(self, bytes, idx, 1, model);
                        let (oc, nc) = (old_l.to_char(), new_l.to_char());
                        Some((oc, nc, Some(oc.to_string()), Some(nc.to_string())))
                    }
                    FaultModel::StuckAt0 | FaultModel::StuckAt1 => {
                        let idx = byte_offset + (len - 1 - bit_lsb);
                        let old_l = Logic9::from_byte(bytes[idx]);
                        let new_l = if matches!(model, FaultModel::StuckAt1) {
                            Logic9::One
                        } else {
                            Logic9::Zero
                        };
                        if old_l == new_l {
                            return None;
                        }
                        bytes[idx] = new_l as u8;
                        apply_commit(self, bytes, idx, 1, model);
                        let (oc, nc) = (old_l.to_char(), new_l.to_char());
                        Some((oc, nc, Some(oc.to_string()), Some(nc.to_string())))
                    }
                }
            }
            FaultLeafKind::Bit | FaultLeafKind::BitVec { .. } => {
                let len = match *leaf {
                    FaultLeafKind::Bit => 1,
                    FaultLeafKind::BitVec { len } => len,
                    _ => unreachable!(),
                };
                if byte_offset + len > total_len || bit_lsb >= len {
                    return None;
                }
                match model {
                    FaultModel::Mbu { width } => {
                        if width < 2 || bit_lsb + width > len {
                            return None;
                        }
                        let mut first: Option<(char, char)> = None;
                        for off in 0..width {
                            let idx = byte_offset + (len - 1 - (bit_lsb + off));
                            let old_b = bytes[idx] & 1;
                            let new_b = old_b ^ 1;
                            let oc = if old_b != 0 { '1' } else { '0' };
                            let nc = if new_b != 0 { '1' } else { '0' };
                            if first.is_none() {
                                first = Some((oc, nc));
                            }
                            bytes[idx] = new_b;
                        }
                        let (oc, nc) = first?;
                        apply_commit(self, bytes, byte_offset, len, model);
                        Some((oc, nc, Some(oc.to_string()), Some(nc.to_string())))
                    }
                    FaultModel::Seu | FaultModel::Set { .. } => {
                        let idx = byte_offset + (len - 1 - bit_lsb);
                        let old_b = bytes[idx] & 1;
                        let new_b = old_b ^ 1;
                        bytes[idx] = new_b;
                        apply_commit(self, bytes, idx, 1, model);
                        let oc = if old_b != 0 { '1' } else { '0' };
                        let nc = if new_b != 0 { '1' } else { '0' };
                        Some((oc, nc, Some(oc.to_string()), Some(nc.to_string())))
                    }
                    FaultModel::StuckAt0 | FaultModel::StuckAt1 => {
                        let idx = byte_offset + (len - 1 - bit_lsb);
                        let old_b = bytes[idx] & 1;
                        let new_b = u8::from(matches!(model, FaultModel::StuckAt1));
                        if old_b == new_b {
                            return None;
                        }
                        bytes[idx] = new_b;
                        apply_commit(self, bytes, idx, 1, model);
                        let oc = if old_b != 0 { '1' } else { '0' };
                        let nc = if new_b != 0 { '1' } else { '0' };
                        Some((oc, nc, Some(oc.to_string()), Some(nc.to_string())))
                    }
                }
            }
            FaultLeafKind::Boolean => {
                if bit_lsb > 0 || matches!(model, FaultModel::Mbu { .. }) {
                    return None;
                }
                let old_b = bytes[byte_offset] != 0;
                let new_b = match model {
                    FaultModel::StuckAt0 => false,
                    FaultModel::StuckAt1 => true,
                    FaultModel::Seu | FaultModel::Set { .. } => !old_b,
                    FaultModel::Mbu { .. } => return None,
                };
                if new_b == old_b {
                    return None;
                }
                bytes[byte_offset] = u8::from(new_b);
                apply_commit(self, bytes, byte_offset, 1, model);
                let oc = if old_b { '1' } else { '0' };
                let nc = if new_b { '1' } else { '0' };
                let ol = if old_b { "true" } else { "false" }.to_owned();
                let nl = if new_b { "true" } else { "false" }.to_owned();
                Some((oc, nc, Some(ol), Some(nl)))
            }
            FaultLeafKind::Enum { variants } => {
                let n_vars = variants.len();
                if n_vars < 2 || matches!(model, FaultModel::Mbu { .. }) {
                    return None;
                }
                let eb = if n_vars <= 256 { 1 } else { 4 };
                if byte_offset + eb > total_len || bit_lsb >= 31 {
                    return None;
                }
                let old_ord = if eb == 1 {
                    bytes[byte_offset] as usize
                } else {
                    u32::from_le_bytes([
                        bytes[byte_offset],
                        bytes[byte_offset + 1],
                        bytes[byte_offset + 2],
                        bytes[byte_offset + 3],
                    ]) as usize
                };
                if old_ord >= n_vars {
                    return None;
                }
                let new_ord = match model {
                    FaultModel::Seu | FaultModel::Set { .. } => {
                        let flipped = old_ord ^ (1usize << bit_lsb);
                        if flipped < n_vars {
                            flipped
                        } else if bit_lsb == 0 {
                            (old_ord + 1) % n_vars
                        } else {
                            return None;
                        }
                    }
                    FaultModel::StuckAt0 => old_ord & !(1usize << bit_lsb),
                    FaultModel::StuckAt1 => {
                        let cand = old_ord | (1usize << bit_lsb);
                        if cand < n_vars { cand } else { return None }
                    }
                    FaultModel::Mbu { .. } => return None,
                };
                if new_ord == old_ord || new_ord >= n_vars {
                    return None;
                }
                if eb == 1 {
                    bytes[byte_offset] = new_ord as u8;
                } else {
                    bytes[byte_offset..byte_offset + 4]
                        .copy_from_slice(&(new_ord as u32).to_le_bytes());
                }
                apply_commit(self, bytes, byte_offset, eb, model);
                let oc = if ((old_ord >> bit_lsb) & 1) != 0 { '1' } else { '0' };
                let nc = if ((new_ord >> bit_lsb) & 1) != 0 { '1' } else { '0' };
                Some((
                    oc,
                    nc,
                    variants.get(old_ord).cloned(),
                    variants.get(new_ord).cloned(),
                ))
            }
            FaultLeafKind::Integer { lo, hi } => {
                if byte_offset + 8 > total_len
                    || bit_lsb >= 31
                    || *lo >= *hi
                    || matches!(model, FaultModel::Mbu { .. })
                {
                    return None;
                }
                let mut raw = [0u8; 8];
                raw.copy_from_slice(&bytes[byte_offset..byte_offset + 8]);
                let old_val = i64::from_le_bytes(raw);
                let mask_bit = 1i64 << bit_lsb;
                let new_val = match model {
                    FaultModel::Seu | FaultModel::Set { .. } => {
                        let cand = old_val ^ mask_bit;
                        if cand >= *lo && cand <= *hi {
                            cand
                        } else if bit_lsb == 0 {
                            if old_val < *hi {
                                old_val + 1
                            } else if old_val > *lo {
                                old_val - 1
                            } else {
                                return None;
                            }
                        } else {
                            return None;
                        }
                    }
                    FaultModel::StuckAt0 => {
                        let cand = old_val & !mask_bit;
                        if cand != old_val && cand >= *lo && cand <= *hi {
                            cand
                        } else {
                            return None;
                        }
                    }
                    FaultModel::StuckAt1 => {
                        let cand = old_val | mask_bit;
                        if cand != old_val && cand >= *lo && cand <= *hi {
                            cand
                        } else {
                            return None;
                        }
                    }
                    FaultModel::Mbu { .. } => return None,
                };
                if new_val == old_val {
                    return None;
                }
                bytes[byte_offset..byte_offset + 8].copy_from_slice(&new_val.to_le_bytes());
                apply_commit(self, bytes, byte_offset, 8, model);
                let oc = if ((old_val >> bit_lsb) & 1) != 0 { '1' } else { '0' };
                let nc = if ((new_val >> bit_lsb) & 1) != 0 { '1' } else { '0' };
                Some((oc, nc, Some(old_val.to_string()), Some(new_val.to_string())))
            }
        }
    }
}

/// Concrete faultable leaf kind inside a scalar, vector, record, or multi-dimensional array signal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FaultLeafKind {
    Logic9,
    Logic9Vec { len: usize },
    Bit,
    BitVec { len: usize },
    Boolean,
    Enum { variants: Vec<String> },
    Integer { lo: i64, hi: i64 },
}

impl FaultLeafKind {
    pub fn flippable_bits(&self) -> usize {
        match self {
            FaultLeafKind::Logic9 | FaultLeafKind::Bit | FaultLeafKind::Boolean => 1,
            FaultLeafKind::Logic9Vec { len } | FaultLeafKind::BitVec { len } => *len,
            FaultLeafKind::Enum { variants } => {
                if variants.len() < 2 {
                    0
                } else {
                    (usize::BITS - (variants.len() - 1).leading_zeros()).max(1) as usize
                }
            }
            FaultLeafKind::Integer { lo, hi } => {
                if *lo >= *hi {
                    0
                } else {
                    let span = (*hi as i128 - *lo as i128) as u128;
                    (128 - span.leading_zeros()).clamp(1, 31) as usize
                }
            }
        }
    }
}

impl<'a> Simulator<'a> {

    pub fn read_signal_str(&self, sig: SigId) -> String {
        let info = self.design.signal(sig);
        decode_signal(info, self.state.sig_bytes(self.design, sig)).to_bit_string()
    }

    /// IEEE 1076 §14.7.5.1: the next simulation time is the earliest driver or
    /// process *resumption* time. A `wait ... for T` timeout whose process already
    /// resumed on a signal is not one, nor is the tick of a transaction that was
    /// deleted; drop such stale events at the queue head instead of advancing time
    /// to them (tc1213, issue664).
    fn drop_stale_proc_wakes(&mut self) {
        while let Some(Reverse(ev)) = self.state.queue.peek() {
            let t = ev.time_fs;
            let live = match &ev.kind {
                EventKind::ProcWake { proc } => match &self.state.procs[proc.0 as usize].wait {
                    WaitCond::UntilTime(w) => *w == t,
                    WaitCond::OnEdge { timeout_fs: Some(w), .. }
                    | WaitCond::OnSignals { timeout_fs: Some(w), .. } => *w == t,
                    _ => false,
                },
                // A transaction removed by a later inertial assignment (issue664:
                // `clk <= '0'` deleting the pending toggle) leaves its tick behind.
                EventKind::WaveformTick { sig, driver } => self.state.waveform_has_due(*sig, *driver, t),
                _ => true,
            };
            if live {
                break;
            }
            self.state.queue.pop();
        }
    }

    /// Peek the next scheduled event timestamp in femtoseconds (for VPI/GPI callback stepping).
    pub fn next_event_time_fs(&self) -> Option<u64> {
        self.state.queue.peek().map(|Reverse(ev)| ev.time_fs)
    }

    /// Settle all delta cycles at the current `now_fs` and return every signal that changed.
    pub fn settle_current_deltas(&mut self) -> Vec<SigId> {
        let mut all_changed = Vec::new();
        let max_deltas = self.state.max_deltas.max(1);
        let mut quiesced = false;
        for _ in 0..max_deltas {
            if self.state.stopped {
                quiesced = true;
                break;
            }
            self.apply_delta_updates();
            self.update_implicit_guards();
            self.update_implicit_transactions();
            if !self.changed_buf.is_empty() {
                for &sig in &self.changed_buf {
                    if !all_changed.contains(&sig) {
                        all_changed.push(sig);
                    }
                }
                if matches!(self.wave, Some(WaveSink::Ring(_))) {
                    self.state.sync_dirty_bytes(self.design);
                }
                if let Some(ref mut w) = self.wave {
                    w.record_changes(self.design, &self.state, &self.changed_buf);
                }
                if let Some(ref plan) = self.cov_plan
                    && let Some(mut cov) = self.state.coverage.take()
                {
                    for &sig in &self.changed_buf {
                        let si = sig.0 as usize;
                        let kind = self.state.sig_packed_kind[si];
                        if kind != PackedKind::None && !self.state.sig_has_non_01x[si] {
                            cov.record_signal_change_packed(
                                plan,
                                sig,
                                kind,
                                self.state.sig_prev_packed_val[si],
                                self.state.sig_prev_packed_xmask[si],
                                self.state.sig_packed_val[si],
                                self.state.sig_packed_xmask[si],
                            );
                        } else {
                            let prev = self.state.prev_sig_bytes(self.design, sig);
                            let cur = self.state.sig_bytes(self.design, sig);
                            cov.record_signal_change(plan, sig, prev, cur);
                        }
                    }
                    self.state.coverage = Some(cov);
                }
                self.wake_sensitive();
            }
            if !self.state.next_delta_procs.is_empty() {
                if self.has_postponed {
                    self.wake_next_delta_cold();
                } else {
                    let due = std::mem::take(&mut self.state.next_delta_procs);
                    for pid in due {
                        let pr = &mut self.state.procs[pid.0 as usize];
                        pr.wait = WaitCond::None;
                        if !pr.ready {
                            pr.ready = true;
                            self.ready_buf.push(pid);
                        }
                    }
                }
            }
            if self.ready_buf.is_empty() {
                if !self.state.has_pending_deltas() && self.state.next_delta_procs.is_empty() {
                    if self.has_postponed && !self.postponed_buf.is_empty() {
                        self.run_due_postponed_cold();
                        if self.state.has_pending_deltas() || !self.state.next_delta_procs.is_empty()
                        {
                            self.state.delta += 1;
                            continue;
                        }
                    }
                    quiesced = true;
                    break;
                }
                self.state.delta += 1;
                continue;
            }
            let count = self.ready_buf.len();
            for idx in 0..count {
                let pid = self.ready_buf[idx];
                self.state.procs[pid.0 as usize].ready = false;
                self.execute_process(pid);
                if self.state.stopped {
                    self.ready_buf.clear();
                    self.state.sync_dirty_bytes(self.design);
                    return all_changed;
                }
            }
            self.ready_buf.drain(..count);
            self.state.delta += 1;
        }
        if !quiesced && !self.state.stopped {
            if self.state.strict_runtime {
                self.report_delta_overflow(max_deltas);
            } else {
                self.state.output_lines.push(format!(
                    "** Warning: delta-cycle limit ({max_deltas}) exceeded at {} fs",
                    self.state.now_fs
                ));
                for &pid in &self.ready_buf {
                    self.state.procs[pid.0 as usize].ready = false;
                }
                self.ready_buf.clear();
                self.state.delta_updates.clear();
                self.state.packed_updates.clear();
                self.state.next_delta_procs.clear();
            }
        }
        self.state.sync_dirty_bytes(self.design);
        all_changed
    }

    /// Advance simulation time directly to the next scheduled event `<= max_fs` (popping its events
    /// and settling its deltas), returning all signals that changed.
    pub fn step_one_time_slot(&mut self, max_fs: u64) -> (u64, Vec<SigId>) {
        if self.state.stopped || max_fs < self.state.now_fs {
            return (self.state.now_fs, Vec::new());
        }
        let mut changed = self.settle_current_deltas();
        if self.state.stopped {
            return (self.state.now_fs, changed);
        }
        self.drop_stale_proc_wakes();
        let Some(Reverse(next_ev)) = self.state.queue.peek() else {
            if max_fs > self.state.now_fs {
                self.state.now_fs = max_fs;
            }
            return (self.state.now_fs, changed);
        };
        let next_time = next_ev.time_fs;
        if next_time > max_fs {
            if max_fs > self.state.now_fs {
                self.state.now_fs = max_fs;
            }
            return (self.state.now_fs, changed);
        }
        self.state.now_fs = next_time;
        self.state.delta = 0;
        while let Some(Reverse(ev)) = self.state.queue.peek() {
            if ev.time_fs != next_time {
                break;
            }
            let Reverse(ev) = self.state.queue.pop().unwrap();
            match ev.kind {
                EventKind::SigAssign { sig, bytes, assign } => {
                    self.state
                        .push_delta_assign(sig, bytes, false, assign, WriteKind::Normal);
                }
                EventKind::WaveformTick { sig, driver } => {
                    self.drain_waveform_tick(sig, driver, next_time);
                }
                EventKind::ForceRelease { sig } => {
                    let due = self.state.forces[sig.0 as usize]
                        .as_ref()
                        .is_some_and(|f| f.release_at_fs == Some(next_time));
                    if due {
                        self.release_signal(sig);
                    }
                }
                EventKind::ProcWake { proc } => {
                    let pr = &mut self.state.procs[proc.0 as usize];
                    let woke = match &pr.wait {
                        WaitCond::UntilTime(t) if *t == next_time => true,
                        WaitCond::OnEdge {
                            timeout_fs: Some(t),
                            ..
                        }
                        | WaitCond::OnSignals {
                            timeout_fs: Some(t),
                            ..
                        } if *t == next_time => true,
                        _ => false,
                    };
                    if woke {
                        pr.wait = WaitCond::None;
                        if !pr.ready {
                            if self.has_postponed {
                                self.enqueue_woken_cold(proc);
                            } else {
                                pr.ready = true;
                                self.ready_buf.push(proc);
                            }
                        }
                    }
                }
            }
        }
        let more = self.settle_current_deltas();
        for s in more {
            if !changed.contains(&s) {
                changed.push(s);
            }
        }
        (self.state.now_fs, changed)
    }

    pub fn deposit_signal(&mut self, sig: SigId, bytes: SmallBytes) {
        self.state
            .push_delta_assign(sig, bytes, true, NO_ASSIGN, WriteKind::Deposit);
    }

    pub fn force_signal(&mut self, sig: SigId, bytes: SmallBytes, release_at_fs: Option<u64>) {
        self.force_signal_masked(sig, bytes, None, release_at_fs);
    }

    pub fn force_signal_masked(
        &mut self,
        sig: SigId,
        bytes: SmallBytes,
        mask: Option<SmallBytes>,
        release_at_fs: Option<u64>,
    ) {
        self.state.sync_one_sig(self.design, sig);
        let saved = self.state.forces[sig.0 as usize]
            .as_ref()
            .map(|f| f.saved_bytes.clone())
            .unwrap_or_else(|| SmallBytes::from_slice(self.state.sig_bytes(self.design, sig)));
        let (eff_bytes, eff_mask) = if let Some(new_mask) = mask {
            if let Some(prev) = self.state.forces[sig.0 as usize].as_ref() {
                if let Some(ref prev_mask) = prev.mask {
                    // Combine multiple masked forces on the same vector (e.g. dual-fault!)
                    let len = bytes.len().min(prev.bytes.len()).min(new_mask.len());
                    let mut comb_bytes = SmallBytes::from_slice(&prev.bytes[..len]);
                    let mut comb_mask = SmallBytes::from_slice(&prev_mask[..len]);
                    for i in 0..len {
                        if new_mask[i] != 0 {
                            comb_bytes[i] = bytes[i];
                            comb_mask[i] = 0xFF;
                        }
                    }
                    (comb_bytes, Some(comb_mask))
                } else {
                    (bytes.clone(), Some(new_mask))
                }
            } else {
                (bytes.clone(), Some(new_mask))
            }
        } else {
            (bytes.clone(), None)
        };
        let entry = ForceEntry {
            bytes: eff_bytes.clone(),
            saved_bytes: saved,
            release_at_fs,
            mask: eff_mask,
        };
        let applied = entry.merge_masked().unwrap_or(eff_bytes);
        self.state.forces[sig.0 as usize] = Some(entry);
        if let Some(at) = release_at_fs {
            self.state
                .schedule_event(at, EventKind::ForceRelease { sig });
        }
        self.state
            .push_delta_assign(sig, applied, true, NO_ASSIGN, WriteKind::Force);
    }

    pub fn release_signal(&mut self, sig: SigId) {
        self.state.release_force(sig);
    }

    #[cold]
    fn report_delta_overflow(&mut self, max_deltas: u32) {
        let sigs: Vec<&str> = self
            .changed_buf
            .iter()
            .take(5)
            .map(|&s| self.design.signal(s).path.as_str())
            .collect();
        let detail = if sigs.is_empty() {
            String::new()
        } else {
            format!(" (oscillating signals: {})", sigs.join(", "))
        };
        self.state.report_runtime_error(format!(
            "delta-cycle limit ({max_deltas}) exceeded — combinational oscillation or zero-delay loop{detail}"
        ));
        self.state.stopped = true;
        self.state.exit_code = 1;
        self.ready_buf.clear();
    }


    fn install_postponed_scheduling(&mut self, at_init: bool) {
        self.has_postponed = self.design.processes.iter().any(|p| p.postponed);
        if !self.has_postponed {
            self.need_init_postponed = false;
            return;
        }
        self.split_ready_postponed_cold();
        self.need_init_postponed = at_init && !self.postponed_buf.is_empty();
    }

    #[cold]
    #[inline(never)]
    fn split_ready_postponed_cold(&mut self) {
        let mut kept = Vec::with_capacity(self.ready_buf.len());
        for pid in self.ready_buf.drain(..) {
            if self.design.processes[pid.0 as usize].postponed {
                if !self.postponed_buf.contains(&pid) {
                    self.postponed_buf.push(pid);
                }
            } else {
                kept.push(pid);
            }
        }
        self.ready_buf = kept;
    }

    #[cold]
    #[inline(never)]
    fn enqueue_woken_cold(&mut self, pid: ProcId) {
        if self.design.processes[pid.0 as usize].postponed {
            let pr = &mut self.state.procs[pid.0 as usize];
            if !pr.ready && !self.postponed_buf.contains(&pid) {
                self.postponed_buf.push(pid);
            }
            return;
        }
        let pr = &mut self.state.procs[pid.0 as usize];
        if !pr.ready {
            pr.ready = true;
            self.ready_buf.push(pid);
        }
    }

    #[cold]
    #[inline(never)]
    fn wake_next_delta_cold(&mut self) {
        let due = std::mem::take(&mut self.state.next_delta_procs);
        for pid in due {
            let pr = &mut self.state.procs[pid.0 as usize];
            pr.wait = WaitCond::None;
            if !pr.ready {
                self.enqueue_woken_cold(pid);
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn wake_sensitive_cold(&mut self) {
        let saved = std::mem::take(&mut self.ready_buf);
        // Reuse the non-postponed wake, then split any postponed procs it queued.
        self.has_postponed = false;
        self.wake_sensitive();
        self.has_postponed = true;
        self.ready_buf.splice(0..0, saved);
        self.split_ready_postponed_cold();
    }

    /// Initialization (IEEE 1076 14.7.5.2): run non-postponed processes, then postponed
    /// processes, before any scheduled signal updates are applied.
    #[cold]
    #[inline(never)]
    fn run_init_postponed_cold(&mut self) {
        self.need_init_postponed = false;
        let ready = std::mem::take(&mut self.ready_buf);
        for pid in ready {
            self.state.procs[pid.0 as usize].ready = false;
            self.execute_process(pid);
            if self.state.stopped {
                return;
            }
        }
        let post = std::mem::take(&mut self.postponed_buf);
        for pid in post {
            self.state.procs[pid.0 as usize].ready = false;
            self.execute_process(pid);
            if self.state.stopped {
                return;
            }
        }
    }

    /// Resume postponed processes after the last non-postponed delta of this time point.
    #[cold]
    #[inline(never)]
    fn run_due_postponed_cold(&mut self) {
        let post = std::mem::take(&mut self.postponed_buf);
        for pid in post {
            self.state.procs[pid.0 as usize].ready = false;
            self.execute_process(pid);
            if self.state.stopped {
                return;
            }
        }
    }

    pub(crate) fn run_delta_cycles(&mut self) {
        if self.need_init_postponed {
            self.run_init_postponed_cold();
        }
        let max_deltas = self.state.max_deltas.max(1);
        let mut last_out_len = self.state.output_lines.len();
        let mut quiesced = false;
        for _ in 0..max_deltas {
            if self.state.stopped {
                return;
            }
            // 1. Apply pending delta updates (O(1) event_tick dedup, zero Vec alloc!)
            self.apply_delta_updates();
            self.update_implicit_guards();
            self.update_implicit_transactions();

            // 2. Wake processes sensitive to changed signals + record windowed VCD & toggle/FSM coverage
            if !self.changed_buf.is_empty() {
                if matches!(self.wave, Some(WaveSink::Ring(_))) {
                    self.state.sync_dirty_bytes(self.design);
                }
                if let Some(ref mut w) = self.wave {
                    w.record_changes(self.design, &self.state, &self.changed_buf);
                }
                if let Some(ref plan) = self.cov_plan
                    && let Some(mut cov) = self.state.coverage.take()
                {
                    for &sig in &self.changed_buf {
                        let si = sig.0 as usize;
                        let kind = self.state.sig_packed_kind[si];
                        if kind != PackedKind::None && !self.state.sig_has_non_01x[si] {
                            cov.record_signal_change_packed(
                                plan,
                                sig,
                                kind,
                                self.state.sig_prev_packed_val[si],
                                self.state.sig_prev_packed_xmask[si],
                                self.state.sig_packed_val[si],
                                self.state.sig_packed_xmask[si],
                            );
                        } else {
                            let prev = self.state.prev_sig_bytes(self.design, sig);
                            let cur = self.state.sig_bytes(self.design, sig);
                            cov.record_signal_change(plan, sig, prev, cur);
                        }
                    }
                    self.state.coverage = Some(cov);
                }
                self.wake_sensitive();
            }

            // 2b. Wake processes suspended on `wait for 0 ns` (exactly one delta cycle, IEEE 1076 §10.2)
            if !self.state.next_delta_procs.is_empty() {
                if self.has_postponed {
                    self.wake_next_delta_cold();
                } else {
                    let due = std::mem::take(&mut self.state.next_delta_procs);
                    for pid in due {
                        let pr = &mut self.state.procs[pid.0 as usize];
                        pr.wait = WaitCond::None;
                        if !pr.ready {
                            pr.ready = true;
                            self.ready_buf.push(pid);
                        }
                    }
                }
            }

            // 3. Execute ONLY ready processes in `ready_buf` (no O(N_procs) scan!)
            if self.ready_buf.is_empty() {
                if !self.state.has_pending_deltas() && self.state.next_delta_procs.is_empty() {
                    if self.has_postponed && !self.postponed_buf.is_empty() {
                        self.run_due_postponed_cold();
                        if self.state.has_pending_deltas() || !self.state.next_delta_procs.is_empty()
                        {
                            self.state.delta += 1;
                            continue;
                        }
                    }
                    quiesced = true;
                    break;
                }
                self.state.delta += 1;
                continue;
            }
            let mut idx = 0;
            let count = self.ready_buf.len();
            while idx < count {
                let pid = self.ready_buf[idx];
                idx += 1;
                self.state.procs[pid.0 as usize].ready = false;
                self.execute_process(pid);
                if self.state.stopped {
                    self.ready_buf.clear();
                    return;
                }
                // Early-stop-on-detect for fault campaigns!
                if let Some(ref needle) = self.stop_on_output {
                    if self.state.errors > 0 {
                        self.state.stopped = true;
                        self.ready_buf.clear();
                        return;
                    }
                    let cur_len = self.state.output_lines.len();
                    if cur_len > last_out_len {
                        for line in &self.state.output_lines[last_out_len..cur_len] {
                            if line.contains(needle.as_str()) {
                                self.state.stopped = true;
                                self.ready_buf.clear();
                                return;
                            }
                        }
                        last_out_len = cur_len;
                    }
                }
            }
            self.ready_buf.drain(..count);
            self.state.delta += 1;
        }
        if !quiesced && !self.state.stopped {
            if self.state.strict_runtime {
                self.report_delta_overflow(max_deltas);
            } else {
                self.state.output_lines.push(format!(
                    "** Warning: delta-cycle limit ({max_deltas}) exceeded at {} fs",
                    self.state.now_fs
                ));
                for &pid in &self.ready_buf {
                    self.state.procs[pid.0 as usize].ready = false;
                }
                self.ready_buf.clear();
                self.state.delta_updates.clear();
                self.state.packed_updates.clear();
                self.state.next_delta_procs.clear();
            }
        }
    }

    fn drain_waveform_tick(&mut self, sig: SigId, driver: u32, now_fs: u64) {
        let mut latest: Option<(SmallBytes, u32)> = None;
        if let Some(wf) = self.state.get_waveform_mut(sig, driver) {
            if wf.len() == 1 && wf[0].0 <= now_fs {
                let (_, bytes, assign) = wf.pop().unwrap();
                latest = Some((bytes, assign));
            } else {
                let mut drain_n = 0usize;
                while drain_n < wf.len() && wf[drain_n].0 <= now_fs {
                    latest = Some((wf[drain_n].1.clone(), wf[drain_n].2));
                    drain_n += 1;
                }
                if drain_n > 0 {
                    wf.drain(..drain_n);
                }
            }
        }
        if let Some((bytes, assign)) = latest {
            self.state.push_delta_drv(
                sig,
                bytes,
                false,
                assign,
                WriteKind::Normal,
                driver,
            );
        }
        // W6-7: delayed record-field transactions (`rec.f <= v after T`).
        for (bytes, assign, off) in self.state.drain_due_sub_waveforms(sig, driver, now_fs) {
            self.state.push_delta_at_drv(
                sig,
                off as usize,
                bytes,
                false,
                assign,
                WriteKind::Normal,
                driver,
            );
        }
    }

    fn update_multi_driver(&mut self, sig: SigId, driver: u32, sub_offset: usize, bytes: &[u8]) {
        let width = self.design.signal(sig).state_bytes;
        let init_bytes = if !self.state.multi_drivers.contains_key(&sig) {
            if let Some(fe) = self.state.forces.get(sig.0 as usize).and_then(|f| f.as_ref()) {
                Some(fe.saved_bytes.clone())
            } else {
                Some(SmallBytes::from_slice(self.state.sig_bytes(self.design, sig)))
            }
        } else {
            None
        };
        let whole_res = self.design.signal(sig).resolution_fn.is_some();
        let entry = self.state.multi_drivers.entry(sig).or_insert_with(|| {
            let init = init_bytes.unwrap_or_else(|| SmallBytes::zeroed(width));
            let undriven = SmallBytes::from_slice(&vec![UNDRIVEN_DRV_BYTE; width]);
            if let Some(procs) = self.plan.multi_driver_procs.get(&sig) {
                procs
                    .iter()
                    .map(|&(p, is_whole)| {
                        // A field write on a record-level resolved signal still contributes
                        // a complete record (last/init value with that field updated).
                        (p, if is_whole || whole_res { init.clone() } else { undriven.clone() })
                    })
                    .collect()
            } else {
                Vec::new()
            }
        });
        let drv_buf = if let Some((_, buf)) = entry.iter_mut().find(|(p, _)| *p == driver) {
            buf
        } else {
            let fresh = SmallBytes::from_slice(&vec![UNDRIVEN_DRV_BYTE; width]);
            entry.push((driver, fresh));
            &mut entry.last_mut().unwrap().1
        };
        // IEEE 1076 §10.5.2.2: empty bytes are a null transaction (disconnect).
        if bytes.is_empty() {
            *drv_buf = SmallBytes::zeroed(0);
            return;
        }
        if drv_buf.is_empty() {
            *drv_buf = SmallBytes::from_slice(&vec![UNDRIVEN_DRV_BYTE; width]);
        }
        let end = (sub_offset + bytes.len()).min(drv_buf.len());
        let len = end.saturating_sub(sub_offset);
        if len > 0 {
            drv_buf[sub_offset..end].copy_from_slice(&bytes[..len]);
        }
    }

    fn update_user_driver(&mut self, sig: SigId, driver: u32, sub_offset: usize, bytes: &[u8]) {
        let width = self.design.signal(sig).state_bytes;
        if !self.state.multi_drivers.contains_key(&sig) {
            let init = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
            let list = self
                .plan
                .multi_driver_procs
                .get(&sig)
                .map(|procs| procs.iter().map(|&(p, _)| (p, init.clone())).collect())
                .unwrap_or_default();
            self.state.multi_drivers.insert(sig, list);
        }
        let cur = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
        let entry = self.state.multi_drivers.get_mut(&sig).expect("inserted");
        let idx = match entry.iter().position(|(p, _)| *p == driver) {
            Some(i) => i,
            None => {
                entry.push((driver, cur.clone()));
                entry.len() - 1
            }
        };
        let buf = &mut entry[idx].1;
        if bytes.is_empty() {
            *buf = SmallBytes::zeroed(0);
            return;
        }
        if buf.len() != width {
            *buf = cur;
        }
        let end = (sub_offset + bytes.len()).min(buf.len());
        let len = end.saturating_sub(sub_offset);
        if len > 0 {
            buf[sub_offset..end].copy_from_slice(&bytes[..len]);
        }
    }

    /// Cold path. Resolved value of a user-resolved / guarded signal from its connected
    /// drivers, or `None` to keep the current value (a `register` with every driver
    /// disconnected, IEEE 1076 §14.7.3.2). A `bus` with none calls the function on `()`.
    /// Elab stores a user function in `resolution_fn` (and sometimes `resolver`);
    /// built-in IEEE logic uses the logic-bus path when neither is set.
    fn resolve_user_sig(&mut self, sig: SigId) -> Option<SmallBytes> {
        let (width, inst, guarded, user, is_logic) = {
            let info = self.design.signal(sig);
            (
                info.state_bytes,
                info.inst,
                info.guarded_kind,
                info.needs_user_resolution(),
                is_resolvable_logic_sig(info),
            )
        };
        let drvs = self.state.multi_drivers.get(&sig).cloned().unwrap_or_default();
        if guarded == Some(forkline_hir::SignalKind::Register) && drivers_all_disconnected(&drvs) {
            return None;
        }
        let fallback = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
        if user {
            let mut ctx = EvalCtx {
                design: self.design,
                state: &mut self.state,
                proc_id: ProcId(0),
                inst_id: inst,
                file_idx: 0,
                quiet: self.quiet,
                active_prot_type: None,
                nested_decls: Vec::new(),
                cov_plan: None,
            };
            return Some(ctx.resolve_user_drivers(sig, &drvs, &fallback, width));
        }
        if is_logic {
            if guarded == Some(forkline_hir::SignalKind::Bus) && drivers_all_disconnected(&drvs) {
                return Some(resolve_disconnected_logic_bus(width));
            }
            return Some(resolve_logic_drivers_with_fallback(&drvs, &fallback, width));
        }
        drvs.iter()
            .filter(|(_, b)| !b.is_empty())
            .map(|(_, b)| b.clone())
            .last()
    }

    fn resolve_any_drivers(
        &mut self,
        sig: SigId,
        fallback: &[u8],
        width: usize,
    ) -> Option<SmallBytes> {
        let drvs = self.state.multi_drivers.get(&sig)?.clone();
        let (inst, is_logic, user) = {
            let info = self.design.signal(sig);
            (
                info.inst,
                is_resolvable_logic_sig(info),
                info.needs_user_resolution(),
            )
        };
        // IEEE 1076 §14.7.3.2: a `register` with every driver disconnected keeps its value.
        if self.design.signal(sig).guarded_kind == Some(forkline_hir::SignalKind::Register)
            && drivers_all_disconnected(&drvs)
        {
            return None;
        }
        if is_logic {
            if self.design.signal(sig).guarded_kind == Some(forkline_hir::SignalKind::Bus)
                && drivers_all_disconnected(&drvs)
            {
                return Some(resolve_disconnected_logic_bus(width));
            }
            return Some(resolve_logic_drivers_with_fallback(&drvs, fallback, width));
        }
        if !user {
            return None;
        }
        let mut ctx = EvalCtx {
            design: self.design,
            state: &mut self.state,
            proc_id: ProcId(0),
            inst_id: inst,
            file_idx: 0,
            quiet: self.quiet,
            active_prot_type: None,
            nested_decls: Vec::new(),
            cov_plan: None,
        };
        Some(ctx.resolve_user_drivers(sig, &drvs, fallback, width))
    }


    fn init_implicit_guards(&mut self) {
        if self.design.guard_signals.is_empty() {
            return;
        }
        let mut empty_locals = HashMap::default();
        for i in 0..self.design.guard_signals.len() {
            if self.state.stopped {
                return;
            }
            let (sig, inst, file_idx, expr) = {
                let g = &self.design.guard_signals[i];
                (g.sig, g.inst, g.file_idx, g.expr)
            };
            let mut ctx = EvalCtx {
                design: self.design,
                state: &mut self.state,
                proc_id: ProcId(0),
                inst_id: inst,
                file_idx,
                quiet: self.quiet,
                active_prot_type: None,
                nested_decls: Vec::new(),
                cov_plan: None,
            };
            let val = ctx.eval_expr(expr, &mut empty_locals);
            if self.state.stopped {
                return;
            }
            let info = self.design.signal(sig);
            crate::eval::check_simval_for_sig(&mut self.state, info, &val);
            if self.state.stopped {
                return;
            }
            let bytes = encode_signal_with_interner(info, &val, &self.design.interner);
            self.state.write_init_bytes(self.design, sig, &bytes);
        }
    }

    fn init_implicit_transactions(&mut self) {
        if self.design.transaction_signals.is_empty() {
            return;
        }
        let n = self.design.signals.len();
        for i in 0..self.design.transaction_signals.len() {
            let t = &self.design.transaction_signals[i];
            let (sig, src, sliced) = (t.sig, t.src, t.slice.is_some());
            self.state.write_init_bytes(self.design, sig, &[1u8]);
            if sliced {
                if self.state.txn_slice_mark.len() != n {
                    self.state.txn_slice_mark = vec![false; n];
                }
                self.state.txn_slice_mark[src.0 as usize] = true;
                self.state.has_txn_slices = true;
            }
        }
    }

    /// IEEE 1076 §16.2.3: toggle each implicit `S'TRANSACTION` whose prefix was active in
    /// this cycle (a value change is not needed). Its toggle is an event in the same cycle.
    #[inline]
    fn update_implicit_transactions(&mut self) {
        if self.design.transaction_signals.is_empty() {
            return;
        }
        self.update_implicit_transactions_cold();
    }

    #[inline(never)]
    fn update_implicit_transactions_cold(&mut self) {
        let stamp = self.state.tick_stamp;
        let now_fs = self.state.now_fs;
        for i in 0..self.design.transaction_signals.len() {
            let t = &self.design.transaction_signals[i];
            let (sig, src) = (t.sig, t.src);
            if self.state.active_tick[src.0 as usize] != stamp {
                continue;
            }
            if let Some((off, len)) = t.slice {
                // Every update path records the active range of a marked signal (packed
                // writes record the whole signal). Nothing recorded for an active source
                // means an unlisted path: treat it as whole-signal activity (conservative).
                let recs = &self.state.txn_slices;
                let any = recs.iter().any(|r| r.0 == src);
                let hit = recs.iter().any(|&(s, o, l)| {
                    s == src && o < off.saturating_add(len) && off < o.saturating_add(l)
                });
                if any && !hit {
                    continue;
                }
            }
            let cur = self.state.sig_bytes(self.design, sig).first().copied().unwrap_or(0);
            let next = [if cur == 0 { 1u8 } else { 0u8 }];
            self.state.apply_sig_write(self.design, sig, 0, &next);
            let si = sig.0 as usize;
            self.state.active_tick[si] = stamp;
            self.state.last_active_fs[si] = now_fs;
            if self.state.event_tick[si] != stamp {
                self.state.event_tick[si] = stamp;
                self.state.last_event_fs[si] = now_fs;
                self.changed_buf.push(sig);
            }
        }
        self.state.txn_slices.clear();
    }

    /// IEEE 1076 §14.7.3.2: after explicit signal updates, refresh implicit
    /// GUARD signals. A value change is an event in the same cycle, with no driver.
    fn update_implicit_guards(&mut self) {
        if self.design.guard_signals.is_empty() {
            return;
        }
        let stamp = self.state.tick_stamp;
        let now_fs = self.state.now_fs;
        let mut empty_locals = HashMap::default();
        for i in 0..self.design.guard_signals.len() {
            if self.state.stopped {
                return;
            }
            let (sig, inst, file_idx, expr, due) = {
                let g = &self.design.guard_signals[i];
                let due = !g.sens.is_empty()
                    && g.sens
                        .iter()
                        .any(|s| self.state.event_tick[s.0 as usize] == stamp);
                (g.sig, g.inst, g.file_idx, g.expr, due)
            };
            if !due {
                continue;
            }
            let mut ctx = EvalCtx {
                design: self.design,
                state: &mut self.state,
                proc_id: ProcId(0),
                inst_id: inst,
                file_idx,
                quiet: self.quiet,
                active_prot_type: None,
                nested_decls: Vec::new(),
                cov_plan: None,
            };
            let val = ctx.eval_expr(expr, &mut empty_locals);
            if self.state.stopped {
                return;
            }
            let info = self.design.signal(sig);
            let bytes = encode_signal_with_interner(info, &val, &self.design.interner);
            if self.state.apply_sig_write(self.design, sig, 0, &bytes)
                && self.state.event_tick[sig.0 as usize] != stamp
            {
                self.state.event_tick[sig.0 as usize] = stamp;
                self.state.last_event_fs[sig.0 as usize] = now_fs;
                self.state.active_tick[sig.0 as usize] = stamp;
                self.state.last_active_fs[sig.0 as usize] = now_fs;
                self.changed_buf.push(sig);
            }
        }
    }


    fn init_implicit_attr_signals(&mut self) {
        if self.design.implicit_attrs.is_empty() {
            return;
        }
        for attr in &self.design.implicit_attrs {
            match attr.kind {
                ImplicitAttrKind::Delayed => {
                    let src = self.state.sig_bytes(self.design, attr.prefix);
                    let bytes = if attr.sub_len == 0 {
                        SmallBytes::from_slice(src)
                    } else {
                        let off = attr.sub_off as usize;
                        let len = attr.sub_len as usize;
                        if off + len <= src.len() {
                            SmallBytes::from_slice(&src[off..off + len])
                        } else {
                            continue;
                        }
                    };
                    self.state
                        .write_init_bytes(self.design, attr.dst, &bytes);
                }
                ImplicitAttrKind::Stable | ImplicitAttrKind::Quiet => {
                    self.state.write_init_bytes(self.design, attr.dst, &[1]);
                }
                ImplicitAttrKind::Transaction => {
                    // Driven only via TransactionSignal (toggles once). Skip this copy.
                }
            }
        }
    }

    /// Cold body of the implicit-attribute driver. The caller must check
    /// `implicit_attrs` is non-empty (one predictable branch on the delta hot path).
    #[cold]
    #[inline(never)]
    fn drive_implicit_attrs_cold(&mut self) {
        let n = self.design.implicit_attrs.len();
        let mut driven = vec![false; n];
        let mut progress = true;
        let mut guard = 0;
        while progress && guard < 32 {
            progress = false;
            guard += 1;
            for (i, already) in driven.iter_mut().enumerate() {
                if *already {
                    continue;
                }
                if !self.implicit_prefix_fired(i) {
                    continue;
                }
                self.drive_one_implicit(i);
                *already = true;
                progress = true;
            }
        }
    }

    fn implicit_prefix_fired(&self, i: usize) -> bool {
        let attr = &self.design.implicit_attrs[i];
        match attr.kind {
            ImplicitAttrKind::Delayed | ImplicitAttrKind::Stable => {
                if attr.sub_len == 0 {
                    self.state.has_event(attr.prefix)
                } else {
                    self.state
                        .has_event_slice(attr.prefix, attr.sub_off as usize, attr.sub_len as usize)
                }
            }
            ImplicitAttrKind::Quiet | ImplicitAttrKind::Transaction => {
                if attr.sub_len == 0 {
                    self.state.is_active(attr.prefix)
                } else {
                    self.state
                        .has_active_slice(attr.prefix, attr.sub_off, attr.sub_len)
                }
            }
        }
    }

    fn drive_one_implicit(&mut self, i: usize) {
        let (kind, prefix, sub_off, sub_len, delay_fs, dst) = {
            let a = &self.design.implicit_attrs[i];
            (a.kind, a.prefix, a.sub_off, a.sub_len, a.delay_fs, a.dst)
        };
        let now = self.state.now_fs;
        match kind {
            ImplicitAttrKind::Delayed => {
                self.state.sync_one_sig(self.design, prefix);
                let src = self.state.sig_bytes(self.design, prefix);
                let bytes = if sub_len == 0 {
                    SmallBytes::from_slice(src)
                } else {
                    let off = sub_off as usize;
                    let len = sub_len as usize;
                    if off + len <= src.len() {
                        SmallBytes::from_slice(&src[off..off + len])
                    } else {
                        return;
                    }
                };
                let t = if delay_fs == 0 {
                    now
                } else {
                    now.saturating_add(delay_fs)
                };
                self.state
                    .schedule_waveform(dst, 0, &[(t, bytes, 0)], None, true);
            }
            ImplicitAttrKind::Stable | ImplicitAttrKind::Quiet => {
                self.commit_implicit_write(dst, &[0]);
                let t = if delay_fs == 0 {
                    now
                } else {
                    now.saturating_add(delay_fs)
                };
                self.state.schedule_waveform(
                    dst,
                    0,
                    &[(t, SmallBytes::from_slice(&[1]), 0)],
                    None,
                    true,
                );
            }
            ImplicitAttrKind::Transaction => {
                // Driven only via TransactionSignal (toggles once).
            }
        }
    }

    fn commit_implicit_write(&mut self, dst: SigId, bytes: &[u8]) {
        let stamp = self.state.tick_stamp;
        let now = self.state.now_fs;
        let di = dst.0 as usize;
        self.state.active_tick[di] = stamp;
        self.state.last_active_fs[di] = now;
        if self.state.apply_sig_write(self.design, dst, 0, bytes)
            && self.state.event_tick[di] != stamp
        {
            self.state.event_tick[di] = stamp;
            self.state.last_event_fs[di] = now;
            self.changed_buf.push(dst);
        }
    }


    fn apply_delta_updates(&mut self) {

        if self.state.provenance.is_some() {
            self.apply_delta_updates_prov();
            return;
        }
        self.changed_buf.clear();
        self.state.tick_stamp += 1;
        self.state.event_slices.clear();
        if self.state.has_implicit_attrs {
            self.state.active_slices.clear();
        }
        if !self.state.has_pending_deltas() {
            return;
        }
        let stamp = self.state.tick_stamp;
        let now_fs = self.state.now_fs;

        // Fast path: compact 24-byte `Copy` packed updates from the bytecode VM (zero SmallBytes!).
        if !self.state.packed_updates.is_empty() {
            self.packed_updates_buf.clear();
            std::mem::swap(&mut self.state.packed_updates, &mut self.packed_updates_buf);
            let txn_rec = self.state.has_txn_slices;
            for i in 0..self.packed_updates_buf.len() {
                let upd = self.packed_updates_buf[i];
                let sig = upd.sig;
                let si = sig.0 as usize;
                if txn_rec && self.state.txn_slice_mark[si] {
                    // Packed writes are whole-signal: every slice is active.
                    self.state.txn_slices.push((sig, 0, u32::MAX));
                }
                if let Some(ref mut fe) = self.state.forces[si] {
                    let kind = self.state.sig_packed_kind[si];
                    let len = fe.saved_bytes.len();
                    encode_packed_to_bytes(kind, upd.val, upd.xmask, &mut fe.saved_bytes[..len]);
                    if let Some(merged) = fe.merge_masked() {
                        self.state.active_tick[si] = stamp;
                        self.state.last_active_fs[si] = now_fs;
                        if self.state.apply_sig_write(self.design, sig, 0, &merged)
                            && self.state.event_tick[si] != stamp
                        {
                            self.state.event_tick[si] = stamp;
                            self.state.last_event_fs[si] = now_fs;
                            self.changed_buf.push(sig);
                        }
                    }
                    continue;
                }
                self.state.active_tick[si] = stamp;
                self.state.last_active_fs[si] = now_fs;
                if self.state.apply_packed_write(self.design, sig, upd.val, upd.xmask)
                    && self.state.event_tick[si] != stamp
                {
                    self.state.event_tick[si] = stamp;
                    self.state.last_event_fs[si] = now_fs;
                    self.changed_buf.push(sig);
                }
            }
            self.packed_updates_buf.clear();
        }

        // General path: byte-based updates (EvalCtx, wide >64-bit vectors, BRAMs, forces, multi-driver).
        let mut touched_multi: Vec<SigId> = Vec::new();
        if !self.state.delta_updates.is_empty() {
            self.updates_buf.clear();
            std::mem::swap(&mut self.state.delta_updates, &mut self.updates_buf);

            let txn_rec = self.state.has_txn_slices;
            for i in 0..self.updates_buf.len() {
                let upd = &self.updates_buf[i];
                let sig = upd.sig;
                if txn_rec && self.state.txn_slice_mark[sig.0 as usize] {
                    self.state.txn_slices.push((sig, upd.sub_offset as u32, upd.bytes.len() as u32));
                }
                if !upd.is_override
                    && self.plan.is_multi_driver[sig.0 as usize]
                    && is_user_resolved_sig(self.design.signal(sig))
                {
                    // Cold path: user resolution function / guarded (bus, register) signal.
                    let driver = upd.driver;
                    let sub_offset = upd.sub_offset;
                    let bytes = upd.bytes.clone();
                    self.state.sync_one_sig(self.design, sig);
                    self.update_user_driver(sig, driver, sub_offset, &bytes);
                    if !touched_multi.contains(&sig) {
                        touched_multi.push(sig);
                    }
                    continue;
                }
                if !upd.is_override
                    && self.plan.is_multi_driver[sig.0 as usize]
                    && (is_resolvable_logic_sig(self.design.signal(sig))
                    || self.design.signal(sig).needs_user_resolution()
                    || self.design.signal(sig).guarded_kind.is_some())
                {
                    let driver = upd.driver;
                    let sub_offset = upd.sub_offset;
                    let bytes = upd.bytes.clone();
                    self.state.sync_one_sig(self.design, sig);
                    self.update_multi_driver(sig, driver, sub_offset, &bytes);
                    if !touched_multi.contains(&sig) {
                        touched_multi.push(sig);
                    }
                    continue;
                }
                if !upd.is_override
                    && let Some(ref mut fe) = self.state.forces[sig.0 as usize] {
                        if upd.sub_offset == 0 && upd.bytes.len() == fe.saved_bytes.len() {
                            fe.saved_bytes = upd.bytes.clone();
                        } else if upd.sub_offset + upd.bytes.len() <= fe.saved_bytes.len() {
                            fe.saved_bytes[upd.sub_offset..upd.sub_offset + upd.bytes.len()]
                                .copy_from_slice(&upd.bytes);
                        }
                        if let Some(merged) = fe.merge_masked() {
                            self.state.active_tick[sig.0 as usize] = stamp;
                            self.state.last_active_fs[sig.0 as usize] = now_fs;
                            if self.state.apply_sig_write(self.design, sig, 0, &merged)
                                && self.state.event_tick[sig.0 as usize] != stamp
                            {
                                self.state.event_tick[sig.0 as usize] = stamp;
                                self.state.last_event_fs[sig.0 as usize] = now_fs;
                                self.changed_buf.push(sig);
                            }
                        }
                        continue;
                    }
                self.state.active_tick[sig.0 as usize] = stamp;
                self.state.last_active_fs[sig.0 as usize] = now_fs;
                if self
                    .state
                    .apply_sig_write(self.design, sig, upd.sub_offset, &upd.bytes)
                    && self.state.event_tick[sig.0 as usize] != stamp {
                        self.state.event_tick[sig.0 as usize] = stamp;
                        self.state.last_event_fs[sig.0 as usize] = now_fs;
                        self.changed_buf.push(sig);
                    }
            }
            self.updates_buf.clear();
        }

        for sig in touched_multi {
            let width = self.design.signal(sig).state_bytes;
            let fallback = if let Some(fe) = self.state.forces[sig.0 as usize].as_ref() {
                fe.saved_bytes.clone()
            } else {
                SmallBytes::from_slice(self.state.sig_bytes(self.design, sig))
            };
            let resolved = if is_user_resolved_sig(self.design.signal(sig)) {
                match self.resolve_user_sig(sig) {
                    Some(b) => b,
                    None => continue,
                }
            } else {
                let Some(b) = self.resolve_any_drivers(sig, &fallback, width) else {
                    continue;
                };
                b
            };
            if let Some(ref mut fe) = self.state.forces[sig.0 as usize] {
                fe.saved_bytes = resolved;
                if let Some(merged) = fe.merge_masked() {
                    self.state.active_tick[sig.0 as usize] = stamp;
                    self.state.last_active_fs[sig.0 as usize] = now_fs;
                    if self.state.apply_sig_write(self.design, sig, 0, &merged)
                        && self.state.event_tick[sig.0 as usize] != stamp
                    {
                        self.state.event_tick[sig.0 as usize] = stamp;
                        self.state.last_event_fs[sig.0 as usize] = now_fs;
                        self.changed_buf.push(sig);
                    }
                }
                continue;
            }
            self.state.active_tick[sig.0 as usize] = stamp;
            self.state.last_active_fs[sig.0 as usize] = now_fs;
            if self.state.apply_sig_write(self.design, sig, 0, &resolved)
                && self.state.event_tick[sig.0 as usize] != stamp {
                    self.state.event_tick[sig.0 as usize] = stamp;
                    self.state.last_event_fs[sig.0 as usize] = now_fs;
                    self.changed_buf.push(sig);
                }
        }

        // IEEE 1076 zero-delta propagation across simple, sub-element, & converted port-map connections (same delta cycle!)
        let mut prop_idx = 0;
        while prop_idx < self.changed_buf.len() {
            let src = self.changed_buf[prop_idx];
            prop_idx += 1;
            let sidx = src.0 as usize;
            if !self.plan.port_assign_fanout[sidx].is_empty()
                && !self.run_port_assign_fanout::<false>(src, stamp, now_fs)
            {
                return;
            }
            if self.plan.port_links[sidx].is_empty() {
                continue;
            }
            let src_pkind = self.state.sig_packed_kind[sidx];
            let src_packed_ok = src_pkind != PackedKind::None && !self.state.sig_has_non_01x[sidx];
            if src_packed_ok {
                let sval = self.state.sig_packed_val[sidx];
                let sxmask = self.state.sig_packed_xmask[sidx];
                let mut sub_buf = [0u8; 64];
                let mut sub_encoded = false;
                for &link in &self.plan.port_links[sidx] {
                    let dst = link.dst;
                    let didx = dst.0 as usize;
                    if let Some(ref mut fe) = self.state.forces[didx] {
                        if !sub_encoded {
                            encode_packed_to_bytes(
                                src_pkind,
                                sval,
                                sxmask,
                                &mut sub_buf[..link.len],
                            );
                            sub_encoded = true;
                        }
                        if link.dst_off + link.len <= fe.saved_bytes.len() {
                            fe.saved_bytes[link.dst_off..link.dst_off + link.len]
                                .copy_from_slice(&sub_buf[..link.len]);
                        }
                        if let Some(merged) = fe.merge_masked()
                            && self.state.apply_sig_write(self.design, dst, 0, &merged)
                            && self.state.event_tick[didx] != stamp
                        {
                            self.state.event_tick[didx] = stamp;
                            self.state.last_event_fs[didx] = now_fs;
                            self.changed_buf.push(dst);
                        }
                        continue;
                    }
                    if link.dst_off == 0
                        && self.state.sig_packed_kind[didx] == src_pkind
                        && self.design.signal(dst).state_bytes == link.len
                    {
                        if self.state.apply_packed_write(self.design, dst, sval, sxmask)
                            && self.state.event_tick[didx] != stamp
                        {
                            self.state.event_tick[didx] = stamp;
                            self.state.last_event_fs[didx] = now_fs;
                            self.changed_buf.push(dst);
                        }
                    } else {
                        if !sub_encoded {
                            encode_packed_to_bytes(
                                src_pkind,
                                sval,
                                sxmask,
                                &mut sub_buf[..link.len],
                            );
                            sub_encoded = true;
                        }
                        if self.state.apply_sig_write(
                            self.design,
                            dst,
                            link.dst_off,
                            &sub_buf[..link.len],
                        ) && self.state.event_tick[didx] != stamp
                        {
                            self.state.event_tick[didx] = stamp;
                            self.state.last_event_fs[didx] = now_fs;
                            self.changed_buf.push(dst);
                        }
                    }
                }
            } else {
                self.state.sync_one_sig(self.design, src);
                let src_bytes = SmallBytes::from_slice(self.state.sig_bytes(self.design, src));
                for &link in &self.plan.port_links[sidx] {
                    let dst = link.dst;
                    let didx = dst.0 as usize;
                    if src_bytes.len() != link.len
                        || link.dst_off + link.len > self.design.signal(dst).state_bytes
                    {
                        continue;
                    }
                    if let Some(ref mut fe) = self.state.forces[didx] {
                        if link.dst_off + link.len <= fe.saved_bytes.len() {
                            fe.saved_bytes[link.dst_off..link.dst_off + link.len]
                                .copy_from_slice(&src_bytes);
                        }
                        if let Some(merged) = fe.merge_masked()
                            && self.state.apply_sig_write(self.design, dst, 0, &merged)
                            && self.state.event_tick[didx] != stamp
                        {
                            self.state.event_tick[didx] = stamp;
                            self.state.last_event_fs[didx] = now_fs;
                            self.changed_buf.push(dst);
                        }
                        continue;
                    }
                    if self.state.apply_sig_write(self.design, dst, link.dst_off, &src_bytes)
                        && self.state.event_tick[didx] != stamp
                    {
                        self.state.event_tick[didx] = stamp;
                        self.state.last_event_fs[didx] = now_fs;
                        self.changed_buf.push(dst);
                    }
                }
            }
        }
        if !self.design.implicit_attrs.is_empty() {
            self.drive_implicit_attrs_cold();
        }
        if self.state.tbf.xguard_armed {
            self.state.sync_dirty_bytes(self.design);
            self.check_tbf_xguard();
        }
        if !self.design.psl_asserts.is_empty() {
            self.state.sync_dirty_bytes(self.design);
            self.eval_psl_on_edges();
        }
    }

    /// Same delta application as [`Self::apply_delta_updates`], plus a causal
    /// event for each write that actually changes bytes.
    fn apply_delta_updates_prov(&mut self) {
        self.changed_buf.clear();
        self.state.tick_stamp += 1;
        self.state.event_slices.clear();
        if self.state.has_implicit_attrs {
            self.state.active_slices.clear();
        }
        if !self.state.has_pending_deltas() {
            return;
        }
        let packed = std::mem::take(&mut self.state.packed_updates);
        let updates = std::mem::take(&mut self.state.delta_updates);
        let stamp = self.state.tick_stamp;
        let now_fs = self.state.now_fs;

        // Phase 1: apply writes and capture all upstream dependencies from PRE-DELTA
        // `last_write` BEFORE mutating `last_write` (preserves IEEE 1076 same-delta semantics
        // and self-dependencies like `r_cnt <= r_cnt + 1`).
        let mut recorded: Vec<(SigId, u32, WriteKind, Vec<u32>)> =
            Vec::with_capacity(packed.len() + updates.len());
        let txn_rec_packed = self.state.has_txn_slices;
        for upd in packed {
            let sig = upd.sig;
            let si = sig.0 as usize;
            if txn_rec_packed && self.state.txn_slice_mark[si] {
                self.state.txn_slices.push((sig, 0, u32::MAX));
            }
            if let Some(ref mut fe) = self.state.forces[si] {
                let kind = self.state.sig_packed_kind[si];
                let len = fe.saved_bytes.len();
                encode_packed_to_bytes(kind, upd.val, upd.xmask, &mut fe.saved_bytes[..len]);
                if let Some(merged) = fe.merge_masked() {
                    self.state.active_tick[si] = stamp;
                    self.state.last_active_fs[si] = now_fs;
                    if self.state.apply_sig_write(self.design, sig, 0, &merged) {
                        let deps = self.provenance_write_deps(upd.assign, WriteKind::Normal, false);
                        recorded.push((sig, upd.assign, WriteKind::Normal, deps));
                        if self.state.event_tick[si] != stamp {
                            self.state.event_tick[si] = stamp;
                            self.state.last_event_fs[si] = now_fs;
                            self.changed_buf.push(sig);
                        }
                    }
                }
                continue;
            }
            self.state.active_tick[si] = stamp;
            self.state.last_active_fs[si] = now_fs;
            if self.state.apply_packed_write(self.design, sig, upd.val, upd.xmask) {
                let deps = self.provenance_write_deps(upd.assign, WriteKind::Normal, false);
                recorded.push((sig, upd.assign, WriteKind::Normal, deps));
                if self.state.event_tick[si] != stamp {
                    self.state.event_tick[si] = stamp;
                    self.state.last_event_fs[si] = now_fs;
                    self.changed_buf.push(sig);
                }
            }
        }
        let mut touched_multi: Vec<(SigId, u32, WriteKind, bool)> = Vec::new();
        let txn_rec = self.state.has_txn_slices;
        for upd in updates {
            let sig = upd.sig;
            if txn_rec && self.state.txn_slice_mark[sig.0 as usize] {
                self.state.txn_slices.push((sig, upd.sub_offset as u32, upd.bytes.len() as u32));
            }
            if !upd.is_override
                && let Some(ref mut fe) = self.state.forces[sig.0 as usize] {
                    if upd.sub_offset == 0 && upd.bytes.len() == fe.saved_bytes.len() {
                        fe.saved_bytes = upd.bytes;
                    } else if upd.sub_offset + upd.bytes.len() <= fe.saved_bytes.len() {
                        fe.saved_bytes[upd.sub_offset..upd.sub_offset + upd.bytes.len()]
                            .copy_from_slice(&upd.bytes);
                    }
                    if let Some(merged) = fe.merge_masked()
                        && self.state.apply_sig_write(self.design, sig, 0, &merged)
                    {
                        let deps = self.provenance_write_deps(upd.assign, upd.kind, upd.is_override);
                        recorded.push((sig, upd.assign, upd.kind, deps));
                        if self.state.event_tick[sig.0 as usize] != stamp {
                            self.state.event_tick[sig.0 as usize] = stamp;
                            self.state.last_event_fs[sig.0 as usize] = now_fs;
                            self.changed_buf.push(sig);
                        }
                    }
                    continue;
                }
            if !upd.is_override
                && self.plan.is_multi_driver[sig.0 as usize]
                && (is_resolvable_logic_sig(self.design.signal(sig))
                    || self.design.signal(sig).needs_user_resolution()
                    || self.design.signal(sig).guarded_kind.is_some())
            {
                self.state.sync_one_sig(self.design, sig);
                self.update_multi_driver(sig, upd.driver, upd.sub_offset, &upd.bytes);
                if !touched_multi.iter().any(|(s, ..)| *s == sig) {
                    touched_multi.push((sig, upd.assign, upd.kind, upd.is_override));
                }
                continue;
            }
            if self
                .state
                .apply_sig_write(self.design, sig, upd.sub_offset, &upd.bytes)
            {
                let deps = self.provenance_write_deps(upd.assign, upd.kind, upd.is_override);
                recorded.push((sig, upd.assign, upd.kind, deps));
                if self.state.event_tick[sig.0 as usize] != stamp {
                    self.state.event_tick[sig.0 as usize] = stamp;
                    self.state.last_event_fs[sig.0 as usize] = now_fs;
                    self.changed_buf.push(sig);
                }
            }
        }
        for (sig, assign, kind, is_override) in touched_multi {
            let width = self.design.signal(sig).state_bytes;
            let fallback = SmallBytes::from_slice(self.state.sig_bytes(self.design, sig));
            let resolved = if is_user_resolved_sig(self.design.signal(sig)) {
                match self.resolve_user_sig(sig) {
                    Some(b) => b,
                    None => continue,
                }
            } else {
                let Some(b) = self.resolve_any_drivers(sig, &fallback, width) else {
                    continue;
                };
                b
            };
            if self.state.apply_sig_write(self.design, sig, 0, &resolved) {
                let deps = self.provenance_write_deps(assign, kind, is_override);
                recorded.push((sig, assign, kind, deps));
                if self.state.event_tick[sig.0 as usize] != stamp {
                    self.state.event_tick[sig.0 as usize] = stamp;
                    self.state.last_event_fs[sig.0 as usize] = now_fs;
                    self.changed_buf.push(sig);
                }
            }
        }
        let time_fs = self.state.now_fs;
        let delta = self.state.delta;
        {
            let prov = self.state.provenance.as_mut().unwrap();
            for (sig, assign, kind, deps) in recorded {
                prov.record(sig, assign, time_fs, delta, kind, &deps);
            }
        }

        let mut prop_idx = 0;
        while prop_idx < self.changed_buf.len() {
            let src = self.changed_buf[prop_idx];
            prop_idx += 1;
            if !self.plan.port_assign_fanout[src.0 as usize].is_empty()
                && !self.run_port_assign_fanout::<true>(src, stamp, now_fs)
            {
                return;
            }
            if self.plan.port_links[src.0 as usize].is_empty() {
                continue;
            }
            self.state.sync_one_sig(self.design, src);
            let src_bytes = SmallBytes::from_slice(self.state.sig_bytes(self.design, src));
            let src_ev = self
                .state
                .provenance
                .as_ref()
                .unwrap()
                .last(src)
                .event_idx;
            for &link in &self.plan.port_links[src.0 as usize] {
                let dst = link.dst;
                if src_bytes.len() != link.len
                    || link.dst_off + link.len > self.design.signal(dst).state_bytes
                {
                    continue;
                }
                if let Some(ref mut fe) = self.state.forces[dst.0 as usize] {
                    if link.dst_off + link.len <= fe.saved_bytes.len() {
                        fe.saved_bytes[link.dst_off..link.dst_off + link.len]
                            .copy_from_slice(&src_bytes);
                    }
                    if let Some(merged) = fe.merge_masked()
                        && self.state.apply_sig_write(self.design, dst, 0, &merged)
                    {
                        let deps = if src_ev != NO_ASSIGN {
                            vec![src_ev]
                        } else {
                            Vec::new()
                        };
                        let time_fs = self.state.now_fs;
                        let delta = self.state.delta;
                        self.state.provenance.as_mut().unwrap().record(
                            dst,
                            NO_ASSIGN,
                            time_fs,
                            delta,
                            WriteKind::PortLink,
                            &deps,
                        );
                        if self.state.event_tick[dst.0 as usize] != stamp {
                            self.state.event_tick[dst.0 as usize] = stamp;
                            self.state.last_event_fs[dst.0 as usize] = now_fs;
                            self.changed_buf.push(dst);
                        }
                    }
                    continue;
                }
                if self.state.apply_sig_write(self.design, dst, link.dst_off, &src_bytes) {
                    let deps = if src_ev != NO_ASSIGN {
                        vec![src_ev]
                    } else {
                        Vec::new()
                    };
                    let time_fs = self.state.now_fs;
                    let delta = self.state.delta;
                    self.state.provenance.as_mut().unwrap().record(
                        dst,
                        NO_ASSIGN,
                        time_fs,
                        delta,
                        WriteKind::PortLink,
                        &deps,
                    );
                    if self.state.event_tick[dst.0 as usize] != stamp {
                        self.state.event_tick[dst.0 as usize] = stamp;
                        self.state.last_event_fs[dst.0 as usize] = now_fs;
                        self.changed_buf.push(dst);
                    }
                }
            }
        }
        if !self.design.implicit_attrs.is_empty() {
            self.drive_implicit_attrs_cold();
        }
        if self.state.tbf.xguard_armed {
            self.state.sync_dirty_bytes(self.design);
            self.check_tbf_xguard();
        }
        if !self.design.psl_asserts.is_empty() {
            self.state.sync_dirty_bytes(self.design);
            self.eval_psl_on_edges();
        }
    }

    #[cold]
    fn run_port_assign_fanout<const PROV: bool>(
        &mut self,
        src: SigId,
        stamp: u64,
        now_fs: u64,
    ) -> bool {
        let sidx = src.0 as usize;
        self.state.sync_one_sig(self.design, src);
        let src_ev = if PROV {
            self.state.provenance.as_ref().unwrap().last(src).event_idx
        } else {
            NO_ASSIGN
        };
        let pa_len = self.plan.port_assign_fanout[sidx].len();
        for pa_i in 0..pa_len {
            let pid = self.plan.port_assign_fanout[sidx][pa_i];
            let proc = &self.design.processes[pid.0 as usize];
            if let ElabProcKind::PortAssign {
                dst_sig,
                ref dst_sub,
                src_inst,
                src_file_idx,
                src_expr,
                formal_span,
            } = proc.kind
            {
                let mut locals = HashMap::default();
                let val = if proc.name.ends_with("<=port_out")
                    && proc.inst != src_inst
                    && let forkline_hir::Expr::IndexedOrCall { prefix, args } =
                        &self.design.hir_files[src_file_idx].expr(src_expr).kind
                    && args.len() == 1
                    && let Some(arg_e) = args[0].actual
                    && match self.design.hir_files[src_file_idx].expr(*prefix).kind {
                        forkline_hir::Expr::Name(psym) => {
                            self.design.resolve_signal(src_inst, psym).is_none()
                        }
                        _ => false,
                    }
                {
                    let mut child_ctx = EvalCtx {
                        design: self.design,
                        state: &mut self.state,
                        proc_id: pid,
                        inst_id: src_inst,
                        file_idx: src_file_idx,
                        quiet: self.quiet,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan: None,
                    };
                    let arg_val = child_ctx.eval_expr(arg_e, &mut locals);
                    let mut parent_ctx = EvalCtx {
                        design: self.design,
                        state: &mut self.state,
                        proc_id: pid,
                        inst_id: proc.inst,
                        file_idx: src_file_idx,
                        quiet: self.quiet,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan: None,
                    };
                    if let forkline_hir::Expr::Name(fn_sym) =
                        self.design.hir_files[src_file_idx].expr(*prefix).kind
                    {
                        parent_ctx.eval_unary_port_conv(fn_sym, arg_val, &mut locals)
                    } else {
                        arg_val
                    }
                } else {
                    let mut ctx = EvalCtx {
                        design: self.design,
                        state: &mut self.state,
                        proc_id: pid,
                        inst_id: src_inst,
                        file_idx: src_file_idx,
                        quiet: self.quiet,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan: None,
                    };
                    ctx.eval_expr(src_expr, &mut locals)
                };
                if self.state.stopped {
                    return false;
                }
                let dst_info = self.design.signal(dst_sig);
                let didx = dst_sig.0 as usize;
                self.state.active_tick[didx] = stamp;
                self.state.last_active_fs[didx] = now_fs;
                if self.state.has_txn_slices && self.state.txn_slice_mark[didx] {
                    // Port propagation: the converted range if known, else the whole signal.
                    let (o, l) = dst_sub
                        .as_ref()
                        .map(|(off, fl)| (*off as u32, fl.byte_size().max(1) as u32))
                        .unwrap_or((0, u32::MAX));
                    self.state.txn_slices.push((dst_sig, o, l));
                }
                let changed = if let Some((sub_off, fl)) = dst_sub {
                    let mut tmp_sig = dst_info.clone();
                    tmp_sig.layout = fl.clone();
                    tmp_sig.state_bytes = fl.byte_size().max(1);
                    tmp_sig.scalar_range = None;
                    crate::eval::check_simval_for_sig(&mut self.state, &tmp_sig, &val);
                    if self.state.stopped {
                        port_assoc_len_error_cold(&mut self.state, self.design, &proc.name, src_file_idx, src_inst, src_expr, formal_span);
                        return false;
                    }
                    let bytes =
                        encode_signal_with_interner(&tmp_sig, &val, &self.design.interner);
                    self.apply_port_assign_write(dst_sig, pid.0, *sub_off, &bytes)
                } else {
                    crate::eval::check_simval_for_sig(&mut self.state, dst_info, &val);
                    if self.state.stopped {
                        port_assoc_len_error_cold(&mut self.state, self.design, &proc.name, src_file_idx, src_inst, src_expr, formal_span);
                        return false;
                    }
                    let bytes =
                        encode_signal_with_interner(dst_info, &val, &self.design.interner);
                    self.apply_port_assign_write(dst_sig, pid.0, 0, &bytes)
                };
                if changed {
                    if PROV {
                        let time_fs = self.state.now_fs;
                        let delta = self.state.delta;
                        let deps: &[u32] = if src_ev != NO_ASSIGN { &[src_ev] } else { &[] };
                        self.state.provenance.as_mut().unwrap().record(
                            dst_sig,
                            NO_ASSIGN,
                            time_fs,
                            delta,
                            WriteKind::PortLink,
                            deps,
                        );
                    }
                    if self.state.event_tick[didx] != stamp {
                        self.state.event_tick[didx] = stamp;
                        self.state.last_event_fs[didx] = now_fs;
                        self.changed_buf.push(dst_sig);
                    }
                }
            }
        }
        true
    }

    /// Apply a PortAssign in the source's update phase (IEEE 1076 §14.7.3).
    /// For a resolved multi-driver destination, update this process's driver
    /// and re-resolve immediately. Do not `apply_sig_write` the converted
    /// bytes themselves: that would bypass the other drivers (conv17).
    /// Unresolved destinations (including inout formals that also have an
    /// internal driver, conv13) still take the converted effective value.
    #[cold]
    #[inline(never)]
    fn apply_port_assign_write(
        &mut self,
        dst: SigId,
        driver: u32,
        sub_off: usize,
        bytes: &[u8],
    ) -> bool {
        let info = self.design.signal(dst);
        let needs_res = self.plan.is_multi_driver[dst.0 as usize]
            && (is_resolvable_logic_sig(info)
                || info.needs_user_resolution()
                || info.guarded_kind.is_some());
        if !needs_res {
            return self.state.apply_sig_write(self.design, dst, sub_off, bytes);
        }
        self.state.sync_one_sig(self.design, dst);
        if is_user_resolved_sig(self.design.signal(dst)) {
            self.update_user_driver(dst, driver, sub_off, bytes);
        } else {
            self.update_multi_driver(dst, driver, sub_off, bytes);
        }
        let width = self.design.signal(dst).state_bytes;
        let fallback = if let Some(fe) = self.state.forces[dst.0 as usize].as_ref() {
            fe.saved_bytes.clone()
        } else {
            SmallBytes::from_slice(self.state.sig_bytes(self.design, dst))
        };
        let resolved = if is_user_resolved_sig(self.design.signal(dst)) {
            match self.resolve_user_sig(dst) {
                Some(b) => b,
                None => return false,
            }
        } else {
            match self.resolve_any_drivers(dst, &fallback, width) {
                Some(b) => b,
                None => return false,
            }
        };
        if let Some(ref mut fe) = self.state.forces[dst.0 as usize] {
            fe.saved_bytes = resolved;
            if let Some(merged) = fe.merge_masked() {
                return self.state.apply_sig_write(self.design, dst, 0, &merged);
            }
            return false;
        }
        self.state.apply_sig_write(self.design, dst, 0, &resolved)
    }

    fn eval_psl_on_edges(&mut self) {
        let now_ns = self.state.now_fs / 1_000_000;
        let mut empty_locals = HashMap::default();
        for i in 0..self.design.psl_asserts.len() {
            let psl = &self.design.psl_asserts[i];
            if !self.state.has_event(psl.clk_sig) {
                continue;
            }
            let edge = self.state.is_edge(psl.clk_sig, psl.rising);
            if !edge {
                continue;
            }
            let inst_id = psl.inst;
            let file_idx = psl.file_idx;
            let label = psl.label.clone();
            let kind = psl.kind.clone();

            let mut ctx = EvalCtx {
                design: self.design,
                state: &mut self.state,
                proc_id: ProcId(0),
                inst_id,
                file_idx,
                quiet: self.quiet,
                active_prot_type: None,
                    nested_decls: Vec::new(),
                    cov_plan: None,
            };

            match kind {
                forkline_elab::ElabPslKind::Always {
                    antecedent,
                    consequent,
                    next_cycle,
                } => {
                    if next_cycle {
                        // First discharge obligation queued on the previous clock edge
                        if ctx.state.psl_pending_next[i] {
                            ctx.state.psl_pending_next[i] = false;
                            if !ctx.eval_expr(consequent, &mut empty_locals).to_bool() {
                                ctx.state.errors += 1;
                                ctx.state.output_lines.push(format!(
                                    "** Error: PSL assert `{label}` failed (next-cycle) at {now_ns} ns"
                                ));
                            }
                        }
                        // Then sample antecedent for the upcoming clock edge
                        let trig = match antecedent {
                            Some(ae) => ctx.eval_expr(ae, &mut empty_locals).to_bool(),
                            None => true,
                        };
                        ctx.state.psl_pending_next[i] = trig;
                    } else {
                        let trig = match antecedent {
                            Some(ae) => ctx.eval_expr(ae, &mut empty_locals).to_bool(),
                            None => true,
                        };
                        if trig && !ctx.eval_expr(consequent, &mut empty_locals).to_bool() {
                            ctx.state.errors += 1;
                            ctx.state.output_lines.push(format!(
                                "** Error: PSL assert `{label}` failed at {now_ns} ns"
                            ));
                        }
                    }
                }
                forkline_elab::ElabPslKind::Never { expr } => {
                    if ctx.eval_expr(expr, &mut empty_locals).to_bool() {
                        ctx.state.errors += 1;
                        ctx.state.output_lines.push(format!(
                            "** Error: PSL assert never `{label}` violated at {now_ns} ns"
                        ));
                    }
                }
                forkline_elab::ElabPslKind::Cover { expr } => {
                    if ctx.eval_expr(expr, &mut empty_locals).to_bool() {
                        ctx.state.psl_cover_hits[i] =
                            ctx.state.psl_cover_hits[i].saturating_add(1);
                    }
                }
            }
        }
    }

    #[cold]
    fn check_tbf_xguard(&mut self) {
        let now_fs = self.state.now_fs;
        for &sig in &self.changed_buf {
            let path = &self.design.signal(sig).path;
            if !self.state.tbf.xguard_matches(path) {
                continue;
            }
            let bytes = self.state.sig_bytes(self.design, sig);
            if crate::tbf::has_ux_byte(self.design, sig, bytes) {
                self.state.tbf.xguard_violations.push((now_fs, sig));
                self.state.errors += 1;
                self.state.output_lines.push(format!(
                    "** Error: tbf_xguard: U/X on {path} at {} ns",
                    now_fs / 1_000_000
                ));
            }
        }
    }

    /// Normal writes depend on each read signal's last event. Force, deposit,
    /// missing sites, and `NO_ASSIGN` record no dependencies.
    fn provenance_write_deps(&self, assign: u32, kind: WriteKind, is_override: bool) -> Vec<u32> {
        if is_override || kind != WriteKind::Normal || assign == NO_ASSIGN {
            return Vec::new();
        }
        let Some(site) = self.design.assign_site(AssignId(assign)) else {
            return Vec::new();
        };
        let prov = self.state.provenance.as_ref().unwrap();
        let mut deps = Vec::new();
        for &read_sig in &site.read_sigs {
            let event_idx = prov.last(read_sig).event_idx;
            if event_idx != NO_ASSIGN {
                deps.push(event_idx);
            }
        }
        deps
    }

    /// Sensitivity-list slice names (`process (s(0 to 3))`) wake only when that
    /// slice changed, using the same `has_event_slice` rule as `wait on`.
    fn sens_list_covers_event(&self, pid: ProcId, sig: SigId) -> bool {
        let slices = &self.design.process(pid).sens_slices;
        let relevant: Vec<(u32, u32)> = slices
            .iter()
            .filter(|(s, _, _)| *s == sig)
            .map(|(_, off, len)| (*off, *len))
            .collect();
        if relevant.is_empty() {
            return true;
        }
        relevant
            .iter()
            .any(|&(off, len)| self.state.has_event_slice(sig, off as usize, len as usize))
    }

    fn wake_sensitive(&mut self) {
        if self.has_postponed {
            self.wake_sensitive_cold();
            return;
        }

        let cov_active = self.cov_plan.is_some();
        for &sig in &self.changed_buf {
            let si = sig.0 as usize;
            for &pid in &self.plan.sig_fanout[si] {
                if !self.sens_list_covers_event(pid, sig) {
                    continue;
                }
                let pr = &mut self.state.procs[pid.0 as usize];
                if !pr.ready {
                    pr.ready = true;
                    self.ready_buf.push(pid);
                }
            }
            let r_list = &self.plan.rising_fanout[si];
            let f_list = &self.plan.falling_fanout[si];
            if !r_list.is_empty() || !f_list.is_empty() {
                let (is_rising, is_falling) = self.state.sig_edge_flags(sig);
                if is_rising {
                    for &pid in r_list {
                        let pr = &mut self.state.procs[pid.0 as usize];
                        if !pr.ready {
                            pr.ready = true;
                            self.ready_buf.push(pid);
                        }
                    }
                } else if cov_active
                    && !r_list.is_empty()
                    && let (Some(plan), Some(cov)) =
                        (self.cov_plan.as_deref(), self.state.coverage.as_deref_mut())
                {
                    for &pid in r_list {
                        let pr = &mut self.state.procs[pid.0 as usize];
                        if pr.ready {
                            continue;
                        }
                        if let Some((sid, bid)) =
                            plan.proc_edge_false_cov.get(pid.0 as usize).copied().flatten()
                        {
                            if let Some(s) = sid {
                                cov.hit_stmt(s);
                            }
                            if let Some(b) = bid {
                                cov.hit_branch(b);
                            }
                        } else {
                            pr.ready = true;
                            self.ready_buf.push(pid);
                        }
                    }
                }
                if is_falling {
                    for &pid in f_list {
                        let pr = &mut self.state.procs[pid.0 as usize];
                        if !pr.ready {
                            pr.ready = true;
                            self.ready_buf.push(pid);
                        }
                    }
                } else if cov_active
                    && !f_list.is_empty()
                    && let (Some(plan), Some(cov)) =
                        (self.cov_plan.as_deref(), self.state.coverage.as_deref_mut())
                {
                    for &pid in f_list {
                        let pr = &mut self.state.procs[pid.0 as usize];
                        if pr.ready {
                            continue;
                        }
                        if let Some((sid, bid)) =
                            plan.proc_edge_false_cov.get(pid.0 as usize).copied().flatten()
                        {
                            if let Some(s) = sid {
                                cov.hit_stmt(s);
                            }
                            if let Some(b) = bid {
                                cov.hit_branch(b);
                            }
                        } else {
                            pr.ready = true;
                            self.ready_buf.push(pid);
                        }
                    }
                }
            }
        }
        // Check wait-driven processes suspended on `wait on` / `wait until` (zero-copy!)
        for &pid in &self.plan.wait_procs {
            match self.state.procs[pid.0 as usize].wait {
                WaitCond::OnEdge { sig, rising, .. } => {
                    if !self.state.has_event(sig) {
                        continue;
                    }
                    let ok = self.state.is_edge(sig, rising);
                    if ok {
                        let pr = &mut self.state.procs[pid.0 as usize];
                        pr.wait = WaitCond::None;
                        if !pr.ready {
                            pr.ready = true;
                            self.ready_buf.push(pid);
                        }
                    }
                }
                WaitCond::OnSignals { .. } => {
                    let wait_cond = std::mem::replace(
                        &mut self.state.procs[pid.0 as usize].wait,
                        WaitCond::None,
                    );
                    if let WaitCond::OnSignals {
                        file_idx,
                        sigs,
                        until_expr,
                        timeout_fs,
                    } = wait_cond
                    {
                        let triggered =
                            sigs.is_empty() || sigs.iter().any(|w| self.state.wait_sense_event(w));
                        let cond_ok = if !triggered {
                            false
                        } else if let Some(ue) = until_expr {
                            self.state.sync_dirty_bytes(self.design);
                            let proc = self.design.process(pid);
                            let mut locals =
                                std::mem::take(&mut self.state.procs[pid.0 as usize].locals);
                            let mut ctx = EvalCtx {
                                design: self.design,
                                state: &mut self.state,
                                proc_id: pid,
                                inst_id: proc.inst,
                                file_idx,
                                quiet: self.quiet,
                                active_prot_type: None,
                                nested_decls: Vec::new(),
                                cov_plan: None,
                            };
                            let ok = ctx.eval_expr(ue, &mut locals).to_bool();
                            self.state.procs[pid.0 as usize].locals = locals;
                            ok
                        } else {
                            true
                        };
                        if cond_ok {
                            let pr = &mut self.state.procs[pid.0 as usize];
                            if !pr.ready {
                                pr.ready = true;
                                self.ready_buf.push(pid);
                            }
                        } else {
                            self.state.procs[pid.0 as usize].wait = WaitCond::OnSignals {
                                file_idx,
                                sigs,
                                until_expr,
                                timeout_fs,
                            };
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn execute_process(&mut self, pid: ProcId) {
        self.execute_process_inner(pid);
        if self.state.stopped {
            self.seal_process_trace(pid);
        }
    }

    /// A process stopped: if on a runtime error, end its NVC trace with the process line.
    #[cold]
    #[inline(never)]
    fn seal_process_trace(&mut self, pid: ProcId) {
        let proc = self.design.process(pid);
        if matches!(proc.kind, ElabProcKind::PortAssign { .. }) {
            return;
        }
        self.state.seal_trace(&proc.name);
    }

    fn execute_process_inner(&mut self, pid: ProcId) {
        let fidx = self.design.process(pid).file_idx;
        self.state.numeric_std_warn = crate::eval::file_imports_pkg(self.design, fidx, "numeric_std");
        // Fast path: pre-resolved flat-op bytecode VM (uses coverage-instrumented bytecode only when --cov is on!).
        // Never switch an already-suspended wait-driven process from uninstrumented `plan.bytecode`
        // to differently-indexed `cov_bytecode`, because its saved `vm_pc` belongs to `plan.bytecode`!
        let use_cov_bc = self.cov_bytecode.is_some()
            && !matches!(
                self.design.process(pid).sensitivity,
                ElabSensitivity::WaitDriven
            );
        let prog = if use_cov_bc {
            self.cov_bytecode.as_deref().unwrap_or(&self.plan.bytecode)
        } else {
            &self.plan.bytecode
        };
        if !self.force_eval_only
            && let Some(ref compiled) = prog.procs[pid.0 as usize]
        {
            if compiled.needs_9state_fallback(self.design, &self.state) {
                crate::bytecode::sync_vm_locals_to_eval(compiled, &mut self.state, pid);
            } else {
                if !self.verify_vm
                    || self.state.rdw_chaos.is_some()
                    || matches!(self.design.process(pid).sensitivity, ElabSensitivity::WaitDriven)
                {
                    if run_compiled_proc(
                        prog,
                        compiled,
                        pid,
                        self.design,
                        &mut self.state,
                        &mut self.vm,
                        self.quiet,
                    ) {
                        return;
                    }
                } else {
                    // Zero-clone dual-execution validation: VHDL processes never mutate the live
                    // signal slab in-place (all writes append to packed_updates / delta_updates),
                    // so we run VM and EvalCtx against the same read-only pre-state and diff their
                    // appended update slices without cloning SimState!
                    self.state.sync_dirty_bytes(self.design);
                    let pre_upd_len = self.state.delta_updates.len();
                    let pre_packed_len = self.state.packed_updates.len();
                    let pre_out_len = self.state.output_lines.len();
                    let pre_errs = self.state.errors;
                    let pre_stopped = self.state.stopped;
                    let pre_stop_reason = self.state.stop_reason;
                    let pre_exit = self.state.exit_code;
                    let saved_vm_locals = if compiled.has_persistent_locals {
                        Some(self.state.procs[pid.0 as usize].vm_locals.clone())
                    } else {
                        None
                    };
                    if run_compiled_proc(
                        prog,
                        compiled,
                        pid,
                        self.design,
                        &mut self.state,
                        &mut self.vm,
                        self.quiet,
                    ) {
                        let vm_deltas: Vec<crate::state::DeltaUpdate> =
                            if self.state.delta_updates.len() > pre_upd_len {
                                self.state.delta_updates.split_off(pre_upd_len)
                            } else {
                                Vec::new()
                            };
                        let vm_out_len = self.state.output_lines.len();
                        let vm_errs = self.state.errors.saturating_sub(pre_errs);
                        let vm_stopped = self.state.stopped;
                        let vm_stop_reason = self.state.stop_reason;
                        let vm_exit = self.state.exit_code;

                        // Restore scalar control flags so EvalCtx sees the exact pre-state.
                        self.state.errors = pre_errs;
                        self.state.stopped = pre_stopped;
                        self.state.stop_reason = pre_stop_reason;
                        self.state.exit_code = pre_exit;

                        Self::execute_process_eval_only(
                            self.design,
                            pid,
                            &mut self.state,
                            true, // suppress duplicate report stdout on reference pass
                            None,
                        );
                        let eval_errs = self.state.errors.saturating_sub(pre_errs);
                        // Restore VM control flags & stdout length (keep EvalCtx's updated locals!).
                        self.state.errors = pre_errs + vm_errs;
                        self.state.stopped = vm_stopped;
                        self.state.stop_reason = vm_stop_reason;
                        self.state.exit_code = vm_exit;
                        self.state.output_lines.truncate(vm_out_len);
                        self.verify_vm_checks += 1;

                        let vm_packed_n = self.state.packed_updates.len() - pre_packed_len;
                        let vm_delta_n = vm_deltas.len();
                        let eval_delta_n = self.state.delta_updates.len() - pre_upd_len;

                        // Zero-allocation fast path for 0-write and single-write processes!
                        let fast_matched = if vm_errs != eval_errs {
                            false
                        } else if vm_packed_n == 0 && vm_delta_n == 0 && eval_delta_n == 0 {
                            true
                        } else if vm_packed_n == 1 && vm_delta_n == 0 && eval_delta_n == 1 {
                            let pu = self.state.packed_updates[pre_packed_len];
                            let eu = &self.state.delta_updates[pre_upd_len];
                            if pu.sig == eu.sig && eu.sub_offset == 0 && !eu.is_override {
                                let sinfo = self.design.signal(pu.sig);
                                let sb_len = sinfo.state_bytes;
                                if sb_len <= 64 && eu.bytes.len() == sb_len {
                                    let mut stack_buf = [0u8; 64];
                                    let kind = self.state.sig_packed_kind[pu.sig.0 as usize];
                                    encode_packed_to_bytes(
                                        kind,
                                        pu.val,
                                        pu.xmask,
                                        &mut stack_buf[..sb_len],
                                    );
                                    stack_buf[..sb_len] == *eu.bytes.as_slice()
                                } else {
                                    false
                                }
                            } else {
                                false
                            }
                        } else {
                            false
                        };

                        if !fast_matched {
                            // Full coalesced comparison for multi-write / partial-offset processes.
                            let mut vm_map: std::collections::BTreeMap<
                                (u32, usize, bool),
                                SmallBytes,
                            > = std::collections::BTreeMap::new();
                            for u in &self.state.packed_updates[pre_packed_len..] {
                                let sinfo = self.design.signal(u.sig);
                                let mut sb = SmallBytes::zeroed(sinfo.state_bytes.max(1));
                                let kind = self.state.sig_packed_kind[u.sig.0 as usize];
                                encode_packed_to_bytes(
                                    kind,
                                    u.val,
                                    u.xmask,
                                    &mut sb[..sinfo.state_bytes],
                                );
                                vm_map.insert((u.sig.0, 0, false), sb);
                            }
                            for u in &vm_deltas {
                                vm_map.insert(
                                    (u.sig.0, u.sub_offset, u.is_override),
                                    u.bytes.clone(),
                                );
                            }
                            let mut eval_map: std::collections::BTreeMap<
                                (u32, usize, bool),
                                SmallBytes,
                            > = std::collections::BTreeMap::new();
                            for u in &self.state.delta_updates[pre_upd_len..] {
                                eval_map.insert(
                                    (u.sig.0, u.sub_offset, u.is_override),
                                    u.bytes.clone(),
                                );
                            }
                            if vm_map != eval_map || vm_errs != eval_errs {
                                let pname = self.design.process(pid).name.clone();
                                let mut detail = String::new();
                                if vm_errs != eval_errs {
                                    detail.push_str(&format!(
                                        "errors vm={vm_errs} eval={eval_errs}; "
                                    ));
                                }
                                for (&k, vb) in &vm_map {
                                    match eval_map.get(&k) {
                                        Some(eb) if eb == vb => {}
                                        Some(eb) => {
                                            let sp = &self.design.signal(SigId(k.0)).path;
                                            detail.push_str(&format!(
                                                "{sp}@{} vm={:?} eval={:?}; ",
                                                k.1,
                                                vb.as_slice(),
                                                eb.as_slice()
                                            ));
                                        }
                                        None => {
                                            let sp = &self.design.signal(SigId(k.0)).path;
                                            detail.push_str(&format!(
                                                "{sp}@{} vm={:?} eval=<none>; ",
                                                k.1,
                                                vb.as_slice()
                                            ));
                                        }
                                    }
                                }
                                for (&k, eb) in &eval_map {
                                    if !vm_map.contains_key(&k) {
                                        let sp = &self.design.signal(SigId(k.0)).path;
                                        detail.push_str(&format!(
                                            "{sp}@{} vm=<none> eval={:?}; ",
                                            k.1,
                                            eb.as_slice()
                                        ));
                                    }
                                }
                                self.state.report_runtime_error(format!(
                                    "VERIFY_VM divergence in `{pname}`: {detail}"
                                ));
                                self.state.stopped = true;
                                self.state.exit_code = 1;
                            }
                        }
                        self.state.delta_updates.truncate(pre_upd_len);
                        self.state.delta_updates.extend(vm_deltas);
                        return;
                    }
                    // VM bailed out mid-process: roll back partial VM outputs before EvalCtx fallback.
                    self.state.delta_updates.truncate(pre_upd_len);
                    self.state.packed_updates.truncate(pre_packed_len);
                    self.state.output_lines.truncate(pre_out_len);
                    self.state.errors = pre_errs;
                    self.state.stopped = pre_stopped;
                    self.state.stop_reason = pre_stop_reason;
                    self.state.exit_code = pre_exit;
                    if let Some(prev_vm) = saved_vm_locals {
                        self.state.procs[pid.0 as usize].vm_locals = prev_vm;
                    }
                }
            }
        }
        self.state.sync_dirty_bytes(self.design);
        Self::execute_process_eval_only(
            self.design,
            pid,
            &mut self.state,
            self.quiet,
            self.cov_plan.as_deref(),
        );
    }

    fn execute_process_eval_only(
        design: &ElaboratedDesign,
        pid: ProcId,
        state: &mut SimState,
        quiet: bool,
        cov_plan: Option<&crate::coverage::CoveragePlan>,
    ) {
        let proc = design.process(pid);
        match &proc.kind {
            ElabProcKind::PortAssign {
                dst_sig,
                dst_sub,
                src_inst,
                src_file_idx,
                src_expr,
                formal_span,
            } => {
                let mut locals = HashMap::default();
                // IEEE 1076-2008 §6.5.7.1: formal output port conversion `conv_fn(child_port) => parent_sig`
                let val = if proc.name.ends_with("<=port_out")
                    && proc.inst != *src_inst
                    && let forkline_hir::Expr::IndexedOrCall { prefix, args } =
                        &design.hir_files[*src_file_idx].expr(*src_expr).kind
                    && args.len() == 1
                    && let Some(arg_e) = args[0].actual
                    && match design.hir_files[*src_file_idx].expr(*prefix).kind {
                        forkline_hir::Expr::Name(psym) => {
                            design.resolve_signal(*src_inst, psym).is_none()
                        }
                        _ => false,
                    }
                {
                    let mut child_ctx = EvalCtx {
                        design,
                        state,
                        proc_id: pid,
                        inst_id: *src_inst,
                        file_idx: *src_file_idx,
                        quiet,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan: None,
                    };
                    let arg_val = child_ctx.eval_expr(arg_e, &mut locals);
                    if state.stopped {
                        return;
                    }
                    let mut parent_ctx = EvalCtx {
                        design,
                        state,
                        proc_id: pid,
                        inst_id: proc.inst,
                        file_idx: *src_file_idx,
                        quiet,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan: None,
                    };
                    if let forkline_hir::Expr::Name(fn_sym) =
                        design.hir_files[*src_file_idx].expr(*prefix).kind
                    {
                        parent_ctx.eval_unary_port_conv(fn_sym, arg_val, &mut locals)
                    } else {
                        arg_val
                    }
                } else {
                    let mut ctx = EvalCtx {
                        design,
                        state,
                        proc_id: pid,
                        inst_id: *src_inst,
                        file_idx: *src_file_idx,
                        quiet,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan: None,
                    };
                    ctx.eval_expr(*src_expr, &mut locals)
                };
                if state.stopped {
                    return;
                }
                let dst_info = design.signal(*dst_sig);
                let assign = if state.provenance.is_some() {
                    design
                        .assign_sites
                        .iter()
                        .find(|s| s.proc == pid && s.target_sig == *dst_sig)
                        .map(|s| s.id.0)
                        .unwrap_or(NO_ASSIGN)
                } else {
                    NO_ASSIGN
                };
                if let Some((sub_off, fl)) = dst_sub {
                    let mut tmp_sig = dst_info.clone();
                    tmp_sig.layout = fl.clone();
                    tmp_sig.state_bytes = fl.byte_size().max(1);
                    tmp_sig.scalar_range = None;
                    crate::eval::check_simval_for_sig(state, &tmp_sig, &val);
                    if state.stopped {
                        port_assoc_len_error_cold(state, design, &proc.name, *src_file_idx, *src_inst, *src_expr, *formal_span);
                        return;
                    }
                    let bytes = encode_signal_with_interner(&tmp_sig, &val, &design.interner);
                    state.push_delta_at_drv(
                        *dst_sig,
                        *sub_off,
                        bytes,
                        false,
                        assign,
                        WriteKind::Normal,
                        pid.0,
                    );
                } else {
                    crate::eval::check_simval_for_sig(state, dst_info, &val);
                    if state.stopped {
                        port_assoc_len_error_cold(state, design, &proc.name, *src_file_idx, *src_inst, *src_expr, *formal_span);
                        return;
                    }
                    let bytes = encode_signal_with_interner(dst_info, &val, &design.interner);
                    state.push_delta_drv(
                        *dst_sig,
                        bytes,
                        false,
                        assign,
                        WriteKind::Normal,
                        pid.0,
                    );
                }
            }
            ElabProcKind::ConcSigAssign { target, waveforms } => {
                let mut locals = HashMap::default();
                let mut ctx = EvalCtx {
                    design,
                    state,
                    proc_id: pid,
                    inst_id: proc.inst,
                    file_idx: proc.file_idx,
                    quiet,
                    active_prot_type: None,
                    nested_decls: Vec::new(),
                    cov_plan: None,
                };
                ctx.apply_sig_assign(*target, waveforms, proc.span, &mut locals);
                if ctx.state.stopped && ctx.state.len_err_field.is_some() {
                    ctx.attach_sig_len_err_span(waveforms);
                }
            }
            ElabProcKind::ConcSelectedAssign {
                selector,
                target,
                alts,
            } => {
                let mut locals = HashMap::default();
                let mut ctx = EvalCtx {
                    design,
                    state,
                    proc_id: pid,
                    inst_id: proc.inst,
                    file_idx: proc.file_idx,
                    quiet,
                    active_prot_type: None,
                    nested_decls: Vec::new(),
                    cov_plan: None,
                };
                let sv = ctx.eval_expr(*selector, &mut locals);
                if ctx.state.stopped {
                    return;
                }
                for a in alts {
                    if ctx.choices_match(&sv, &a.choices, &mut locals) {
                        if ctx.state.stopped {
                            return;
                        }
                        if let Some(ve) = a.value
                            && let Some(sid) = ctx.expr_to_sig(proc.file_idx, *target) {
                                let v = ctx.eval_expr(ve, &mut locals);
                                if ctx.state.stopped {
                                    return;
                                }
                                let dst_info = design.signal(sid);
                                crate::eval::check_simval_for_sig(ctx.state, dst_info, &v);
                                if ctx.state.stopped {
                                    return;
                                }
                                let bytes = encode_signal(dst_info, &v);
                                let assign = if state.provenance.is_some() {
                                    design
                                        .assign_sites
                                        .iter()
                                        .find(|s| s.proc == pid && s.target_sig == sid)
                                        .map(|s| s.id.0)
                                        .unwrap_or(NO_ASSIGN)
                                } else {
                                    NO_ASSIGN
                                };
                                state.push_delta_drv(
                                    sid,
                                    bytes,
                                    false,
                                    assign,
                                    WriteKind::Normal,
                                    pid.0,
                                );
                            }
                        break;
                    }
                }
            }
            ElabProcKind::Sequential { body, .. } => match proc.sensitivity {
                ElabSensitivity::WaitDriven => {
                    let mut ctx = EvalCtx {
                        design,
                        state,
                        proc_id: pid,
                        inst_id: proc.inst,
                        file_idx: proc.file_idx,
                        quiet,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan,
                    };
                    let _ = ctx.resume_wait_process(body);
                }
                ElabSensitivity::Signals(_) | ElabSensitivity::All => {
                    let mut locals = std::mem::take(&mut state.procs[pid.0 as usize].locals);
                    let mut ctx = EvalCtx {
                        design,
                        state,
                        proc_id: pid,
                        inst_id: proc.inst,
                        file_idx: proc.file_idx,
                        quiet,
                        active_prot_type: None,
                        nested_decls: Vec::new(),
                        cov_plan,
                    };
                    let outcome = ctx.exec_seq_blocking(body, &mut locals);
                    state.procs[pid.0 as usize].locals = locals;
                    let _ = outcome;
                }
            },
        }
    }
}

/// Signal resolved by a user function or declared `bus` / `register`: kernel cold path.
#[inline]
fn is_user_resolved_sig(sig: &forkline_elab::SignalInfo) -> bool {
    sig.needs_user_resolution() || sig.guarded_kind.is_some()
}

#[inline]

/// True when every recorded driver has been disconnected by a null transaction
/// (empty contribution). `UNDRIVEN_DRV_BYTE` is a sub-element hole, not a disconnect.
fn drivers_all_disconnected(drvs: &[(u32, SmallBytes)]) -> bool {
    !drvs.is_empty() && drvs.iter().all(|(_, b)| b.is_empty())
}

/// IEEE 1164 resolution of a `bus` with no connected drivers is `'Z` (not the last value).
#[cold]
#[inline(never)]
fn resolve_disconnected_logic_bus(width: usize) -> SmallBytes {
    SmallBytes::from_slice(&vec![Logic9::Z as u8; width])
}

fn is_resolvable_logic_sig(info: &forkline_elab::SignalInfo) -> bool {
    forkline_elab::layout_all_logic9(&info.layout)
}

fn resolve_target_root_sig(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    expr_id: forkline_hir::ExprId,
) -> Option<SigId> {
    let hir = &design.hir_files[file_idx];
    let mut cur = expr_id;
    for _ in 0..8 {
        match hir.expr(cur).kind {
            forkline_hir::Expr::Name(sym) => {
                return design
                    .resolve_signal(inst, sym)
                    .or_else(|| design.pkg_signals.get(&sym).copied());
            }
            forkline_hir::Expr::Selected { prefix, field } => {
                if let forkline_hir::Expr::Name(psym) = hir.expr(prefix).kind
                    && let Some(sid) = design.lookup_pkg_signal(inst, psym, field)
                {
                    return Some(sid);
                }
                cur = prefix;
            }
            forkline_hir::Expr::IndexedOrCall { prefix, .. }
            | forkline_hir::Expr::Slice { prefix, .. } => {
                cur = prefix;
            }
            _ => return None,
        }
    }
    None
}

fn collect_seq_driven_sigs(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    stmts: &[forkline_hir::SeqStmt],
    out: &mut Vec<(SigId, bool)>,
) {
    let hir = &design.hir_files[file_idx];
    for st in stmts {
        match st {
            forkline_hir::SeqStmt::SigAssign { target, .. } => {
                if let Some(sid) = resolve_target_root_sig(design, inst, file_idx, *target) {
                    let is_whole = matches!(hir.expr(*target).kind, forkline_hir::Expr::Name(_));
                    if let Some((_, existing)) = out.iter_mut().find(|(s, _)| *s == sid) {
                        *existing |= is_whole;
                    } else {
                        out.push((sid, is_whole));
                    }
                }
            }
            forkline_hir::SeqStmt::If {
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                collect_seq_driven_sigs(design, inst, file_idx, then_stmts, out);
                for (_, eb) in elsifs {
                    collect_seq_driven_sigs(design, inst, file_idx, eb, out);
                }
                if !else_stmts.is_empty() {
                    collect_seq_driven_sigs(design, inst, file_idx, else_stmts, out);
                }
            }
            forkline_hir::SeqStmt::Case { alts, .. } => {
                for (_, ab) in alts {
                    collect_seq_driven_sigs(design, inst, file_idx, ab, out);
                }
            }
            forkline_hir::SeqStmt::Loop { body, .. } => {
                collect_seq_driven_sigs(design, inst, file_idx, body, out);
            }
            _ => {}
        }
    }
}

/// Detect pure edge-triggered processes: sensitivity list `(clk)` with body
/// `if rising_edge(clk) then ... end if;` (no `elsif`/`else`).
fn pure_clock_edge_proc(
    design: &ElaboratedDesign,
    proc: &forkline_elab::ElabProcess,
    clk_sig: SigId,
) -> Option<bool> {
    let ElabProcKind::Sequential { body, .. } = &proc.kind else {
        return None;
    };
    if body.len() != 1 {
        return None;
    }
    let forkline_hir::SeqStmt::If {
        cond,
        elsifs,
        else_stmts,
        ..
    } = &body[0]
    else {
        return None;
    };
    if !elsifs.is_empty() || !else_stmts.is_empty() {
        return None;
    }
    let hir = &design.hir_files[proc.file_idx];
    let forkline_hir::Expr::IndexedOrCall { prefix, args } = &hir.expr(*cond).kind else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let forkline_hir::Expr::Name(fn_sym) = hir.expr(*prefix).kind else {
        return None;
    };
    let fname = design.interner.resolve(fn_sym);
    let rising = match fname {
        "rising_edge" => true,
        "falling_edge" => false,
        _ => return None,
    };
    let act = args[0].actual?;
    let forkline_hir::Expr::Name(arg_sym) = hir.expr(act).kind else {
        return None;
    };
    let sid = design.resolve_signal(proc.inst, arg_sym)?;
    if sid == clk_sig {
        Some(rising)
    } else {
        None
    }
}

fn layouts_byte_compatible(src: &ValueLayout, dst: &ValueLayout) -> bool {
    match (src, dst) {
        (ValueLayout::Logic9, ValueLayout::Logic9) => true,
        (
            ValueLayout::Array { elem: e1, .. },
            ValueLayout::Array { elem: e2, .. },
        ) => layouts_byte_compatible(e1, e2),
        (
            ValueLayout::Enum { variants: v1 },
            ValueLayout::Enum { variants: v2 },
        ) => v1.len() == v2.len(),
        (
            ValueLayout::Scalar { bytes: b1, .. },
            ValueLayout::Scalar { bytes: b2, .. },
        ) => b1 == b2,
        _ => false,
    }
}

#[allow(clippy::type_complexity)]
fn build_fanout(
    design: &ElaboratedDesign,
) -> (
    Vec<Vec<ProcId>>,
    Vec<Vec<ProcId>>,
    Vec<Vec<ProcId>>,
    Vec<Vec<PortLink>>,
    Vec<Vec<ProcId>>,
    Vec<ProcId>,
    Vec<bool>,
    Vec<bool>,
    HashMap<SigId, Vec<(u32, bool)>>,
    Vec<Vec<(u32, bool)>>,
) {
    let n_sigs = design.signals.len();
    // Phase 1: discover distinct driving processes per signal (tracking whether each process
    // drives the whole signal vs only sub-elements) so IEEE 1164 resolution handles both
    // tri-state buses and generate-loop per-element drivers cleanly.
    let mut sig_drivers: Vec<Vec<(u32, bool)>> = vec![Vec::new(); n_sigs];
    let mut add_drv = |sid: SigId, pid: ProcId, is_whole: bool| {
        let v = &mut sig_drivers[sid.0 as usize];
        if let Some((_, existing)) = v.iter_mut().find(|(p, _)| *p == pid.0) {
            *existing |= is_whole;
        } else {
            v.push((pid.0, is_whole));
        }
    };
    let mut tmp_sigs = Vec::new();
    for proc in &design.processes {
        match &proc.kind {
            ElabProcKind::PortAssign {
                dst_sig,
                dst_sub: None,
                ..
            } => {
                add_drv(*dst_sig, proc.id, true);
            }
            ElabProcKind::PortAssign {
                dst_sub: Some(_), ..
            } => {}
            ElabProcKind::ConcSigAssign { target, .. }
            | ElabProcKind::ConcSelectedAssign { target, .. } => {
                if let Some(sid) =
                    resolve_target_root_sig(design, proc.inst, proc.file_idx, *target)
                {
                    let is_whole = matches!(
                        design.hir_files[proc.file_idx].expr(*target).kind,
                        forkline_hir::Expr::Name(_)
                    );
                    add_drv(sid, proc.id, is_whole);
                }
            }
            ElabProcKind::Sequential { body, .. } => {
                tmp_sigs.clear();
                collect_seq_driven_sigs(design, proc.inst, proc.file_idx, body, &mut tmp_sigs);
                for &(sid, is_whole) in &tmp_sigs {
                    add_drv(sid, proc.id, is_whole);
                }
            }
        }
    }
    for site in &design.assign_sites {
        add_drv(site.target_sig, site.proc, false);
    }
    let mut is_multi_driver = vec![false; n_sigs];
    let mut multi_driver_procs: HashMap<SigId, Vec<(u32, bool)>> = HashMap::default();
    for (i, drvs) in sig_drivers.iter().enumerate() {
        // IEEE 1076 §14.7.3.2: a user resolution function is called even for a single
        // driver (driver1: `k <= C` resolves to B), and for any bus/register driver.
        let user = design.signals[i].needs_user_resolution();
        let guarded = design.signals[i].guarded_kind.is_some();
        if drvs.len() >= 2 || ((user || guarded) && !drvs.is_empty()) {
            is_multi_driver[i] = true;
            if is_resolvable_logic_sig(&design.signals[i]) || user || guarded {
                multi_driver_procs.insert(SigId(i as u32), drvs.clone());
            }
        }
    }

    let mut fanout = vec![Vec::new(); n_sigs];
    let mut rising_fanout = vec![Vec::new(); n_sigs];
    let mut falling_fanout = vec![Vec::new(); n_sigs];
    let mut port_links: Vec<Vec<PortLink>> = vec![Vec::new(); n_sigs];
    let mut port_assign_fanout: Vec<Vec<ProcId>> = vec![Vec::new(); n_sigs];
    let mut wait_procs = Vec::new();
    let mut collapsed = vec![false; design.processes.len()];
    for proc in &design.processes {
        // Collapse simple direct & sub-element signal-to-port assignments into zero-delta `port_links`,
        // EXCEPT when `dst_sig` is a multi-driver resolved signal (needs per-driver resolution).
        if let ElabProcKind::PortAssign {
            dst_sig,
            ref dst_sub,
            src_inst,
            src_file_idx,
            src_expr,
            ..
        } = proc.kind
            && !proc.delayed_port
            && !is_multi_driver[dst_sig.0 as usize]
            && let forkline_hir::Expr::Name(sym) =
                design.hir_files[src_file_idx].expr(src_expr).kind
            && let Some(src_sig) = design.resolve_signal(src_inst, sym)
        {
            let sinfo = design.signal(src_sig);
            let dinfo = design.signal(dst_sig);
            match dst_sub {
                None => {
                    let range_ok = match (sinfo.scalar_range, dinfo.scalar_range) {
                        (Some((slo, shi)), Some((dlo, dhi))) => slo >= dlo && shi <= dhi,
                        (_, None) => true,
                        (None, Some(_)) => false,
                    };
                    if sinfo.state_bytes == dinfo.state_bytes && range_ok {
                        let link = PortLink {
                            dst: dst_sig,
                            dst_off: 0,
                            len: dinfo.state_bytes,
                        };
                        if !port_links[src_sig.0 as usize].contains(&link) {
                            port_links[src_sig.0 as usize].push(link);
                        }
                        collapsed[proc.id.0 as usize] = true;
                        continue;
                    }
                }
                Some((sub_off, fl)) => {
                    let sub_len = fl.byte_size();
                    if sub_len > 0
                        && sinfo.state_bytes == sub_len
                        && sub_off + sub_len <= dinfo.state_bytes
                        && dinfo.scalar_range.is_none()
                        && layouts_byte_compatible(&sinfo.layout, fl)
                    {
                        let link = PortLink {
                            dst: dst_sig,
                            dst_off: *sub_off,
                            len: sub_len,
                        };
                        if !port_links[src_sig.0 as usize].contains(&link) {
                            port_links[src_sig.0 as usize].push(link);
                        }
                        collapsed[proc.id.0 as usize] = true;
                        continue;
                    }
                }
            }
        }

        // Non-collapsed PortAssigns run in the source's update phase, including
        // when the dest is multi-driver: IEEE 1076 §14.7.3 applies the conversion
        // as part of the driving/effective value update, not a later process write.
        if let ElabProcKind::PortAssign { .. } = proc.kind
            && !proc.delayed_port
            && let ElabSensitivity::Signals(ref sigs) = proc.sensitivity
        {
            for &s in sigs {
                if !port_assign_fanout[s.0 as usize].contains(&proc.id) {
                    port_assign_fanout[s.0 as usize].push(proc.id);
                }
            }
            continue;
        }

        match &proc.sensitivity {
            ElabSensitivity::Signals(sigs) => {
                if sigs.len() == 1 {
                    let clk = sigs[0];
                    if let Some(rising) = pure_clock_edge_proc(design, proc, clk) {
                        let dst = if rising {
                            &mut rising_fanout[clk.0 as usize]
                        } else {
                            &mut falling_fanout[clk.0 as usize]
                        };
                        if !dst.contains(&proc.id) {
                            dst.push(proc.id);
                        }
                        continue;
                    }
                }
                for &s in sigs {
                    if !fanout[s.0 as usize].contains(&proc.id) {
                        fanout[s.0 as usize].push(proc.id);
                    }
                }
                // VHDL-2008 external names in concurrent assignments are not
                // captured as identifier reads at elab (and the target instance
                // may not exist yet). Resolve them now that path_to_sig is complete.
                collect_conc_assign_extname_fanout(design, proc, &mut fanout);
            }
            ElabSensitivity::All => {
                // IEEE 1076-2008 §11.3: `process(all)` is sensitive ONLY to signals read by
                // the process (never purely-driven output signals).
                let mut read_sigs: Vec<SigId> = Vec::new();
                if let ElabProcKind::Sequential { decls, body } = &proc.kind {
                    collect_all_sens_decls(design, proc.inst, proc.file_idx, decls, &mut read_sigs);
                    collect_all_sens_stmts(design, proc.inst, proc.file_idx, body, &mut read_sigs);
                }
                if read_sigs.is_empty() {
                    // Conservative fallback, minus the signals this process only drives
                    // (an equivalent process with a constant selector must not wake on
                    // its own target).
                    let mut driven: Vec<(SigId, bool)> = Vec::new();
                    if let ElabProcKind::Sequential { body, .. } = &proc.kind {
                        collect_seq_driven_sigs(design, proc.inst, proc.file_idx, body, &mut driven);
                    }
                    let inst = design.instance(proc.inst);
                    read_sigs.extend(inst.signals.iter().copied().filter(|s| !driven.iter().any(|(d, _)| d == s)));
                }
                for s in read_sigs {
                    if !fanout[s.0 as usize].contains(&proc.id) {
                        fanout[s.0 as usize].push(proc.id);
                    }
                }
            }
            ElabSensitivity::WaitDriven => {
                wait_procs.push(proc.id);
            }
        }
    }
    (
        fanout,
        rising_fanout,
        falling_fanout,
        port_links,
        port_assign_fanout,
        wait_procs,
        collapsed,
        is_multi_driver,
        multi_driver_procs,
        sig_drivers,
    )
}

fn collect_conc_assign_extname_fanout(
    design: &ElaboratedDesign,
    proc: &forkline_elab::ElabProcess,
    fanout: &mut [Vec<ProcId>],
) {
    let mut reads = Vec::new();
    match &proc.kind {
        ElabProcKind::ConcSigAssign { waveforms, .. } => {
            for wf in waveforms {
                if let Some(v) = wf.value {
                    collect_all_sens_expr(design, proc.inst, proc.file_idx, v, &mut reads);
                }
                if let Some(c) = wf.cond {
                    collect_all_sens_expr(design, proc.inst, proc.file_idx, c, &mut reads);
                }
            }
        }
        ElabProcKind::ConcSelectedAssign { selector, alts, .. } => {
            collect_all_sens_expr(design, proc.inst, proc.file_idx, *selector, &mut reads);
            for a in alts {
                if let Some(v) = a.value {
                    collect_all_sens_expr(design, proc.inst, proc.file_idx, v, &mut reads);
                }
            }
        }
        _ => return,
    }
    for sid in reads {
        let slot = &mut fanout[sid.0 as usize];
        if !slot.contains(&proc.id) {
            slot.push(proc.id);
        }
    }
}

fn collect_all_sens_expr(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    expr_id: forkline_hir::ExprId,
    out: &mut Vec<SigId>,
) {
    use forkline_hir::{Expr, RangeHir};
    let hir = &design.hir_files[file_idx];
    match &hir.expr(expr_id).kind {
        Expr::Name(sym) => {
            if let Some(sid) = design.resolve_signal(inst, *sym)
                && !out.contains(&sid)
            {
                out.push(sid);
            }
        }
        Expr::Selected { prefix, .. } | Expr::Paren(prefix) | Expr::Qualified { expr: prefix, .. } => {
            collect_all_sens_expr(design, inst, file_idx, *prefix, out);
        }
        Expr::IndexedOrCall { prefix, args } => {
            collect_all_sens_expr(design, inst, file_idx, *prefix, out);
            for a in args {
                if let Some(act) = a.actual {
                    collect_all_sens_expr(design, inst, file_idx, act, out);
                }
            }
        }
        Expr::Slice { prefix, range } => {
            collect_all_sens_expr(design, inst, file_idx, *prefix, out);
            if let RangeHir::Bounds { lhs, rhs, .. } = range {
                collect_all_sens_expr(design, inst, file_idx, *lhs, out);
                collect_all_sens_expr(design, inst, file_idx, *rhs, out);
            }
        }
        Expr::Unary { rhs, .. } => collect_all_sens_expr(design, inst, file_idx, *rhs, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_all_sens_expr(design, inst, file_idx, *lhs, out);
            collect_all_sens_expr(design, inst, file_idx, *rhs, out);
        }
        Expr::Attr { prefix, attr, arg } => {
            collect_all_sens_expr(design, inst, file_idx, *prefix, out);
            if let Some(a) = arg {
                collect_all_sens_expr(design, inst, file_idx, *a, out);
            }
            let aname = design.interner.resolve(*attr);
            if let Some(kind) = ImplicitAttrKind::from_name(aname) {
                let mut prefs = Vec::new();
                collect_all_sens_expr(design, inst, file_idx, *prefix, &mut prefs);
                // If the prefix is itself an implicit signal, it was added above.
                for a in &design.implicit_attrs {
                    if a.kind == kind
                        && (prefs.contains(&a.prefix) || prefs.contains(&a.dst))
                        && !out.contains(&a.dst)
                    {
                        out.push(a.dst);
                    }
                }
            }
        }
        Expr::Aggregate(elems) => {
            for e in elems {
                collect_all_sens_expr(design, inst, file_idx, e.value, out);
            }
        }
        Expr::ExternalName { path, .. } => {
            if let Some(sid) = design.resolve_external_signal(inst, path)
                && !out.contains(&sid)
            {
                out.push(sid);
            }
        }
        _ => {}
    }
}

fn collect_all_sens_target_indices(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    expr_id: forkline_hir::ExprId,
    out: &mut Vec<SigId>,
) {
    use forkline_hir::{Expr, RangeHir};
    let hir = &design.hir_files[file_idx];
    match &hir.expr(expr_id).kind {
        Expr::Selected { prefix, .. } | Expr::Paren(prefix) => {
            collect_all_sens_target_indices(design, inst, file_idx, *prefix, out);
        }
        Expr::IndexedOrCall { prefix, args } => {
            collect_all_sens_target_indices(design, inst, file_idx, *prefix, out);
            for a in args {
                if let Some(act) = a.actual {
                    collect_all_sens_expr(design, inst, file_idx, act, out);
                }
            }
        }
        Expr::Slice { prefix, range } => {
            collect_all_sens_target_indices(design, inst, file_idx, *prefix, out);
            if let RangeHir::Bounds { lhs, rhs, .. } = range {
                collect_all_sens_expr(design, inst, file_idx, *lhs, out);
                collect_all_sens_expr(design, inst, file_idx, *rhs, out);
            }
        }
        _ => {}
    }
}

fn collect_all_sens_decls(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    decls: &[forkline_hir::Decl],
    out: &mut Vec<SigId>,
) {
    for d in decls {
        if let forkline_hir::Decl::Subprogram {
            decls: sd,
            body: Some(sb),
            ..
        } = d
        {
            collect_all_sens_decls(design, inst, file_idx, sd, out);
            collect_all_sens_stmts(design, inst, file_idx, sb, out);
        }
    }
}

fn collect_all_sens_stmts(
    design: &ElaboratedDesign,
    inst: forkline_elab::InstId,
    file_idx: usize,
    stmts: &[forkline_hir::SeqStmt],
    out: &mut Vec<SigId>,
) {
    use forkline_hir::SeqStmt;
    for st in stmts {
        match st {
            SeqStmt::SigAssign {
                target, waveforms, ..
            } => {
                collect_all_sens_target_indices(design, inst, file_idx, *target, out);
                for wf in waveforms {
                    if let Some(c) = wf.cond {
                        collect_all_sens_expr(design, inst, file_idx, c, out);
                    }
                    if let Some(v) = wf.value {
                        collect_all_sens_expr(design, inst, file_idx, v, out);
                    }
                }
            }
            SeqStmt::VarAssign {
                target,
                value,
                cond_else,
                ..
            } => {
                collect_all_sens_target_indices(design, inst, file_idx, *target, out);
                collect_all_sens_expr(design, inst, file_idx, *value, out);
                for (c, v) in cond_else {
                    collect_all_sens_expr(design, inst, file_idx, *c, out);
                    collect_all_sens_expr(design, inst, file_idx, *v, out);
                }
            }
            SeqStmt::Force { target, value, .. } => {
                collect_all_sens_target_indices(design, inst, file_idx, *target, out);
                collect_all_sens_expr(design, inst, file_idx, *value, out);
            }
            SeqStmt::If {
                cond,
                then_stmts,
                elsifs,
                else_stmts,
                ..
            } => {
                collect_all_sens_expr(design, inst, file_idx, *cond, out);
                collect_all_sens_stmts(design, inst, file_idx, then_stmts, out);
                for (ec, eb) in elsifs {
                    collect_all_sens_expr(design, inst, file_idx, *ec, out);
                    collect_all_sens_stmts(design, inst, file_idx, eb, out);
                }
                collect_all_sens_stmts(design, inst, file_idx, else_stmts, out);
            }
            SeqStmt::Case { selector, alts, .. } => {
                collect_all_sens_expr(design, inst, file_idx, *selector, out);
                for (_, ab) in alts {
                    collect_all_sens_stmts(design, inst, file_idx, ab, out);
                }
            }
            SeqStmt::Loop { kind, body, .. } => {
                match kind {
                    forkline_hir::LoopKind::While(c) => {
                        collect_all_sens_expr(design, inst, file_idx, *c, out);
                    }
                    forkline_hir::LoopKind::For { range, .. } => {
                        if let forkline_hir::RangeHir::Bounds { lhs, rhs, .. } = range {
                            collect_all_sens_expr(design, inst, file_idx, *lhs, out);
                            collect_all_sens_expr(design, inst, file_idx, *rhs, out);
                        }
                    }
                    forkline_hir::LoopKind::Infinite => {}
                }
                collect_all_sens_stmts(design, inst, file_idx, body, out);
            }
            SeqStmt::Assert { cond, report, .. } => {
                collect_all_sens_expr(design, inst, file_idx, *cond, out);
                if let Some(r) = report {
                    collect_all_sens_expr(design, inst, file_idx, *r, out);
                }
            }
            SeqStmt::Report { msg, .. } => {
                collect_all_sens_expr(design, inst, file_idx, *msg, out);
            }
            SeqStmt::Call { expr, .. } => {
                collect_all_sens_expr(design, inst, file_idx, *expr, out);
            }
            SeqStmt::Return { expr: Some(e), .. } => {
                collect_all_sens_expr(design, inst, file_idx, *e, out);
            }
            SeqStmt::Next { when: Some(w), .. } | SeqStmt::Exit { when: Some(w), .. } => {
                collect_all_sens_expr(design, inst, file_idx, *w, out);
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_base::SourceDb;
    use forkline_elab::{ElabOptions, elaborate};
    use forkline_sema::SemaWorkspace;

    fn elab_src(src: &str, top: &str) -> (forkline_elab::ElaboratedDesign, SourceDb) {
        let mut db = SourceDb::new();
        let fid = db.add_file("test.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab");
        (design, db)
    }

    #[test]
    fn provenance_records_clocked_assign_with_site() {
        let src = "\
library ieee;
use ieee.std_logic_1164.all;

entity dut is
  port (
    i_clk : in std_logic;
    i_d   : in std_logic
  );
end entity dut;

architecture rtl of dut is
  signal r_q : std_logic;
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_q <= i_d;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity tb is
end entity tb;

architecture sim of tb is
  signal clk : std_logic := '0';
  signal d   : std_logic := '0';
begin
  clk <= not clk after 10 ns;
  d <= '1';
  u_dut : entity work.dut port map (i_clk => clk, i_d => d);
end architecture sim;
";
        let assign_line = src
            .lines()
            .position(|l| l.contains("r_q <= i_d"))
            .expect("assignment present") as u32
            + 1;

        let (design, db) = elab_src(src, "tb");
        let sid = *design
            .path_to_sig
            .get(".tb.u_dut.r_q")
            .expect("r_q path");

        let mut sim = Simulator::new(&design);
        sim.enable_provenance();
        sim.set_quiet(true);
        sim.run_until(20_000_000);

        let prov = sim.state.provenance.as_ref().expect("provenance allocated");
        let last = prov.last(sid);
        assert_ne!(last.assign, NO_ASSIGN);
        let site = design
            .assign_site(AssignId(last.assign))
            .expect("assign site");
        assert_eq!(site.target_sig, sid);
        let (_path, lc) = db.location(site.span).expect("span location");
        assert_eq!(lc.line, assign_line);

        let mut off = Simulator::new(&design);
        off.set_quiet(true);
        off.run_until(20_000_000);
        assert!(off.state.provenance.is_none());
    }
}

/// A one-argument function or type mark in a port map (`f(q) => p` / `p => f(q)`),
/// as opposed to a general expression actual (which may have several arguments).
fn is_unary_port_conv(
    design: &ElaboratedDesign,
    file_idx: usize,
    inst: InstId,
    expr: forkline_hir::ExprId,
) -> bool {
    let hir = &design.hir_files[file_idx];
    let forkline_hir::Expr::IndexedOrCall { prefix, args } = &hir.expr(expr).kind else {
        return false;
    };
    if args.len() != 1 {
        return false;
    }
    match hir.expr(*prefix).kind {
        forkline_hir::Expr::Name(psym) => design.resolve_signal(inst, psym).is_none(),
        _ => false,
    }
}

/// Length error in a port-map conversion function or type conversion: NVC words it
/// `(init): value length A does not match target length B` and points at the conversion.
#[cold]
#[inline(never)]
fn port_conv_len_error_cold(state: &mut crate::state::SimState, conv_span: forkline_base::Span) {
    let Some(last) = state.output_lines.last_mut() else { return };
    let rest = last
        .strip_prefix("** Error: (init): value length ")
        .or_else(|| last.strip_prefix("** Error: value length "));
    let Some(rest) = rest else { return };
    let Some((a, tail)) = rest.split_once(" does not match ") else { return };
    let Some((_, b_tail)) = tail.split_once(" length ") else { return };
    let Some((b, at)) = b_tail.split_once(' ') else { return };
    *last = format!("** Error: (init): value length {a} does not match target length {b} {at}");
    state.attach_span_to_last_error(conv_span);
}

/// A length error while driving an `in` port from a general expression actual
/// (`p => inertial f(x)`): NVC words it `actual length A does not match formal length B`
/// and points at the formal. Conversion-function actuals use [`port_conv_len_error_cold`].
#[cold]
#[inline(never)]
fn port_in_len_error_cold(state: &mut crate::state::SimState, proc_name: &str, formal_span: forkline_base::Span) {
    if !proc_name.ends_with("<=port_in") {
        return;
    }
    let Some(last) = state.output_lines.last_mut() else { return };
    // NVC reports a general expression actual at 0ms+0, not as an `(init)` error.
    let Some(rest) = last
        .strip_prefix("** Error: value length ")
        .or_else(|| last.strip_prefix("** Error: (init): value length "))
    else {
        return;
    };
    let Some((a, tail)) = rest.split_once(" does not match ") else { return };
    let Some((_, b_tail)) = tail.split_once(" length ") else { return };
    let Some((b, at)) = b_tail.split_once(' ') else { return };
    *last = format!("** Error: actual length {a} does not match formal length {b} {at}");
    state.attach_span_to_last_error(formal_span);
}

/// Pick conversion vs general-expression wording after a port-association length error.
#[cold]
#[inline(never)]
fn port_assoc_len_error_cold(
    state: &mut crate::state::SimState,
    design: &ElaboratedDesign,
    proc_name: &str,
    src_file_idx: usize,
    src_inst: InstId,
    src_expr: forkline_hir::ExprId,
    formal_span: forkline_base::Span,
) {
    if is_unary_port_conv(design, src_file_idx, src_inst, src_expr) {
        let span = design.hir_files[src_file_idx].expr(src_expr).span;
        port_conv_len_error_cold(state, span);
    } else {
        port_in_len_error_cold(state, proc_name, formal_span);
    }
}
