//! Native Copy-on-Write Power-Up Chaos & X-Propagation Engine (`forkline chaos`).
//!
//! Replaces multi-process VHPI scenario/FST loops with sub-millisecond in-memory CoW branching:
//! 1. Runs a baseline simulation up to `at_fs` (typically just after reset release, or `0` for power-up).
//! 2. Scans the flat `SimState` snapshot directly to find every unreset (`U`/`X`) register and
//!    uninitialized RAM array inside `scope`.
//! 3. Forks paired CoW snapshots (`0x55` vs `0xAA`, or `0x00` vs `0xFF` for `--xprop`, plus optional
//!    deterministic random seed pairs) and optionally enables same-clock BRAM Read-During-Write (`--rdw`)
//!    perturbation on variant B.
//! 4. Steps paired runs in lockstep up to `stop_fs`, comparing observed outputs with automatic
//!    valid/handshake qualification (`tvalid`, `rd_empty`, `tx_en`, `valid`, plus `--qual` overrides).
//! 5. Runs CoW single-target isolation to pinpoint the exact unreset register(s) responsible for
//!    each output divergence.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::sync::Arc;
use std::time::Instant;

use forkline_base::Json;
use forkline_elab::{ElaboratedDesign, SigId, ValueLayout};
use forkline_hir::PortMode;

use crate::kernel::{SimPlan, Simulator};
use crate::state::{RdwChaosState, SimState};
use crate::value::{Logic9, decode_signal};

/// Explicit data-net qualifier override: `(data_pattern, qual_path, active_high)`.
#[derive(Clone, Debug)]
pub struct QualifierSpec {
    pub data_pattern: String,
    pub qual_path: String,
    pub active_high: bool,
}

/// Configuration for [`run_chaos_campaign`].
#[derive(Clone, Debug)]
pub struct ChaosConfig {
    /// Optional hierarchical scope filter for target discovery (default: all non-TB DUT instances).
    pub scope: Option<String>,
    /// Snapshot timestamp in femtoseconds (e.g., right after reset release; 0 = power-up).
    pub at_fs: u64,
    /// Stop timestamp in femtoseconds for lockstep comparison.
    pub stop_fs: u64,
    /// Seed pairs `(seed_a, seed_b)` to poke into unreset targets (default: `[(0x55, 0xAA)]`).
    pub seed_pairs: Vec<(u8, u8)>,
    /// Enable same-clock BRAM read-during-write (`--rdw`) collision corruption on variant B.
    pub rdw: bool,
    /// Run single-target CoW culprit isolation on any divergent output (default: true).
    pub isolate: bool,
    /// Explicit observed net paths/substrings (empty = auto-select DUT `out` ports + TB nets).
    pub observe: Vec<String>,
    /// Explicit data-to-qualifier overrides (`DATA=QUAL[:0|1]`).
    pub qualifiers: Vec<QualifierSpec>,
    /// Disable automatic handshake qualifier heuristics (compare all observed nets unconditionally).
    pub no_auto_qual: bool,
}

impl Default for ChaosConfig {
    fn default() -> Self {
        Self {
            scope: None,
            at_fs: 0,
            stop_fs: 1_000_000_000, // 1 us
            seed_pairs: vec![(0x55, 0xAA)],
            rdw: false,
            isolate: true,
            observe: Vec::new(),
            qualifiers: Vec::new(),
            no_auto_qual: false,
        }
    }
}

impl ChaosConfig {
    /// Append `n` deterministic pseudo-random seed pairs (distinct low bytes).
    pub fn add_random_seed_pairs(&mut self, n: usize) {
        let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
        for _ in 0..n {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let a = (x & 0xFF) as u8;
            let b = ((x >> 8) & 0xFF) as u8;
            let b = if a == b { b ^ 0xFF } else { b };
            self.seed_pairs.push((a, b));
        }
    }
}

/// One discovered unreset register or uninitialized RAM target at `at_fs`.
#[derive(Clone, Debug)]
pub struct ChaosTarget {
    pub sig: SigId,
    pub path: String,
    pub kind: &'static str, // "reg" | "ram"
    pub width_bits: usize,
    pub ux_bytes: usize,
}

/// One output divergence detected between a paired chaos seed run.
#[derive(Clone, Debug)]
pub struct ChaosDivergence {
    pub path: String,
    pub pair_label: String,
    pub first_time_fs: u64,
    pub val_a: String,
    pub val_b: String,
    pub qualifier: Option<String>,
    pub culprits: Vec<String>,
}

/// Complete result of a `forkline chaos` / `xprop` campaign.
#[derive(Clone, Debug)]
pub struct ChaosReport {
    pub top: String,
    pub ok: bool,
    pub at_fs: u64,
    pub stop_fs: u64,
    pub targets: Vec<ChaosTarget>,
    pub observed_count: usize,
    pub seed_pairs: Vec<(u8, u8)>,
    pub rdw_enabled: bool,
    pub rdw_collisions: u64,
    pub status_diverged: bool,
    pub errors_a: usize,
    pub errors_b: usize,
    pub divergences: Vec<ChaosDivergence>,
    pub wall_ms: u64,
}

impl ChaosReport {
    pub fn to_json(&self) -> Json {
        let targets_json = self
            .targets
            .iter()
            .map(|t| {
                Json::obj(vec![
                    ("path", Json::from(t.path.as_str())),
                    ("kind", Json::from(t.kind)),
                    ("width", Json::from(t.width_bits)),
                    ("ux_bytes", Json::from(t.ux_bytes)),
                ])
            })
            .collect();
        let pairs_json = self
            .seed_pairs
            .iter()
            .map(|(a, b)| {
                Json::obj(vec![
                    ("a", Json::from(format!("0x{a:02X}"))),
                    ("b", Json::from(format!("0x{b:02X}"))),
                ])
            })
            .collect();
        let divs_json = self
            .divergences
            .iter()
            .map(|d| {
                Json::obj(vec![
                    ("path", Json::from(d.path.as_str())),
                    ("pair", Json::from(d.pair_label.as_str())),
                    ("first_time_fs", Json::UInt(d.first_time_fs)),
                    ("first_time_ns", Json::UInt(d.first_time_fs / 1_000_000)),
                    ("val_a", Json::from(d.val_a.as_str())),
                    ("val_b", Json::from(d.val_b.as_str())),
                    (
                        "qualifier",
                        match &d.qualifier {
                            Some(q) => Json::from(q.as_str()),
                            None => Json::Null,
                        },
                    ),
                    (
                        "culprits",
                        Json::Array(d.culprits.iter().map(|c| Json::from(c.as_str())).collect()),
                    ),
                ])
            })
            .collect();

        Json::obj(vec![
            ("ok", Json::Bool(self.ok)),
            ("top", Json::from(self.top.as_str())),
            ("at_fs", Json::UInt(self.at_fs)),
            ("stop_fs", Json::UInt(self.stop_fs)),
            ("targets_count", Json::from(self.targets.len())),
            ("observed_count", Json::from(self.observed_count)),
            ("seed_pairs", Json::Array(pairs_json)),
            ("rdw_enabled", Json::Bool(self.rdw_enabled)),
            ("rdw_collisions", Json::UInt(self.rdw_collisions)),
            ("status_diverged", Json::Bool(self.status_diverged)),
            ("divergences_count", Json::from(self.divergences.len())),
            ("divergences", Json::Array(divs_json)),
            ("targets", Json::Array(targets_json)),
            ("wall_ms", Json::UInt(self.wall_ms)),
        ])
    }

    pub fn format_human(&self) -> String {
        let mut s = String::new();
        let status = if self.ok { "PASS" } else { "FAIL" };
        let _ = writeln!(
            s,
            "forkline chaos `{}` [{}]: {} unreset targets, {} observed nets, {} seed pair(s), rdw={} (collisions={}), {} divergence(s) ({} ms)",
            self.top,
            status,
            self.targets.len(),
            self.observed_count,
            self.seed_pairs.len(),
            self.rdw_enabled,
            self.rdw_collisions,
            self.divergences.len(),
            self.wall_ms
        );
        if self.status_diverged {
            let _ = writeln!(
                s,
                "  [FAIL] testbench pass/fail status diverged (errors_a={}, errors_b={})",
                self.errors_a, self.errors_b
            );
        }
        for d in &self.divergences {
            let qual_str = d
                .qualifier
                .as_deref()
                .map(|q| format!(" [qual={q}]"))
                .unwrap_or_default();
            let culprit_str = if d.culprits.is_empty() {
                String::new()
            } else {
                format!(" -> culprits: {}", d.culprits.join(", "))
            };
            let _ = writeln!(
                s,
                "  [DIVERGE] {} @ {}ns ({}{}): A={} vs B={}{}",
                d.path,
                d.first_time_fs / 1_000_000,
                d.pair_label,
                qual_str,
                d.val_a,
                d.val_b,
                culprit_str
            );
        }
        s
    }
}

#[derive(Clone, Debug)]
struct ObservedNet {
    sig: SigId,
    path: String,
    qualifier: Option<(SigId, String, bool)>,
}

/// Run a complete paired power-up chaos / x-prop / BRAM-RDW campaign via CoW snapshots.
pub fn run_chaos_campaign(design: &ElaboratedDesign, cfg: &ChaosConfig) -> ChaosReport {
    let t0 = Instant::now();
    let plan = SimPlan::build(design);

    // 1. Baseline run up to `at_fs` to obtain clean CoW snapshot after reset release.
    let mut base_sim = Simulator::with_plan(design, Arc::clone(&plan));
    base_sim.set_quiet(true);
    if cfg.at_fs > 0 {
        base_sim.run_until(cfg.at_fs);
    }
    let base_state = base_sim.snapshot();

    // 2. Discover unreset (`U`/`X`) register & RAM targets inside scope.
    let targets = discover_targets(design, &base_state, cfg.scope.as_deref());

    // 3. Discover observed output nets and attach valid/handshake qualifiers.
    let observed = discover_observed(design, cfg);

    let pairs = if cfg.seed_pairs.is_empty() {
        vec![(0x55u8, 0xAAu8)]
    } else {
        cfg.seed_pairs.clone()
    };

    let mut divergences: Vec<ChaosDivergence> = Vec::new();
    let mut seen_div_paths: HashSet<String> = HashSet::new();
    let mut total_rdw_collisions = 0u64;
    let mut status_diverged = false;
    let mut last_errors_a = 0usize;
    let mut last_errors_b = 0usize;

    // 4. Paired lockstep execution across all seed pairs.
    for &(seed_a, seed_b) in &pairs {
        let mut state_a = base_state.clone();
        let mut state_b = base_state.clone();
        for t in &targets {
            poke_ux_bytes(design, &mut state_a, t.sig, seed_a);
            poke_ux_bytes(design, &mut state_b, t.sig, seed_b);
        }
        if cfg.rdw {
            state_b.rdw_chaos = Some(Box::new(RdwChaosState::new(seed_b)));
        }

        let mut sim_a = Simulator::from_snapshot_with_plan(design, Arc::clone(&plan), state_a);
        let mut sim_b = Simulator::from_snapshot_with_plan(design, Arc::clone(&plan), state_b);
        sim_a.set_quiet(true);
        sim_b.set_quiet(true);

        // Settle delta 0 after poking so combinational cones reflect the seeded registers.
        let _ = sim_a.settle_current_deltas();
        let _ = sim_b.settle_current_deltas();

        let pair_label = format!("0x{seed_a:02X}/0x{seed_b:02X}");
        let pair_divs = run_lockstep_pair(
            design,
            &mut sim_a,
            &mut sim_b,
            &observed,
            cfg.stop_fs,
            &pair_label,
        );

        if let Some(ref rdw) = sim_b.state.rdw_chaos {
            total_rdw_collisions += rdw.collisions;
        }
        if (sim_a.state.errors == 0) != (sim_b.state.errors == 0) {
            status_diverged = true;
            last_errors_a = sim_a.state.errors;
            last_errors_b = sim_b.state.errors;
        }

        for mut d in pair_divs {
            if seen_div_paths.insert(d.path.clone()) {
                // 5. CoW single-target culprit isolation.
                if cfg.isolate && !targets.is_empty() && targets.len() <= 256 {
                    d.culprits = isolate_culprits(
                        design,
                        &plan,
                        &base_state,
                        &targets,
                        &observed,
                        &d.path,
                        d.first_time_fs,
                        seed_a,
                        seed_b,
                    );
                }
                divergences.push(d);
            }
        }
    }

    let ok = divergences.is_empty() && !status_diverged;
    ChaosReport {
        top: design.top_name.clone(),
        ok,
        at_fs: cfg.at_fs,
        stop_fs: cfg.stop_fs,
        targets,
        observed_count: observed.len(),
        seed_pairs: pairs,
        rdw_enabled: cfg.rdw,
        rdw_collisions: total_rdw_collisions,
        status_diverged,
        errors_a: last_errors_a,
        errors_b: last_errors_b,
        divergences,
        wall_ms: t0.elapsed().as_millis() as u64,
    }
}

fn run_lockstep_pair(
    design: &ElaboratedDesign,
    sim_a: &mut Simulator<'_>,
    sim_b: &mut Simulator<'_>,
    observed: &[ObservedNet],
    stop_fs: u64,
    pair_label: &str,
) -> Vec<ChaosDivergence> {
    let mut found: BTreeMap<String, ChaosDivergence> = BTreeMap::new();

    // Check initial settled state right after poke (if stop_fs >= now_fs).
    compare_observed_at(design, sim_a, sim_b, observed, pair_label, &mut found);

    const MAX_SLOTS: usize = 200_000;
    for _ in 0..MAX_SLOTS {
        if sim_a.state.stopped && sim_b.state.stopped {
            break;
        }
        let next_a = sim_a
            .state
            .queue
            .peek()
            .map(|r| r.0.time_fs)
            .unwrap_or(u64::MAX);
        let next_b = sim_b
            .state
            .queue
            .peek()
            .map(|r| r.0.time_fs)
            .unwrap_or(u64::MAX);
        let next_t = next_a.min(next_b);
        if next_t > stop_fs || next_t == u64::MAX {
            break;
        }
        if !sim_a.state.stopped && sim_a.state.now_fs < next_t {
            let _ = sim_a.step_one_time_slot(next_t);
        }
        if !sim_b.state.stopped && sim_b.state.now_fs < next_t {
            let _ = sim_b.step_one_time_slot(next_t);
        }
        compare_observed_at(design, sim_a, sim_b, observed, pair_label, &mut found);
        if found.len() >= observed.len() {
            break;
        }
    }

    found.into_values().collect()
}

fn compare_observed_at(
    design: &ElaboratedDesign,
    sim_a: &Simulator<'_>,
    sim_b: &Simulator<'_>,
    observed: &[ObservedNet],
    pair_label: &str,
    found: &mut BTreeMap<String, ChaosDivergence>,
) {
    let now_fs = sim_a.state.now_fs.max(sim_b.state.now_fs);
    for obs in observed {
        if found.contains_key(&obs.path) {
            continue;
        }
        let mut qual_desc: Option<String> = None;
        if let Some((qsig, ref qpath, active_high)) = obs.qualifier {
            let qa = is_logic_active(sim_a.state.sig_bytes(design, qsig), active_high);
            let qb = is_logic_active(sim_b.state.sig_bytes(design, qsig), active_high);
            if !qa && !qb {
                continue; // Both inactive: data bus is don't-care right now!
            }
            if qa != qb {
                // Qualifier itself diverged! Report on the qualifier or this net.
                let va = decode_signal(design.signal(qsig), sim_a.state.sig_bytes(design, qsig))
                    .to_bit_string();
                let vb = decode_signal(design.signal(qsig), sim_b.state.sig_bytes(design, qsig))
                    .to_bit_string();
                found.entry(qpath.clone()).or_insert_with(|| ChaosDivergence {
                    path: qpath.clone(),
                    pair_label: pair_label.to_owned(),
                    first_time_fs: now_fs,
                    val_a: va,
                    val_b: vb,
                    qualifier: None,
                    culprits: Vec::new(),
                });
                continue;
            }
            qual_desc = Some(format!(
                "{}={}",
                qpath.rsplit('.').next().unwrap_or(qpath),
                if active_high { '1' } else { '0' }
            ));
        }

        let ba = sim_a.state.sig_bytes(design, obs.sig);
        let bb = sim_b.state.sig_bytes(design, obs.sig);
        if ba != bb {
            let info = design.signal(obs.sig);
            let va = decode_signal(info, ba).to_bit_string();
            let vb = decode_signal(info, bb).to_bit_string();
            found.insert(
                obs.path.clone(),
                ChaosDivergence {
                    path: obs.path.clone(),
                    pair_label: pair_label.to_owned(),
                    first_time_fs: now_fs,
                    val_a: va,
                    val_b: vb,
                    qualifier: qual_desc,
                    culprits: Vec::new(),
                },
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn isolate_culprits(
    design: &ElaboratedDesign,
    plan: &Arc<SimPlan>,
    base_state: &SimState,
    targets: &[ChaosTarget],
    observed: &[ObservedNet],
    target_obs_path: &str,
    diverge_fs: u64,
    seed_a: u8,
    seed_b: u8,
) -> Vec<String> {
    let Some(obs_net) = observed.iter().find(|o| o.path == target_obs_path) else {
        return Vec::new();
    };
    let check_fs = diverge_fs.saturating_add(1);

    // Reference: all targets seeded with `seed_a`.
    let mut ref_state = base_state.clone();
    for t in targets {
        poke_ux_bytes(design, &mut ref_state, t.sig, seed_a);
    }
    let mut ref_sim = Simulator::from_snapshot_with_plan(design, Arc::clone(plan), ref_state);
    ref_sim.set_quiet(true);
    let _ = ref_sim.settle_current_deltas();
    if diverge_fs > ref_sim.state.now_fs {
        ref_sim.run_until(diverge_fs);
    }
    let ref_bytes = ref_sim.state.sig_bytes(design, obs_net.sig).to_vec();

    let mut culprits = Vec::new();
    for cand in targets {
        let mut st = base_state.clone();
        for t in targets {
            let s = if t.sig == cand.sig { seed_b } else { seed_a };
            poke_ux_bytes(design, &mut st, t.sig, s);
        }
        let mut sim = Simulator::from_snapshot_with_plan(design, Arc::clone(plan), st);
        sim.set_quiet(true);
        let _ = sim.settle_current_deltas();
        if diverge_fs > sim.state.now_fs {
            sim.run_until(diverge_fs);
        }
        let cur = sim.state.sig_bytes(design, obs_net.sig);
        if cur != ref_bytes.as_slice() {
            culprits.push(cand.path.clone());
        } else if check_fs > diverge_fs {
            // Also check if divergence already occurred earlier during the run (no need if equal at diverge_fs).
        }
    }
    culprits
}

fn discover_targets(
    design: &ElaboratedDesign,
    state: &SimState,
    scope: Option<&str>,
) -> Vec<ChaosTarget> {
    let top_inst = &design.instances[design.top.0 as usize];
    let top_is_tb = !top_inst
        .ports
        .iter()
        .any(|p| matches!(p.mode, PortMode::In | PortMode::InOut));
    let scope_norm = scope.map(|s| s.trim().to_ascii_lowercase());

    // Identify combinational vs sequential signals: skip pure combinational wires, keep
    // clocked registers, RAMs, and never-assigned internal signals that are still U/X at `at_fs`.
    let mut seq_sigs: HashSet<String> = HashSet::new();
    let mut comb_sigs: HashSet<String> = HashSet::new();
    for d in &design.drivers {
        if d.kind == "var" {
            continue;
        }
        let p = d.target_path.to_ascii_lowercase();
        if d.seq {
            seq_sigs.insert(p);
        } else {
            comb_sigs.insert(p);
        }
    }

    let mut out = Vec::new();
    for sig in &design.signals {
        if sig.is_port {
            continue;
        }
        if top_is_tb && sig.inst == design.top {
            continue;
        }
        let path_low = sig.path.to_ascii_lowercase();
        if let Some(ref sc) = scope_norm
            && !path_low.starts_with(sc.as_str()) && !path_low.contains(sc.as_str()) {
                continue;
            }
        let is_ram = matches!(
            &sig.layout,
            ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Array { .. })
        );
        let is_logic_reg = matches!(&sig.layout, ValueLayout::Logic9)
            || matches!(&sig.layout, ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9));
        if !is_ram && !is_logic_reg {
            continue;
        }
        let is_pure_comb = comb_sigs.contains(&path_low) && !seq_sigs.contains(&path_low);
        if !is_ram && is_pure_comb {
            continue;
        }

        let bytes = state.sig_bytes(design, sig.id);
        let ux_bytes = bytes
            .iter()
            .filter(|&&b| b == Logic9::U as u8 || b == Logic9::X as u8)
            .count();
        if ux_bytes == 0 {
            continue;
        }

        out.push(ChaosTarget {
            sig: sig.id,
            path: sig.path.clone(),
            kind: if is_ram { "ram" } else { "reg" },
            width_bits: sig.width.unwrap_or(sig.state_bytes),
            ux_bytes,
        });
    }
    out
}

fn discover_observed(design: &ElaboratedDesign, cfg: &ChaosConfig) -> Vec<ObservedNet> {
    let top_inst = &design.instances[design.top.0 as usize];
    let top_is_tb = !top_inst
        .ports
        .iter()
        .any(|p| matches!(p.mode, PortMode::In | PortMode::InOut));

    let all_names: Vec<String> = design.signals.iter().map(|s| s.path.clone()).collect();
    let name_to_sig: HashMap<String, SigId> = design
        .signals
        .iter()
        .map(|s| (s.path.to_ascii_lowercase(), s.id))
        .collect();

    let mut chosen: Vec<(SigId, String)> = Vec::new();
    if !cfg.observe.is_empty() {
        for pat in &cfg.observe {
            let low = pat.trim().to_ascii_lowercase();
            for s in &design.signals {
                let sp = s.path.to_ascii_lowercase();
                if (sp == low || sp.ends_with(&format!(".{low}")) || sp.contains(&low))
                    && !chosen.iter().any(|(id, _)| *id == s.id)
                {
                    chosen.push((s.id, s.path.clone()));
                }
            }
        }
    } else {
        for s in &design.signals {
            let leaf = s.path.rsplit('.').next().unwrap_or("").to_ascii_lowercase();
            if is_clk_or_rst_leaf(&leaf) {
                continue;
            }
            let is_dut_out = s.is_port && matches!(s.port_mode, Some(PortMode::Out | PortMode::InOut));
            let is_tb_sig = top_is_tb && s.inst == design.top && !s.is_port;
            if is_dut_out || (top_is_tb && is_tb_sig && !leaf.starts_with("i_")) {
                // Skip 2D RAM arrays as observed outputs
                let is_ram = matches!(
                    &s.layout,
                    ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Array { .. })
                );
                if !is_ram {
                    chosen.push((s.id, s.path.clone()));
                }
            }
        }
    }

    chosen
        .into_iter()
        .map(|(sig, path)| {
            let qualifier = resolve_qualifier(&path, &all_names, &name_to_sig, cfg);
            ObservedNet {
                sig,
                path,
                qualifier,
            }
        })
        .collect()
}

fn resolve_qualifier(
    path: &str,
    all_names: &[String],
    name_to_sig: &HashMap<String, SigId>,
    cfg: &ChaosConfig,
) -> Option<(SigId, String, bool)> {
    let low = path.to_ascii_lowercase();
    // 1. Explicit `--qual` overrides take precedence.
    for q in &cfg.qualifiers {
        let pat = q.data_pattern.to_ascii_lowercase();
        if low == pat || low.ends_with(&format!(".{pat}")) || low.contains(&pat) {
            let ql = q.qual_path.to_ascii_lowercase();
            if let Some(&qsid) = name_to_sig.get(&ql).or_else(|| {
                name_to_sig
                    .iter()
                    .find(|(k, _)| k.ends_with(&format!(".{ql}")))
                    .map(|(_, id)| id)
            }) {
                let qname = all_names
                    .iter()
                    .find(|n| n.eq_ignore_ascii_case(&ql) || n.to_ascii_lowercase().ends_with(&format!(".{ql}")))
                    .cloned()
                    .unwrap_or_else(|| q.qual_path.clone());
                return Some((qsid, qname, q.active_high));
            }
        }
    }
    if cfg.no_auto_qual {
        return None;
    }

    // 2. Name-heuristic qualifier matching `probe chaos` conventions.
    let (parent, leaf) = path.rsplit_once('.')?;
    let leaf_low = leaf.to_ascii_lowercase();
    if leaf_low.starts_with("i_") || is_clk_or_rst_leaf(&leaf_low) {
        return None;
    }
    let key = strip_io_prefix(&leaf_low);
    let data_suffixes = ["tdata", "rd_data", "rdata", "wr_data", "payload", "txd", "rxd", "data", "sum", "pipe", "q"];
    if !data_suffixes.iter().any(|suf| key.ends_with(suf)) {
        return None;
    }

    let mut pos: Vec<String> = Vec::new();
    let mut neg: Vec<String> = Vec::new();
    if let Some(stem) = key.strip_suffix("tdata") {
        pos.extend([format!("{stem}tvalid"), format!("{stem}valid"), "tvalid".to_owned()]);
    } else if let Some(stem) = key.strip_suffix("rd_data").or_else(|| key.strip_suffix("rdata")) {
        pos.push(format!("{stem}rd_valid"));
        neg.extend([
            format!("{stem}rd_empty"),
            format!("{stem}empty"),
            "rd_empty".to_owned(),
            "empty".to_owned(),
        ]);
    } else if let Some(stem) = key.strip_suffix("txd") {
        pos.extend([format!("{stem}tx_en"), format!("{stem}txen"), "tx_en".to_owned()]);
    } else if key.ends_with("rxd") || key.ends_with("rxd_q") {
        let stem = key.trim_end_matches("_q").trim_end_matches("rxd");
        pos.extend([format!("{stem}rx_dv_q"), format!("{stem}crs_dv"), format!("{stem}dv"), "rx_dv".to_owned()]);
    } else {
        let stem = key
            .trim_end_matches("payload")
            .trim_end_matches("data")
            .trim_end_matches("sum")
            .trim_end_matches("pipe")
            .trim_end_matches('q');
        pos.extend([format!("{stem}valid"), format!("{stem}vld"), "valid".to_owned()]);
        neg.extend([format!("{stem}empty"), "empty".to_owned()]);
    }

    for cand in &pos {
        if let Some((sid, full)) = find_sibling(parent, all_names, name_to_sig, cand)
            && full != path {
                return Some((sid, full, true));
            }
    }
    for cand in &neg {
        if let Some((sid, full)) = find_sibling(parent, all_names, name_to_sig, cand)
            && full != path {
                return Some((sid, full, false));
            }
    }
    None
}

fn find_sibling(
    parent: &str,
    all_names: &[String],
    name_to_sig: &HashMap<String, SigId>,
    want: &str,
) -> Option<(SigId, String)> {
    let want_s = strip_io_prefix(want);
    for p in all_names {
        let Some((par, leaf)) = p.rsplit_once('.') else {
            continue;
        };
        if !par.eq_ignore_ascii_case(parent) {
            continue;
        }
        let ll = leaf.to_ascii_lowercase();
        if (ll == want || strip_io_prefix(&ll) == want_s)
            && let Some(&sid) = name_to_sig.get(&p.to_ascii_lowercase())
        {
            return Some((sid, p.clone()));
        }
    }
    None
}

fn strip_io_prefix(leaf: &str) -> &str {
    for pfx in ["i_", "o_", "r_", "w_", "s_"] {
        if let Some(rest) = leaf.strip_prefix(pfx) {
            return rest;
        }
    }
    leaf
}

fn is_clk_or_rst_leaf(leaf: &str) -> bool {
    leaf == "clk"
        || leaf == "i_clk"
        || leaf == "rst"
        || leaf == "i_rst"
        || leaf.ends_with("_clk")
        || leaf.ends_with("_rst")
        || leaf.ends_with("_rst_n")
}

fn is_logic_active(bytes: &[u8], active_high: bool) -> bool {
    let Some(&b) = bytes.first() else {
        return false;
    };
    if active_high {
        b == Logic9::One as u8 || b == Logic9::H as u8
    } else {
        b == Logic9::Zero as u8 || b == Logic9::L as u8
    }
}

/// Overwrite only `'U'` / `'X'` bytes of `sig` with the repeating bit pattern of `seed`.
/// For 1-bit signals, bit 0 of `seed` is used (so 0x55 -> '1', 0xAA -> '0').
fn poke_ux_bytes(design: &ElaboratedDesign, state: &mut SimState, sig: SigId, seed: u8) {
    let cur = state.sig_bytes(design, sig);
    let n = cur.len();
    if n == 0 {
        return;
    }
    let mut patched = cur.to_vec();
    let mut changed = false;
    for (i, b) in patched.iter_mut().enumerate() {
        if *b == Logic9::U as u8 || *b == Logic9::X as u8 {
            let bit_from_lsb = (n - 1 - i) & 7;
            *b = if ((seed >> bit_from_lsb) & 1) != 0 {
                Logic9::One as u8
            } else {
                Logic9::Zero as u8
            };
            changed = true;
        }
    }
    if changed {
        if patched.len() <= 256 {
            state.push_delta_assign(
                sig,
                crate::value::SmallBytes::from_slice(&patched),
                true,
                crate::provenance::NO_ASSIGN,
                crate::provenance::WriteKind::Deposit,
            );
        } else {
            state.write_init_bytes(design, sig, &patched);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_base::SourceDb;
    use forkline_elab::{ElabOptions, elaborate};
    use forkline_sema::SemaWorkspace;

    fn elab(src: &str, top: &str) -> ElaboratedDesign {
        let mut db = SourceDb::new();
        let fid = db.add_file("chaos_test.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab succeeds")
    }

    #[test]
    fn detects_unreset_register_bug_and_isolates_exact_culprit() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity dut_chaos is
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_go    : in  std_logic;
    o_valid : out std_logic;
    o_data  : out std_logic_vector(7 downto 0)
  );
end entity dut_chaos;

architecture rtl of dut_chaos is
  signal r_ok    : std_logic_vector(7 downto 0);
  signal r_bug   : std_logic_vector(7 downto 0); -- MISSING RESET!
  signal r_valid : std_logic := '0';
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_ok    <= x"00";
        r_valid <= '0';
      else
        r_ok    <= std_logic_vector(unsigned(r_ok) + 1);
        r_valid <= i_go;
      end if;
    end if;
  end process;
  o_valid <= r_valid;
  o_data  <= r_ok xor r_bug;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity tb_chaos is
end entity tb_chaos;

architecture sim of tb_chaos is
  signal clk     : std_logic := '0';
  signal rst     : std_logic := '1';
  signal go      : std_logic := '0';
  signal o_valid : std_logic;
  signal o_data  : std_logic_vector(7 downto 0);
begin
  clk <= not clk after 5 ns;
  u_dut : entity work.dut_chaos
    port map (
      i_clk   => clk,
      i_rst   => rst,
      i_go    => go,
      o_valid => o_valid,
      o_data  => o_data
    );
  process
  begin
    rst <= '1';
    wait for 20 ns;
    rst <= '0';
    wait for 10 ns;
    go <= '1';
    wait for 40 ns;
    wait;
  end process;
end architecture sim;
"#;
        let design = elab(src, "tb_chaos");
        let cfg = ChaosConfig {
            at_fs: 22_000_000,   // right after reset release at 20ns
            stop_fs: 80_000_000, // 80ns
            ..Default::default()
        };
        let rep = run_chaos_campaign(&design, &cfg);
        assert!(!rep.ok, "expected chaos divergence on unreset r_bug");
        assert!(
            rep.targets.iter().any(|t| t.path.ends_with(".r_bug")),
            "expected r_bug in targets: {:?}",
            rep.targets
        );
        let div = rep
            .divergences
            .iter()
            .find(|d| d.path.ends_with(".o_data"))
            .expect("expected divergence on o_data");
        assert!(
            div.culprits.iter().any(|c| c.ends_with(".r_bug")),
            "expected r_bug isolated as culprit, got {:?}",
            div.culprits
        );
    }

    #[test]
    fn valid_qualifier_suppresses_dont_care_unreset_datapath() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dut_qual is
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_we    : in  std_logic;
    i_din   : in  std_logic_vector(7 downto 0);
    o_valid : out std_logic;
    o_data  : out std_logic_vector(7 downto 0)
  );
end entity dut_qual;

architecture rtl of dut_qual is
  signal r_data  : std_logic_vector(7 downto 0); -- intentionally unreset; valid only after i_we
  signal r_valid : std_logic := '0';
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_valid <= '0';
      elsif i_we = '1' then
        r_data  <= i_din;
        r_valid <= '1';
      else
        r_valid <= '0';
      end if;
    end if;
  end process;
  o_valid <= r_valid;
  o_data  <= r_data;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity tb_qual is
end entity tb_qual;

architecture sim of tb_qual is
  signal clk     : std_logic := '0';
  signal rst     : std_logic := '1';
  signal we      : std_logic := '0';
  signal din     : std_logic_vector(7 downto 0) := x"A5";
  signal o_valid : std_logic;
  signal o_data  : std_logic_vector(7 downto 0);
begin
  clk <= not clk after 5 ns;
  u_dut : entity work.dut_qual
    port map (i_clk => clk, i_rst => rst, i_we => we, i_din => din, o_valid => o_valid, o_data => o_data);
  process
  begin
    rst <= '1';
    wait for 20 ns;
    rst <= '0';
    wait for 20 ns;
    we <= '1';
    wait for 10 ns;
    we <= '0';
    wait for 30 ns;
    wait;
  end process;
end architecture sim;
"#;
        let design = elab(src, "tb_qual");
        let cfg = ChaosConfig {
            at_fs: 22_000_000,
            stop_fs: 80_000_000,
            ..Default::default()
        };
        let rep = run_chaos_campaign(&design, &cfg);
        assert!(
            rep.ok,
            "valid-qualified datapath should have 0 divergences, got:\n{}",
            rep.format_human()
        );
    }

    #[test]
    fn detects_same_clock_bram_rdw_collision() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity dut_ram_rdw is
  port (
    i_clk   : in  std_logic;
    i_we    : in  std_logic;
    i_waddr : in  unsigned(2 downto 0);
    i_wdata : in  std_logic_vector(7 downto 0);
    i_raddr : in  unsigned(2 downto 0);
    o_rdata : out std_logic_vector(7 downto 0)
  );
end entity dut_ram_rdw;

architecture rtl of dut_ram_rdw is
  type t_mem is array (0 to 7) of std_logic_vector(7 downto 0);
  signal r_mem : t_mem := (others => x"00");
  signal r_q   : std_logic_vector(7 downto 0) := x"00";
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_we = '1' then
        r_mem(to_integer(i_waddr)) <= i_wdata;
      end if;
      r_q <= r_mem(to_integer(i_raddr));
    end if;
  end process;
  o_rdata <= r_q;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_ram_rdw is
end entity tb_ram_rdw;

architecture sim of tb_ram_rdw is
  signal clk   : std_logic := '0';
  signal we    : std_logic := '0';
  signal waddr : unsigned(2 downto 0) := (others => '0');
  signal wdata : std_logic_vector(7 downto 0) := x"3C";
  signal raddr : unsigned(2 downto 0) := (others => '0');
  signal rdata : std_logic_vector(7 downto 0);
begin
  clk <= not clk after 5 ns;
  u_dut : entity work.dut_ram_rdw
    port map (i_clk => clk, i_we => we, i_waddr => waddr, i_wdata => wdata, i_raddr => raddr, o_rdata => rdata);
  process
  begin
    wait for 12 ns;
    we <= '1';
    waddr <= "010";
    raddr <= "010"; -- same-clock read & write to index 2!
    wait for 10 ns;
    we <= '0';
    wait for 20 ns;
    wait;
  end process;
end architecture sim;
"#;
        let design = elab(src, "tb_ram_rdw");
        let cfg = ChaosConfig {
            at_fs: 0,
            stop_fs: 50_000_000,
            rdw: true,
            ..Default::default()
        };
        let rep = run_chaos_campaign(&design, &cfg);
        assert!(rep.rdw_collisions >= 1, "expected >=1 RDW collision");
        assert!(
            !rep.ok && rep.divergences.iter().any(|d| d.path.ends_with(".o_rdata") || d.path.ends_with(".rdata")),
            "expected RDW divergence on rdata, got:\n{}",
            rep.format_human()
        );
    }
}
