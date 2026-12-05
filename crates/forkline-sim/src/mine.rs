//! Native Cycle-Sampled Invariant Miner & Synthesizable VHDL-2008 Flight-Recorder Monitor Emitter.
//!
//! Learns likely RTL invariants (`onehot`, `onehot0`, `mutex`, `gray`, `range`, `implies`,
//! `implies_next`, `reqack`, `fsm`) directly in memory from a passing Forkline simulation,
//! optionally ranks them by CoW fault-injection kill power, and emits a synthesizable
//! pipelined VHDL-2008 flight-recorder monitor (`o_syndrome` + `o_trigger`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::sync::Arc;
use std::time::Instant;

use forkline_base::Json;
use forkline_elab::{ElaboratedDesign, SigId, ValueLayout};
use forkline_hir::PortMode;

use crate::kernel::{SimPlan, Simulator};
use crate::value::{Logic9, decode_signal};

/// Configuration for [`mine_invariants`].
#[derive(Clone, Debug)]
pub struct MineConfig {
    /// Scope filter for mined signals (default: all non-TB DUT instances).
    pub scope: Option<String>,
    /// Optional clock signal path/name (auto-detected if `None`).
    pub clock: Option<String>,
    /// Optional active-high reset signal path/name (auto-detected if `None`).
    pub reset: Option<String>,
    /// Ignore samples before this timestamp (femtoseconds).
    pub start_fs: u64,
    /// Stop timestamp (femtoseconds).
    pub stop_fs: u64,
    /// Maximum bounded latency (in clock cycles) for `reqack` discovery.
    pub max_reqack_cycles: usize,
    /// Rank mined invariants by CoW fault-injection kill power.
    pub rank_mutants: bool,
    /// Cap number of CoW single-bit mutants evaluated when `rank_mutants` is enabled.
    pub max_mutants: usize,
}

impl Default for MineConfig {
    fn default() -> Self {
        Self {
            scope: None,
            clock: None,
            reset: None,
            start_fs: 0,
            stop_fs: 10_000_000_000, // 10 us
            max_reqack_cycles: 16,
            rank_mutants: false,
            max_mutants: 48,
        }
    }
}

/// Kind of mined invariant (names match `probe_mine.py` schema).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum InvariantKind {
    OneHot,
    OneHot0,
    Mutex,
    Gray,
    ReqAck,
    Implies,
    ImpliesNext,
    Range,
    Fsm,
}

impl InvariantKind {
    pub fn as_str(self) -> &'static str {
        match self {
            InvariantKind::OneHot => "onehot",
            InvariantKind::OneHot0 => "onehot0",
            InvariantKind::Mutex => "mutex",
            InvariantKind::Gray => "gray",
            InvariantKind::ReqAck => "reqack",
            InvariantKind::Implies => "implies",
            InvariantKind::ImpliesNext => "implies_next",
            InvariantKind::Range => "range",
            InvariantKind::Fsm => "fsm",
        }
    }
}

/// One mined RTL invariant.
#[derive(Clone, Debug)]
pub struct MinedInvariant {
    pub id: String,
    pub kind: InvariantKind,
    pub paths: Vec<String>,
    pub widths: Vec<usize>,
    pub lo: Option<i64>,
    pub hi: Option<i64>,
    pub distinct: Option<usize>,
    pub transitions: Vec<String>,
    pub support: usize,
    pub confidence: &'static str, // "high" | "medium" | "low"
    pub text: String,
    pub kills: Vec<String>,
}

impl MinedInvariant {
    pub fn to_json(&self) -> Json {
        let mut pairs = vec![
            ("id", Json::from(self.id.as_str())),
            ("kind", Json::from(self.kind.as_str())),
            (
                "paths",
                Json::Array(self.paths.iter().map(|p| Json::from(p.as_str())).collect()),
            ),
            (
                "widths",
                Json::Array(self.widths.iter().map(|&w| Json::from(w)).collect()),
            ),
            ("support", Json::from(self.support)),
            ("confidence", Json::from(self.confidence)),
            ("text", Json::from(self.text.as_str())),
            (
                "kills",
                Json::Array(self.kills.iter().map(|k| Json::from(k.as_str())).collect()),
            ),
            ("n_kills", Json::from(self.kills.len())),
        ];
        if let Some(lo) = self.lo {
            pairs.push(("lo", Json::Int(lo)));
        }
        if let Some(hi) = self.hi {
            pairs.push(("hi", Json::Int(hi)));
        }
        if let Some(d) = self.distinct {
            pairs.push(("distinct", Json::from(d)));
        }
        if !self.transitions.is_empty() {
            pairs.push((
                "transitions",
                Json::Array(
                    self.transitions
                        .iter()
                        .map(|t| Json::from(t.as_str()))
                        .collect(),
                ),
            ));
        }
        Json::obj(pairs)
    }
}

/// Complete report from [`mine_invariants`].
#[derive(Clone, Debug)]
pub struct MineReport {
    pub top: String,
    pub clock_path: Option<String>,
    pub samples: usize,
    pub signals_observed: usize,
    pub mutants_tested: usize,
    pub invariants: Vec<MinedInvariant>,
    pub wall_ms: u64,
}

impl MineReport {
    pub fn to_json(&self) -> Json {
        Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("top", Json::from(self.top.as_str())),
            (
                "clock",
                match &self.clock_path {
                    Some(c) => Json::from(c.as_str()),
                    None => Json::Null,
                },
            ),
            ("samples", Json::from(self.samples)),
            ("signals_observed", Json::from(self.signals_observed)),
            ("mutants_tested", Json::from(self.mutants_tested)),
            ("invariants_count", Json::from(self.invariants.len())),
            (
                "invariants",
                Json::Array(self.invariants.iter().map(MinedInvariant::to_json).collect()),
            ),
            ("wall_ms", Json::UInt(self.wall_ms)),
        ])
    }

    pub fn format_human(&self) -> String {
        let mut s = String::new();
        let _ = writeln!(
            s,
            "forkline mine `{}`: {} cycles sampled, {} signals, {} invariants (mutants_tested={}, {} ms)",
            self.top,
            self.samples,
            self.signals_observed,
            self.invariants.len(),
            self.mutants_tested,
            self.wall_ms
        );
        for inv in &self.invariants {
            let kstr = if inv.kills.is_empty() {
                String::new()
            } else {
                format!(" [kills={}]", inv.kills.len())
            };
            let _ = writeln!(
                s,
                "  {} [{:<6}] {:<12} {} (support={}){}",
                inv.id,
                inv.confidence,
                inv.kind.as_str(),
                inv.text,
                inv.support,
                kstr
            );
        }
        s
    }
}

#[derive(Clone, Debug)]
struct SampledSig {
    sig: SigId,
    path: String,
    width: usize,
    is_bit: bool,
    is_vec: bool,
    is_enum: bool,
    enum_variants: Vec<String>,
}

/// Sample value at one clock tick.
#[derive(Copy, Clone, Debug)]
enum SampleVal {
    Unknown,
    Bit(bool),
    Bits(u64),
    Enum(u32),
}

/// Run cycle-sampled invariant mining over `design`.
pub fn mine_invariants(design: &ElaboratedDesign, cfg: &MineConfig) -> MineReport {
    let t0 = Instant::now();
    let plan = SimPlan::build(design);

    let clk_sig = resolve_clock_sig(design, cfg.clock.as_deref());
    let rst_sig = resolve_reset_sig(design, cfg.reset.as_deref());
    let sigs = collect_mined_signals(design, cfg.scope.as_deref(), clk_sig, rst_sig);

    let (trace, _mid_snapshot) = collect_cycle_trace(
        design,
        &plan,
        &sigs,
        clk_sig,
        rst_sig,
        cfg.start_fs,
        cfg.stop_fs,
        cfg.rank_mutants,
    );

    let mut invs = discover_invariants(&sigs, &trace, cfg.max_reqack_cycles);
    let mut mutants_tested = 0usize;

    if cfg.rank_mutants && !invs.is_empty() && trace.len() >= 2 {
        mutants_tested = rank_invariants_by_mutants(
            design,
            &plan,
            &sigs,
            &mut invs,
            clk_sig,
            rst_sig,
            cfg,
        );
    }

    // Sort: mutant kills desc -> confidence desc -> kind priority -> support desc -> paths
    invs.sort_by(|a, b| {
        b.kills
            .len()
            .cmp(&a.kills.len())
            .then_with(|| conf_rank(b.confidence).cmp(&conf_rank(a.confidence)))
            .then_with(|| a.kind.cmp(&b.kind))
            .then_with(|| b.support.cmp(&a.support))
            .then_with(|| a.paths.cmp(&b.paths))
    });

    for (idx, inv) in invs.iter_mut().enumerate() {
        inv.id = format!("inv_{:03}", idx + 1);
    }

    MineReport {
        top: design.top_name.clone(),
        clock_path: clk_sig.map(|id| design.signal(id).path.clone()),
        samples: trace.len(),
        signals_observed: sigs.len(),
        mutants_tested,
        invariants: invs,
        wall_ms: t0.elapsed().as_millis() as u64,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_cycle_trace(
    design: &ElaboratedDesign,
    plan: &Arc<SimPlan>,
    sigs: &[SampledSig],
    clk_sig: Option<SigId>,
    rst_sig: Option<SigId>,
    start_fs: u64,
    stop_fs: u64,
    capture_mid: bool,
) -> (Vec<Vec<SampleVal>>, Option<(u64, crate::state::SimState)>) {
    let mut sim = Simulator::with_plan(design, Arc::clone(plan));
    sim.set_quiet(true);
    let mut trace: Vec<Vec<SampleVal>> = Vec::new();
    let mut prev_clk = clk_sig
        .map(|id| logic_is_one(sim.state.sig_bytes(design, id)))
        .unwrap_or(false);
    let mut mid_snap = None;
    let mid_target = start_fs + (stop_fs.saturating_sub(start_fs)) / 3;

    const MAX_SLOTS: usize = 250_000;
    for _ in 0..MAX_SLOTS {
        if sim.state.stopped || sim.state.now_fs >= stop_fs {
            break;
        }
        let (t, _) = sim.step_one_time_slot(stop_fs);
        if capture_mid && mid_snap.is_none() && t >= mid_target {
            mid_snap = Some((t, sim.snapshot()));
        }
        let take_sample = if let Some(cid) = clk_sig {
            let cur_clk = logic_is_one(sim.state.sig_bytes(design, cid));
            let rising = !prev_clk && cur_clk;
            prev_clk = cur_clk;
            rising
        } else {
            true
        };
        if !take_sample || t < start_fs {
            continue;
        }
        if let Some(rid) = rst_sig
            && is_reset_active(design, &sim.state, rid) {
                continue;
            }
        let row: Vec<SampleVal> = sigs
            .iter()
            .map(|s| read_sample_val(design, &sim.state, s))
            .collect();
        trace.push(row);
        if t >= stop_fs {
            break;
        }
    }
    (trace, mid_snap)
}

fn discover_invariants(
    sigs: &[SampledSig],
    trace: &[Vec<SampleVal>],
    max_reqack_cycles: usize,
) -> Vec<MinedInvariant> {
    let mut out: Vec<MinedInvariant> = Vec::new();
    if trace.len() < 2 {
        return out;
    }
    let n_samples = trace.len();

    // 1. Per-signal invariants: onehot / onehot0 / gray / range / fsm
    let mut onehot_paths: HashSet<String> = HashSet::new();

    for (si, s) in sigs.iter().enumerate() {
        if s.is_vec && s.width >= 2 && s.width <= 64 {
            let mut all_known = true;
            let mut known_cnt = 0usize;
            let mut always_oh = true;
            let mut always_oh0 = true;
            let mut saw_one = false;
            let mut always_gray = true;
            let mut gray_transitions = 0usize;
            let mut prev_v: Option<u64> = None;
            let mut min_v = u64::MAX;
            let mut max_v = 0u64;
            let mut distinct: HashSet<u64> = HashSet::new();

            for row in trace {
                match row[si] {
                    SampleVal::Bits(val) => {
                        known_cnt += 1;
                        let pc = val.count_ones();
                        if pc != 1 {
                            always_oh = false;
                        }
                        if pc > 1 {
                            always_oh0 = false;
                        }
                        if pc == 1 {
                            saw_one = true;
                        }
                        if let Some(pv) = prev_v
                            && pv != val {
                                let hd = (pv ^ val).count_ones();
                                if hd > 1 {
                                    always_gray = false;
                                } else {
                                    gray_transitions += 1;
                                }
                            }
                        prev_v = Some(val);
                        min_v = min_v.min(val);
                        max_v = max_v.max(val);
                        if distinct.len() <= 64 {
                            distinct.insert(val);
                        }
                    }
                    _ => {
                        all_known = false;
                    }
                }
            }

            if known_cnt >= 2 {
                if all_known && always_oh && distinct.len() >= 2 {
                    onehot_paths.insert(s.path.clone());
                    out.push(MinedInvariant {
                        id: String::new(),
                        kind: InvariantKind::OneHot,
                        paths: vec![s.path.clone()],
                        widths: vec![s.width],
                        lo: None,
                        hi: None,
                        distinct: Some(distinct.len()),
                        transitions: Vec::new(),
                        support: known_cnt,
                        confidence: "high",
                        text: format!("onehot({})", s.path),
                        kills: Vec::new(),
                    });
                } else if all_known && always_oh0 && saw_one && distinct.len() >= 2 {
                    onehot_paths.insert(s.path.clone());
                    out.push(MinedInvariant {
                        id: String::new(),
                        kind: InvariantKind::OneHot0,
                        paths: vec![s.path.clone()],
                        widths: vec![s.width],
                        lo: None,
                        hi: None,
                        distinct: Some(distinct.len()),
                        transitions: Vec::new(),
                        support: known_cnt,
                        confidence: "high",
                        text: format!("onehot0({})", s.path),
                        kills: Vec::new(),
                    });
                }

                if all_known && always_gray && gray_transitions >= 2 && distinct.len() >= 3 {
                    out.push(MinedInvariant {
                        id: String::new(),
                        kind: InvariantKind::Gray,
                        paths: vec![s.path.clone()],
                        widths: vec![s.width],
                        lo: None,
                        hi: None,
                        distinct: Some(distinct.len()),
                        transitions: Vec::new(),
                        support: gray_transitions,
                        confidence: "high",
                        text: format!("gray({}) [{} single-bit steps]", s.path, gray_transitions),
                        kills: Vec::new(),
                    });
                }

                // Range invariant (subsumed if onehot/onehot0 already kept)
                if !onehot_paths.contains(&s.path) && distinct.len() >= 2 {
                    let full_max = if s.width >= 64 {
                        u64::MAX
                    } else {
                        (1u64 << s.width) - 1
                    };
                    // Only keep non-trivial bounded ranges (not spanning the whole bitwidth)
                    if max_v < full_max || min_v > 0 {
                        let conf = if distinct.len() >= 32 { "low" } else { "medium" };
                        out.push(MinedInvariant {
                            id: String::new(),
                            kind: InvariantKind::Range,
                            paths: vec![s.path.clone()],
                            widths: vec![s.width],
                            lo: Some(min_v as i64),
                            hi: Some(max_v as i64),
                            distinct: Some(distinct.len()),
                            transitions: Vec::new(),
                            support: known_cnt,
                            confidence: conf,
                            text: format!("{} in [{}..{}]", s.path, min_v, max_v),
                            kills: Vec::new(),
                        });
                    }
                }
            }
        } else if s.is_enum && !s.enum_variants.is_empty() {
            let mut edges: BTreeSet<String> = BTreeSet::new();
            let mut states_seen: HashSet<u32> = HashSet::new();
            let mut prev_e: Option<u32> = None;
            let mut cnt = 0usize;
            for row in trace {
                if let SampleVal::Enum(ord) = row[si] {
                    cnt += 1;
                    states_seen.insert(ord);
                    if let Some(pe) = prev_e
                        && pe != ord {
                            let from = s
                                .enum_variants
                                .get(pe as usize)
                                .map(String::as_str)
                                .unwrap_or("?");
                            let to = s
                                .enum_variants
                                .get(ord as usize)
                                .map(String::as_str)
                                .unwrap_or("?");
                            edges.insert(format!("{from}->{to}"));
                        }
                    prev_e = Some(ord);
                }
            }
            if !edges.is_empty() && states_seen.len() >= 2 {
                let tr: Vec<String> = edges.into_iter().collect();
                out.push(MinedInvariant {
                    id: String::new(),
                    kind: InvariantKind::Fsm,
                    paths: vec![s.path.clone()],
                    widths: vec![s.width],
                    lo: None,
                    hi: None,
                    distinct: Some(states_seen.len()),
                    transitions: tr.clone(),
                    support: cnt,
                    confidence: "high",
                    text: format!("fsm({}) [{} legal edges]", s.path, tr.len()),
                    kills: Vec::new(),
                });
            }
        }
    }

    // 2. Pairwise 1-bit invariants: mutex, implies, implies_next, reqack
    // Limit pairwise matrix to 48 active 1-bit signals to keep mining sub-millisecond.
    let mut active_bits: Vec<(usize, usize, usize)> = Vec::new(); // (sig_idx, ones_cnt, zeros_cnt)
    for (si, s) in sigs.iter().enumerate() {
        if !s.is_bit {
            continue;
        }
        let mut ones = 0usize;
        let mut zeros = 0usize;
        for row in trace {
            match row[si] {
                SampleVal::Bit(true) => ones += 1,
                SampleVal::Bit(false) => zeros += 1,
                _ => {}
            }
        }
        if ones >= 1 && zeros >= 1 {
            active_bits.push((si, ones, zeros));
        }
        if active_bits.len() >= 48 {
            break;
        }
    }

    for i in 0..active_bits.len() {
        let (ai, a_ones, _) = active_bits[i];
        for &(bi, b_ones, _) in active_bits.iter().skip(i + 1) {

            // Check mutex: never both 1 simultaneously
            let mut both_one = false;
            for row in trace {
                if matches!((row[ai], row[bi]), (SampleVal::Bit(true), SampleVal::Bit(true))) {
                    both_one = true;
                    break;
                }
            }
            if !both_one {
                out.push(MinedInvariant {
                    id: String::new(),
                    kind: InvariantKind::Mutex,
                    paths: vec![sigs[ai].path.clone(), sigs[bi].path.clone()],
                    widths: vec![1, 1],
                    lo: None,
                    hi: None,
                    distinct: None,
                    transitions: Vec::new(),
                    support: a_ones.min(b_ones),
                    confidence: "high",
                    text: format!("mutex({}, {})", sigs[ai].path, sigs[bi].path),
                    kills: Vec::new(),
                });
            }
        }

        // Directed checks (a -> b): implies, implies_next, reqack
        for &(bi, _, _) in &active_bits {
            if ai == bi {
                continue;
            }
            // Only mine directed relations within the same instance or parent/child scope
            if !related_scope(&sigs[ai].path, &sigs[bi].path) {
                continue;
            }

            // implies: whenever a=1, b=1
            let mut holds_implies = true;
            for row in trace {
                if matches!(row[ai], SampleVal::Bit(true)) && !matches!(row[bi], SampleVal::Bit(true)) {
                    holds_implies = false;
                    break;
                }
            }
            if holds_implies && a_ones >= 2 {
                out.push(MinedInvariant {
                    id: String::new(),
                    kind: InvariantKind::Implies,
                    paths: vec![sigs[ai].path.clone(), sigs[bi].path.clone()],
                    widths: vec![1, 1],
                    lo: None,
                    hi: None,
                    distinct: None,
                    transitions: Vec::new(),
                    support: a_ones,
                    confidence: "medium",
                    text: format!("{} -> {}", sigs[ai].path, sigs[bi].path),
                    kills: Vec::new(),
                });
                continue;
            }

            // implies_next: whenever a=1 at t, b=1 at t+1
            let mut holds_next = true;
            let mut next_sup = 0usize;
            for t in 0..(n_samples - 1) {
                if matches!(trace[t][ai], SampleVal::Bit(true)) {
                    next_sup += 1;
                    if !matches!(trace[t + 1][bi], SampleVal::Bit(true)) {
                        holds_next = false;
                        break;
                    }
                }
            }
            if holds_next && next_sup >= 2 {
                out.push(MinedInvariant {
                    id: String::new(),
                    kind: InvariantKind::ImpliesNext,
                    paths: vec![sigs[ai].path.clone(), sigs[bi].path.clone()],
                    widths: vec![1, 1],
                    lo: Some(1),
                    hi: Some(1),
                    distinct: None,
                    transitions: Vec::new(),
                    support: next_sup,
                    confidence: "high",
                    text: format!("{} -> next({})", sigs[ai].path, sigs[bi].path),
                    kills: Vec::new(),
                });
                continue;
            }

            // reqack: rising edge of a=1 is followed by b=1 within [min_lat..max_lat] cycles
            if looks_like_req_ack(&sigs[ai].path, &sigs[bi].path) {
                let mut min_lat = usize::MAX;
                let mut max_lat = 0usize;
                let mut req_events = 0usize;
                let mut ok = true;
                for t in 0..n_samples {
                    let prev_a = t > 0 && matches!(trace[t - 1][ai], SampleVal::Bit(true));
                    if !prev_a && matches!(trace[t][ai], SampleVal::Bit(true)) {
                        let end = (t + max_reqack_cycles).min(n_samples - 1);
                        if t + max_reqack_cycles >= n_samples {
                            break; // near tail of trace
                        }
                        req_events += 1;
                        let mut hit = None;
                        for dt in 1..=(end - t) {
                            if matches!(trace[t + dt][bi], SampleVal::Bit(true)) {
                                hit = Some(dt);
                                break;
                            }
                        }
                        if let Some(dt) = hit {
                            min_lat = min_lat.min(dt);
                            max_lat = max_lat.max(dt);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok && req_events >= 2 && max_lat >= 1 {
                    out.push(MinedInvariant {
                        id: String::new(),
                        kind: InvariantKind::ReqAck,
                        paths: vec![sigs[ai].path.clone(), sigs[bi].path.clone()],
                        widths: vec![1, 1],
                        lo: Some(min_lat as i64),
                        hi: Some(max_lat as i64),
                        distinct: None,
                        transitions: Vec::new(),
                        support: req_events,
                        confidence: "high",
                        text: format!(
                            "reqack({}, {}) in [{}..{}] cycles",
                            sigs[ai].path, sigs[bi].path, min_lat, max_lat
                        ),
                        kills: Vec::new(),
                    });
                }
            }
        }
    }

    out
}

/// Evaluate CoW single-bit register mutants to rank invariants by real bug-catching kill power.
fn rank_invariants_by_mutants(
    design: &ElaboratedDesign,
    plan: &Arc<SimPlan>,
    sigs: &[SampledSig],
    invs: &mut [MinedInvariant],
    clk_sig: Option<SigId>,
    rst_sig: Option<SigId>,
    cfg: &MineConfig,
) -> usize {
    let path_to_idx: HashMap<&str, usize> = sigs
        .iter()
        .enumerate()
        .map(|(i, s)| (s.path.as_str(), i))
        .collect();

    // Snapshot baseline at 1/3 through the simulation window.
    let inject_fs = cfg.start_fs + (cfg.stop_fs.saturating_sub(cfg.start_fs)) / 3;
    let mut base_sim = Simulator::with_plan(design, Arc::clone(plan));
    base_sim.set_quiet(true);
    if inject_fs > 0 {
        base_sim.run_until(inject_fs);
    }
    let snap = base_sim.snapshot();

    // Pick candidate mutant bit locations from mined signals (registers in scope).
    let mut mutants: Vec<(SigId, usize, String)> = Vec::new();
    for s in sigs {
        if mutants.len() >= cfg.max_mutants {
            break;
        }
        let bits = s.width.min(4);
        for b in 0..bits {
            if mutants.len() >= cfg.max_mutants {
                break;
            }
            mutants.push((s.sig, b, format!("{}[{}]", s.path, b)));
        }
    }

    for (sig, bit, label) in &mutants {
        let mut msim = Simulator::from_snapshot_with_plan(design, Arc::clone(plan), snap.clone());
        msim.set_quiet(true);
        if msim.inject_bit_flip(*sig, *bit, false).is_none() {
            continue;
        }
        let mut mtrace: Vec<Vec<SampleVal>> = Vec::new();
        let mut prev_clk = clk_sig
            .map(|id| logic_is_one(msim.state.sig_bytes(design, id)))
            .unwrap_or(false);

        const MAX_SLOTS: usize = 50_000;
        for _ in 0..MAX_SLOTS {
            if msim.state.stopped || msim.state.now_fs >= cfg.stop_fs {
                break;
            }
            let (t, _) = msim.step_one_time_slot(cfg.stop_fs);
            let rising = if let Some(cid) = clk_sig {
                let c = logic_is_one(msim.state.sig_bytes(design, cid));
                let r = !prev_clk && c;
                prev_clk = c;
                r
            } else {
                true
            };
            if !rising {
                continue;
            }
            if let Some(rid) = rst_sig
                && is_reset_active(design, &msim.state, rid) {
                    continue;
                }
            mtrace.push(
                sigs.iter()
                    .map(|s| read_sample_val(design, &msim.state, s))
                    .collect(),
            );
            if t >= cfg.stop_fs {
                break;
            }
        }

        if mtrace.is_empty() {
            continue;
        }
        for inv in invs.iter_mut() {
            if invariant_violated(inv, sigs, &path_to_idx, &mtrace) {
                inv.kills.push(label.clone());
            }
        }
    }

    mutants.len()
}

fn invariant_violated(
    inv: &MinedInvariant,
    sigs: &[SampledSig],
    path_to_idx: &HashMap<&str, usize>,
    trace: &[Vec<SampleVal>],
) -> bool {
    let i0 = inv.paths.first().and_then(|p| path_to_idx.get(p.as_str())).copied();
    let i1 = inv.paths.get(1).and_then(|p| path_to_idx.get(p.as_str())).copied();
    match inv.kind {
        InvariantKind::OneHot => {
            let Some(a) = i0 else { return false };
            trace.iter().any(|r| match r[a] {
                SampleVal::Bits(val) => val.count_ones() != 1,
                _ => false,
            })
        }
        InvariantKind::OneHot0 => {
            let Some(a) = i0 else { return false };
            trace.iter().any(|r| match r[a] {
                SampleVal::Bits(val) => val.count_ones() > 1,
                _ => false,
            })
        }
        InvariantKind::Mutex => {
            let (Some(a), Some(b)) = (i0, i1) else { return false };
            trace
                .iter()
                .any(|r| matches!((r[a], r[b]), (SampleVal::Bit(true), SampleVal::Bit(true))))
        }
        InvariantKind::Gray => {
            let Some(a) = i0 else { return false };
            let mut prev: Option<u64> = None;
            for r in trace {
                if let SampleVal::Bits(val) = r[a] {
                    if let Some(p) = prev
                        && (p ^ val).count_ones() > 1 {
                            return true;
                        }
                    prev = Some(val);
                }
            }
            false
        }
        InvariantKind::Range => {
            let Some(a) = i0 else { return false };
            let lo = inv.lo.unwrap_or(0) as u64;
            let hi = inv.hi.unwrap_or(i64::MAX) as u64;
            trace.iter().any(|r| match r[a] {
                SampleVal::Bits(val) => val < lo || val > hi,
                _ => false,
            })
        }
        InvariantKind::Implies => {
            let (Some(a), Some(b)) = (i0, i1) else { return false };
            trace
                .iter()
                .any(|r| matches!(r[a], SampleVal::Bit(true)) && matches!(r[b], SampleVal::Bit(false)))
        }
        InvariantKind::ImpliesNext => {
            let (Some(a), Some(b)) = (i0, i1) else { return false };
            for t in 0..trace.len().saturating_sub(1) {
                if matches!(trace[t][a], SampleVal::Bit(true))
                    && matches!(trace[t + 1][b], SampleVal::Bit(false))
                {
                    return true;
                }
            }
            false
        }
        InvariantKind::ReqAck => {
            let (Some(a), Some(b)) = (i0, i1) else { return false };
            let max_lat = inv.hi.unwrap_or(16).max(1) as usize;
            for t in 0..trace.len() {
                let prev_a = t > 0 && matches!(trace[t - 1][a], SampleVal::Bit(true));
                if !prev_a && matches!(trace[t][a], SampleVal::Bit(true)) && t + max_lat < trace.len() {
                    let hit = (1..=max_lat).any(|dt| matches!(trace[t + dt][b], SampleVal::Bit(true)));
                    if !hit {
                        return true;
                    }
                }
            }
            false
        }
        InvariantKind::Fsm => {
            let Some(a) = i0 else { return false };
            let allowed: HashSet<&str> = inv.transitions.iter().map(String::as_str).collect();
            let mut prev = None;
            for r in trace {
                if let SampleVal::Enum(ord) = r[a] {
                    if let Some(p) = prev
                        && p != ord {
                            let f = sigs[a].enum_variants.get(p as usize).map(String::as_str).unwrap_or("?");
                            let t = sigs[a].enum_variants.get(ord as usize).map(String::as_str).unwrap_or("?");
                            let edge = format!("{f}->{t}");
                            if !allowed.contains(edge.as_str()) {
                                return true;
                            }
                        }
                    prev = Some(ord);
                }
            }
            false
        }
    }
}

/// Emit a synthesizable, pipelined VHDL-2008 flight-recorder monitor for the top `top_n`
/// invariants in `report`.
pub fn emit_hw_monitor_vhdl(report: &MineReport, entity_name: &str, top_n: usize) -> String {
    let selected: Vec<&MinedInvariant> = report
        .invariants
        .iter()
        .filter(|inv| {
            matches!(
                inv.kind,
                InvariantKind::OneHot
                    | InvariantKind::OneHot0
                    | InvariantKind::Mutex
                    | InvariantKind::Gray
                    | InvariantKind::Range
                    | InvariantKind::Implies
                    | InvariantKind::ImpliesNext
                    | InvariantKind::ReqAck
            )
        })
        .take(top_n.max(1))
        .collect();

    // Deduplicate monitored input ports: path -> (vhdl_port_name, width)
    let mut ports: BTreeMap<String, (String, usize)> = BTreeMap::new();
    let mut used_names: HashSet<String> = HashSet::from([
        "i_clk".to_owned(),
        "i_rst".to_owned(),
        "i_clear".to_owned(),
        "o_syndrome".to_owned(),
        "o_trigger".to_owned(),
    ]);
    for inv in &selected {
        for (pi, path) in inv.paths.iter().enumerate() {
            if ports.contains_key(path) {
                continue;
            }
            let width = inv.widths.get(pi).copied().unwrap_or(1).max(1);
            let leaf = path.rsplit('.').next().unwrap_or(path);
            let base = sanitize_vhdl_ident(leaf);
            let mut pname = if base.to_ascii_lowercase().starts_with("i_") {
                base
            } else {
                format!("i_{base}")
            };
            let mut suffix = 1usize;
            while !used_names.insert(pname.to_ascii_lowercase()) {
                pname = format!("{pname}_{suffix}");
                suffix += 1;
            }
            ports.insert(path.clone(), (pname, width));
        }
    }

    let n_bits = selected.len().max(1);
    let mut out = String::with_capacity(4096);
    let _ = writeln!(out, "-- Generated by Forkline Native Invariant Miner (synthesizable VHDL-2008)");
    let _ = writeln!(out, "-- Source top: {}, invariants embedded: {}", report.top, selected.len());
    let _ = writeln!(out, "library ieee;");
    let _ = writeln!(out, "use ieee.std_logic_1164.all;");
    let _ = writeln!(out, "use ieee.numeric_std.all;\n");

    let _ = writeln!(out, "entity {entity_name} is");
    let _ = writeln!(out, "  port (");
    let _ = writeln!(out, "    i_clk      : in  std_logic;");
    let _ = writeln!(out, "    i_rst      : in  std_logic;");
    let _ = writeln!(out, "    i_clear    : in  std_logic;");
    for (path, (pname, width)) in &ports {
        if *width <= 1 {
            let _ = writeln!(out, "    {pname:<16} : in  std_logic; -- {path}");
        } else {
            let _ = writeln!(
                out,
                "    {pname:<16} : in  std_logic_vector({} downto 0); -- {path}",
                width - 1
            );
        }
    }
    let _ = writeln!(
        out,
        "    o_syndrome : out std_logic_vector({} downto 0);",
        n_bits - 1
    );
    let _ = writeln!(out, "    o_trigger  : out std_logic");
    let _ = writeln!(out, "  );");
    let _ = writeln!(out, "end entity {entity_name};\n");

    let _ = writeln!(out, "architecture rtl of {entity_name} is");
    // Helper popcount function for onehot / onehot0 / gray
    let _ = writeln!(out, "  function popcount(v : std_logic_vector) return natural is");
    let _ = writeln!(out, "    variable c : natural := 0;");
    let _ = writeln!(out, "  begin");
    let _ = writeln!(out, "    for k in v'range loop");
    let _ = writeln!(out, "      if v(k) = '1' then c := c + 1; end if;");
    let _ = writeln!(out, "    end loop;");
    let _ = writeln!(out, "    return c;");
    let _ = writeln!(out, "  end function;\n");

    let _ = writeln!(out, "  signal r_armed    : std_logic := '0';");
    let _ = writeln!(out, "  signal r_has_prev : std_logic := '0';");
    let _ = writeln!(
        out,
        "  signal r_syndrome : std_logic_vector({} downto 0) := (others => '0');",
        n_bits - 1
    );
    for (pname, width) in ports.values() {
        if *width <= 1 {
            let _ = writeln!(out, "  signal r_s_{pname} : std_logic := '0';");
            let _ = writeln!(out, "  signal r_p_{pname} : std_logic := '0';");
        } else {
            let _ = writeln!(
                out,
                "  signal r_s_{pname} : std_logic_vector({} downto 0) := (others => '0');",
                width - 1
            );
            let _ = writeln!(
                out,
                "  signal r_p_{pname} : std_logic_vector({} downto 0) := (others => '0');",
                width - 1
            );
        }
    }
    for (idx, inv) in selected.iter().enumerate() {
        if inv.kind == InvariantKind::ReqAck {
            let _ = writeln!(out, "  signal r_pend_{idx} : std_logic := '0';");
            let _ = writeln!(out, "  signal r_age_{idx}  : natural range 0 to 255 := 0;");
        }
    }
    let _ = writeln!(out, "begin");
    let _ = writeln!(out, "  p_monitor : process(i_clk)");
    let _ = writeln!(out, "  begin");
    let _ = writeln!(out, "    if rising_edge(i_clk) then");
    let _ = writeln!(out, "      if i_rst = '1' then");
    let _ = writeln!(out, "        r_armed    <= '0';");
    let _ = writeln!(out, "        r_has_prev <= '0';");
    let _ = writeln!(out, "        r_syndrome <= (others => '0');");
    for (idx, inv) in selected.iter().enumerate() {
        if inv.kind == InvariantKind::ReqAck {
            let _ = writeln!(out, "        r_pend_{idx} <= '0';");
            let _ = writeln!(out, "        r_age_{idx}  <= 0;");
        }
    }
    let _ = writeln!(out, "      else");
    let _ = writeln!(out, "        -- Stage 1: sample inputs and shift previous cycle state");
    for (pname, _) in ports.values() {
        let _ = writeln!(out, "        r_p_{pname} <= r_s_{pname};");
        let _ = writeln!(out, "        r_s_{pname} <= {pname};");
    }
    let _ = writeln!(out, "        r_armed    <= '1';");
    let _ = writeln!(out, "        r_has_prev <= r_armed;");
    let _ = writeln!(out, "        if i_clear = '1' then");
    let _ = writeln!(out, "          r_syndrome <= (others => '0');");
    let _ = writeln!(out, "        elsif r_armed = '1' then");
    for (idx, inv) in selected.iter().enumerate() {
        let _ = writeln!(out, "          -- bit {idx}: {} ({})", inv.id, inv.text);
        match inv.kind {
            InvariantKind::OneHot => {
                let (p0, _) = &ports[&inv.paths[0]];
                let _ = writeln!(
                    out,
                    "          if popcount(r_s_{p0}) /= 1 then r_syndrome({idx}) <= '1'; end if;"
                );
            }
            InvariantKind::OneHot0 => {
                let (p0, _) = &ports[&inv.paths[0]];
                let _ = writeln!(
                    out,
                    "          if popcount(r_s_{p0}) > 1 then r_syndrome({idx}) <= '1'; end if;"
                );
            }
            InvariantKind::Mutex => {
                let (p0, _) = &ports[&inv.paths[0]];
                let (p1, _) = &ports[&inv.paths[1]];
                let _ = writeln!(
                    out,
                    "          if r_s_{p0} = '1' and r_s_{p1} = '1' then r_syndrome({idx}) <= '1'; end if;"
                );
            }
            InvariantKind::Gray => {
                let (p0, _) = &ports[&inv.paths[0]];
                let _ = writeln!(
                    out,
                    "          if r_has_prev = '1' and popcount(r_s_{p0} xor r_p_{p0}) > 1 then r_syndrome({idx}) <= '1'; end if;"
                );
            }
            InvariantKind::Range => {
                let (p0, _) = &ports[&inv.paths[0]];
                let lo = inv.lo.unwrap_or(0).max(0);
                let hi = inv.hi.unwrap_or(0).max(lo);
                let _ = writeln!(
                    out,
                    "          if unsigned(r_s_{p0}) < {lo} or unsigned(r_s_{p0}) > {hi} then r_syndrome({idx}) <= '1'; end if;"
                );
            }
            InvariantKind::Implies => {
                let (p0, _) = &ports[&inv.paths[0]];
                let (p1, _) = &ports[&inv.paths[1]];
                let _ = writeln!(
                    out,
                    "          if r_s_{p0} = '1' and r_s_{p1} = '0' then r_syndrome({idx}) <= '1'; end if;"
                );
            }
            InvariantKind::ImpliesNext => {
                let (p0, _) = &ports[&inv.paths[0]];
                let (p1, _) = &ports[&inv.paths[1]];
                let _ = writeln!(
                    out,
                    "          if r_has_prev = '1' and r_p_{p0} = '1' and r_s_{p1} = '0' then r_syndrome({idx}) <= '1'; end if;"
                );
            }
            InvariantKind::ReqAck => {
                let (p0, _) = &ports[&inv.paths[0]];
                let (p1, _) = &ports[&inv.paths[1]];
                let hi = inv.hi.unwrap_or(16).clamp(1, 254);
                let _ = writeln!(out, "          if r_s_{p1} = '1' then");
                let _ = writeln!(out, "            r_pend_{idx} <= '0';");
                let _ = writeln!(out, "            r_age_{idx}  <= 0;");
                let _ = writeln!(out, "          elsif r_pend_{idx} = '1' then");
                let _ = writeln!(out, "            if r_age_{idx} >= {hi} then");
                let _ = writeln!(out, "              r_syndrome({idx}) <= '1';");
                let _ = writeln!(out, "              r_pend_{idx} <= '0';");
                let _ = writeln!(out, "            else");
                let _ = writeln!(out, "              r_age_{idx} <= r_age_{idx} + 1;");
                let _ = writeln!(out, "            end if;");
                let _ = writeln!(out, "          elsif r_has_prev = '1' and r_p_{p0} = '0' and r_s_{p0} = '1' then");
                let _ = writeln!(out, "            r_pend_{idx} <= '1';");
                let _ = writeln!(out, "            r_age_{idx}  <= 1;");
                let _ = writeln!(out, "          end if;");
            }
            InvariantKind::Fsm => {}
        }
    }
    if selected.is_empty() {
        let _ = writeln!(out, "          null;");
    }
    let _ = writeln!(out, "        end if;");
    let _ = writeln!(out, "      end if;");
    let _ = writeln!(out, "    end if;");
    let _ = writeln!(out, "  end process;\n");

    let _ = writeln!(out, "  o_syndrome <= r_syndrome;");
    let _ = writeln!(
        out,
        "  o_trigger  <= '1' when r_syndrome /= ({} downto 0 => '0') else '0';",
        n_bits - 1
    );
    let _ = writeln!(out, "end architecture rtl;");
    out
}

fn resolve_clock_sig(design: &ElaboratedDesign, explicit: Option<&str>) -> Option<SigId> {
    if let Some(raw) = explicit {
        let low = raw.trim().to_ascii_lowercase();
        return design
            .signals
            .iter()
            .find(|s| {
                let sp = s.path.to_ascii_lowercase();
                sp == low || sp.ends_with(&format!(".{low}"))
            })
            .map(|s| s.id);
    }
    // Prefer a clock referenced by a sequential driver.
    for d in &design.drivers {
        if d.seq
            && let Some(ref clk) = d.clk {
                let inst_path = &design.instances[d.inst.0 as usize].path;
                let full = format!("{inst_path}.{clk}").to_ascii_lowercase();
                if let Some(&sid) = design.path_to_sig.get(&full) {
                    return Some(sid);
                }
            }
    }
    design
        .signals
        .iter()
        .find(|s| {
            let leaf = s.path.rsplit('.').next().unwrap_or("").to_ascii_lowercase();
            leaf == "clk" || leaf == "i_clk" || leaf.ends_with("_clk")
        })
        .map(|s| s.id)
}

fn resolve_reset_sig(design: &ElaboratedDesign, explicit: Option<&str>) -> Option<SigId> {
    if let Some(raw) = explicit {
        let low = raw.trim().to_ascii_lowercase();
        return design
            .signals
            .iter()
            .find(|s| {
                let sp = s.path.to_ascii_lowercase();
                sp == low || sp.ends_with(&format!(".{low}"))
            })
            .map(|s| s.id);
    }
    design
        .signals
        .iter()
        .find(|s| {
            let leaf = s.path.rsplit('.').next().unwrap_or("").to_ascii_lowercase();
            leaf == "rst" || leaf == "i_rst" || leaf == "rst_n" || leaf == "i_rst_n"
        })
        .map(|s| s.id)
}

fn is_reset_active(design: &ElaboratedDesign, state: &crate::state::SimState, rid: SigId) -> bool {
    let leaf = design
        .signal(rid)
        .path
        .rsplit('.')
        .next()
        .unwrap_or("")
        .to_ascii_lowercase();
    let active_low = leaf.ends_with("_n") || leaf.ends_with("_b");
    let b = state.sig_bytes(design, rid).first().copied().unwrap_or(0);
    if active_low {
        b == Logic9::Zero as u8 || b == Logic9::L as u8
    } else {
        b == Logic9::One as u8 || b == Logic9::H as u8
    }
}

fn collect_mined_signals(
    design: &ElaboratedDesign,
    scope: Option<&str>,
    clk_sig: Option<SigId>,
    rst_sig: Option<SigId>,
) -> Vec<SampledSig> {
    let top_inst = &design.instances[design.top.0 as usize];
    let top_is_tb = !top_inst
        .ports
        .iter()
        .any(|p| matches!(p.mode, PortMode::In | PortMode::InOut));
    let scope_norm = scope.map(|s| s.trim().to_ascii_lowercase());

    let mut out = Vec::new();
    for s in &design.signals {
        if Some(s.id) == clk_sig || Some(s.id) == rst_sig {
            continue;
        }
        if top_is_tb && s.inst == design.top && scope_norm.is_none() {
            continue;
        }
        let pl = s.path.to_ascii_lowercase();
        let leaf = pl.rsplit('.').next().unwrap_or(&pl);
        if leaf.contains("clk") || leaf.contains("rst") || leaf.contains("reset") {
            continue;
        }
        if let Some(ref sc) = scope_norm
            && !pl.starts_with(sc.as_str()) && !pl.contains(sc.as_str()) {
                continue;
            }
        match &s.layout {
            ValueLayout::Logic9 => out.push(SampledSig {
                sig: s.id,
                path: s.path.clone(),
                width: 1,
                is_bit: true,
                is_vec: false,
                is_enum: false,
                enum_variants: Vec::new(),
            }),
            ValueLayout::Array { elem, .. }
                if matches!(**elem, ValueLayout::Logic9) && s.state_bytes >= 2 && s.state_bytes <= 64 =>
            {
                out.push(SampledSig {
                    sig: s.id,
                    path: s.path.clone(),
                    width: s.state_bytes,
                    is_bit: false,
                    is_vec: true,
                    is_enum: false,
                    enum_variants: Vec::new(),
                });
            }
            ValueLayout::Enum { variants } if !s.is_boolean => out.push(SampledSig {
                sig: s.id,
                path: s.path.clone(),
                width: 8,
                is_bit: false,
                is_vec: false,
                is_enum: true,
                enum_variants: variants.clone(),
            }),
            _ => {}
        }
    }
    out
}

fn read_sample_val(
    design: &ElaboratedDesign,
    state: &crate::state::SimState,
    s: &SampledSig,
) -> SampleVal {
    let bytes = state.sig_bytes(design, s.sig);
    if s.is_bit {
        match bytes.first().copied().unwrap_or(0) {
            2 | 6 => SampleVal::Bit(false),
            3 | 7 => SampleVal::Bit(true),
            _ => SampleVal::Unknown,
        }
    } else if s.is_vec {
        let mut val = 0u64;
        for &b in bytes {
            val <<= 1;
            match b {
                2 | 6 => {}
                3 | 7 => val |= 1,
                _ => return SampleVal::Unknown,
            }
        }
        SampleVal::Bits(val)
    } else if s.is_enum {
        let _ = decode_signal(design.signal(s.sig), bytes);
        SampleVal::Enum(bytes.first().copied().unwrap_or(0) as u32)
    } else {
        SampleVal::Unknown
    }
}

fn logic_is_one(bytes: &[u8]) -> bool {
    matches!(bytes.first().copied().unwrap_or(0), 3 | 7)
}

fn related_scope(a: &str, b: &str) -> bool {
    let pa = a.rsplit_once('.').map(|(p, _)| p).unwrap_or("");
    let pb = b.rsplit_once('.').map(|(p, _)| p).unwrap_or("");
    pa == pb || pa.starts_with(pb) || pb.starts_with(pa)
}

fn looks_like_req_ack(a: &str, b: &str) -> bool {
    let la = a.rsplit('.').next().unwrap_or(a).to_ascii_lowercase();
    let lb = b.rsplit('.').next().unwrap_or(b).to_ascii_lowercase();
    let a_req = la.contains("req") || la.contains("start") || la.contains("stb") || la.contains("valid");
    let b_ack = lb.contains("ack") || lb.contains("gnt") || lb.contains("done") || lb.contains("ready") || lb.contains("valid");
    a_req && b_ack
}

fn conf_rank(c: &str) -> u8 {
    match c {
        "high" => 3,
        "medium" => 2,
        _ => 1,
    }
}

fn sanitize_vhdl_ident(raw: &str) -> String {
    let mut s = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            s.push(ch);
        } else if !s.ends_with('_') {
            s.push('_');
        }
    }
    let trimmed = s.trim_matches('_').to_owned();
    if trimmed.is_empty() || !trimmed.chars().next().unwrap().is_ascii_alphabetic() {
        format!("sig_{trimmed}")
    } else {
        trimmed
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
        let fid = db.add_file("mine_test.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab succeeds")
    }

    #[test]
    fn mines_onehot_gray_mutex_reqack_and_emits_valid_vhdl_monitor() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity dut_mine is
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_req   : in  std_logic;
    o_ack   : out std_logic;
    o_gnt   : out std_logic_vector(2 downto 0);
    o_gray  : out std_logic_vector(3 downto 0)
  );
end entity dut_mine;

architecture rtl of dut_mine is
  signal r_bin   : unsigned(3 downto 0) := (others => '0');
  signal r_gray  : std_logic_vector(3 downto 0) := (others => '0');
  signal r_gnt   : std_logic_vector(2 downto 0) := "001";
  signal r_req_d : std_logic := '0';
  signal r_ack   : std_logic := '0';
  signal r_m0    : std_logic := '1';
  signal r_m1    : std_logic := '0';
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_bin   <= (others => '0');
        r_gray  <= (others => '0');
        r_gnt   <= "001";
        r_req_d <= '0';
        r_ack   <= '0';
        r_m0    <= '1';
        r_m1    <= '0';
      else
        r_bin   <= r_bin + 1;
        r_gray  <= std_logic_vector(r_bin xor shift_right(r_bin, 1));
        r_gnt   <= r_gnt(1 downto 0) & r_gnt(2);
        r_req_d <= i_req;
        r_ack   <= r_req_d;
        r_m0    <= not r_m0;
        r_m1    <= r_m0;
      end if;
    end if;
  end process;
  o_ack  <= r_ack;
  o_gnt  <= r_gnt;
  o_gray <= r_gray;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity tb_mine is
end entity tb_mine;

architecture sim of tb_mine is
  signal clk  : std_logic := '0';
  signal rst  : std_logic := '1';
  signal req  : std_logic := '0';
  signal ack  : std_logic;
  signal gnt  : std_logic_vector(2 downto 0);
  signal gray : std_logic_vector(3 downto 0);
begin
  clk <= not clk after 5 ns;
  u_dut : entity work.dut_mine
    port map (i_clk => clk, i_rst => rst, i_req => req, o_ack => ack, o_gnt => gnt, o_gray => gray);
  process
  begin
    rst <= '1';
    wait for 20 ns;
    rst <= '0';
    for k in 0 to 5 loop
      wait for 20 ns;
      req <= '1';
      wait for 10 ns;
      req <= '0';
    end loop;
    wait for 50 ns;
    wait;
  end process;
end architecture sim;
"#;
        let design = elab(src, "tb_mine");
        let cfg = MineConfig {
            stop_fs: 260_000_000,
            rank_mutants: true,
            max_mutants: 16,
            ..Default::default()
        };
        let rep = mine_invariants(&design, &cfg);
        assert!(rep.samples >= 15, "expected >= 15 cycles, got {}", rep.samples);

        let kinds: HashSet<InvariantKind> = rep.invariants.iter().map(|i| i.kind).collect();
        assert!(kinds.contains(&InvariantKind::OneHot), "missing OneHot: {kinds:?}");
        assert!(kinds.contains(&InvariantKind::Gray), "missing Gray: {kinds:?}");
        assert!(kinds.contains(&InvariantKind::Mutex), "missing Mutex: {kinds:?}");
        assert!(
            kinds.contains(&InvariantKind::ReqAck) || kinds.contains(&InvariantKind::ImpliesNext),
            "missing ReqAck/ImpliesNext: {kinds:?}"
        );

        // Emit synthesizable VHDL-2008 monitor and compile it with Forkline itself!
        let mon_vhdl = emit_hw_monitor_vhdl(&rep, "dut_mine_hw_mon", 6);
        let mon_design = elab(&mon_vhdl, "dut_mine_hw_mon");
        assert!(mon_design.path_to_sig.contains_key(".dut_mine_hw_mon.o_syndrome"));
        assert!(mon_design.path_to_sig.contains_key(".dut_mine_hw_mon.o_trigger"));
    }
}
