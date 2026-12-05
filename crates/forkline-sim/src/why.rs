//! Counterfactual Time-Travel Root-Cause Localizer & What-If Engine (`forkline why` / `whatif`).
//!
//! Uses Forkline's O(1) Copy-on-Write [`SimState`] snapshots and causal provenance to answer two
//! core debugging questions in milliseconds:
//!
//! 1. **Auto-Root-Cause Localization (`run_why_root_cause`)**:
//!    Runs a failing VHDL testbench until the first error (`assert ... severity error/failure`,
//!    PSL violation, or runtime error) at `t_fail`, extracts candidate causal signal writes from
//!    [`ProvenanceState`], rewinds in O(1) to CoW checkpoints right at each write, and forks
//!    parallel counterfactual universes testing minimal interventions (`hold_prev` / bit-flip /
//!    zero / `+1` / `-1`). Reports every single-point intervention that **cures the failure**,
//!    pinned to exact VHDL `file:line` and ranked earliest-first (root cause before downstream
//!    symptoms).
//!
//! 2. **Explicit What-If Simulation (`run_whatif`) + Dual-Universe VCD (`write_dual_universe_vcd`)**:
//!    Applies one or more user-specified `--whatif SIG=VAL@TIME[..RELEASE]` interventions to a
//!    CoW-forked universe, compares Original vs Counterfactual errors and signal divergences, and
//!    optionally emits a side-by-side Dual-Universe VCD (`orig.*` vs `whatif.*`) for GTKWave/Surfer.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt::Write as _;
use std::sync::Arc;

use forkline_base::{Json, SourceDb};
use forkline_elab::{AssignId, ElaboratedDesign, SigId, SignalInfo, ValueLayout};

use crate::kernel::{SimPlan, Simulator};
use crate::platform::Instant;
use crate::provenance::NO_ASSIGN;
use crate::slice::backward_slice;
use crate::state::{SimState, StopReason};
use crate::value::{Logic9, SimVal, SmallBits, SmallBytes, decode_signal, encode_signal, is_bit_enum};

/// Configuration for automatic counterfactual root-cause localization (`run_why_root_cause`).
#[derive(Clone, Debug)]
pub struct WhyConfig {
    /// Maximum simulation horizon (fs).
    pub stop_fs: u64,
    /// Optional hierarchical scope prefix filter for candidate signals (e.g. `".tb.u_dut"`).
    pub scope: Option<String>,
    /// Optional focus signal path to slice backward from before testing interventions.
    pub focus_sig: Option<String>,
    /// Lookback window before `t_fail_fs` (`0` = consider all provenance events up to `t_fail_fs`).
    pub window_fs: u64,
    /// Maximum number of counterfactual CoW universe evaluations (default: 256).
    pub max_trials: usize,
    /// If true, also check whether a curing intervention remains error-free all the way to `stop_fs`.
    pub verify_to_stop: bool,
    /// If true, allow perturbing clock-like signals (default: false — avoids trivial "stop clock" cures).
    pub include_clocks: bool,
}

impl Default for WhyConfig {
    fn default() -> Self {
        Self {
            stop_fs: 10_000_000_000, // 10 us
            scope: None,
            focus_sig: None,
            window_fs: 0,
            max_trials: 256,
            verify_to_stop: true,
            include_clocks: false,
        }
    }
}

/// A single counterfactual intervention that eliminated the testbench failure.
#[derive(Clone, Debug)]
pub struct CuringIntervention {
    pub signal_path: String,
    pub sig_id: SigId,
    pub time_fs: u64,
    pub intervention_kind: String,
    pub original_val: String,
    pub counterfactual_val: String,
    pub cured_at_fail: bool,
    pub cured_to_stop: bool,
    pub assign_id: u32,
    pub file: Option<String>,
    pub line: Option<u32>,
    pub col: Option<u32>,
    pub snippet: Option<String>,
}

impl CuringIntervention {
    pub fn to_json(&self) -> Json {
        Json::obj(vec![
            ("signal", Json::from(self.signal_path.as_str())),
            ("time_fs", Json::UInt(self.time_fs)),
            ("time_ns", Json::Float(self.time_fs as f64 / 1_000_000.0)),
            ("kind", Json::from(self.intervention_kind.as_str())),
            ("original_val", Json::from(self.original_val.as_str())),
            (
                "counterfactual_val",
                Json::from(self.counterfactual_val.as_str()),
            ),
            ("cured_at_fail", Json::Bool(self.cured_at_fail)),
            ("cured_to_stop", Json::Bool(self.cured_to_stop)),
            (
                "file",
                self.file
                    .as_deref()
                    .map(Json::from)
                    .unwrap_or(Json::Null),
            ),
            (
                "line",
                self.line.map(|n| Json::UInt(n as u64)).unwrap_or(Json::Null),
            ),
            (
                "col",
                self.col.map(|n| Json::UInt(n as u64)).unwrap_or(Json::Null),
            ),
            (
                "snippet",
                self.snippet
                    .as_deref()
                    .map(Json::from)
                    .unwrap_or(Json::Null),
            ),
        ])
    }
}

/// Full report from [`run_why_root_cause`].
#[derive(Clone, Debug)]
pub struct WhyReport {
    pub top: String,
    pub failed: bool,
    pub fail_time_fs: Option<u64>,
    pub fail_message: Option<String>,
    pub original_errors: usize,
    pub candidates_scanned: usize,
    pub trials_run: usize,
    pub wall_ms: u64,
    pub causes: Vec<CuringIntervention>,
}

impl WhyReport {
    pub fn to_json(&self) -> Json {
        Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("mode", Json::from("root_cause")),
            ("top", Json::from(self.top.as_str())),
            ("failed", Json::Bool(self.failed)),
            (
                "fail_time_fs",
                self.fail_time_fs.map(Json::UInt).unwrap_or(Json::Null),
            ),
            (
                "fail_time_ns",
                self.fail_time_fs
                    .map(|t| Json::Float(t as f64 / 1_000_000.0))
                    .unwrap_or(Json::Null),
            ),
            (
                "fail_message",
                self.fail_message
                    .as_deref()
                    .map(Json::from)
                    .unwrap_or(Json::Null),
            ),
            ("original_errors", Json::from(self.original_errors)),
            ("candidates_scanned", Json::from(self.candidates_scanned)),
            ("trials_run", Json::from(self.trials_run)),
            ("wall_ms", Json::UInt(self.wall_ms)),
            ("curing_causes_count", Json::from(self.causes.len())),
            (
                "causes",
                Json::Array(self.causes.iter().map(CuringIntervention::to_json).collect()),
            ),
        ])
    }
}

/// Explicit user-requested counterfactual intervention (`SIG=VAL@TIME[..RELEASE]` or `SIG:=VAL@TIME`).
#[derive(Clone, Debug)]
pub struct WhatIfIntervention {
    pub signal_path: String,
    pub value_str: String,
    pub at_fs: u64,
    pub release_fs: Option<u64>,
    /// True for one-shot deposit (`:=`), false for held force (`=`).
    pub is_deposit: bool,
}

/// Signal value difference between original and counterfactual universes.
#[derive(Clone, Debug)]
pub struct WhatIfSignalDiff {
    pub path: String,
    pub orig_val: String,
    pub whatif_val: String,
}

/// Full report from [`run_whatif`].
#[derive(Clone, Debug)]
pub struct WhatIfReport {
    pub top: String,
    pub stop_fs: u64,
    pub orig_errors: usize,
    pub orig_stop_reason: StopReason,
    pub whatif_errors: usize,
    pub whatif_stop_reason: StopReason,
    /// True iff the original run failed and the counterfactual intervention cured all errors!
    pub cured: bool,
    pub first_div_fs: Option<u64>,
    pub diffs_at_stop: Vec<WhatIfSignalDiff>,
    pub orig_last_output: Option<String>,
    pub whatif_last_output: Option<String>,
    pub wall_ms: u64,
    /// Optional Dual-Universe VCD text when `emit_dual_vcd` was requested.
    pub dual_vcd: Option<String>,
}

impl WhatIfReport {
    pub fn to_json(&self) -> Json {
        Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("mode", Json::from("whatif")),
            ("top", Json::from(self.top.as_str())),
            ("stop_fs", Json::UInt(self.stop_fs)),
            ("orig_errors", Json::from(self.orig_errors)),
            ("orig_stop_reason", Json::from(self.orig_stop_reason.as_str())),
            ("whatif_errors", Json::from(self.whatif_errors)),
            (
                "whatif_stop_reason",
                Json::from(self.whatif_stop_reason.as_str()),
            ),
            ("cured", Json::Bool(self.cured)),
            (
                "first_div_fs",
                self.first_div_fs.map(Json::UInt).unwrap_or(Json::Null),
            ),
            (
                "first_div_ns",
                self.first_div_fs
                    .map(|t| Json::Float(t as f64 / 1_000_000.0))
                    .unwrap_or(Json::Null),
            ),
            ("diverged_signals_count", Json::from(self.diffs_at_stop.len())),
            (
                "diffs_at_stop",
                Json::Array(
                    self.diffs_at_stop
                        .iter()
                        .map(|d| {
                            Json::obj(vec![
                                ("path", Json::from(d.path.as_str())),
                                ("orig", Json::from(d.orig_val.as_str())),
                                ("whatif", Json::from(d.whatif_val.as_str())),
                            ])
                        })
                        .collect(),
                ),
            ),
            ("wall_ms", Json::UInt(self.wall_ms)),
        ])
    }
}

/// Resolve a signal path by exact match or unique suffix (e.g. `r_cnt` or `.tb.u_dut.r_cnt`).
pub fn resolve_signal_path(design: &ElaboratedDesign, query: &str) -> Result<SigId, String> {
    let q = query.trim().to_ascii_lowercase();
    if let Some(&sid) = design.path_to_sig.get(&q) {
        return Ok(sid);
    }
    let dotted = if q.starts_with('.') {
        q.clone()
    } else {
        format!(".{q}")
    };
    let mut matches: Vec<(&String, SigId)> = design
        .path_to_sig
        .iter()
        .filter(|(p, _)| *p == &q || p.ends_with(&dotted))
        .map(|(p, &s)| (p, s))
        .collect();
    matches.sort_by(|a, b| a.0.cmp(b.0));
    match matches.len() {
        1 => Ok(matches[0].1),
        0 => Err(format!("signal `{query}` not found in `{}`", design.top_name)),
        _ => Err(format!(
            "ambiguous signal `{query}` (matches: {})",
            matches
                .iter()
                .take(4)
                .map(|(p, _)| p.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        )),
    }
}

/// Parse a human-written value literal (`1`, `'0'`, `"1010"`, `0x2A`, `42`, `true`, `ST_RUN`)
/// into encoded `SmallBytes` matching `info.layout`.
pub fn parse_signal_value_bytes(info: &SignalInfo, raw: &str) -> Result<SmallBytes, String> {
    let t = raw.trim().trim_matches('\'').trim_matches('"');
    let sv = match &info.layout {
        ValueLayout::Logic9 => {
            let ch = t
                .chars()
                .next()
                .ok_or_else(|| format!("empty logic value for `{}`", info.path))?;
            let l9 = Logic9::from_char(ch)
                .ok_or_else(|| format!("invalid std_logic value `{raw}` for `{}`", info.path))?;
            SimVal::Logic(l9)
        }
        ValueLayout::Array {
            left,
            right,
            dir,
            elem,
            ..
        } if matches!(**elem, ValueLayout::Logic9) => {
            let width = (left - right).unsigned_abs() as usize + 1;
            let bits = parse_bits_literal(t, width)
                .ok_or_else(|| format!("invalid vector value `{raw}` for `{}`", info.path))?;
            SimVal::LogicVec {
                bits: SmallBits::from_slice(&bits),
                left: *left,
                dir: *dir,
                right: *right,
                signed: info.is_signed,
            }
        }
        ValueLayout::Scalar { .. } => {
            let v = parse_int_literal(t)
                .ok_or_else(|| format!("invalid integer value `{raw}` for `{}`", info.path))?;
            SimVal::Int(v)
        }
        ValueLayout::Enum { variants } => {
            if info.is_boolean {
                match t.to_ascii_lowercase().as_str() {
                    "true" | "1" => SimVal::Enum(1, "true".to_owned()),
                    "false" | "0" => SimVal::Enum(0, "false".to_owned()),
                    _ => return Err(format!("invalid boolean `{raw}` for `{}`", info.path)),
                }
            } else if is_bit_enum(variants) {
                match t {
                    "1" => SimVal::Enum(1, "'1'".to_owned()),
                    "0" => SimVal::Enum(0, "'0'".to_owned()),
                    _ => return Err(format!("invalid bit `{raw}` for `{}`", info.path)),
                }
            } else if let Some(idx) = variants.iter().position(|v| v.eq_ignore_ascii_case(t)) {
                SimVal::Enum(idx, variants[idx].clone())
            } else if let Ok(idx) = t.parse::<usize>()
                && idx < variants.len()
            {
                SimVal::Enum(idx, variants[idx].clone())
            } else {
                return Err(format!("unknown enum literal `{raw}` for `{}`", info.path));
            }
        }
        _ => {
            return Err(format!(
                "signal `{}` has unsupported layout for direct value force",
                info.path
            ));
        }
    };
    Ok(encode_signal(info, &sv))
}

fn parse_int_literal(t: &str) -> Option<i64> {
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        i64::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
        i64::from_str_radix(bin, 2).ok()
    } else {
        t.parse::<i64>().ok()
    }
}

fn parse_bits_literal(t: &str, width: usize) -> Option<Vec<Logic9>> {
    let cleaned = t.replace('_', "");
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
        .or_else(|| cleaned.strip_prefix("x\""))
        .or_else(|| cleaned.strip_prefix("X\""))
    {
        let hex = hex.trim_end_matches('"');
        let val = u128::from_str_radix(hex, 16).ok()?;
        return Some(u128_to_logic_vec(val, width));
    }
    if cleaned.len() == width && cleaned.chars().all(|c| Logic9::from_char(c).is_some()) {
        return Some(
            cleaned
                .chars()
                .map(|c| Logic9::from_char(c).unwrap())
                .collect(),
        );
    }
    if let Ok(val) = cleaned.parse::<i128>() {
        return Some(u128_to_logic_vec(val as u128, width));
    }
    if !cleaned.is_empty() && cleaned.chars().all(|c| Logic9::from_char(c).is_some()) {
        let mut v: Vec<Logic9> = cleaned
            .chars()
            .map(|c| Logic9::from_char(c).unwrap())
            .collect();
        while v.len() < width {
            v.insert(0, Logic9::Zero);
        }
        v.truncate(width);
        return Some(v);
    }
    None
}

fn u128_to_logic_vec(val: u128, width: usize) -> Vec<Logic9> {
    let mut out = Vec::with_capacity(width);
    for i in (0..width).rev() {
        let bit = if i < 128 { (val >> i) & 1 } else { 0 };
        out.push(if bit != 0 { Logic9::One } else { Logic9::Zero });
    }
    out
}

fn looks_like_clock(path: &str) -> bool {
    let leaf = path.rsplit('.').next().unwrap_or(path).to_ascii_lowercase();
    leaf == "clk"
        || leaf == "clock"
        || leaf.ends_with("_clk")
        || leaf.starts_with("clk_")
        || leaf == "i_clk"
        || leaf == "s_clk"
        || leaf == "aclk"
        || leaf == "pclk"
}

fn format_bytes(info: &SignalInfo, bytes: &[u8]) -> String {
    let val = decode_signal(info, bytes);
    match (&info.layout, &val) {
        (ValueLayout::Enum { variants }, SimVal::Enum(idx, _)) => variants
            .get(*idx)
            .cloned()
            .unwrap_or_else(|| val.to_bit_string()),
        _ => val.to_bit_string(),
    }
}

/// Generate candidate counterfactual byte replacements for `sig` given its current and previous bytes.
fn build_counterfactual_variants(
    info: &SignalInfo,
    curr: &[u8],
    prev: &[u8],
) -> Vec<(String, SmallBytes, bool)> {
    // Returns `(label, replacement_bytes, prefer_force)`
    let mut out: Vec<(String, SmallBytes, bool)> = Vec::new();
    let mut seen: HashSet<Vec<u8>> = HashSet::new();
    seen.insert(curr.to_vec());

    // 1. "Hold previous value" (what if this assignment had NOT updated the signal?)
    if prev != curr && prev.len() == curr.len() && seen.insert(prev.to_vec()) {
        out.push(("hold_prev".to_owned(), SmallBytes::from_slice(prev), false));
        out.push((
            "hold_prev_force".to_owned(),
            SmallBytes::from_slice(prev),
            true,
        ));
    }

    match &info.layout {
        ValueLayout::Logic9 => {
            let flipped = match Logic9::from_byte(curr[0]) {
                Logic9::One => Logic9::Zero,
                _ => Logic9::One,
            };
            let b = SmallBytes::from_slice(&[flipped as u8]);
            if seen.insert(b.as_slice().to_vec()) {
                out.push(("flip_deposit".to_owned(), b.clone(), false));
                out.push(("flip_force".to_owned(), b, true));
            }
        }
        ValueLayout::Array {
            left,
            right,
            dir,
            elem,
            ..
        } if matches!(**elem, ValueLayout::Logic9) => {
            let width = (left - right).unsigned_abs() as usize + 1;
            let val = decode_signal(info, curr);
            // Zero vector
            let zeros = encode_signal(
                info,
                &SimVal::LogicVec {
                    bits: SmallBits::from_slice(&vec![Logic9::Zero; width]),
                    left: *left,
                    dir: *dir,
                    right: *right,
                    signed: info.is_signed,
                },
            );
            if seen.insert(zeros.as_slice().to_vec()) {
                out.push(("zero_deposit".to_owned(), zeros.clone(), false));
                out.push(("zero_force".to_owned(), zeros, true));
            }
            // Arithmetic +/- 1 (catches off-by-one bugs!)
            if let Some(iv) = val.to_int() {
                for (lbl, nv) in [("inc_1", iv.wrapping_add(1)), ("dec_1", iv.wrapping_sub(1))] {
                    let b = encode_signal(
                        info,
                        &SimVal::LogicVec {
                            bits: SmallBits::from_slice(&u128_to_logic_vec(nv as u128, width)),
                            left: *left,
                            dir: *dir,
                            right: *right,
                            signed: info.is_signed,
                        },
                    );
                    if seen.insert(b.as_slice().to_vec()) {
                        out.push((format!("{lbl}_deposit"), b.clone(), false));
                        out.push((format!("{lbl}_force"), b, true));
                    }
                }
            }
            // Per-bit flips for narrow vectors (<= 8 bits)
            if width <= 8 {
                for bit_lsb in 0..width {
                    let byte_idx = width - 1 - bit_lsb;
                    let mut flipped = curr.to_vec();
                    flipped[byte_idx] = match Logic9::from_byte(flipped[byte_idx]) {
                        Logic9::One => Logic9::Zero as u8,
                        _ => Logic9::One as u8,
                    };
                    if seen.insert(flipped.clone()) {
                        out.push((
                            format!("flip_bit{bit_lsb}"),
                            SmallBytes::from_slice(&flipped),
                            false,
                        ));
                    }
                }
            }
        }
        ValueLayout::Scalar { .. } => {
            if let SimVal::Int(iv) = decode_signal(info, curr) {
                for (lbl, nv) in [
                    ("zero", 0i64),
                    ("inc_1", iv.wrapping_add(1)),
                    ("dec_1", iv.wrapping_sub(1)),
                ] {
                    let b = encode_signal(info, &SimVal::Int(nv));
                    if seen.insert(b.as_slice().to_vec()) {
                        out.push((format!("{lbl}_deposit"), b.clone(), false));
                        out.push((format!("{lbl}_force"), b, true));
                    }
                }
            }
        }
        ValueLayout::Enum { variants } if !variants.is_empty() => {
            let cur_ord = curr[0] as usize;
            for (ord, vname) in variants.iter().enumerate().take(6) {
                if ord == cur_ord {
                    continue;
                }
                let b = encode_signal(info, &SimVal::Enum(ord, vname.clone()));
                if seen.insert(b.as_slice().to_vec()) {
                    out.push((format!("enum_{vname}_deposit"), b.clone(), false));
                    out.push((format!("enum_{vname}_force"), b, true));
                }
            }
        }
        _ => {}
    }

    out
}

/// Automatically localize the causal root cause(s) of a failing VHDL testbench using
/// Copy-on-Write counterfactual time-travel interventions.
pub fn run_why_root_cause(
    design: &ElaboratedDesign,
    db: Option<&SourceDb>,
    cfg: &WhyConfig,
) -> Result<WhyReport, String> {
    let t0 = Instant::now();
    let plan = SimPlan::build(design);

    // Pass 1: Run golden simulation with provenance until first error.
    let mut golden = Simulator::with_plan(design, Arc::clone(&plan));
    golden.set_quiet(true);
    golden.enable_provenance();
    let Some(t_fail_fs) = golden.run_until_first_error(cfg.stop_fs) else {
        return Ok(WhyReport {
            top: design.top_name.clone(),
            failed: false,
            fail_time_fs: None,
            fail_message: None,
            original_errors: 0,
            candidates_scanned: 0,
            trials_run: 0,
            wall_ms: t0.elapsed().as_millis() as u64,
            causes: Vec::new(),
        });
    };
    let original_errors = golden.state.errors;
    let fail_message = golden.state.output_lines.last().cloned();

    // Collect candidate causal write events `(time_fs, sig, assign_id)` from provenance.
    let min_t = if cfg.window_fs > 0 {
        t_fail_fs.saturating_sub(cfg.window_fs)
    } else {
        0
    };
    let scope_low = cfg.scope.as_ref().map(|s| s.to_ascii_lowercase());

    // If `--sig` focus signal was specified, restrict to its backward causal slice first.
    let focus_sigs: Option<HashSet<SigId>> = if let Some(ref fsig) = cfg.focus_sig {
        let sid = resolve_signal_path(design, fsig)?;
        let hops = backward_slice(design, db, &golden, sid, Some(t_fail_fs), 128)?;
        let mut set = HashSet::new();
        set.insert(sid);
        for h in hops {
            if let Ok(hs) = resolve_signal_path(design, &h.path) {
                set.insert(hs);
            }
        }
        Some(set)
    } else {
        None
    };

    let mut raw_cands: Vec<(u64, SigId, u32)> = Vec::new();
    let mut dedup_cands: HashSet<(u64, u32)> = HashSet::new();
    if let Some(prov) = golden.state.provenance.as_deref() {
        for ev in prov.events.iter() {
            if ev.time_fs < min_t || ev.time_fs > t_fail_fs {
                continue;
            }
            let info = design.signal(ev.sig);
            if !cfg.include_clocks && looks_like_clock(&info.path) {
                continue;
            }
            if let Some(ref sc) = scope_low
                && !info.path.to_ascii_lowercase().starts_with(sc)
            {
                continue;
            }
            if let Some(ref fset) = focus_sigs
                && !fset.contains(&ev.sig)
            {
                continue;
            }
            // Skip signals with > 64 bytes (e.g. huge BRAM arrays) during single-signal interventions.
            if info.state_bytes > 64 {
                continue;
            }
            if dedup_cands.insert((ev.time_fs, ev.sig.0)) {
                raw_cands.push((ev.time_fs, ev.sig, ev.assign));
            }
        }
    }
    // Sort chronologically (earliest writes first — upstream root causes before downstream symptoms!).
    raw_cands.sort_by_key(|&(t, s, _)| (t, s.0));

    // Pass 2: Fast replay capturing O(1) CoW snapshots right at each unique candidate timestamp.
    let unique_times: BTreeSet<u64> = raw_cands.iter().map(|&(t, _, _)| t).collect();
    let mut snapshots: BTreeMap<u64, SimState> = BTreeMap::new();
    {
        let mut replay = Simulator::with_plan(design, Arc::clone(&plan));
        replay.set_quiet(true);
        for &ts in &unique_times {
            if ts > replay.state.now_fs {
                replay.run_until(ts);
            } else {
                replay.run_delta_cycles();
                replay.state.sync_dirty_bytes(design);
            }
            // Only capture snapshot if we haven't already errored before `ts`!
            if replay.state.errors == 0 && !replay.state.stopped {
                snapshots.insert(ts, replay.snapshot());
            } else if ts == t_fail_fs {
                // Error happened at `t_fail_fs`; capture snapshot right BEFORE `t_fail_fs` if needed.
                break;
            }
        }
    }

    // Pass 3: Fork counterfactual CoW universes for each candidate `(t_cand, sig, assign_id)`.
    let mut trials_run = 0usize;
    let mut causes: Vec<CuringIntervention> = Vec::new();
    let eval_horizon_fs = t_fail_fs.saturating_add(1).min(cfg.stop_fs);
    let max_trials = if cfg.max_trials == 0 { 256 } else { cfg.max_trials };

    'cand_loop: for &(t_cand, sig, assign_id) in &raw_cands {
        let Some(snap) = snapshots.get(&t_cand) else {
            continue;
        };
        let info = design.signal(sig);
        let curr_bytes = snap.sig_bytes(design, sig);
        let prev_bytes = snap.prev_sig_bytes(design, sig);
        let orig_str = format_bytes(info, curr_bytes);
        let variants = build_counterfactual_variants(info, curr_bytes, prev_bytes);

        for (kind_label, new_bytes, use_force) in variants {
            if trials_run >= max_trials {
                break 'cand_loop;
            }
            trials_run += 1;

            let mut cf =
                Simulator::from_snapshot_with_plan(design, Arc::clone(&plan), snap.clone());
            cf.set_quiet(true);
            if use_force {
                cf.force_signal(sig, new_bytes.clone(), Some(eval_horizon_fs));
            } else {
                cf.deposit_signal(sig, new_bytes.clone());
            }

            let err_at_fail = cf.run_until_first_error(eval_horizon_fs);
            if err_at_fail.is_none() && cf.state.errors == 0 {
                // Intervention cured the failure at `t_fail_fs`!
                // Optionally verify whether it stays error-free all the way to `stop_fs`.
                let cured_to_stop = if cfg.verify_to_stop && eval_horizon_fs < cfg.stop_fs {
                    cf.run_until_first_error(cfg.stop_fs).is_none() && cf.state.errors == 0
                } else {
                    true
                };

                let (file, line, col, snippet) = resolve_assign_loc(design, db, assign_id);
                causes.push(CuringIntervention {
                    signal_path: info.path.clone(),
                    sig_id: sig,
                    time_fs: t_cand,
                    intervention_kind: kind_label,
                    original_val: orig_str.clone(),
                    counterfactual_val: format_bytes(info, new_bytes.as_slice()),
                    cured_at_fail: true,
                    cured_to_stop,
                    assign_id,
                    file,
                    line,
                    col,
                    snippet,
                });
                // One clean curing intervention per `(t_cand, sig)` is enough; avoid noisy duplicates!
                break;
            }
        }
    }

    // Rank: `cured_to_stop == true` first, then earliest timestamp (upstream root cause first!),
    // then deeper hierarchy (DUT signals before top-level testbench wires).
    causes.sort_by(|a, b| {
        let a_depth = a.signal_path.matches('.').count();
        let b_depth = b.signal_path.matches('.').count();
        b.cured_to_stop
            .cmp(&a.cured_to_stop)
            .then_with(|| a.time_fs.cmp(&b.time_fs))
            .then_with(|| b_depth.cmp(&a_depth))
            .then_with(|| a.signal_path.cmp(&b.signal_path))
    });

    Ok(WhyReport {
        top: design.top_name.clone(),
        failed: true,
        fail_time_fs: Some(t_fail_fs),
        fail_message,
        original_errors,
        candidates_scanned: raw_cands.len(),
        trials_run,
        wall_ms: t0.elapsed().as_millis() as u64,
        causes,
    })
}

fn resolve_assign_loc(
    design: &ElaboratedDesign,
    db: Option<&SourceDb>,
    assign_id: u32,
) -> (Option<String>, Option<u32>, Option<u32>, Option<String>) {
    if assign_id == NO_ASSIGN {
        return (None, None, None, None);
    }
    let Some(site) = design.assign_site(AssignId(assign_id)) else {
        return (None, None, None, None);
    };
    let Some(db) = db else {
        return (None, None, None, None);
    };
    let (file, line, col) = if let Some((p, lc)) = db.location(site.span) {
        (Some(p.display().to_string()), Some(lc.line), Some(lc.col))
    } else {
        (None, None, None)
    };
    let snippet = db
        .get(site.span.file)
        .map(|f| f.slice(site.span).trim().to_owned());
    (file, line, col, snippet)
}

/// Run an explicit Counterfactual "What-If" simulation comparing Original vs Intervention universe
/// from a shared CoW snapshot, optionally emitting a side-by-side Dual-Universe VCD!
pub fn run_whatif(
    design: &ElaboratedDesign,
    interventions: &[WhatIfIntervention],
    stop_fs: u64,
    emit_dual_vcd: bool,
) -> Result<WhatIfReport, String> {
    if interventions.is_empty() {
        return Err("at least one `--whatif` intervention is required".to_owned());
    }
    let t0 = Instant::now();

    // Resolve and pre-encode every intervention before starting simulation.
    let mut resolved: Vec<(SigId, SmallBytes, u64, Option<u64>, bool)> =
        Vec::with_capacity(interventions.len());
    for iv in interventions {
        let sid = resolve_signal_path(design, &iv.signal_path)?;
        let bytes = parse_signal_value_bytes(design.signal(sid), &iv.value_str)?;
        resolved.push((sid, bytes, iv.at_fs, iv.release_fs, iv.is_deposit));
    }
    resolved.sort_by_key(|x| x.2);

    let plan = SimPlan::build(design);
    let min_at_fs = resolved[0].2;

    // Advance once to `min_at_fs` and fork both universes via O(1) CoW snapshot!
    let mut base = Simulator::with_plan(design, Arc::clone(&plan));
    base.set_quiet(true);
    if min_at_fs > 0 {
        base.run_until(min_at_fs);
    } else {
        base.run_delta_cycles();
        base.state.sync_dirty_bytes(design);
    }
    let fork_snap = base.snapshot();

    // Universe A: Original (unperturbed)
    let mut orig = base;
    let mut orig_samples: Vec<(u64, Vec<(SigId, String)>)> = Vec::new();
    // Universe B: Counterfactual
    let mut cf = Simulator::from_snapshot_with_plan(design, Arc::clone(&plan), fork_snap);
    cf.set_quiet(true);
    let mut cf_samples: Vec<(u64, Vec<(SigId, String)>)> = Vec::new();

    // Collect all small signals (<= 64 bytes) for divergence detection & VCD sampling.
    let tracked_sigs: Vec<SigId> = design
        .signals
        .iter()
        .enumerate()
        .filter(|(_, s)| s.state_bytes > 0 && s.state_bytes <= 64)
        .map(|(i, _)| SigId(i as u32))
        .collect();

    // Helper to apply interventions due at `now_fs`.
    let mut applied = vec![false; resolved.len()];
    let apply_due = |sim: &mut Simulator<'_>, applied: &mut [bool]| {
        let now = sim.state.now_fs;
        for (idx, &(sid, ref bytes, at_fs, rel_fs, is_dep)) in resolved.iter().enumerate() {
            if !applied[idx] && at_fs <= now {
                applied[idx] = true;
                if is_dep {
                    sim.deposit_signal(sid, bytes.clone());
                } else {
                    sim.force_signal(sid, bytes.clone(), rel_fs);
                }
            }
        }
    };

    let sample_state = |sim: &mut Simulator<'_>, out: &mut Vec<(u64, Vec<(SigId, String)>)>| {
        sim.state.sync_dirty_bytes(design);
        let row: Vec<(SigId, String)> = tracked_sigs
            .iter()
            .map(|&sid| (sid, sim.read_signal_str(sid)))
            .collect();
        out.push((sim.state.now_fs, row));
    };

    // Apply interventions due right at `min_at_fs` on `cf`.
    apply_due(&mut cf, &mut applied);
    cf.run_delta_cycles();
    cf.state.sync_dirty_bytes(design);
    orig.state.sync_dirty_bytes(design);

    let mut first_div_fs: Option<u64> = None;
    let check_div = |o: &Simulator<'_>, c: &Simulator<'_>| -> bool {
        tracked_sigs
            .iter()
            .any(|&sid| o.state.sig_bytes(design, sid) != c.state.sig_bytes(design, sid))
    };

    if emit_dual_vcd {
        sample_state(&mut orig, &mut orig_samples);
        sample_state(&mut cf, &mut cf_samples);
    }
    if check_div(&orig, &cf) {
        first_div_fs = Some(orig.state.now_fs);
    }

    // Lockstep time advance between Universe A and Universe B until `stop_fs`.
    loop {
        let next_iv = resolved
            .iter()
            .enumerate()
            .find(|(idx, _)| !applied[*idx])
            .map(|(_, x)| x.2);
        let next_o = orig.state.queue.peek().map(|r| r.0.time_fs);
        let next_c = cf.state.queue.peek().map(|r| r.0.time_fs);
        let next_t = [next_iv, next_o, next_c]
            .into_iter()
            .flatten()
            .min();
        let Some(t) = next_t else {
            break;
        };
        if t > stop_fs {
            break;
        }
        if !orig.state.stopped && orig.state.now_fs < t {
            orig.run_until(t);
        }
        if !cf.state.stopped && cf.state.now_fs < t {
            cf.run_until(t);
        }
        apply_due(&mut cf, &mut applied);
        if !cf.state.stopped {
            cf.run_delta_cycles();
            cf.state.sync_dirty_bytes(design);
        }
        orig.state.sync_dirty_bytes(design);
        if first_div_fs.is_none() && check_div(&orig, &cf) {
            first_div_fs = Some(t);
        }
        if emit_dual_vcd {
            sample_state(&mut orig, &mut orig_samples);
            sample_state(&mut cf, &mut cf_samples);
        }
    }

    // Finish both universes up to `stop_fs`.
    if !orig.state.stopped && orig.state.now_fs < stop_fs {
        orig.run_until(stop_fs);
    }
    if !cf.state.stopped && cf.state.now_fs < stop_fs {
        cf.run_until(stop_fs);
    }
    orig.state.sync_dirty_bytes(design);
    cf.state.sync_dirty_bytes(design);
    if emit_dual_vcd {
        sample_state(&mut orig, &mut orig_samples);
        sample_state(&mut cf, &mut cf_samples);
    }

    let mut diffs_at_stop = Vec::new();
    for &sid in &tracked_sigs {
        let ob = orig.state.sig_bytes(design, sid);
        let cb = cf.state.sig_bytes(design, sid);
        if ob != cb {
            let info = design.signal(sid);
            diffs_at_stop.push(WhatIfSignalDiff {
                path: info.path.clone(),
                orig_val: format_bytes(info, ob),
                whatif_val: format_bytes(info, cb),
            });
        }
    }

    let dual_vcd = if emit_dual_vcd {
        Some(build_dual_universe_vcd(
            design,
            &tracked_sigs,
            &orig_samples,
            &cf_samples,
        ))
    } else {
        None
    };

    let cured = orig.state.errors > 0 && cf.state.errors == 0;
    Ok(WhatIfReport {
        top: design.top_name.clone(),
        stop_fs,
        orig_errors: orig.state.errors,
        orig_stop_reason: orig.state.stop_reason,
        whatif_errors: cf.state.errors,
        whatif_stop_reason: cf.state.stop_reason,
        cured,
        first_div_fs,
        diffs_at_stop,
        orig_last_output: orig.state.output_lines.last().cloned(),
        whatif_last_output: cf.state.output_lines.last().cloned(),
        wall_ms: t0.elapsed().as_millis() as u64,
        dual_vcd,
    })
}

fn vcd_id(mut idx: usize) -> String {
    let mut s = String::new();
    loop {
        let ch = (b'!' + (idx % 94) as u8) as char;
        s.push(ch);
        if idx < 94 {
            break;
        }
        idx = idx / 94 - 1;
    }
    s
}

fn sig_vcd_width(info: &SignalInfo) -> Option<usize> {
    match &info.layout {
        ValueLayout::Logic9 => Some(1),
        ValueLayout::Array {
            left, right, elem, ..
        } if matches!(**elem, ValueLayout::Logic9) => {
            Some((left - right).unsigned_abs() as usize + 1)
        }
        ValueLayout::Enum { variants } if info.is_boolean || is_bit_enum(variants) => Some(1),
        _ => None,
    }
}

fn format_vcd_val(width: usize, val_str: &str, id: &str) -> String {
    let cleaned = val_str.trim().trim_matches('\'').trim_matches('"');
    if width == 1 {
        let ch = match cleaned.to_ascii_lowercase().as_str() {
            "1" | "true" | "h" => '1',
            "0" | "false" | "l" => '0',
            "z" => 'z',
            _ => 'x',
        };
        format!("{ch}{id}")
    } else {
        let mut bits = String::with_capacity(width);
        for c in cleaned.chars() {
            let vc = match c.to_ascii_lowercase() {
                '0' | 'l' => '0',
                '1' | 'h' => '1',
                'z' => 'z',
                _ => 'x',
            };
            bits.push(vc);
        }
        while bits.len() < width {
            bits.insert(0, '0');
        }
        bits.truncate(width);
        format!("b{bits} {id}")
    }
}

/// Emit a clean IEEE-standard Dual-Universe VCD with `orig` and `whatif` scopes side-by-side.
fn build_dual_universe_vcd(
    design: &ElaboratedDesign,
    tracked: &[SigId],
    orig_samples: &[(u64, Vec<(SigId, String)>)],
    cf_samples: &[(u64, Vec<(SigId, String)>)],
) -> String {
    let mut out = String::with_capacity(4096);
    writeln!(out, "$version Forkline Dual-Universe Counterfactual VCD $end").unwrap();
    writeln!(out, "$timescale 1ps $end").unwrap();

    // Filter to VCD-representable logic signals.
    let vcd_sigs: Vec<(SigId, usize, String)> = tracked
        .iter()
        .filter_map(|&sid| {
            let info = design.signal(sid);
            let w = sig_vcd_width(info)?;
            let name = info.path.trim_start_matches('.').replace('.', "_");
            Some((sid, w, name))
        })
        .collect();

    writeln!(out, "$scope module orig $end").unwrap();
    for (i, (_, w, name)) in vcd_sigs.iter().enumerate() {
        writeln!(out, "$var wire {w} {} {name} $end", vcd_id(i * 2)).unwrap();
    }
    writeln!(out, "$upscope $end").unwrap();

    writeln!(out, "$scope module whatif $end").unwrap();
    for (i, (_, w, name)) in vcd_sigs.iter().enumerate() {
        writeln!(out, "$var wire {w} {} {name} $end", vcd_id(i * 2 + 1)).unwrap();
    }
    writeln!(out, "$upscope $end").unwrap();
    writeln!(out, "$enddefinitions $end").unwrap();

    let mut orig_by_t: BTreeMap<u64, &Vec<(SigId, String)>> = BTreeMap::new();
    for (t, row) in orig_samples {
        orig_by_t.insert(*t, row);
    }
    let mut cf_by_t: BTreeMap<u64, &Vec<(SigId, String)>> = BTreeMap::new();
    for (t, row) in cf_samples {
        cf_by_t.insert(*t, row);
    }
    let all_times: BTreeSet<u64> = orig_by_t
        .keys()
        .chain(cf_by_t.keys())
        .copied()
        .collect();

    let mut last_orig: Vec<String> = vec![String::new(); vcd_sigs.len()];
    let mut last_cf: Vec<String> = vec![String::new(); vcd_sigs.len()];

    for t_fs in all_times {
        let mut lines = Vec::new();
        if let Some(orow) = orig_by_t.get(&t_fs) {
            for (i, (sid, w, _)) in vcd_sigs.iter().enumerate() {
                if let Some((_, val)) = orow.iter().find(|(s, _)| s == sid) {
                    let enc = format_vcd_val(*w, val, &vcd_id(i * 2));
                    if last_orig[i] != enc {
                        last_orig[i] = enc.clone();
                        lines.push(enc);
                    }
                }
            }
        }
        if let Some(crow) = cf_by_t.get(&t_fs) {
            for (i, (sid, w, _)) in vcd_sigs.iter().enumerate() {
                if let Some((_, val)) = crow.iter().find(|(s, _)| s == sid) {
                    let enc = format_vcd_val(*w, val, &vcd_id(i * 2 + 1));
                    if last_cf[i] != enc {
                        last_cf[i] = enc.clone();
                        lines.push(enc);
                    }
                }
            }
        }
        if !lines.is_empty() {
            writeln!(out, "#{}", t_fs / 1000).unwrap();
            for l in lines {
                writeln!(out, "{l}").unwrap();
            }
        }
    }
    out
}
