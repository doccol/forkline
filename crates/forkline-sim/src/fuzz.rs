//! CoW State-Snapshotting Coverage-Guided Greybox RTL Fuzzer & Auto-Shrinker (`forkline fuzz`).
//!
//! Boots an elaborated VHDL-2008 DUT past reset **once**, snapshots its live `SimState` (~3 KB CoW),
//! and explores deep state space in parallel across threads using coverage feedback (statements,
//! branches, FSM states, FSM edges, toggles) + HIR-mined magic constants. Whenever a burst unlocks
//! new coverage, the fuzzer snapshots that deep `SimState` into the corpus and mutates forward from
//! there — reaching deep protocol states without re-running reset.
//!
//! On any assertion/PSL failure, runtime trap, `--xguard` unknown output propagation, or `--target`
//! hit, a 3-pass auto-shrinker (binary prefix trim + DDMIN chunk removal + per-port simplification)
//! minimizes the failing sequence and can emit a standalone VHDL-2008 testbench and FST/VCD wave.

use std::collections::HashSet;
use std::fmt::Write as _;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use forkline_base::{Json, SourceDb};
use forkline_elab::{ElaboratedDesign, SigId, SignalInfo, ValueLayout};
use forkline_hir::{Dir, Expr, PortMode};

use crate::bytecode::CompiledProgram;
use crate::platform::Instant;
use crate::coverage::{CoveragePlan, CoverageState, CoverageSummary};
use crate::fst::FstWriter;
use crate::kernel::{SimPlan, Simulator};
use crate::state::{SimState, StopReason};
use crate::value::{Logic9, SimVal, SmallBytes, parse_bit_string_literal};
use crate::wave::VcdWriter;

/// Configuration for a `forkline fuzz` campaign.
#[derive(Clone, Debug)]
pub struct FuzzConfig {
    /// Maximum wall-clock fuzzing budget (in milliseconds). `0` means rely on `max_iters`.
    pub budget_ms: u64,
    /// Maximum total fuzz iterations across all workers (`0` = unlimited until `budget_ms`).
    pub max_iters: usize,
    /// Minimum / maximum cycles mutated per burst from a corpus snapshot.
    pub min_burst_cycles: usize,
    pub max_burst_cycles: usize,
    /// Maximum total depth (in cycles from post-reset `S0`) of any corpus chain.
    pub max_depth_cycles: usize,
    /// Maximum CoW snapshots retained in the corpus.
    pub max_corpus: usize,
    /// Deterministic PRNG seed.
    pub seed: u64,
    /// Worker threads (`0` = auto-detect up to 8).
    pub jobs: usize,
    /// Clock period in femtoseconds (default: `10 ns` = `10_000_000 fs`).
    pub clock_period_fs: u64,
    /// Explicit clock port name (`None` = auto-detect).
    pub clock_port: Option<String>,
    /// Additional secondary clocks `(port_name, ratio_per_primary_cycle)` for multi-clock SoCs
    /// (e.g. `("eclk", 5)` toggles `eclk` 5 times per primary clock period!).
    pub extra_clocks: Vec<(String, usize)>,
    /// Input ports pinned to constant values `(port_name, literal_str)` (e.g. `("i_mode", "01")`)
    /// so fuzzing respects static configuration / protocol mode constraints.
    pub pinned_inputs: Vec<(String, String)>,
    /// Explicit reset port name (`None` = auto-detect).
    pub reset_port: Option<String>,
    /// Override reset polarity (`Some(true)` = active-low, `Some(false)` = active-high, `None` = infer).
    pub reset_active_low: Option<bool>,
    /// Clock cycles to hold reset asserted before taking base snapshot `S0` (default: 2).
    pub reset_cycles: usize,
    /// Flag `'U'`/`'X'`/`'W'`/`'-'` on any top-level `out`/`inout` port after reset as a bug.
    pub xguard: bool,
    /// Optional reachability target (`signal_path=value_str`), e.g. `.dut.r_state=s_error` or `.dut.o_hit=1`.
    pub target: Option<(String, String)>,
    /// Keep fuzzing after finding the first bug to discover multiple distinct bugs.
    pub keep_going: bool,
    /// Maximum distinct findings to collect when `keep_going` is true.
    pub max_findings: usize,
    /// Allow injecting `'X'`/`'Z'` on logic inputs (default: false — 2-state `'0'`/`'1'` stimulus).
    pub fuzz_unknowns: bool,
    /// Disable automatic shrinking (useful for raw speed benchmarking).
    pub no_shrink: bool,
}

impl Default for FuzzConfig {
    fn default() -> Self {
        Self {
            budget_ms: 5_000,
            max_iters: 0,
            min_burst_cycles: 4,
            max_burst_cycles: 24,
            max_depth_cycles: 256,
            max_corpus: 256,
            seed: 0xF024_114E_C0DE_5EED,
            jobs: 0,
            clock_period_fs: 10_000_000, // 10 ns
            clock_port: None,
            extra_clocks: Vec::new(),
            pinned_inputs: Vec::new(),
            reset_port: None,
            reset_active_low: None,
            reset_cycles: 2,
            xguard: false,
            target: None,
            keep_going: false,
            max_findings: 8,
            fuzz_unknowns: false,
            no_shrink: false,
        }
    }
}

/// Kind of fuzzable top-level input port.
#[derive(Clone, Debug)]
pub enum FuzzPortKind {
    Logic1,
    LogicVec {
        width: usize,
        left: i64,
        dir: Dir,
        right: i64,
        signed: bool,
        is_unsigned: bool,
        is_bit_vec: bool,
    },
    Int {
        bytes: usize,
        lo: i64,
        hi: i64,
    },
    Enum {
        variants: Vec<String>,
        is_boolean: bool,
        is_bit: bool,
    },
}

/// Metadata for one fuzzable top-level DUT input port.
#[derive(Clone, Debug)]
pub struct FuzzPort {
    pub sig: SigId,
    pub name: String,
    pub path: String,
    pub kind: FuzzPortKind,
}

/// Concrete input value applied to a single [`FuzzPort`] in one clock cycle.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PortVal {
    Logic(Logic9),
    Bits(Vec<Logic9>),
    Int(i64),
    Enum(usize),
}

impl PortVal {
    fn zero_for(kind: &FuzzPortKind) -> Self {
        match kind {
            FuzzPortKind::Logic1 => PortVal::Logic(Logic9::Zero),
            FuzzPortKind::LogicVec { width, .. } => PortVal::Bits(vec![Logic9::Zero; *width]),
            FuzzPortKind::Int { lo, hi, .. } => {
                if *lo <= 0 && 0 <= *hi {
                    PortVal::Int(0)
                } else {
                    PortVal::Int(*lo)
                }
            }
            FuzzPortKind::Enum { .. } => PortVal::Enum(0),
        }
    }

    fn from_u64(kind: &FuzzPortKind, v: u64) -> Self {
        match kind {
            FuzzPortKind::Logic1 => {
                PortVal::Logic(if (v & 1) != 0 { Logic9::One } else { Logic9::Zero })
            }
            FuzzPortKind::LogicVec { width, .. } => {
                let w = *width;
                let mut bits = Vec::with_capacity(w);
                for i in 0..w {
                    let bit_idx = w - 1 - i;
                    let b = if bit_idx < 64 {
                        ((v >> bit_idx) & 1) != 0
                    } else {
                        // Tile pattern across wide (>64-bit) vectors
                        ((v >> (bit_idx % 64)) & 1) != 0
                    };
                    bits.push(if b { Logic9::One } else { Logic9::Zero });
                }
                PortVal::Bits(bits)
            }
            FuzzPortKind::Int { lo, hi, .. } => {
                let span = (*hi as i128) - (*lo as i128) + 1;
                if span <= 0 {
                    PortVal::Int(*lo)
                } else {
                    let mapped = (*lo as i128) + ((v as i128).rem_euclid(span));
                    PortVal::Int(mapped as i64)
                }
            }
            FuzzPortKind::Enum { variants, .. } => {
                if variants.is_empty() {
                    PortVal::Enum(0)
                } else {
                    PortVal::Enum((v as usize) % variants.len())
                }
            }
        }
    }

    fn encode_bytes(&self, layout: &ValueLayout) -> SmallBytes {
        let mut out: Vec<u8> = Vec::with_capacity(layout.byte_size());
        match (self, layout) {
            (PortVal::Logic(l), ValueLayout::Logic9) => {
                out.push(*l as u8);
            }
            (PortVal::Logic(l), ValueLayout::Enum { variants }) => {
                let idx = if matches!(l, Logic9::One | Logic9::H) {
                    1usize.min(variants.len().saturating_sub(1))
                } else {
                    0
                };
                if variants.len() <= 256 {
                    out.push(idx as u8);
                } else {
                    out.extend_from_slice(&(idx as u32).to_le_bytes());
                }
            }
            (PortVal::Bits(bits), ValueLayout::Array { elem, .. }) => {
                if matches!(**elem, ValueLayout::Logic9) {
                    for &b in bits {
                        out.push(b as u8);
                    }
                } else {
                    for &b in bits {
                        let idx = u8::from(matches!(b, Logic9::One | Logic9::H));
                        out.push(idx);
                    }
                }
            }
            (PortVal::Int(n), ValueLayout::Scalar { bytes, .. }) => {
                let le = n.to_le_bytes();
                let take = (*bytes).min(8);
                out.extend_from_slice(&le[..take]);
            }
            (PortVal::Enum(idx), ValueLayout::Enum { variants }) => {
                if variants.len() <= 256 {
                    out.push((*idx).min(255) as u8);
                } else {
                    out.extend_from_slice(&(*idx as u32).to_le_bytes());
                }
            }
            (PortVal::Enum(idx), ValueLayout::Logic9) => {
                out.push(if *idx != 0 {
                    Logic9::One as u8
                } else {
                    Logic9::Zero as u8
                });
            }
            _ => {
                out.resize(layout.byte_size(), 0);
            }
        }
        SmallBytes::from_slice(&out)
    }

    /// Format as a valid VHDL-2008 literal expression for `--emit-tb`.
    pub fn to_vhdl_literal(&self, kind: &FuzzPortKind) -> String {
        match (self, kind) {
            (PortVal::Logic(l), _) => format!("'{}'", l.to_char()),
            (PortVal::Bits(bits), FuzzPortKind::LogicVec { .. }) => {
                let s: String = bits.iter().map(|b| b.to_char()).collect();
                format!("\"{s}\"")
            }
            (PortVal::Int(n), _) => n.to_string(),
            (PortVal::Enum(idx), FuzzPortKind::Enum { variants, .. }) => variants
                .get(*idx)
                .cloned()
                .unwrap_or_else(|| "0".to_owned()),
            _ => "'0'".to_owned(),
        }
    }
}

/// One clock cycle of stimulus across all fuzzable input ports.
pub type InputFrame = Vec<PortVal>;

/// Kind of hardware bug or reachability event discovered by the fuzzer.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum FuzzFindingKind {
    AssertionFailure { message: String },
    XPropagation { port: String, value: String },
    TargetReached { path: String, value: String },
}

impl FuzzFindingKind {
    pub fn tag(&self) -> &'static str {
        match self {
            FuzzFindingKind::AssertionFailure { .. } => "assertion_failure",
            FuzzFindingKind::XPropagation { .. } => "x_propagation",
            FuzzFindingKind::TargetReached { .. } => "target_reached",
        }
    }

    pub fn summary(&self) -> String {
        match self {
            FuzzFindingKind::AssertionFailure { message } => {
                format!("assertion/runtime failure: {message}")
            }
            FuzzFindingKind::XPropagation { port, value } => {
                format!("unknown (X/U) propagated to output `{port}` = {value}")
            }
            FuzzFindingKind::TargetReached { path, value } => {
                format!("target reached: `{path}` = {value}")
            }
        }
    }

    fn dedup_key(&self) -> String {
        match self {
            FuzzFindingKind::AssertionFailure { message } => {
                // Strip `@ 123 ns` timestamp suffix so the same assertion at different cycles dedups cleanly.
                let base = message
                    .split(" (@ ")
                    .next()
                    .unwrap_or(message.as_str())
                    .trim();
                format!("assert:{base}")
            }
            FuzzFindingKind::XPropagation { port, .. } => format!("xprop:{port}"),
            FuzzFindingKind::TargetReached { path, value } => format!("target:{path}={value}"),
        }
    }
}

/// A minimized failing (or target-reaching) trace found by `forkline fuzz`.
#[derive(Clone, Debug)]
pub struct FuzzFinding {
    pub kind: FuzzFindingKind,
    pub found_at_iter: usize,
    pub original_cycles: usize,
    pub shrunk_cycles: usize,
    pub frames: Vec<InputFrame>,
}

/// Complete report returned by [`run_cow_fuzz_campaign`].
#[derive(Clone, Debug)]
pub struct FuzzReport {
    pub top_entity: String,
    pub clock_port: Option<String>,
    pub reset_port: Option<String>,
    pub reset_active_low: bool,
    pub reset_cycles: usize,
    pub clock_period_fs: u64,
    pub fuzz_ports: Vec<FuzzPort>,
    pub dictionary_size: usize,
    pub iterations: usize,
    pub total_cycles_simulated: u64,
    pub corpus_size: usize,
    pub wall_ms: u64,
    pub initial_coverage: CoverageSummary,
    pub final_coverage: CoverageSummary,
    pub merged_coverage: CoverageState,
    pub findings: Vec<FuzzFinding>,
    pub base_snapshot: SimState,
    /// Deepest / highest-scoring CoW corpus snapshot reached during fuzzing (for concolic handoff).
    pub best_snapshot: SimState,
    /// Full input frame prefix from `base_snapshot` to `best_snapshot`.
    pub best_prefix_frames: Vec<InputFrame>,
    /// Pinned constant inputs `(port_name, vhdl_literal)` applied throughout fuzzing.
    pub pinned_inputs: Vec<(String, String)>,
}

impl FuzzReport {
    pub fn to_json(&self) -> Json {
        let execs_per_sec = if self.wall_ms > 0 {
            (self.iterations as f64) * 1000.0 / (self.wall_ms as f64)
        } else {
            self.iterations as f64
        };
        let cycles_per_sec = if self.wall_ms > 0 {
            (self.total_cycles_simulated as f64) * 1000.0 / (self.wall_ms as f64)
        } else {
            self.total_cycles_simulated as f64
        };
        let findings_json: Vec<Json> = self
            .findings
            .iter()
            .map(|f| {
                let trace: Vec<Json> = f
                    .frames
                    .iter()
                    .enumerate()
                    .map(|(cyc, fr)| {
                        let mut kvs: Vec<(String, Json)> =
                            vec![("cycle".to_owned(), Json::from(cyc))];
                        for (p, v) in self.fuzz_ports.iter().zip(fr.iter()) {
                            kvs.push((p.name.clone(), Json::from(v.to_vhdl_literal(&p.kind))));
                        }
                        Json::Object(kvs)
                    })
                    .collect();
                Json::obj(vec![
                    ("kind", Json::from(f.kind.tag())),
                    ("summary", Json::from(f.kind.summary())),
                    ("found_at_iter", Json::from(f.found_at_iter)),
                    ("original_cycles", Json::from(f.original_cycles)),
                    ("shrunk_cycles", Json::from(f.shrunk_cycles)),
                    ("trace", Json::Array(trace)),
                ])
            })
            .collect();
        Json::obj(vec![
            ("top", Json::from(self.top_entity.as_str())),
            (
                "clock",
                self.clock_port
                    .as_deref()
                    .map(Json::from)
                    .unwrap_or(Json::Null),
            ),
            (
                "reset",
                self.reset_port
                    .as_deref()
                    .map(Json::from)
                    .unwrap_or(Json::Null),
            ),
            ("reset_active_low", Json::Bool(self.reset_active_low)),
            ("reset_cycles", Json::from(self.reset_cycles)),
            ("fuzz_ports", Json::from(self.fuzz_ports.len())),
            ("dictionary_values", Json::from(self.dictionary_size)),
            ("iterations", Json::from(self.iterations)),
            ("total_cycles", Json::UInt(self.total_cycles_simulated)),
            ("corpus_snapshots", Json::from(self.corpus_size)),
            ("wall_ms", Json::UInt(self.wall_ms)),
            ("iters_per_sec", Json::Float(execs_per_sec)),
            ("cycles_per_sec", Json::Float(cycles_per_sec)),
            (
                "initial_coverage",
                cov_summary_to_json(&self.initial_coverage),
            ),
            ("final_coverage", cov_summary_to_json(&self.final_coverage)),
            ("findings_count", Json::from(self.findings.len())),
            ("findings", Json::Array(findings_json)),
        ])
    }
}

fn summarize_cov(cov: &CoverageState) -> CoverageSummary {
    CoverageSummary {
        stmt_hit: cov.stmt_hits.iter().filter(|&&c| c > 0).count(),
        stmt_total: cov.stmt_hits.len(),
        br_hit: cov.branch_hits.iter().filter(|&&c| c > 0).count(),
        br_total: cov.branch_hits.len(),
        tog_hit: cov.toggle_bits.iter().filter(|&&b| (b & 0b11) == 0b11).count(),
        tog_total: cov.toggle_bits.len(),
        fsm_hit: cov.fsm_state_hits.iter().filter(|&&c| c > 0).count()
            + cov.fsm_edge_hits.iter().filter(|&&c| c > 0).count(),
        fsm_total: cov.fsm_state_hits.len() + cov.fsm_edge_hits.len(),
    }
}

fn cov_summary_to_json(c: &CoverageSummary) -> Json {
    Json::obj(vec![
        ("stmt_hit", Json::from(c.stmt_hit)),
        ("stmt_total", Json::from(c.stmt_total)),
        ("br_hit", Json::from(c.br_hit)),
        ("br_total", Json::from(c.br_total)),
        ("fsm_hit", Json::from(c.fsm_hit)),
        ("fsm_total", Json::from(c.fsm_total)),
        ("tog_hit", Json::from(c.tog_hit)),
        ("tog_total", Json::from(c.tog_total)),
    ])
}

/// Deterministic zero-dependency XorShift64* PRNG.
#[derive(Clone, Debug)]
struct FuzzRng(u64);

impl FuzzRng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        })
    }

    #[inline(always)]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    #[inline(always)]
    fn range(&mut self, max_excl: usize) -> usize {
        if max_excl <= 1 {
            return 0;
        }
        (self.next_u64() as usize) % max_excl
    }

    #[inline(always)]
    fn coin(&mut self, numerator: u64, denom: u64) -> bool {
        (self.next_u64() % denom) < numerator
    }
}

struct CorpusEntry {
    parent_id: Option<usize>,
    delta_frames: Vec<InputFrame>,
    total_depth: usize,
    snapshot: SimState,
    /// Structural novelty weight (statements/branches/FSMs unlocked by this snapshot).
    structural_score: u32,
    times_selected: u32,
}

struct SharedFuzzPool {
    corpus: Vec<CorpusEntry>,
    global_cov: CoverageState,
    findings: Vec<FuzzFinding>,
    seen_finding_keys: HashSet<String>,
    total_iters: usize,
    total_cycles: u64,
    stop_early: bool,
}

struct DutHarness {
    clock_sig: Option<(SigId, String)>,
    extra_clocks: Vec<(SigId, String, usize)>,
    reset_sig: Option<(SigId, String)>,
    reset_active_low: bool,
    pinned: Vec<(SigId, String, PortVal, FuzzPortKind)>,
    fuzz_ports: Vec<FuzzPort>,
    out_ports: Vec<(SigId, String)>,
    target_sig: Option<(SigId, String, String)>,
}

fn parse_pinned_port_val(raw: &str, kind: &FuzzPortKind) -> Result<PortVal, String> {
    let s = raw.trim().trim_matches('\'').trim_matches('"');
    match kind {
        FuzzPortKind::Logic1 => {
            let ch = s
                .chars()
                .next()
                .ok_or_else(|| format!("empty logic value `{raw}`"))?;
            let l = Logic9::from_char(ch)
                .ok_or_else(|| format!("invalid logic value `{raw}`"))?;
            Ok(PortVal::Logic(l))
        }
        FuzzPortKind::LogicVec { width, .. } => {
            if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                let v = u64::from_str_radix(hex, 16)
                    .map_err(|_| format!("invalid hex literal `{raw}`"))?;
                Ok(PortVal::from_u64(kind, v))
            } else if s.len() == *width && s.chars().all(|c| Logic9::from_char(c).is_some()) {
                Ok(PortVal::Bits(
                    s.chars().filter_map(Logic9::from_char).collect(),
                ))
            } else if let Ok(v) = s.parse::<u64>() {
                Ok(PortVal::from_u64(kind, v))
            } else {
                Err(format!(
                    "cannot parse `{raw}` for {width}-bit vector port (use binary, decimal, or 0x hex)"
                ))
            }
        }
        FuzzPortKind::Int { lo, hi, .. } => {
            let n = s
                .parse::<i64>()
                .map_err(|_| format!("invalid integer literal `{raw}`"))?;
            Ok(PortVal::Int(n.clamp(*lo, *hi)))
        }
        FuzzPortKind::Enum { variants, .. } => {
            if let Some(idx) = variants.iter().position(|v| v.eq_ignore_ascii_case(s)) {
                Ok(PortVal::Enum(idx))
            } else if let Ok(idx) = s.parse::<usize>()
                && idx < variants.len()
            {
                Ok(PortVal::Enum(idx))
            } else {
                Err(format!("invalid enum value `{raw}` (expected one of {variants:?})"))
            }
        }
    }
}

fn classify_dut_ports(design: &ElaboratedDesign, cfg: &FuzzConfig) -> Result<DutHarness, String> {
    if design.instances.is_empty() {
        return Err("elaborated design has no top-level instance".to_owned());
    }
    let top_inst = &design.instances[0];
    let mut top_in_sigs: Vec<&SignalInfo> = Vec::new();
    let mut out_ports: Vec<(SigId, String)> = Vec::new();
    for &sid in &top_inst.signals {
        let s = design.signal(sid);
        if !s.is_port {
            continue;
        }
        match s.port_mode {
            Some(PortMode::In) => top_in_sigs.push(s),
            Some(PortMode::Out) => out_ports.push((sid, s.display_name.clone())),
            Some(PortMode::InOut) => {
                top_in_sigs.push(s);
                out_ports.push((sid, s.display_name.clone()));
            }
            _ => {}
        }
    }

    let is_1bit = |s: &SignalInfo| -> bool {
        matches!(s.layout, ValueLayout::Logic9)
            || matches!(&s.layout, ValueLayout::Enum { variants } if variants.len() == 2)
    };

    // 1. Identify clock port (explicit override > heuristic name match)
    let clock_sig = if let Some(ref cname) = cfg.clock_port {
        let want = cname.to_ascii_lowercase();
        let found = top_in_sigs.iter().find(|s| {
            s.display_name.eq_ignore_ascii_case(&want) || s.path.eq_ignore_ascii_case(&want)
        });
        match found {
            Some(s) => Some((s.id, s.display_name.clone())),
            None => return Err(format!("clock port `{cname}` not found on top entity")),
        }
    } else {
        top_in_sigs
            .iter()
            .find(|s| {
                if !is_1bit(s) {
                    return false;
                }
                let n = s.display_name.to_ascii_lowercase();
                n == "clk"
                    || n == "clock"
                    || n == "i_clk"
                    || n == "clk_i"
                    || n == "aclk"
                    || n == "sclk"
                    || n == "pclk"
                    || n == "pix_clk"
                    || n.ends_with("_clk")
                    || n.starts_with("clk_")
            })
            .map(|s| (s.id, s.display_name.clone()))
    };

    // 2. Identify reset port (explicit override > heuristic name match)
    let reset_sig = if let Some(ref rname) = cfg.reset_port {
        let want = rname.to_ascii_lowercase();
        let found = top_in_sigs.iter().find(|s| {
            s.display_name.eq_ignore_ascii_case(&want) || s.path.eq_ignore_ascii_case(&want)
        });
        match found {
            Some(s) => Some((s.id, s.display_name.clone())),
            None => return Err(format!("reset port `{rname}` not found on top entity")),
        }
    } else {
        top_in_sigs
            .iter()
            .find(|s| {
                if !is_1bit(s) || clock_sig.as_ref().is_some_and(|(cid, _)| *cid == s.id) {
                    return false;
                }
                let n = s.display_name.to_ascii_lowercase();
                n == "rst"
                    || n == "reset"
                    || n == "rst_n"
                    || n == "rstn"
                    || n == "reset_n"
                    || n == "resetn"
                    || n == "aresetn"
                    || n == "arst_n"
                    || n == "i_rst"
                    || n == "i_rst_n"
                    || n == "i_reset"
                    || n == "rst_i"
                    || n == "rst_ni"
                    || n == "srst"
                    || n.contains("rst")
                    || n.contains("reset")
            })
            .map(|s| (s.id, s.display_name.clone()))
    };

    let reset_active_low = cfg.reset_active_low.unwrap_or_else(|| {
        reset_sig.as_ref().is_some_and(|(_, rname)| {
            let n = rname.to_ascii_lowercase();
            n.ends_with("_n")
                || n.ends_with("rstn")
                || n.ends_with("resetn")
                || n.ends_with("_ni")
                || n.ends_with("_b")
                || n.ends_with("_l")
        })
    });

    // 2b. Resolve optional secondary clocks (`--clock clk2:5`)
    let mut extra_clocks: Vec<(SigId, String, usize)> = Vec::new();
    for (cname, ratio) in &cfg.extra_clocks {
        let want = cname.to_ascii_lowercase();
        let found = top_in_sigs.iter().find(|s| {
            s.display_name.eq_ignore_ascii_case(&want) || s.path.eq_ignore_ascii_case(&want)
        });
        match found {
            Some(s) => extra_clocks.push((s.id, s.display_name.clone(), (*ratio).max(1))),
            None => return Err(format!("secondary clock port `{cname}` not found on top entity")),
        }
    }

    // 3. Collect fuzzable & pinned inputs
    let mut fuzz_ports = Vec::new();
    let mut pinned = Vec::new();
    for s in &top_in_sigs {
        if clock_sig.as_ref().is_some_and(|(cid, _)| *cid == s.id) {
            continue;
        }
        if extra_clocks.iter().any(|(cid, _, _)| *cid == s.id) {
            continue;
        }
        if reset_sig.as_ref().is_some_and(|(rid, _)| *rid == s.id) {
            continue;
        }
        let kind = match &s.layout {
            ValueLayout::Logic9 => FuzzPortKind::Logic1,
            ValueLayout::Array {
                left,
                dir,
                right,
                elem,
                ..
            } if matches!(**elem, ValueLayout::Logic9)
                || matches!(elem.as_ref(), ValueLayout::Enum { variants } if variants.len() == 2 && variants[0].contains('0')) =>
            {
                let width = match dir {
                    Dir::To => (*right - *left + 1).max(0) as usize,
                    Dir::Downto => (*left - *right + 1).max(0) as usize,
                };
                if width == 0 || width > 4096 {
                    continue;
                }
                FuzzPortKind::LogicVec {
                    width,
                    left: *left,
                    dir: *dir,
                    right: *right,
                    signed: s.is_signed,
                    is_unsigned: s.is_unsigned,
                    is_bit_vec: !matches!(**elem, ValueLayout::Logic9),
                }
            }
            ValueLayout::Scalar { bytes, .. } if *bytes <= 8 => {
                let (lo, hi) = s
                    .scalar_range
                    .unwrap_or((i32::MIN as i64, i32::MAX as i64));
                FuzzPortKind::Int {
                    bytes: *bytes,
                    lo,
                    hi,
                }
            }
            ValueLayout::Enum { variants } if !variants.is_empty() => {
                let is_boolean = s.is_boolean
                    || (variants.len() == 2
                        && variants[0].eq_ignore_ascii_case("false")
                        && variants[1].eq_ignore_ascii_case("true"));
                let is_bit = variants.len() == 2
                    && variants[0].trim_matches('\'') == "0"
                    && variants[1].trim_matches('\'') == "1";
                if is_bit {
                    FuzzPortKind::Logic1
                } else {
                    FuzzPortKind::Enum {
                        variants: variants.clone(),
                        is_boolean,
                        is_bit,
                    }
                }
            }
            _ => continue,
        };
        if let Some((_, raw_val)) = cfg.pinned_inputs.iter().find(|(pn, _)| {
            s.display_name.eq_ignore_ascii_case(pn) || s.path.eq_ignore_ascii_case(pn)
        }) {
            let pv = parse_pinned_port_val(raw_val, &kind)?;
            pinned.push((s.id, s.display_name.clone(), pv, kind));
        } else {
            fuzz_ports.push(FuzzPort {
                sig: s.id,
                name: s.display_name.clone(),
                path: s.path.clone(),
                kind,
            });
        }
    }

    // 4. Resolve optional `--target PATH=VAL`
    let target_sig = if let Some((ref tpath, ref tval)) = cfg.target {
        let want = tpath.to_ascii_lowercase();
        let found = design.signals.iter().find(|s| {
            s.path.eq_ignore_ascii_case(&want)
                || s.display_name.eq_ignore_ascii_case(&want)
                || s.path
                    .to_ascii_lowercase()
                    .ends_with(&format!(".{want}"))
        });
        match found {
            Some(s) => Some((s.id, s.path.clone(), tval.clone())),
            None => return Err(format!("target signal `{tpath}` not found in design")),
        }
    } else {
        None
    };

    Ok(DutHarness {
        clock_sig,
        extra_clocks,
        reset_sig,
        reset_active_low,
        pinned,
        fuzz_ports,
        out_ports,
        target_sig,
    })
}

/// Extract magic constants (opcodes, thresholds, bit patterns) directly from the DUT's HIR!
fn extract_hir_constants(design: &ElaboratedDesign) -> Vec<u64> {
    let mut set: HashSet<u64> = HashSet::new();
    // Standard hardware corner-case seed values
    for &v in &[
        0u64,
        1,
        2,
        3,
        4,
        7,
        8,
        15,
        16,
        31,
        32,
        63,
        64,
        127,
        128,
        255,
        256,
        0x55,
        0xAA,
        0x5555,
        0xAAAA,
        0xFFFF,
        0x7FFF_FFFF,
        0x8000_0000,
        0xFFFF_FFFF,
        0x5555_5555_5555_5555,
        0xAAAA_AAAA_AAAA_AAAA,
        u64::MAX,
    ] {
        set.insert(v);
    }
    for fhir in &design.hir_files {
        for expr in &fhir.exprs {
            match &expr.kind {
                Expr::IntLit(n) => {
                    let u = *n as u64;
                    set.insert(u);
                    if *n > 0 {
                        set.insert(u.saturating_sub(1));
                        set.insert(u.saturating_add(1));
                    }
                }
                Expr::BitStringLit(raw) => {
                    if let SimVal::LogicVec { bits, .. } = parse_bit_string_literal(raw)
                        && !bits.is_empty()
                        && bits.len() <= 64
                    {
                        let mut val = 0u64;
                        let mut valid = true;
                        for &b in bits.iter() {
                            val <<= 1;
                            match b {
                                Logic9::One | Logic9::H => val |= 1,
                                Logic9::Zero | Logic9::L => {}
                                _ => {
                                    valid = false;
                                    break;
                                }
                            }
                        }
                        if valid {
                            set.insert(val);
                            set.insert(val.wrapping_sub(1));
                            set.insert(val.wrapping_add(1));
                        }
                    }
                }
                Expr::StringLit(s)
                    if !s.is_empty()
                        && s.len() <= 64
                        && s.bytes().all(|b| b == b'0' || b == b'1' || b == b'_') =>
                {
                    let mut val = 0u64;
                    let mut nbits = 0usize;
                    for b in s.bytes() {
                        if b == b'_' {
                            continue;
                        }
                        val = (val << 1) | u64::from(b == b'1');
                        nbits += 1;
                    }
                    if nbits > 0 && nbits <= 64 {
                        set.insert(val);
                    }
                }
                _ => {}
            }
        }
    }
    let mut out: Vec<u64> = set.into_iter().collect();
    out.sort_unstable();
    out
}

fn drive_bit_sig(sim: &mut Simulator<'_>, design: &ElaboratedDesign, sig: SigId, high: bool) {
    let layout = &design.signal(sig).layout;
    let pv = PortVal::Logic(if high { Logic9::One } else { Logic9::Zero });
    sim.deposit_signal(sig, pv.encode_bytes(layout));
}

fn apply_frame(
    sim: &mut Simulator<'_>,
    design: &ElaboratedDesign,
    ports: &[FuzzPort],
    frame: &[PortVal],
) {
    for (p, v) in ports.iter().zip(frame.iter()) {
        let bytes = v.encode_bytes(&design.signal(p.sig).layout);
        sim.deposit_signal(p.sig, bytes);
    }
}

/// Advance the DUT by one full primary clock cycle (with optional synchronous secondary clock ratios).
fn step_one_cycle(
    sim: &mut Simulator<'_>,
    design: &ElaboratedDesign,
    harness: &DutHarness,
    period_fs: u64,
) {
    if !harness.extra_clocks.is_empty()
        && let Some((clk, _)) = harness.clock_sig.as_ref()
    {
        let max_ratio = harness
            .extra_clocks
            .iter()
            .map(|(_, _, r)| *r)
            .max()
            .unwrap_or(1)
            .max(1);
        let sub_steps = max_ratio * 2;
        let step_fs = (period_fs / sub_steps as u64).max(1);
        let t0 = sim.state.now_fs;
        for step in 0..sub_steps {
            let primary_high = step >= max_ratio;
            drive_bit_sig(sim, design, *clk, primary_high);
            for &(ec, _, ratio) in &harness.extra_clocks {
                let phase = ((step * ratio) / max_ratio) & 1;
                drive_bit_sig(sim, design, ec, phase == 1);
            }
            sim.run_until(t0.saturating_add(step_fs.saturating_mul((step + 1) as u64)));
            if sim.state.stopped {
                return;
            }
        }
        drive_bit_sig(sim, design, *clk, false);
        for &(ec, _, _) in &harness.extra_clocks {
            drive_bit_sig(sim, design, ec, false);
        }
        sim.settle_current_deltas();
        return;
    }
    let half = (period_fs / 2).max(1);
    if let Some((clk, _)) = harness.clock_sig {
        let t0 = sim.state.now_fs;
        drive_bit_sig(sim, design, clk, false);
        sim.run_until(t0.saturating_add(half));
        if sim.state.stopped {
            return;
        }
        drive_bit_sig(sim, design, clk, true);
        sim.run_until(t0.saturating_add(period_fs));
        if sim.state.stopped {
            return;
        }
        drive_bit_sig(sim, design, clk, false);
        sim.settle_current_deltas();
    } else {
        let t0 = sim.state.now_fs;
        sim.settle_current_deltas();
        sim.run_until(t0.saturating_add(period_fs));
    }
}

/// Boot the DUT once through `reset_cycles` and capture the clean post-reset CoW snapshot `S0`.
fn boot_reset_snapshot(
    sim: &mut Simulator<'_>,
    design: &ElaboratedDesign,
    harness: &DutHarness,
    cfg: &FuzzConfig,
) {
    for (psig, _, pv, _) in &harness.pinned {
        sim.deposit_signal(*psig, pv.encode_bytes(&design.signal(*psig).layout));
    }
    let zeros: InputFrame = harness
        .fuzz_ports
        .iter()
        .map(|p| PortVal::zero_for(&p.kind))
        .collect();
    apply_frame(sim, design, &harness.fuzz_ports, &zeros);

    if let Some((rst, _)) = harness.reset_sig {
        // Assert reset
        drive_bit_sig(sim, design, rst, !harness.reset_active_low);
        for _ in 0..cfg.reset_cycles.max(1) {
            step_one_cycle(sim, design, harness, cfg.clock_period_fs);
        }
        // Deassert reset and settle one clean idle cycle
        drive_bit_sig(sim, design, rst, harness.reset_active_low);
        step_one_cycle(sim, design, harness, cfg.clock_period_fs);
    } else {
        // No reset port: settle initial deltas + 1 idle cycle
        step_one_cycle(sim, design, harness, cfg.clock_period_fs);
    }
}

/// Check all enabled hardware bug/reachability oracles after a cycle.
fn check_oracles(
    sim: &mut Simulator<'_>,
    design: &ElaboratedDesign,
    harness: &DutHarness,
    cfg: &FuzzConfig,
    base_errors: usize,
) -> Option<FuzzFindingKind> {
    if sim.state.errors > base_errors || sim.state.stop_reason == StopReason::Fatal {
        let msg = sim
            .state
            .output_lines
            .iter()
            .rev()
            .find(|l| {
                l.contains("Error")
                    || l.contains("Failure")
                    || l.contains("error")
                    || l.contains("failure")
                    || l.contains("PSL")
            })
            .cloned()
            .unwrap_or_else(|| format!("simulation halted with {} errors", sim.state.errors));
        return Some(FuzzFindingKind::AssertionFailure { message: msg });
    }
    if cfg.xguard || harness.target_sig.is_some() {
        sim.state.sync_dirty_bytes(design);
    }
    if cfg.xguard {
        for (sid, pname) in &harness.out_ports {
            let s = sim.read_signal_str(*sid);
            if s.bytes()
                .any(|b| matches!(b, b'U' | b'X' | b'W' | b'-' | b'u' | b'x' | b'w'))
            {
                return Some(FuzzFindingKind::XPropagation {
                    port: pname.clone(),
                    value: s,
                });
            }
        }
    }
    if let Some((tsig, ref tpath, ref want)) = harness.target_sig {
        let cur = sim.read_signal_str(tsig);
        if signal_matches_target(&cur, want) {
            return Some(FuzzFindingKind::TargetReached {
                path: tpath.clone(),
                value: cur,
            });
        }
    }
    None
}

fn signal_matches_target(actual: &str, want: &str) -> bool {
    let a = actual.trim().trim_matches('\'').trim_matches('"');
    let w = want.trim().trim_matches('\'').trim_matches('"');
    if a.eq_ignore_ascii_case(w) {
        return true;
    }
    // Compare numeric values if `want` is decimal/hex (e.g. `255` or `0xFF`) and `actual` is binary
    let parsed_w = if let Some(hex) = w.strip_prefix("0x").or_else(|| w.strip_prefix("0X")) {
        u128::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = w.strip_prefix("0b").or_else(|| w.strip_prefix("0B")) {
        u128::from_str_radix(bin, 2).ok()
    } else {
        w.parse::<u128>().ok()
    };
    if let Some(wn) = parsed_w {
        if a.parse::<u128>() == Ok(wn) {
            return true;
        }
        if !a.is_empty()
            && a.bytes().all(|b| b == b'0' || b == b'1')
            && u128::from_str_radix(a, 2) == Ok(wn)
        {
            return true;
        }
    }
    false
}

/// Measure how many NEW coverage bins `cur` hit relative to `global`.
/// Returns `(total_new_bins, structural_new_bins)` where `structural_new_bins` counts
/// statements, branches, FSM states, and FSM edges (weighted higher than raw toggles).
fn coverage_novelty(cur: &CoverageState, global: &CoverageState) -> (u32, u32) {
    let mut structural = 0u32;
    for (&c, &g) in cur.stmt_hits.iter().zip(global.stmt_hits.iter()) {
        if c > 0 && g == 0 {
            structural += 1;
        }
    }
    for (&c, &g) in cur.branch_hits.iter().zip(global.branch_hits.iter()) {
        if c > 0 && g == 0 {
            structural += 2;
        }
    }
    for (&c, &g) in cur.fsm_state_hits.iter().zip(global.fsm_state_hits.iter()) {
        if c > 0 && g == 0 {
            structural += 4;
        }
    }
    for (&c, &g) in cur.fsm_edge_hits.iter().zip(global.fsm_edge_hits.iter()) {
        if c > 0 && g == 0 {
            structural += 3;
        }
    }
    let mut toggles = 0u32;
    for (&c, &g) in cur.toggle_bits.iter().zip(global.toggle_bits.iter()) {
        let diff = c & !g;
        if diff != 0 {
            toggles += diff.count_ones();
        }
    }
    (structural + toggles, structural)
}

/// Hardware-aware random value generator for one port using HIR dictionary + corner cases.
fn gen_port_val(
    port: &FuzzPort,
    dict: &[u64],
    rng: &mut FuzzRng,
    fuzz_unknowns: bool,
) -> PortVal {
    match &port.kind {
        FuzzPortKind::Logic1 => {
            if fuzz_unknowns && rng.coin(1, 32) {
                PortVal::Logic(if rng.coin(1, 2) { Logic9::X } else { Logic9::Z })
            } else {
                PortVal::Logic(if rng.coin(1, 2) {
                    Logic9::One
                } else {
                    Logic9::Zero
                })
            }
        }
        FuzzPortKind::LogicVec { width, .. } => {
            let mode = rng.range(10);
            if mode < 4 && !dict.is_empty() {
                // 40%: pull directly from HIR-mined magic constant dictionary!
                let dv = dict[rng.range(dict.len())];
                PortVal::from_u64(&port.kind, dv)
            } else if mode == 4 {
                PortVal::Bits(vec![Logic9::Zero; *width])
            } else if mode == 5 {
                PortVal::Bits(vec![Logic9::One; *width])
            } else if mode == 6 {
                // One-hot bit pattern
                let mut bits = vec![Logic9::Zero; *width];
                if *width > 0 {
                    let bit = rng.range(*width);
                    bits[bit] = Logic9::One;
                }
                PortVal::Bits(bits)
            } else {
                // Uniform random bits (arbitrary width)
                let mut bits = Vec::with_capacity(*width);
                let mut word = rng.next_u64();
                for i in 0..*width {
                    if i > 0 && (i & 63) == 0 {
                        word = rng.next_u64();
                    }
                    let b = if fuzz_unknowns && rng.coin(1, 128) {
                        Logic9::X
                    } else if ((word >> (i & 63)) & 1) != 0 {
                        Logic9::One
                    } else {
                        Logic9::Zero
                    };
                    bits.push(b);
                }
                PortVal::Bits(bits)
            }
        }
        FuzzPortKind::Int { lo, hi, .. } => {
            let mode = rng.range(8);
            if mode < 3 && !dict.is_empty() {
                let dv = dict[rng.range(dict.len())];
                // Prefer exact hit if inside [lo, hi], else wrap into range
                let signed = dv as i64;
                if signed >= *lo && signed <= *hi {
                    PortVal::Int(signed)
                } else {
                    PortVal::from_u64(&port.kind, dv)
                }
            } else if mode == 3 {
                PortVal::Int(*lo)
            } else if mode == 4 {
                PortVal::Int(*hi)
            } else if mode == 5 && *lo <= 0 && 0 <= *hi {
                PortVal::Int(0)
            } else {
                PortVal::from_u64(&port.kind, rng.next_u64())
            }
        }
        FuzzPortKind::Enum { variants, .. } => {
            if variants.is_empty() {
                PortVal::Enum(0)
            } else {
                PortVal::Enum(rng.range(variants.len()))
            }
        }
    }
}

/// Mutate a single port value in place (bit flip, +/-1, dictionary overwrite, or fresh value).
fn mutate_port_val(
    cur: &mut PortVal,
    port: &FuzzPort,
    dict: &[u64],
    rng: &mut FuzzRng,
    fuzz_unknowns: bool,
) {
    match (cur, &port.kind) {
        (PortVal::Logic(l), FuzzPortKind::Logic1) => {
            *l = if *l == Logic9::Zero {
                Logic9::One
            } else {
                Logic9::Zero
            };
        }
        (PortVal::Bits(bits), FuzzPortKind::LogicVec { .. }) if !bits.is_empty() => {
            match rng.range(5) {
                0 | 1 => {
                    // Flip 1 random bit
                    let idx = rng.range(bits.len());
                    bits[idx] = if bits[idx] == Logic9::Zero {
                        Logic9::One
                    } else {
                        Logic9::Zero
                    };
                }
                2 if !dict.is_empty() => {
                    let dv = dict[rng.range(dict.len())];
                    if let PortVal::Bits(nb) = PortVal::from_u64(&port.kind, dv) {
                        *bits = nb;
                    }
                }
                3 => {
                    // Increment / decrement low 64 bits
                    let mut v = 0u64;
                    let n = bits.len().min(64);
                    for &b in &bits[bits.len() - n..] {
                        v = (v << 1) | u64::from(b == Logic9::One);
                    }
                    let next = if rng.coin(1, 2) {
                        v.wrapping_add(1)
                    } else {
                        v.wrapping_sub(1)
                    };
                    let blen = bits.len();
                    for i in 0..n {
                        let bit_idx = n - 1 - i;
                        bits[blen - n + i] = if ((next >> bit_idx) & 1) != 0 {
                            Logic9::One
                        } else {
                            Logic9::Zero
                        };
                    }
                }
                _ => {
                    if let PortVal::Bits(nb) = gen_port_val(port, dict, rng, fuzz_unknowns) {
                        *bits = nb;
                    }
                }
            }
        }
        (PortVal::Int(n), FuzzPortKind::Int { lo, hi, .. }) => match rng.range(4) {
            0 => *n = n.saturating_add(1).clamp(*lo, *hi),
            1 => *n = n.saturating_sub(1).clamp(*lo, *hi),
            2 if !dict.is_empty() => {
                if let PortVal::Int(nv) = gen_port_val(port, dict, rng, fuzz_unknowns) {
                    *n = nv;
                }
            }
            _ => {
                if let PortVal::Int(nv) = PortVal::from_u64(&port.kind, rng.next_u64()) {
                    *n = nv;
                }
            }
        },
        (PortVal::Enum(idx), FuzzPortKind::Enum { variants, .. }) if !variants.is_empty() => {
            *idx = rng.range(variants.len());
        }
        (slot, _) => {
            *slot = gen_port_val(port, dict, rng, fuzz_unknowns);
        }
    }
}

/// Generate a hardware-aware burst of `burst_len` input frames.
fn generate_burst(
    ports: &[FuzzPort],
    dict: &[u64],
    seed_frame: Option<&InputFrame>,
    splice_frames: Option<&[InputFrame]>,
    burst_len: usize,
    rng: &mut FuzzRng,
    fuzz_unknowns: bool,
) -> Vec<InputFrame> {
    let mut frames = Vec::with_capacity(burst_len);
    if ports.is_empty() {
        for _ in 0..burst_len {
            frames.push(Vec::new());
        }
        return frames;
    }

    // Strategy selection:
    // 0 = Hold-and-tweak burst (great for handshakes, FIFO fill, multi-cycle protocols)
    // 1 = Per-cycle random + HIR dictionary injection (great for opcode/magic cracking)
    // 2 = Splice from another interesting corpus entry + light mutation
    let strategy = if splice_frames.is_some_and(|s| !s.is_empty()) && rng.coin(1, 4) {
        2
    } else if rng.coin(1, 2) {
        0
    } else {
        1
    };

    match strategy {
        0 => {
            let mut cur: InputFrame = match seed_frame {
                Some(sf) if sf.len() == ports.len() => sf.clone(),
                _ => ports
                    .iter()
                    .map(|p| gen_port_val(p, dict, rng, fuzz_unknowns))
                    .collect(),
            };
            for _ in 0..burst_len {
                // Mutate 1..=2 ports per cycle, holding the rest steady (handshake-friendly!)
                let n_mut = 1 + rng.range(ports.len().min(2));
                for _ in 0..n_mut {
                    let pi = rng.range(ports.len());
                    mutate_port_val(&mut cur[pi], &ports[pi], dict, rng, fuzz_unknowns);
                }
                frames.push(cur.clone());
            }
        }
        1 => {
            for _ in 0..burst_len {
                let frame: InputFrame = ports
                    .iter()
                    .map(|p| gen_port_val(p, dict, rng, fuzz_unknowns))
                    .collect();
                frames.push(frame);
            }
        }
        _ => {
            let src = splice_frames.unwrap();
            let start = rng.range(src.len());
            for i in 0..burst_len {
                let mut fr = src[(start + i) % src.len()].clone();
                if rng.coin(1, 3) && !ports.is_empty() {
                    let pi = rng.range(ports.len());
                    mutate_port_val(&mut fr[pi], &ports[pi], dict, rng, fuzz_unknowns);
                }
                frames.push(fr);
            }
        }
    }
    frames
}

/// Reconstruct the complete sequence of input frames from `S0` to `corpus[entry_idx]` + `tail`.
fn reconstruct_full_frames(
    corpus: &[CorpusEntry],
    entry_idx: usize,
    tail: &[InputFrame],
) -> Vec<InputFrame> {
    let mut chain = Vec::new();
    let mut cur = Some(entry_idx);
    while let Some(idx) = cur {
        chain.push(idx);
        cur = corpus[idx].parent_id;
    }
    chain.reverse();
    let mut full = Vec::new();
    for idx in chain {
        full.extend(corpus[idx].delta_frames.iter().cloned());
    }
    full.extend(tail.iter().cloned());
    full
}

/// Replay `frames` from `base_snapshot` (`S0`) and return the first cycle index (1-based) where
/// the exact finding `want_key` reproduces.
#[allow(clippy::too_many_arguments)]
fn replays_finding(
    sim: &mut Simulator<'_>,
    design: &ElaboratedDesign,
    harness: &DutHarness,
    cfg: &FuzzConfig,
    base_snapshot: &SimState,
    base_errors: usize,
    frames: &[InputFrame],
    want_key: &str,
) -> Option<(usize, FuzzFindingKind)> {
    sim.restore_snapshot_from(base_snapshot);
    for (i, frame) in frames.iter().enumerate() {
        apply_frame(sim, design, &harness.fuzz_ports, frame);
        step_one_cycle(sim, design, harness, cfg.clock_period_fs);
        if let Some(found) = check_oracles(sim, design, harness, cfg, base_errors)
            && found.dedup_key() == want_key
        {
            return Some((i + 1, found));
        }
        if sim.state.stopped {
            break;
        }
    }
    None
}

/// 3-pass automatic shrinker:
/// 1. Exact prefix trim to earliest failing cycle.
/// 2. DDMIN chunk deletion (`chunk = len/2 .. 1`).
/// 3. Per-port zeroing / hold-previous simplification to strip irrelevant stimulus.
#[allow(clippy::too_many_arguments)]
fn shrink_finding(
    sim: &mut Simulator<'_>,
    design: &ElaboratedDesign,
    harness: &DutHarness,
    cfg: &FuzzConfig,
    base_snapshot: &SimState,
    base_errors: usize,
    mut frames: Vec<InputFrame>,
    mut kind: FuzzFindingKind,
) -> (Vec<InputFrame>, FuzzFindingKind) {
    let want_key = kind.dedup_key();

    // Pass 1: Prefix trim to exact earliest failing cycle
    if let Some((earliest, k2)) = replays_finding(
        sim,
        design,
        harness,
        cfg,
        base_snapshot,
        base_errors,
        &frames,
        &want_key,
    ) {
        frames.truncate(earliest);
        kind = k2;
    } else {
        return (frames, kind);
    }

    // Pass 2: DDMIN chunk removal (bounded replay budget so shrinking stays sub-second)
    let mut replay_budget = 256usize;
    let mut chunk = (frames.len() / 2).max(1);
    while frames.len() > 1 && chunk >= 1 && replay_budget > 0 {
        let mut removed_any = false;
        let mut pos = 0usize;
        while pos < frames.len() && replay_budget > 0 {
            let end = (pos + chunk).min(frames.len());
            if end - pos == frames.len() {
                break;
            }
            let mut candidate = Vec::with_capacity(frames.len() - (end - pos));
            candidate.extend_from_slice(&frames[..pos]);
            candidate.extend_from_slice(&frames[end..]);
            replay_budget -= 1;
            if let Some((earliest, k2)) = replays_finding(
                sim,
                design,
                harness,
                cfg,
                base_snapshot,
                base_errors,
                &candidate,
                &want_key,
            ) {
                candidate.truncate(earliest);
                frames = candidate;
                kind = k2;
                removed_any = true;
                // Stay at `pos` since the next chunk shifted left
            } else {
                pos += chunk;
            }
        }
        if !removed_any {
            if chunk == 1 {
                break;
            }
            chunk /= 2;
        } else {
            chunk = chunk.min((frames.len() / 2).max(1));
        }
    }

    // Pass 3: Per-port zeroing (strip irrelevant inputs from remaining cycles)
    let zeros: InputFrame = harness
        .fuzz_ports
        .iter()
        .map(|p| PortVal::zero_for(&p.kind))
        .collect();
    if frames.len() <= 32 && harness.fuzz_ports.len() <= 32 {
        for ci in 0..frames.len() {
            for pi in 0..harness.fuzz_ports.len() {
                if replay_budget == 0 {
                    break;
                }
                if frames[ci][pi] == zeros[pi] {
                    continue;
                }
                let saved = frames[ci][pi].clone();
                frames[ci][pi] = zeros[pi].clone();
                replay_budget -= 1;
                if let Some((earliest, k2)) = replays_finding(
                    sim,
                    design,
                    harness,
                    cfg,
                    base_snapshot,
                    base_errors,
                    &frames,
                    &want_key,
                ) {
                    frames.truncate(earliest);
                    kind = k2;
                    if ci >= frames.len() {
                        break;
                    }
                } else {
                    frames[ci][pi] = saved;
                }
            }
        }
    }

    (frames, kind)
}

/// Run a multi-threaded CoW coverage-guided greybox fuzzing campaign on `design`.
pub fn run_cow_fuzz_campaign(
    design: &ElaboratedDesign,
    db: Option<&SourceDb>,
    cfg: &FuzzConfig,
) -> Result<FuzzReport, String> {
    let t0 = Instant::now();
    let harness = classify_dut_ports(design, cfg)?;
    let dict = extract_hir_constants(design);

    // Precompile SimPlan, CoveragePlan, and coverage-instrumented bytecode ONCE across all workers!
    let plan = SimPlan::build(design);
    let cov_plan = Arc::new(CoveragePlan::build(design, db));
    let mut boot_sim = Simulator::with_plan(design, Arc::clone(&plan));
    boot_sim.set_quiet(true);
    boot_sim.enable_coverage_with_plan(Arc::clone(&cov_plan));
    let cov_bytecode: Option<Arc<CompiledProgram>> = boot_sim.coverage_bytecode().cloned();

    // Boot once through reset and snapshot `S0`
    boot_reset_snapshot(&mut boot_sim, design, &harness, cfg);
    let base_errors = boot_sim.state.errors;
    let initial_cov_state = boot_sim
        .state
        .coverage
        .as_deref()
        .cloned()
        .unwrap_or_else(|| CoverageState::new(&cov_plan, design.fsms.len()));
    let initial_coverage = summarize_cov(&initial_cov_state);
    let base_snapshot = boot_sim.snapshot();

    // Check if reset itself already triggered a failure (e.g. X on output right after reset!)
    let mut initial_findings = Vec::new();
    let mut initial_seen = HashSet::new();
    if let Some(fkind) = check_oracles(&mut boot_sim, design, &harness, cfg, 0) {
        initial_seen.insert(fkind.dedup_key());
        initial_findings.push(FuzzFinding {
            kind: fkind,
            found_at_iter: 0,
            original_cycles: 0,
            shrunk_cycles: 0,
            frames: Vec::new(),
        });
    }

    let root_entry = CorpusEntry {
        parent_id: None,
        delta_frames: Vec::new(),
        total_depth: 0,
        snapshot: base_snapshot.clone(),
        structural_score: 1,
        times_selected: 0,
    };

    let stop_after_reset = !initial_findings.is_empty() && !cfg.keep_going;
    let pool = Arc::new(Mutex::new(SharedFuzzPool {
        corpus: vec![root_entry],
        global_cov: initial_cov_state,
        findings: initial_findings,
        seen_finding_keys: initial_seen,
        total_iters: 0,
        total_cycles: 0,
        stop_early: stop_after_reset,
    }));

    let deadline = if cfg.budget_ms > 0 {
        Some(t0 + Duration::from_millis(cfg.budget_ms))
    } else {
        None
    };
    let effective_max_iters = if cfg.max_iters > 0 {
        cfg.max_iters
    } else if deadline.is_some() {
        usize::MAX
    } else {
        1_000
    };

    let n_workers = if stop_after_reset {
        0
    } else if cfg.jobs > 0 {
        cfg.jobs
    } else {
        crate::platform::available_parallelism_or(4).min(8)
    };

    if n_workers > 0 {
        let harness_ref = &harness;
        let dict_ref = &dict;
        let base_snap_ref = &base_snapshot;

        crate::platform::scope(|s| {
            for wid in 0..n_workers {
                let pool_w = Arc::clone(&pool);
                let plan_w = Arc::clone(&plan);
                let cov_plan_w = Arc::clone(&cov_plan);
                let cov_bc_w = cov_bytecode.clone();
                s.spawn(move || {
                    let mut rng = FuzzRng::new(
                        cfg.seed
                            ^ ((wid as u64).wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                    );
                    let mut sim = Simulator::with_plan(design, plan_w);
                    sim.set_quiet(true);
                    if let Some(bc) = cov_bc_w {
                        sim.attach_precompiled_coverage(cov_plan_w, bc);
                    } else {
                        sim.enable_coverage_with_plan(cov_plan_w);
                    }

                    // Each worker pulls a small batch of iterations per lock to eliminate contention
                    const BATCH: usize = 8;
                    loop {
                        if let Some(dl) = deadline
                            && Instant::now() >= dl
                        {
                            break;
                        }

                        // Select a corpus entry and clone its CoW snapshot (~3 KB!) + optional splice source
                        let (entry_idx, entry_depth, entry_snap, seed_frame, splice_frames, iter_base) = {
                            let mut guard = pool_w.lock().unwrap();
                            if guard.stop_early || guard.total_iters >= effective_max_iters {
                                break;
                            }
                            let n = guard.corpus.len();
                            // Power-scheduled tournament selection (pick best of 3 candidates)
                            let mut chosen = rng.range(n);
                            let score_of = |e: &CorpusEntry| -> f64 {
                                let base = 1.0 + (e.structural_score as f64) * 4.0;
                                base / (1.0 + e.times_selected as f64)
                            };
                            for _ in 0..2 {
                                let cand = rng.range(n);
                                if score_of(&guard.corpus[cand]) > score_of(&guard.corpus[chosen]) {
                                    chosen = cand;
                                }
                            }
                            guard.corpus[chosen].times_selected =
                                guard.corpus[chosen].times_selected.saturating_add(1);
                            let snap = guard.corpus[chosen].snapshot.clone();
                            let depth = guard.corpus[chosen].total_depth;
                            let last_fr = guard.corpus[chosen].delta_frames.last().cloned();
                            let splice = if n > 1 {
                                let si = rng.range(n);
                                if !guard.corpus[si].delta_frames.is_empty() {
                                    Some(guard.corpus[si].delta_frames.clone())
                                } else {
                                    None
                                }
                            } else {
                                None
                            };
                            let it_base = guard.total_iters;
                            (chosen, depth, snap, last_fr, splice, it_base)
                        };

                        let mut local_iters = 0usize;
                        let mut local_cycles = 0u64;
                        let min_b = cfg.min_burst_cycles.max(1);
                        let max_b = cfg.max_burst_cycles.max(min_b);

                        for b_idx in 0..BATCH {
                            if let Some(dl) = deadline
                                && Instant::now() >= dl
                            {
                                break;
                            }
                            if iter_base + b_idx >= effective_max_iters {
                                break;
                            }
                            let burst_len = min_b + rng.range(max_b - min_b + 1);
                            let burst = generate_burst(
                                &harness_ref.fuzz_ports,
                                dict_ref,
                                seed_frame.as_ref(),
                                splice_frames.as_deref(),
                                burst_len,
                                &mut rng,
                                cfg.fuzz_unknowns,
                            );

                            sim.restore_snapshot_from(&entry_snap);
                            let mut hit_finding: Option<(usize, FuzzFindingKind)> = None;
                            let mut executed = 0usize;
                            for (ci, frame) in burst.iter().enumerate() {
                                apply_frame(&mut sim, design, &harness_ref.fuzz_ports, frame);
                                step_one_cycle(&mut sim, design, harness_ref, cfg.clock_period_fs);
                                executed = ci + 1;
                                local_cycles += 1;
                                if let Some(fk) =
                                    check_oracles(&mut sim, design, harness_ref, cfg, base_errors)
                                {
                                    hit_finding = Some((executed, fk));
                                    break;
                                }
                                if sim.state.stopped {
                                    break;
                                }
                            }
                            local_iters += 1;

                            // Check coverage novelty & record findings under the lock
                            let need_shrink: Option<(Vec<InputFrame>, FuzzFindingKind, usize)> = {
                                let mut guard = pool_w.lock().unwrap();
                                if let Some(ref cur_cov) = sim.state.coverage {
                                    let (new_bins, new_struct) =
                                        coverage_novelty(cur_cov, &guard.global_cov);
                                    if new_bins > 0 {
                                        guard.global_cov.merge(cur_cov);
                                        let new_depth = entry_depth + executed;
                                        if hit_finding.is_none()
                                            && !sim.state.stopped
                                            && new_depth <= cfg.max_depth_cycles
                                        {
                                            let new_entry = CorpusEntry {
                                                parent_id: Some(entry_idx),
                                                delta_frames: burst[..executed].to_vec(),
                                                total_depth: new_depth,
                                                snapshot: sim.snapshot(),
                                                structural_score: new_struct.max(1),
                                                times_selected: 0,
                                            };
                                            if guard.corpus.len() < cfg.max_corpus {
                                                guard.corpus.push(new_entry);
                                            } else if new_struct > 0 {
                                                // Evict most-stale non-root entry with lower structural score
                                                if let Some((ev_idx, _)) = guard
                                                    .corpus
                                                    .iter()
                                                    .enumerate()
                                                    .skip(1)
                                                    .max_by_key(|(_, e)| {
                                                        (
                                                            e.times_selected,
                                                            u32::MAX - e.structural_score,
                                                        )
                                                    })
                                                {
                                                    guard.corpus[ev_idx] = new_entry;
                                                }
                                            }
                                        }
                                    }
                                }
                                if let Some((exec_len, fk)) = hit_finding {
                                    let dkey = fk.dedup_key();
                                    if !guard.seen_finding_keys.contains(&dkey)
                                        && guard.findings.len() < cfg.max_findings
                                    {
                                        guard.seen_finding_keys.insert(dkey);
                                        let full = reconstruct_full_frames(
                                            &guard.corpus,
                                            entry_idx,
                                            &burst[..exec_len],
                                        );
                                        let found_iter = guard.total_iters + local_iters;
                                        if !cfg.keep_going {
                                            guard.stop_early = true;
                                        }
                                        Some((full, fk, found_iter))
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            };

                            if let Some((full_frames, fk, found_iter)) = need_shrink {
                                let orig_len = full_frames.len();
                                let (shrunk_frames, shrunk_kind) = if cfg.no_shrink {
                                    (full_frames, fk)
                                } else {
                                    shrink_finding(
                                        &mut sim,
                                        design,
                                        harness_ref,
                                        cfg,
                                        base_snap_ref,
                                        base_errors,
                                        full_frames,
                                        fk,
                                    )
                                };
                                let mut guard = pool_w.lock().unwrap();
                                guard.findings.push(FuzzFinding {
                                    kind: shrunk_kind,
                                    found_at_iter: found_iter,
                                    original_cycles: orig_len,
                                    shrunk_cycles: shrunk_frames.len(),
                                    frames: shrunk_frames,
                                });
                                if !cfg.keep_going || guard.findings.len() >= cfg.max_findings {
                                    guard.stop_early = true;
                                    break;
                                }
                            }
                        }

                        let mut guard = pool_w.lock().unwrap();
                        guard.total_iters += local_iters;
                        guard.total_cycles += local_cycles;
                        if guard.stop_early || guard.total_iters >= effective_max_iters {
                            break;
                        }
                    }
                });
            }
        });
    }

    let wall_ms = t0.elapsed().as_millis() as u64;
    let pool_final = Arc::try_unwrap(pool)
        .ok()
        .expect("all fuzz worker threads joined")
        .into_inner()
        .unwrap();
    let final_coverage = summarize_cov(&pool_final.global_cov);
    let best_idx = pool_final
        .corpus
        .iter()
        .enumerate()
        .max_by_key(|(_, e)| (e.structural_score, e.total_depth))
        .map(|(idx, _)| idx)
        .unwrap_or(0);
    let best_snapshot = pool_final.corpus[best_idx].snapshot.clone();
    let best_prefix_frames = reconstruct_full_frames(&pool_final.corpus, best_idx, &[]);
    let pinned_inputs: Vec<(String, String)> = harness
        .pinned
        .iter()
        .map(|(_, name, pv, kind)| (name.clone(), pv.to_vhdl_literal(kind)))
        .collect();

    Ok(FuzzReport {
        top_entity: design.top_name.clone(),
        clock_port: harness.clock_sig.map(|(_, n)| n),
        reset_port: harness.reset_sig.map(|(_, n)| n),
        reset_active_low: harness.reset_active_low,
        reset_cycles: cfg.reset_cycles,
        clock_period_fs: cfg.clock_period_fs,
        fuzz_ports: harness.fuzz_ports,
        dictionary_size: dict.len(),
        iterations: pool_final.total_iters,
        total_cycles_simulated: pool_final.total_cycles,
        corpus_size: pool_final.corpus.len(),
        wall_ms,
        initial_coverage,
        final_coverage,
        merged_coverage: pool_final.global_cov,
        findings: pool_final.findings,
        base_snapshot,
        best_snapshot,
        best_prefix_frames,
        pinned_inputs,
    })
}

/// Extract concrete 2-state register/signal values from a live CoW `SimState` snapshot
/// for concolic handoff into `forkline-formal` (`FormalConfig::init_state_overrides`).
/// Signals containing `'X'`/`'U'` or wider than 64 bits are skipped so they remain unconstrained (sound).
pub fn snapshot_state_overrides(design: &ElaboratedDesign, state: &SimState) -> Vec<(SigId, u64)> {
    let mut synced = state.clone();
    synced.sync_dirty_bytes(design);
    let mut overrides = Vec::new();
    for (idx, sig) in design.signals.iter().enumerate() {
        let sid = SigId(idx as u32);
        let is_top_input = sig.inst == design.top
            && sig.is_port
            && matches!(sig.port_mode, Some(PortMode::In | PortMode::InOut));
        if is_top_input {
            continue;
        }
        let raw = synced.sig_bytes(design, sid);
        match &sig.layout {
            ValueLayout::Logic9 => {
                if let Some(&b) = raw.first() {
                    match Logic9::from_byte(b) {
                        Logic9::Zero | Logic9::L => overrides.push((sid, 0)),
                        Logic9::One | Logic9::H => overrides.push((sid, 1)),
                        _ => {}
                    }
                }
            }
            ValueLayout::Array { elem, .. }
                if matches!(**elem, ValueLayout::Logic9) && raw.len() <= 64 && !raw.is_empty() =>
            {
                let mut val = 0u64;
                let mut clean = true;
                for &b in raw {
                    val <<= 1;
                    match Logic9::from_byte(b) {
                        Logic9::Zero | Logic9::L => {}
                        Logic9::One | Logic9::H => val |= 1,
                        _ => {
                            clean = false;
                            break;
                        }
                    }
                }
                if clean {
                    overrides.push((sid, val));
                }
            }
            ValueLayout::Scalar { bytes, .. } if *bytes <= 8 && raw.len() >= *bytes => {
                let mut buf = [0u8; 8];
                buf[..*bytes].copy_from_slice(&raw[..*bytes]);
                overrides.push((sid, u64::from_le_bytes(buf)));
            }
            ValueLayout::Enum { variants } if !variants.is_empty() => {
                let ord = if variants.len() <= 256 {
                    raw.first().copied().unwrap_or(0) as u64
                } else if raw.len() >= 4 {
                    u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]) as u64
                } else {
                    0
                };
                if (ord as usize) < variants.len() {
                    overrides.push((sid, ord));
                }
            }
            _ => {}
        }
    }
    overrides
}

/// Simulate a DUT for `sim_cycles` (including reset) and capture a concrete CoW `SimState`
/// snapshot + `(SigId, u64)` state overrides for snapshot-seeded formal verification (`--from-sim-cycles`).
pub fn boot_dut_cycles_snapshot(
    design: &ElaboratedDesign,
    cfg: &FuzzConfig,
    extra_cycles: usize,
) -> Result<(SimState, Vec<(SigId, u64)>), String> {
    let harness = classify_dut_ports(design, cfg)?;
    let mut sim = Simulator::new(design);
    sim.set_quiet(true);
    boot_reset_snapshot(&mut sim, design, &harness, cfg);
    for _ in 0..extra_cycles {
        step_one_cycle(&mut sim, design, &harness, cfg.clock_period_fs);
        if sim.state.stopped {
            break;
        }
    }
    let snap = sim.snapshot();
    let overrides = snapshot_state_overrides(design, &snap);
    Ok((snap, overrides))
}

/// Emit a 100% standalone, compilable VHDL-2008 testbench reproducing a shrunk [`FuzzFinding`].
pub fn emit_fuzz_repro_vhdl(
    design: &ElaboratedDesign,
    report: &FuzzReport,
    finding: &FuzzFinding,
    tb_entity_name: &str,
) -> String {
    let mut out = String::new();
    let half_ns = (report.clock_period_fs / 2_000_000).max(1);
    let _ = writeln!(
        out,
        "-- Auto-generated by `forkline fuzz` (shrunk {} -> {} cycles)",
        finding.original_cycles, finding.shrunk_cycles
    );
    let _ = writeln!(out, "-- Finding: {}", finding.kind.summary());
    let _ = writeln!(out, "library ieee;");
    let _ = writeln!(out, "use ieee.std_logic_1164.all;");
    let _ = writeln!(out, "use ieee.numeric_std.all;");
    let _ = writeln!(out);
    let _ = writeln!(out, "entity {tb_entity_name} is");
    let _ = writeln!(out, "end entity {tb_entity_name};");
    let _ = writeln!(out);
    let _ = writeln!(out, "architecture sim of {tb_entity_name} is");

    let top_inst = &design.instances[0];
    let mut port_map_entries: Vec<(String, String)> = Vec::new();
    for &sid in &top_inst.signals {
        let s = design.signal(sid);
        if !s.is_port {
            continue;
        }
        let pname = &s.display_name;
        let sname = format!("s_{pname}");
        let type_str = vhdl_port_type_decl(s);
        let init_str = vhdl_port_init_expr(s);
        let _ = writeln!(out, "  signal {sname} : {type_str} := {init_str};");
        port_map_entries.push((pname.clone(), sname));
    }

    let _ = writeln!(out, "begin");
    let _ = writeln!(out, "  u_dut : entity work.{}", report.top_entity);
    if !port_map_entries.is_empty() {
        let _ = writeln!(out, "    port map (");
        for (idx, (pname, sname)) in port_map_entries.iter().enumerate() {
            let comma = if idx + 1 < port_map_entries.len() {
                ","
            } else {
                ""
            };
            let _ = writeln!(out, "      {pname} => {sname}{comma}");
        }
        let _ = writeln!(out, "    );");
    } else {
        let _ = writeln!(out, "    ;");
    }

    let _ = writeln!(out);
    let _ = writeln!(out, "  p_repro : process");
    let _ = writeln!(out, "  begin");
    for (pname, lit) in &report.pinned_inputs {
        let _ = writeln!(out, "    s_{pname} <= {lit}; -- pinned input");
    }
    if let Some(ref rst) = report.reset_port {
        let assert_ch = if report.reset_active_low { '0' } else { '1' };
        let deassert_ch = if report.reset_active_low { '1' } else { '0' };
        let _ = writeln!(out, "    -- Reset phase ({} cycles)", report.reset_cycles);
        let _ = writeln!(out, "    s_{rst} <= '{assert_ch}';");
        for _ in 0..report.reset_cycles.max(1) {
            emit_vhdl_cycle(&mut out, report.clock_port.as_deref(), half_ns);
        }
        let _ = writeln!(out, "    s_{rst} <= '{deassert_ch}';");
        emit_vhdl_cycle(&mut out, report.clock_port.as_deref(), half_ns);
    } else {
        emit_vhdl_cycle(&mut out, report.clock_port.as_deref(), half_ns);
    }

    let _ = writeln!(out, "    -- Shrunk failing stimulus ({} cycles)", finding.frames.len());
    for (ci, frame) in finding.frames.iter().enumerate() {
        let _ = writeln!(out, "    -- Cycle {ci}");
        for (p, v) in report.fuzz_ports.iter().zip(frame.iter()) {
            let lit = v.to_vhdl_literal(&p.kind);
            let _ = writeln!(out, "    s_{} <= {lit};", p.name);
        }
        emit_vhdl_cycle(&mut out, report.clock_port.as_deref(), half_ns);
    }

    let _ = writeln!(out, "    wait;");
    let _ = writeln!(out, "  end process;");
    let _ = writeln!(out, "end architecture sim;");
    out
}

fn emit_vhdl_cycle(out: &mut String, clk: Option<&str>, half_ns: u64) {
    if let Some(c) = clk {
        let _ = writeln!(out, "    s_{c} <= '0'; wait for {half_ns} ns;");
        let _ = writeln!(out, "    s_{c} <= '1'; wait for {half_ns} ns;");
        let _ = writeln!(out, "    s_{c} <= '0'; wait for 0 ns;");
    } else {
        let _ = writeln!(out, "    wait for {} ns;", half_ns * 2);
    }
}

fn vhdl_port_type_decl(s: &SignalInfo) -> String {
    match &s.layout {
        ValueLayout::Logic9 => "std_logic".to_owned(),
        ValueLayout::Array {
            left,
            dir,
            right,
            elem,
            ..
        } => {
            let d = if *dir == Dir::Downto { "downto" } else { "to" };
            let base = if !matches!(**elem, ValueLayout::Logic9) {
                "bit_vector"
            } else if s.is_signed {
                "signed"
            } else if s.is_unsigned {
                "unsigned"
            } else {
                "std_logic_vector"
            };
            format!("{base}({left} {d} {right})")
        }
        ValueLayout::Scalar { .. } => "integer".to_owned(),
        ValueLayout::Enum { variants } => {
            if s.is_boolean
                || (variants.len() == 2 && variants[0].eq_ignore_ascii_case("false"))
            {
                "boolean".to_owned()
            } else if variants.len() == 2 && variants[0].trim_matches('\'') == "0" {
                "bit".to_owned()
            } else {
                "std_logic".to_owned()
            }
        }
        ValueLayout::Record { .. } => "std_logic".to_owned(),
    }
}

fn vhdl_port_init_expr(s: &SignalInfo) -> String {
    match &s.layout {
        ValueLayout::Logic9 => "'0'".to_owned(),
        ValueLayout::Array { .. } => "(others => '0')".to_owned(),
        ValueLayout::Scalar { .. } => s.scalar_range.map_or(0, |(lo, hi)| {
            if lo <= 0 && 0 <= hi { 0 } else { lo }
        })
        .to_string(),
        ValueLayout::Enum { variants } => variants
            .first()
            .cloned()
            .unwrap_or_else(|| "'0'".to_owned()),
        ValueLayout::Record { .. } => "'0'".to_owned(),
    }
}

/// Replay a shrunk [`FuzzFinding`] from time 0 (including reset) and write an FST or VCD waveform.
pub fn replay_finding_to_wave(
    design: &ElaboratedDesign,
    cfg: &FuzzConfig,
    finding: &FuzzFinding,
    out_path: &Path,
) -> Result<(), String> {
    let harness = classify_dut_ports(design, cfg)?;
    let mut sim = Simulator::new(design);
    sim.set_quiet(true);
    let is_fst = out_path
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("fst"));
    if is_fst {
        let w = FstWriter::create(out_path, design, 0)
            .map_err(|e| format!("failed to create FST `{}`: {e}", out_path.display()))?;
        sim.attach_fst(w);
    } else {
        let w = VcdWriter::create(out_path, design, 0)
            .map_err(|e| format!("failed to create VCD `{}`: {e}", out_path.display()))?;
        sim.attach_vcd(w);
    }
    boot_reset_snapshot(&mut sim, design, &harness, cfg);
    for frame in &finding.frames {
        apply_frame(&mut sim, design, &harness.fuzz_ports, frame);
        step_one_cycle(&mut sim, design, &harness, cfg.clock_period_fs);
        if sim.state.stopped {
            break;
        }
    }
    sim.finish_wave();
    Ok(())
}
