//! Native Hardware Waveform Replay Engine (`forkline hw-replay`).
//!
//! Parses captured VCD, CSV (SignalTap / Vivado ILA / Saleae), or `probe-capture-1` JSON
//! waveforms in pure `std` Rust and replays them directly in memory against an elaborated
//! VHDL-2008 DUT — pinpointing the exact first hardware-vs-RTL output mismatch in milliseconds,
//! with optional portable VHDL-2008 self-checking testbench export.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::Path;

use forkline_base::Json;
use forkline_elab::{ElaboratedDesign, SigId, ValueLayout};
use forkline_hir::PortMode;

use crate::kernel::Simulator;
use crate::platform::Instant;
use crate::value::{Logic9, SmallBytes, decode_signal};

/// One captured signal with run-length-encoded timestamped bit-string values.
#[derive(Clone, Debug)]
pub struct CaptureSignal {
    pub name: String,
    pub width: usize,
    /// Sorted `(time_fs, bit_string_msb_left)` changes.
    pub changes: Vec<(u64, String)>,
}

impl CaptureSignal {
    /// Value active at or immediately before `time_fs`.
    pub fn value_at(&self, time_fs: u64) -> Option<&str> {
        if self.changes.is_empty() {
            return None;
        }
        match self.changes.binary_search_by_key(&time_fs, |&(t, _)| t) {
            Ok(idx) => Some(self.changes[idx].1.as_str()),
            Err(0) => None,
            Err(idx) => Some(self.changes[idx - 1].1.as_str()),
        }
    }
}

/// Normalized waveform capture (compatible with `probe-capture-1`).
#[derive(Clone, Debug)]
pub struct CaptureData {
    pub format: String, // "vcd" | "csv" | "probe-capture-1"
    pub source: String,
    pub tick_fs: u64,
    pub end_fs: u64,
    pub signals: BTreeMap<String, CaptureSignal>,
    pub sample_times_fs: Vec<u64>,
}

impl CaptureData {
    pub fn to_probe_json(&self) -> Json {
        let sig_entries: Vec<(&str, Json)> = self
            .signals
            .iter()
            .map(|(name, sig)| {
                let ch = sig
                    .changes
                    .iter()
                    .map(|(t, v)| Json::Array(vec![Json::UInt(*t), Json::from(v.as_str())]))
                    .collect();
                (
                    name.as_str(),
                    Json::obj(vec![
                        ("width", Json::from(sig.width)),
                        ("changes", Json::Array(ch)),
                    ]),
                )
            })
            .collect();
        Json::obj(vec![
            ("format", Json::from("probe-capture-1")),
            ("source", Json::from(self.source.as_str())),
            ("fmt", Json::from(self.format.as_str())),
            ("tick_fs", Json::UInt(self.tick_fs)),
            ("end_fs", Json::UInt(self.end_fs)),
            ("signals", Json::obj(sig_entries)),
            (
                "sample_times_fs",
                Json::Array(self.sample_times_fs.iter().map(|&t| Json::UInt(t)).collect()),
            ),
        ])
    }
}

/// Configuration for [`replay_capture_on_dut`].
#[derive(Clone, Debug)]
pub struct HwReplayConfig {
    /// Explicit capture-to-DUT port overrides: `(capture_signal, dut_port)`.
    pub port_map: Vec<(String, String)>,
    /// Skip checking outputs for the first `skip_samples` samples (e.g. reset / pipeline warmup).
    pub skip_samples: usize,
    /// Optional start time (femtoseconds) before which mismatches are ignored.
    pub start_fs: u64,
    /// Maximum mismatch rows to record before stopping early (default 16).
    pub max_mismatches: usize,
    /// Ignore output comparisons when capture value contains `x`/`u`/`z`/`-`.
    pub ignore_unknown_expected: bool,
}

impl Default for HwReplayConfig {
    fn default() -> Self {
        Self {
            port_map: Vec::new(),
            skip_samples: 0,
            start_fs: 0,
            max_mismatches: 16,
            ignore_unknown_expected: true,
        }
    }
}

/// One hardware-capture vs RTL-simulation output mismatch.
#[derive(Clone, Debug)]
pub struct HwMismatch {
    pub sample_idx: usize,
    pub time_fs: u64,
    pub port_name: String,
    pub port_path: String,
    pub capture_signal: String,
    pub expected: String,
    pub actual: String,
}

/// Result of replaying a capture against an elaborated DUT.
#[derive(Clone, Debug)]
pub struct HwReplayReport {
    pub top: String,
    pub ok: bool,
    pub source: String,
    pub format: String,
    pub samples_replayed: usize,
    pub checks_passed: usize,
    pub mapped_inputs: Vec<(String, String)>,
    pub mapped_outputs: Vec<(String, String)>,
    pub unmapped_dut_inputs: Vec<String>,
    pub mismatches: Vec<HwMismatch>,
    pub wall_ms: u64,
}

impl HwReplayReport {
    pub fn to_json(&self) -> Json {
        let map_arr = |v: &[(String, String)]| {
            Json::Array(
                v.iter()
                    .map(|(c, p)| {
                        Json::obj(vec![
                            ("capture", Json::from(c.as_str())),
                            ("port", Json::from(p.as_str())),
                        ])
                    })
                    .collect(),
            )
        };
        let mm_arr = self
            .mismatches
            .iter()
            .map(|m| {
                Json::obj(vec![
                    ("sample", Json::from(m.sample_idx)),
                    ("time_fs", Json::UInt(m.time_fs)),
                    ("time_ns", Json::UInt(m.time_fs / 1_000_000)),
                    ("port", Json::from(m.port_name.as_str())),
                    ("port_path", Json::from(m.port_path.as_str())),
                    ("capture", Json::from(m.capture_signal.as_str())),
                    ("expected", Json::from(m.expected.as_str())),
                    ("actual", Json::from(m.actual.as_str())),
                ])
            })
            .collect();

        Json::obj(vec![
            ("ok", Json::Bool(self.ok)),
            ("top", Json::from(self.top.as_str())),
            ("source", Json::from(self.source.as_str())),
            ("format", Json::from(self.format.as_str())),
            ("samples_replayed", Json::from(self.samples_replayed)),
            ("checks_passed", Json::from(self.checks_passed)),
            ("mapped_inputs", map_arr(&self.mapped_inputs)),
            ("mapped_outputs", map_arr(&self.mapped_outputs)),
            (
                "unmapped_dut_inputs",
                Json::Array(
                    self.unmapped_dut_inputs
                        .iter()
                        .map(|s| Json::from(s.as_str()))
                        .collect(),
                ),
            ),
            ("mismatches_count", Json::from(self.mismatches.len())),
            ("mismatches", Json::Array(mm_arr)),
            ("wall_ms", Json::UInt(self.wall_ms)),
        ])
    }

    pub fn format_human(&self) -> String {
        let mut s = String::new();
        let status = if self.ok { "PASS" } else { "FAIL" };
        let _ = writeln!(
            s,
            "forkline hw-replay `{}` [{}]: {} samples, {} checks passed, {} mapped in / {} mapped out, {} mismatch(es) ({} ms)",
            self.top,
            status,
            self.samples_replayed,
            self.checks_passed,
            self.mapped_inputs.len(),
            self.mapped_outputs.len(),
            self.mismatches.len(),
            self.wall_ms
        );
        for m in &self.mismatches {
            let _ = writeln!(
                s,
                "  [MISMATCH] sample #{} @ {}ns port `{}` (capture `{}`): expected={} got={}",
                m.sample_idx,
                m.time_fs / 1_000_000,
                m.port_name,
                m.capture_signal,
                m.expected,
                m.actual
            );
        }
        s
    }
}

/// Auto-detect and parse a capture file (`.vcd`, `.csv`, or `.json` `probe-capture-1`).
pub fn load_capture_file(
    path: &Path,
    scope: Option<&str>,
    tick_ns: u64,
) -> Result<CaptureData, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    let source = path.display().to_string();
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("")
        .to_ascii_lowercase();
    if ext == "json" || text.trim_start().starts_with('{') {
        parse_capture_json(&text, &source)
    } else if ext == "vcd" || text.contains("$enddefinitions") {
        parse_vcd_capture(&text, &source, scope)
    } else {
        parse_csv_capture(&text, &source, tick_ns.max(1).saturating_mul(1_000_000))
    }
}

/// Parse standard IEEE 1364 VCD text into [`CaptureData`].
/// Maximum signal bitwidth accepted from untrusted VCD/JSON captures (DoS/OOM guard).
const MAX_CAPTURE_SIG_WIDTH: usize = 65_536;

pub fn parse_vcd_capture(
    text: &str,
    source: &str,
    scope_filter: Option<&str>,
) -> Result<CaptureData, String> {
    let timescale_fs = parse_vcd_timescale_fs(text);
    let (head, body) = match text.split_once("$enddefinitions") {
        Some((h, b)) => (h, b),
        None => return Err("invalid VCD: missing `$enddefinitions`".to_owned()),
    };

    let mut scope_stack: Vec<String> = Vec::new();
    let mut vars: HashMap<String, (Vec<String>, usize)> = HashMap::new();

    // Parse header directives `$scope`, `$upscope`, `$var`.
    let tokens: Vec<&str> = head.split_whitespace().collect();
    let mut i = 0;
    while i < tokens.len() {
        match tokens[i] {
            "$scope" => {
                if i + 2 < tokens.len() {
                    scope_stack.push(tokens[i + 2].to_owned());
                }
                while i < tokens.len() && tokens[i] != "$end" {
                    i += 1;
                }
            }
            "$upscope" => {
                scope_stack.pop();
                while i < tokens.len() && tokens[i] != "$end" {
                    i += 1;
                }
            }
            "$var" => {
                if i + 4 < tokens.len() {
                    let vtype = tokens[i + 1];
                    let raw_w: usize = tokens[i + 2].parse().unwrap_or(1).max(1);
                    if raw_w > MAX_CAPTURE_SIG_WIDTH {
                        return Err(format!(
                            "invalid VCD: signal width {raw_w} exceeds maximum ({MAX_CAPTURE_SIG_WIDTH})"
                        ));
                    }
                    let width = raw_w;
                    let id = tokens[i + 3].to_owned();
                    let raw_name = tokens[i + 4].split('[').next().unwrap_or(tokens[i + 4]);
                    if !matches!(vtype, "string" | "real" | "realtime" | "event") {
                        let full = if scope_stack.is_empty() {
                            raw_name.to_ascii_lowercase()
                        } else {
                            format!("{}.{}", scope_stack.join("."), raw_name).to_ascii_lowercase()
                        };
                        let ent = vars.entry(id).or_insert_with(|| (Vec::new(), width));
                        if !ent.0.contains(&full) {
                            ent.0.push(full);
                        }
                    }
                }
                while i < tokens.len() && tokens[i] != "$end" {
                    i += 1;
                }
            }
            _ => {}
        }
        i += 1;
    }

    let mut raw_changes: HashMap<String, Vec<(u64, String)>> = HashMap::new();
    let mut sample_times: BTreeSet<u64> = BTreeSet::new();
    let mut cur_t_fs = 0u64;
    let mut delta_fs = 0u64;
    let mut written_this_delta: BTreeSet<String> = BTreeSet::new();

    for line in body.lines() {
        let ln = line.trim();
        if ln.is_empty() {
            continue;
        }
        if ln == "$end" {
            // End of `$dumpvars` starts post-init delta within the same `#t`.
            if !written_this_delta.is_empty() {
                delta_fs = delta_fs.saturating_add(1);
                written_this_delta.clear();
            }
            continue;
        }
        if ln.starts_with('$') {
            continue;
        }
        if let Some(rest) = ln.strip_prefix('#') {
            if let Ok(raw_t) = rest.trim().parse::<u64>() {
                cur_t_fs = raw_t.saturating_mul(timescale_fs);
                delta_fs = 0;
                written_this_delta.clear();
                sample_times.insert(cur_t_fs);
            }
            continue;
        }
        let first = ln.as_bytes()[0];
        if first == b'b' || first == b'B' {
            if let Some((bits, vid)) = ln[1..].split_once(char::is_whitespace) {
                let vid = vid.trim();
                if let Some((_, w)) = vars.get(vid) {
                    if !written_this_delta.insert(vid.to_owned()) {
                        delta_fs = delta_fs.saturating_add(1);
                        written_this_delta.clear();
                        written_this_delta.insert(vid.to_owned());
                    }
                    let eff_t = cur_t_fs.saturating_add(delta_fs);
                    let norm = normalize_bits(bits, *w);
                    raw_changes.entry(vid.to_owned()).or_default().push((eff_t, norm));
                    sample_times.insert(eff_t);
                }
            }
        } else if matches!(
            first,
            b'0' | b'1' | b'x' | b'X' | b'z' | b'Z' | b'u' | b'U' | b'w' | b'W' | b'l' | b'L' | b'h' | b'H' | b'-'
        ) {
            let vid = &ln[1..];
            if let Some((_, w)) = vars.get(vid) {
                if !written_this_delta.insert(vid.to_owned()) {
                    delta_fs = delta_fs.saturating_add(1);
                    written_this_delta.clear();
                    written_this_delta.insert(vid.to_owned());
                }
                let eff_t = cur_t_fs.saturating_add(delta_fs);
                let ch = (first as char).to_ascii_lowercase().to_string();
                let norm = normalize_bits(&ch, *w);
                raw_changes.entry(vid.to_owned()).or_default().push((eff_t, norm));
                sample_times.insert(eff_t);
            }
        }
    }

    let scope_norm = scope_filter.map(|s| s.trim().trim_matches('.').to_ascii_lowercase());
    let mut signals: BTreeMap<String, CaptureSignal> = BTreeMap::new();
    for (vid, (names, width)) in vars {
        let ch = raw_changes.remove(&vid).unwrap_or_default();
        for name in names {
            if let Some(ref sc) = scope_norm
                && name != *sc && !name.starts_with(&format!("{sc}.")) {
                    continue;
                }
            signals.insert(
                name.clone(),
                CaptureSignal {
                    name,
                    width,
                    changes: ch.clone(),
                },
            );
        }
    }

    let sample_times_fs: Vec<u64> = sample_times.into_iter().collect();
    let end_fs = sample_times_fs.last().copied().unwrap_or(0);
    Ok(CaptureData {
        format: "vcd".to_owned(),
        source: source.to_owned(),
        tick_fs: timescale_fs,
        end_fs,
        signals,
        sample_times_fs,
    })
}

/// Parse CSV waveform capture (SignalTap / Vivado ILA / Saleae / generic CSV).
pub fn parse_csv_capture(text: &str, source: &str, tick_fs: u64) -> Result<CaptureData, String> {
    let mut lines = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'));
    let Some(header_line) = lines.next() else {
        return Err("empty CSV capture".to_owned());
    };
    let headers: Vec<String> = header_line
        .split(',')
        .map(|h| h.trim().trim_matches('"').to_ascii_lowercase())
        .collect();
    if headers.is_empty() {
        return Err("CSV capture has no columns".to_owned());
    }

    // Detect optional time / sample index column in col 0.
    let first_is_time = matches!(
        headers[0].as_str(),
        "time" | "time_ns" | "time_fs" | "time_ps" | "sample" | "sample_in_buffer" | "t" | "cycle"
    );
    let time_scale = match headers[0].as_str() {
        "time_fs" => 1u64,
        "time_ps" => 1_000u64,
        "time_ns" => 1_000_000u64,
        _ => tick_fs,
    };
    let sig_start = usize::from(first_is_time);

    let mut rows: Vec<(u64, Vec<String>)> = Vec::new();
    let mut row_idx = 0u64;
    for line in lines {
        let cols: Vec<String> = line
            .split(',')
            .map(|c| c.trim().trim_matches('"').to_owned())
            .collect();
        if cols.len() <= sig_start {
            continue;
        }
        // Skip Vivado ILA radix row (`Radix - ...`)
        if cols[0].to_ascii_lowercase().starts_with("radix") {
            continue;
        }
        let t_fs = if first_is_time {
            parse_csv_time_fs(&cols[0], time_scale).unwrap_or(row_idx.saturating_mul(tick_fs))
        } else {
            row_idx.saturating_mul(tick_fs)
        };
        rows.push((t_fs, cols));
        row_idx += 1;
    }

    let mut signals: BTreeMap<String, CaptureSignal> = BTreeMap::new();
    for (col, header) in headers.iter().enumerate().skip(sig_start) {
        let col_name = header.clone();
        if col_name.is_empty() {
            continue;
        }
        // Infer width from header `[hi:lo]` or parsed values.
        let mut width = infer_width_from_name(&col_name).unwrap_or(1);
        let mut raw_vals: Vec<(u64, String)> = Vec::with_capacity(rows.len());
        for (t_fs, cols) in &rows {
            if let Some(cell) = cols.get(col) {
                let bits = parse_csv_cell_bits(cell, width);
                width = width.max(bits.len());
                raw_vals.push((*t_fs, bits));
            }
        }
        let mut changes: Vec<(u64, String)> = Vec::new();
        for (t_fs, bits) in raw_vals {
            let norm = normalize_bits(&bits, width);
            if changes.last().is_none_or(|(_, prev)| prev != &norm) {
                changes.push((t_fs, norm));
            }
        }
        let clean_name = col_name.split('[').next().unwrap_or(&col_name).to_owned();
        signals.insert(
            clean_name.clone(),
            CaptureSignal {
                name: clean_name,
                width,
                changes,
            },
        );
    }

    let sample_times_fs: Vec<u64> = rows.iter().map(|(t, _)| *t).collect();
    let end_fs = sample_times_fs.last().copied().unwrap_or(0);
    Ok(CaptureData {
        format: "csv".to_owned(),
        source: source.to_owned(),
        tick_fs,
        end_fs,
        signals,
        sample_times_fs,
    })
}

/// Parse a `probe-capture-1` JSON capture document.
pub fn parse_capture_json(text: &str, source: &str) -> Result<CaptureData, String> {
    let j = Json::parse(text).map_err(|e| format!("invalid capture JSON: {e}"))?;
    let tick_fs = j.get("tick_fs").and_then(Json::as_u64).unwrap_or(1_000_000);
    let mut signals = BTreeMap::new();
    let mut times_set = BTreeSet::new();

    if let Some(Json::Object(entries)) = j.get("signals") {
        for (name, val) in entries {
            let raw_w = val.get("width").and_then(Json::as_u64).unwrap_or(1).max(1) as usize;
            if raw_w > MAX_CAPTURE_SIG_WIDTH {
                return Err(format!(
                    "invalid capture JSON: signal `{name}` width {raw_w} exceeds maximum ({MAX_CAPTURE_SIG_WIDTH})"
                ));
            }
            let width = raw_w;
            let mut changes = Vec::new();
            if let Some(Json::Array(arr)) = val.get("changes") {
                for pair in arr {
                    if let Json::Array(items) = pair
                        && items.len() >= 2 {
                            let t = items[0].as_u64().unwrap_or(0);
                            let v = items[1].as_str().unwrap_or("0");
                            changes.push((t, normalize_bits(v, width)));
                            times_set.insert(t);
                        }
                }
            }
            signals.insert(
                name.to_ascii_lowercase(),
                CaptureSignal {
                    name: name.to_ascii_lowercase(),
                    width,
                    changes,
                },
            );
        }
    }

    let sample_times_fs: Vec<u64> = if let Some(Json::Array(arr)) = j.get("sample_times_fs") {
        arr.iter().filter_map(Json::as_u64).collect()
    } else {
        times_set.into_iter().collect()
    };
    let end_fs = sample_times_fs.last().copied().unwrap_or(0);
    Ok(CaptureData {
        format: "probe-capture-1".to_owned(),
        source: source.to_owned(),
        tick_fs,
        end_fs,
        signals,
        sample_times_fs,
    })
}

/// Replay `capture` directly in memory against `design` (whose top entity is the DUT).
pub fn replay_capture_on_dut(
    design: &ElaboratedDesign,
    capture: &CaptureData,
    cfg: &HwReplayConfig,
) -> HwReplayReport {
    let t0 = Instant::now();
    let top_inst = &design.instances[design.top.0 as usize];

    // Map capture signals to DUT top-level ports.
    let explicit_by_port: HashMap<String, String> = cfg
        .port_map
        .iter()
        .map(|(cap, port)| (port.to_ascii_lowercase(), cap.to_ascii_lowercase()))
        .collect();

    let mut mapped_in: Vec<(String, SigId, String)> = Vec::new();
    let mut mapped_out: Vec<(String, SigId, String)> = Vec::new();
    let mut unmapped_in: Vec<String> = Vec::new();

    for port in &top_inst.ports {
        let port_low = port.name.to_ascii_lowercase();
        let cap_hit = if let Some(explicit_cap) = explicit_by_port.get(&port_low) {
            find_capture_sig(capture, explicit_cap)
        } else {
            find_capture_sig_for_port(capture, &port_low)
        };
        match port.mode {
            PortMode::In => {
                if let Some(cname) = cap_hit {
                    mapped_in.push((cname, port.sig_id, port.name.clone()));
                } else {
                    unmapped_in.push(port.name.clone());
                }
            }
            PortMode::Out | PortMode::InOut => {
                if let Some(cname) = cap_hit {
                    mapped_out.push((cname, port.sig_id, port.name.clone()));
                }
            }
            _ => {}
        }
    }

    let mut sim = Simulator::new(design);
    sim.set_quiet(true);

    let mut mismatches: Vec<HwMismatch> = Vec::new();
    let mut checks_passed = 0usize;
    let mut samples_replayed = 0usize;

    for (sample_idx, &t_fs) in capture.sample_times_fs.iter().enumerate() {
        samples_replayed += 1;
        sim.state.now_fs = t_fs;
        sim.state.delta = 0;

        // Drive mapped DUT input ports with realistic setup/hold ordering:
        // If a clock port rises at `t_fs`, apply the clock rising edge first while other inputs
        // still hold their pre-edge (setup) values (since VCD collapses delta-1+ TB updates
        // into the same `#t` block), settle the clocked flip-flops, then apply remaining inputs.
        let mut clock_rose = false;
        for (cap_name, sig_id, port_name) in &mapped_in {
            if !is_clock_port_name(port_name) {
                continue;
            }
            if let Some(csig) = capture.signals.get(cap_name)
                && let Some(bits) = csig.value_at(t_fs) {
                    let prev_one = sim.state.sig_bytes(design, *sig_id).first().copied()
                        == Some(Logic9::One as u8);
                    let next_one = bits.ends_with('1');
                    if !prev_one && next_one {
                        let info = design.signal(*sig_id);
                        sim.deposit_signal(*sig_id, bits_to_sig_bytes(info, bits));
                        clock_rose = true;
                    }
                }
        }
        if clock_rose {
            let _ = sim.settle_current_deltas();
        }
        for (cap_name, sig_id, _) in &mapped_in {
            if let Some(csig) = capture.signals.get(cap_name)
                && let Some(bits) = csig.value_at(t_fs) {
                    let info = design.signal(*sig_id);
                    let bytes = bits_to_sig_bytes(info, bits);
                    sim.deposit_signal(*sig_id, bytes);
                }
        }
        let _ = sim.settle_current_deltas();

        if sample_idx < cfg.skip_samples || t_fs < cfg.start_fs {
            continue;
        }

        // Check all mapped DUT output ports against capture at `t_fs`.
        for (cap_name, sig_id, port_name) in &mapped_out {
            let Some(csig) = capture.signals.get(cap_name) else {
                continue;
            };
            let Some(exp_raw) = csig.value_at(t_fs) else {
                continue;
            };
            if cfg.ignore_unknown_expected
                && exp_raw.bytes().any(|b| !matches!(b, b'0' | b'1'))
            {
                continue;
            }
            let info = design.signal(*sig_id);
            let actual_raw = decode_signal(info, sim.state.sig_bytes(design, *sig_id))
                .to_bit_string()
                .to_ascii_lowercase();
            let width = actual_raw.len().max(exp_raw.len());
            let exp_norm = normalize_bits(exp_raw, width);
            let act_norm = normalize_bits(&actual_raw, width);
            if exp_norm == act_norm {
                checks_passed += 1;
            } else {
                mismatches.push(HwMismatch {
                    sample_idx,
                    time_fs: t_fs,
                    port_name: port_name.clone(),
                    port_path: info.path.clone(),
                    capture_signal: cap_name.clone(),
                    expected: exp_norm,
                    actual: act_norm,
                });
                if mismatches.len() >= cfg.max_mismatches {
                    break;
                }
            }
        }
        if mismatches.len() >= cfg.max_mismatches {
            break;
        }
    }

    let ok = mismatches.is_empty();
    HwReplayReport {
        top: design.top_name.clone(),
        ok,
        source: capture.source.clone(),
        format: capture.format.clone(),
        samples_replayed,
        checks_passed,
        mapped_inputs: mapped_in
            .into_iter()
            .map(|(c, _, p)| (c, p))
            .collect(),
        mapped_outputs: mapped_out
            .into_iter()
            .map(|(c, _, p)| (c, p))
            .collect(),
        unmapped_dut_inputs: unmapped_in,
        mismatches,
        wall_ms: t0.elapsed().as_millis() as u64,
    }
}

/// Emit a portable, self-checking VHDL-2008 regression testbench for `capture` on `design`
/// (runnable on Forkline, Questa/ModelSim Starter, GHDL, and NVC).
pub fn emit_hw_replay_tb_vhdl(
    design: &ElaboratedDesign,
    capture: &CaptureData,
    report: &HwReplayReport,
    tb_name: &str,
) -> String {
    let top_inst = &design.instances[design.top.0 as usize];
    let in_map: HashMap<String, String> = report
        .mapped_inputs
        .iter()
        .map(|(c, p)| (p.to_ascii_lowercase(), c.clone()))
        .collect();
    let out_map: HashMap<String, String> = report
        .mapped_outputs
        .iter()
        .map(|(c, p)| (p.to_ascii_lowercase(), c.clone()))
        .collect();

    let mut out = String::with_capacity(4096);
    let _ = writeln!(out, "-- Generated by Forkline Native hw-replay (portable VHDL-2008)");
    let _ = writeln!(out, "library ieee;");
    let _ = writeln!(out, "use ieee.std_logic_1164.all;");
    let _ = writeln!(out, "use ieee.numeric_std.all;\n");
    let _ = writeln!(out, "entity {tb_name} is");
    let _ = writeln!(out, "end entity {tb_name};\n");
    let _ = writeln!(out, "architecture sim of {tb_name} is");

    for port in &top_inst.ports {
        let info = design.signal(port.sig_id);
        let ty = vhdl_port_type(info);
        let _ = writeln!(out, "  signal s_{} : {};", port.name, ty);
    }
    let _ = writeln!(out, "begin");
    let _ = writeln!(out, "  u_dut : entity work.{}", design.top_name);
    let _ = writeln!(out, "    port map (");
    for (idx, port) in top_inst.ports.iter().enumerate() {
        let comma = if idx + 1 < top_inst.ports.len() { "," } else { "" };
        let _ = writeln!(out, "      {} => s_{}{comma}", port.name, port.name);
    }
    let _ = writeln!(out, "    );\n");

    let _ = writeln!(out, "  p_replay : process");
    let _ = writeln!(out, "  begin");
    let mut prev_t = 0u64;
    for (si, &t_fs) in capture.sample_times_fs.iter().enumerate() {
        let dt_fs = t_fs.saturating_sub(prev_t);
        if dt_fs > 0 {
            let _ = writeln!(out, "    wait for {dt_fs} fs;");
        }
        prev_t = t_fs;
        for port in &top_inst.ports {
            let pl = port.name.to_ascii_lowercase();
            if let Some(cname) = in_map.get(&pl)
                && let Some(csig) = capture.signals.get(cname)
                    && let Some(bits) = csig.value_at(t_fs) {
                        let lit = vhdl_literal(design.signal(port.sig_id), bits);
                        let _ = writeln!(out, "    s_{} <= {lit};", port.name);
                    }
        }
        // Settle delta-cycle chain (port_in -> clocked proc -> output combinational/port_out)
        // portably across IEEE 1076 simulators (Forkline, NVC, GHDL).
        let _ = writeln!(out, "    for d in 1 to 4 loop wait for 0 fs; end loop;");
        for port in &top_inst.ports {
            let pl = port.name.to_ascii_lowercase();
            if let Some(cname) = out_map.get(&pl)
                && let Some(csig) = capture.signals.get(cname)
                    && let Some(bits) = csig.value_at(t_fs)
                        && bits.bytes().all(|b| matches!(b, b'0' | b'1')) {
                            let lit = vhdl_literal(design.signal(port.sig_id), bits);
                            let _ = writeln!(
                                out,
                                "    assert s_{} = {lit} report \"hw-replay mismatch at sample {si} on {}\" severity error;",
                                port.name, port.name
                            );
                        }
        }
    }
    let _ = writeln!(out, "    report \"HW_REPLAY PASS\";");
    let _ = writeln!(out, "    wait;");
    let _ = writeln!(out, "  end process;");
    let _ = writeln!(out, "end architecture sim;");
    out
}

fn parse_vcd_timescale_fs(text: &str) -> u64 {
    let Some(idx) = text.find("$timescale") else {
        return 1_000_000; // default 1 ns
    };
    let rest = &text[idx + "$timescale".len()..];
    let end = rest.find("$end").unwrap_or(rest.len());
    let chunk = rest[..end].trim();
    let mut digits = String::new();
    let mut unit = String::new();
    for ch in chunk.chars() {
        if ch.is_ascii_digit() {
            digits.push(ch);
        } else if ch.is_ascii_alphabetic() {
            unit.push(ch.to_ascii_lowercase());
        }
    }
    let mult: u64 = digits.parse().unwrap_or(1).max(1);
    let unit_fs: u64 = match unit.as_str() {
        "fs" => 1,
        "ps" => 1_000,
        "ns" => 1_000_000,
        "us" => 1_000_000_000,
        "ms" => 1_000_000_000_000,
        "s" => 1_000_000_000_000_000,
        _ => 1_000_000,
    };
    mult.saturating_mul(unit_fs)
}

fn parse_csv_time_fs(cell: &str, default_scale: u64) -> Option<u64> {
    let s = cell.trim().to_ascii_lowercase();
    if let Ok(n) = s.parse::<u64>() {
        return Some(n.saturating_mul(default_scale));
    }
    if let Ok(f) = s.parse::<f64>() {
        return Some((f * default_scale as f64).max(0.0) as u64);
    }
    None
}

fn infer_width_from_name(name: &str) -> Option<usize> {
    let (_, br) = name.split_once('[')?;
    let inside = br.strip_suffix(']')?;
    let (a, b) = inside.split_once(':')?;
    let hi: i64 = a.trim().parse().ok()?;
    let lo: i64 = b.trim().parse().ok()?;
    Some((hi - lo).unsigned_abs() as usize + 1)
}

fn parse_csv_cell_bits(cell: &str, hint_width: usize) -> String {
    let s = cell.trim().to_ascii_lowercase();
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("x\"")) {
        let hex = hex.trim_end_matches('"');
        let mut out = String::with_capacity(hex.len() * 4);
        for ch in hex.chars() {
            if let Some(d) = ch.to_digit(16) {
                let _ = write!(out, "{d:04b}");
            } else {
                out.push_str("xxxx");
            }
        }
        return normalize_bits(&out, hint_width.max(out.len()));
    }
    if s.bytes().all(|b| matches!(b, b'0' | b'1' | b'x' | b'z' | b'u' | b'-')) && !s.is_empty() {
        return s;
    }
    if let Ok(n) = s.parse::<u64>() {
        let w = hint_width.max(1);
        let bin = format!("{n:b}");
        return normalize_bits(&bin, w);
    }
    "x".repeat(hint_width.max(1))
}

fn normalize_bits(raw: &str, width: usize) -> String {
    let w = width.max(1);
    let clean: String = raw
        .trim()
        .trim_start_matches(['b', 'B'])
        .chars()
        .filter(|&c| c != '_')
        .map(|c| c.to_ascii_lowercase())
        .collect();
    if clean.len() == w {
        clean
    } else if clean.len() > w {
        clean[clean.len() - w..].to_owned()
    } else {
        let pad = match clean.chars().next() {
            Some('x') => 'x',
            Some('z') => 'z',
            Some('u') => 'u',
            _ => '0',
        };
        let mut out = String::with_capacity(w);
        for _ in 0..(w - clean.len()) {
            out.push(pad);
        }
        out.push_str(&clean);
        out
    }
}

fn find_capture_sig(capture: &CaptureData, want: &str) -> Option<String> {
    if capture.signals.contains_key(want) {
        return Some(want.to_owned());
    }
    capture
        .signals
        .keys()
        .find(|k| k.ends_with(&format!(".{want}")))
        .cloned()
}

fn find_capture_sig_for_port(capture: &CaptureData, port_low: &str) -> Option<String> {
    if capture.signals.contains_key(port_low) {
        return Some(port_low.to_owned());
    }
    if let Some(hit) = capture
        .signals
        .keys()
        .find(|k| k.rsplit('.').next() == Some(port_low))
    {
        return Some(hit.clone());
    }
    let stripped = strip_dir_prefix(port_low);
    capture
        .signals
        .keys()
        .find(|k| {
            let leaf = k.rsplit('.').next().unwrap_or(k.as_str());
            strip_dir_prefix(leaf) == stripped
        })
        .cloned()
}

fn is_clock_port_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    low == "clk" || low == "i_clk" || low.ends_with("_clk") || low.contains("clock")
}

fn strip_dir_prefix(s: &str) -> &str {
    for pfx in ["i_", "o_", "io_", "s_", "r_"] {
        if let Some(rest) = s.strip_prefix(pfx) {
            return rest;
        }
    }
    s
}

fn bits_to_sig_bytes(info: &forkline_elab::SignalInfo, bits: &str) -> SmallBytes {
    let len = info.state_bytes.max(1);
    let mut out = SmallBytes::zeroed(len);
    match &info.layout {
        ValueLayout::Logic9 => {
            let ch = bits.chars().last().unwrap_or('u').to_ascii_uppercase();
            out[0] = Logic9::from_char(ch).unwrap_or(Logic9::X) as u8;
        }
        ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9) => {
            let norm = normalize_bits(bits, len);
            for (i, ch) in norm.chars().take(len).enumerate() {
                out[i] = Logic9::from_char(ch.to_ascii_uppercase()).unwrap_or(Logic9::X) as u8;
            }
        }
        ValueLayout::Scalar { .. } => {
            let val = u64::from_str_radix(bits, 2).unwrap_or(0) as i64;
            let le = val.to_le_bytes();
            let k = len.min(8);
            out[..k].copy_from_slice(&le[..k]);
        }
        _ => {}
    }
    out
}

fn vhdl_port_type(info: &forkline_elab::SignalInfo) -> String {
    match &info.layout {
        ValueLayout::Logic9 => "std_logic".to_owned(),
        ValueLayout::Array { left, right, elem, .. } if matches!(**elem, ValueLayout::Logic9) => {
            if info.is_signed {
                format!("signed({left} downto {right})")
            } else {
                format!("std_logic_vector({left} downto {right})")
            }
        }
        _ => format!("std_logic_vector({} downto 0)", info.state_bytes.saturating_sub(1)),
    }
}

fn vhdl_literal(info: &forkline_elab::SignalInfo, bits: &str) -> String {
    match &info.layout {
        ValueLayout::Logic9 => {
            let c = bits.chars().last().unwrap_or('0').to_ascii_uppercase();
            format!("'{c}'")
        }
        _ => {
            let norm = normalize_bits(bits, info.state_bytes.max(1)).to_ascii_uppercase();
            format!("\"{norm}\"")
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
        let fid = db.add_file("hw_replay_test.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab succeeds")
    }

    const CNT_DUT: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cnt4 is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_en  : in  std_logic;
    o_q   : out std_logic_vector(3 downto 0)
  );
end entity cnt4;

architecture rtl of cnt4 is
  signal r_q : unsigned(3 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_q <= (others => '0');
      elsif i_en = '1' then
        r_q <= r_q + 1;
      end if;
    end if;
  end process;
  o_q <= std_logic_vector(r_q);
end architecture rtl;
"#;

    #[test]
    fn replays_vcd_capture_with_zero_mismatches_and_detects_csv_mismatch() {
        let design = elab(CNT_DUT, "cnt4");

        // 1. Clean VCD capture matching cnt4 behavior
        let vcd = r#"
$timescale 1 ns $end
$scope module lab $end
$var wire 1 ! i_clk $end
$var wire 1 " i_rst $end
$var wire 1 # i_en $end
$var wire 4 $ o_q $end
$upscope $end
$enddefinitions $end
#0
0!
1"
1#
b0000 $
#5
1!
b0000 $
#10
0!
0"
#15
1!
b0001 $
#20
0!
#25
1!
b0010 $
#30
0!
#35
1!
b0011 $
"#;
        let cap = parse_vcd_capture(vcd, "lab.vcd", Some("lab")).expect("vcd parses");
        let rep = replay_capture_on_dut(&design, &cap, &HwReplayConfig::default());
        assert!(rep.ok, "expected 0 mismatches on clean VCD, got:\n{}", rep.format_human());
        assert_eq!(rep.mapped_inputs.len(), 3);
        assert_eq!(rep.mapped_outputs.len(), 1);
        assert!(rep.checks_passed >= 6);

        // 2. CSV capture with intentional hardware mismatch on sample 5 (expects 0x5 instead of 0x2!)
        let csv = "\
time_ns,i_clk,i_rst,i_en,o_q[3:0]
0,0,1,1,0x0
5,1,1,1,0x0
10,0,0,1,0x0
15,1,0,1,0x1
20,0,0,1,0x1
25,1,0,1,0x5
";
        let cap_csv = parse_csv_capture(csv, "ila.csv", 1_000_000).expect("csv parses");
        let rep_csv = replay_capture_on_dut(&design, &cap_csv, &HwReplayConfig::default());
        assert!(!rep_csv.ok, "expected mismatch on corrupted CSV sample");
        assert_eq!(rep_csv.mismatches.len(), 1);
        assert_eq!(rep_csv.mismatches[0].sample_idx, 5);
        assert_eq!(rep_csv.mismatches[0].expected, "0101");
        assert_eq!(rep_csv.mismatches[0].actual, "0010");

        // 3. Emit standalone portable VHDL-2008 TB and verify it parses cleanly in Forkline!
        let tb_vhdl = emit_hw_replay_tb_vhdl(&design, &cap, &rep, "tb_cnt4_replay");
        let combined = format!("{CNT_DUT}\n{tb_vhdl}");
        let tb_design = elab(&combined, "tb_cnt4_replay");
        let mut sim = Simulator::new(&tb_design);
        sim.set_quiet(true);
        sim.run_until(100_000_000);
        assert_eq!(sim.state.errors, 0, "emitted replay TB had errors");
    }
}
