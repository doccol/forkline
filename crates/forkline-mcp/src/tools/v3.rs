//! MCP v3 autonomous verification tools (M13):
//! - `forkline_fault_campaign`: CoW Fault Engine v2 (`SEU`, `MBU`, `SET`, `SA0`, `SA1`, COI pruning)
//! - `forkline_close_holes`: Automated coverage-hole formal closure (SMT2 + BTOR2 + optional solver)
//! - `forkline_wave_sparkline`: CoW-isolated LLM-friendly ASCII sparklines & signal timelines
//! - `forkline_formal_btor2`: Word-level BTOR2 export for unbounded model checking

use std::sync::Arc;

use forkline_base::Json;
use forkline_elab::{SigId, ValueLayout};
use forkline_sim::value::decode_signal;
use forkline_sim::{
    FaultClass, FaultConfig, FaultModel, Simulator, coverage_to_json, run_cow_fault_campaign,
};

use crate::server::McpServer;

use super::{
    expect_obj, fail, lookup, opt_bool, opt_str, req_session_id, req_str_array, time_to_fs,
};

pub(super) fn tool_fault_campaign(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "scope",
            "include_prefix",
            "model",
            "at",
            "stop",
            "detect",
            "out",
            "coi_prune",
            "threads",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let design = &sess.compiled.design;
    let scope = opt_str(obj, "scope")?
        .unwrap_or_else(|| format!(".{}.u_dut", design.top_name));
    let include_prefix = opt_str(obj, "include_prefix")?.unwrap_or_else(|| "r_".to_owned());
    let model = match opt_str(obj, "model")? {
        Some(m) => match FaultModel::parse(&m) {
            Ok(fm) => fm,
            Err(e) => return Ok(fail(e)),
        },
        None => FaultModel::Seu,
    };
    let mut inject_times_ns = Vec::new();
    if let Some(at_val) = lookup(obj, "at") {
        match at_val {
            Json::Array(arr) => {
                for v in arr {
                    let Some(s) = v.as_str() else {
                        return Err("`at` entries must be time strings (e.g. \"37ns\")".to_owned());
                    };
                    inject_times_ns.push(time_to_fs(s)? / 1_000_000);
                }
            }
            Json::Str(s) => inject_times_ns.push(time_to_fs(s)? / 1_000_000),
            _ => return Err("`at` must be a time string or array of time strings".to_owned()),
        }
    }
    if inject_times_ns.is_empty() {
        inject_times_ns.push(50);
    }
    let stop_ns = match opt_str(obj, "stop")? {
        Some(s) => time_to_fs(&s)? / 1_000_000,
        None => 500,
    };
    let detect_substr = opt_str(obj, "detect")?.unwrap_or_else(|| "FAULT_DETECTED".to_owned());
    let out_substr = opt_str(obj, "out")?.unwrap_or_else(|| "OUT_MISMATCH".to_owned());
    let coi_prune = opt_bool(obj, "coi_prune")?.unwrap_or(true);
    let threads = match lookup(obj, "threads") {
        Some(Json::UInt(u)) => (*u as usize).min(16),
        Some(Json::Int(i)) if *i >= 0 => (*i as usize).min(16),
        _ => 0,
    };

    let cfg = FaultConfig {
        scope: scope.clone(),
        include_prefix,
        inject_times_ns,
        stop_ns,
        detect_substr,
        out_substr,
        model,
        coi_prune,
        threads,
        ..FaultConfig::default()
    };
    let rep = run_cow_fault_campaign(design, &cfg);
    let undetected_rows: Vec<Json> = rep
        .rows
        .iter()
        .filter(|r| r.class == FaultClass::Undetected)
        .take(32)
        .map(|r| {
            Json::obj(vec![
                ("path", Json::from(r.path.as_str())),
                ("bit", Json::from(r.bit)),
                ("time_ns", Json::UInt(r.time_ns)),
                ("old", Json::from(r.old_bit.to_string())),
                ("new", Json::from(r.new_bit.to_string())),
            ])
        })
        .collect();
    let clusters_json: Vec<Json> = rep
        .clusters
        .iter()
        .map(|c| {
            Json::obj(vec![
                ("path", Json::from(c.path.as_str())),
                ("model", Json::from(c.model.as_str())),
                ("class", Json::from(c.class.as_str())),
                ("count", Json::from(c.count)),
                (
                    "bits",
                    Json::Array(c.bits.iter().map(|&b| Json::from(b)).collect()),
                ),
            ])
        })
        .collect();

    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("session_id", Json::from(sid)),
        ("scope", Json::from(scope)),
        ("model", Json::from(model.as_str())),
        ("coi_prune", Json::Bool(coi_prune)),
        ("total_faults", Json::from(rep.total_faults)),
        ("detected", Json::from(rep.detected)),
        ("undetected", Json::from(rep.undetected)),
        ("masked", Json::from(rep.masked)),
        ("pruned_coi", Json::from(rep.pruned_coi)),
        ("skipped", Json::from(rep.skipped)),
        ("diagnostic_coverage_pct", Json::Float(rep.coverage_pct)),
        ("clusters", Json::Array(clusters_json)),
        ("undetected_sample", Json::Array(undetected_rows)),
        ("campaign_ms", Json::Float(rep.campaign_ms)),
    ]))
}

pub(super) fn tool_close_holes(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &["session_id", "session", "cycles", "solver", "max_holes"],
    )?;
    let sid = req_session_id(obj)?;
    let cycles = match lookup(obj, "cycles") {
        Some(Json::UInt(u)) => (*u as usize).clamp(1, 64),
        Some(Json::Int(i)) if *i >= 1 => (*i as usize).clamp(1, 64),
        _ => 8,
    };
    let max_holes = match lookup(obj, "max_holes") {
        Some(Json::UInt(u)) => (*u as usize).clamp(1, 32),
        Some(Json::Int(i)) if *i >= 1 => (*i as usize).clamp(1, 32),
        _ => 8,
    };
    let solver = opt_str(obj, "solver")?;
    if let Some(ref bin) = solver
        && !forkline_formal::is_allowed_solver(bin)
    {
        return Ok(fail(format!(
            "unsupported solver `{bin}` (allowed: {})",
            forkline_formal::ALLOWED_SOLVERS.join(", ")
        )));
    }

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let design = &sess.compiled.design;
    let Some((cov_plan, _)) = sess.cov.as_ref() else {
        return Ok(fail(
            "session was loaded without `coverage: true`; reload with coverage enabled",
        ));
    };
    let Some(cov_state) = sess.active_state().coverage.as_deref() else {
        return Ok(fail("no active coverage state on current branch"));
    };
    let cov_json = coverage_to_json(design, Some(&sess.compiled.db), cov_plan, cov_state);

    let mut holes: Vec<(String, String)> = Vec::new();
    if let Some(Json::Array(edges)) = cov_json.get("fsm_edges") {
        for edge in edges {
            if edge.get("hits").and_then(Json::as_u64).unwrap_or(1) == 0
                && let (Some(raw_sig), Some(to_st)) = (
                    edge.get("path")
                        .or_else(|| edge.get("signal"))
                        .and_then(Json::as_str),
                    edge.get("to").and_then(Json::as_str),
                )
            {
                let pair = (raw_sig.to_owned(), to_st.to_owned());
                if !holes.contains(&pair) {
                    holes.push(pair);
                }
            }
        }
    }
    if let Some(Json::Array(toggles)) = cov_json.get("toggles") {
        for tog in toggles {
            if tog.get("width").and_then(Json::as_u64).unwrap_or(1) != 1 {
                continue;
            }
            if let Some(raw_sig) = tog.get("path").and_then(Json::as_str) {
                if tog.get("rise").and_then(Json::as_u64).unwrap_or(1) == 0 {
                    let pair = (raw_sig.to_owned(), "1".to_owned());
                    if !holes.contains(&pair) {
                        holes.push(pair);
                    }
                }
                if tog.get("fall").and_then(Json::as_u64).unwrap_or(1) == 0 {
                    let pair = (raw_sig.to_owned(), "0".to_owned());
                    if !holes.contains(&pair) {
                        holes.push(pair);
                    }
                }
            }
        }
    }
    holes.truncate(max_holes);

    let mut results = Vec::new();
    for (sig, tgt) in &holes {
        let fcfg = forkline_formal::FormalConfig {
            cycles,
            target: Some((sig.clone(), tgt.clone())),
            check_psl: false,
            emit_model: true,
            strict: false,
            ..Default::default()
        };
        match forkline_formal::lower_to_smt2(design, &fcfg) {
            Ok(smt) => {
                let btor2_bytes = forkline_formal::lower_to_btor2(design, &fcfg)
                    .map(|b| b.btor2.len())
                    .unwrap_or(0);
                let mut status = "emitted".to_owned();
                let mut witness = Json::Null;
                if let Some(ref bin) = solver
                    && let Ok(sr) = forkline_formal::solve_smt2(&smt.smt2, bin)
                {
                    status = sr.status.clone();
                    if status == "sat" {
                        let wt = forkline_formal::parse_smt2_model(&sr.raw_output, design);
                        witness = forkline_formal::witness_to_json(&wt);
                    }
                }
                results.push(Json::obj(vec![
                    ("signal", Json::from(sig.as_str())),
                    ("target", Json::from(tgt.as_str())),
                    ("status", Json::from(status)),
                    ("smt2_bytes", Json::from(smt.smt2.len())),
                    ("btor2_bytes", Json::from(btor2_bytes)),
                    ("witness", witness),
                ]));
            }
            Err(e) => {
                results.push(Json::obj(vec![
                    ("signal", Json::from(sig.as_str())),
                    ("target", Json::from(tgt.as_str())),
                    ("status", Json::from("error")),
                    ("err", Json::from(e)),
                ]));
            }
        }
    }

    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("session_id", Json::from(sid)),
        ("holes_analyzed", Json::from(results.len())),
        ("cycles", Json::from(cycles)),
        ("holes", Json::Array(results)),
    ]))
}

pub(super) fn tool_wave_sparkline(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &["session_id", "session", "signals", "from", "to", "samples"],
    )?;
    let sid = req_session_id(obj)?;
    let sig_names = req_str_array(obj, "signals", 32)?;
    let from_fs = match opt_str(obj, "from")? {
        Some(s) => Some(time_to_fs(&s)?),
        None => None,
    };
    let to_fs = match opt_str(obj, "to")? {
        Some(s) => time_to_fs(&s)?,
        None => return Err("`to` timestamp is required (e.g. \"100ns\")".to_owned()),
    };
    let samples = match lookup(obj, "samples") {
        Some(Json::UInt(u)) => (*u as usize).clamp(2, 128),
        Some(Json::Int(i)) if *i >= 2 => (*i as usize).clamp(2, 128),
        _ => 32,
    };

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let design = &sess.compiled.design;
    let plan = Arc::clone(&sess.compiled.plan);

    // Resolve requested signals
    let mut resolved: Vec<(String, SigId)> = Vec::new();
    for raw in &sig_names {
        let low = raw.trim().to_ascii_lowercase();
        let dotted = if low.starts_with('.') {
            low.clone()
        } else {
            format!(".{low}")
        };
        let qualified = format!(".{}.{low}", design.top_name);
        let found = design
            .path_to_sig
            .get(&low)
            .or_else(|| design.path_to_sig.get(&qualified))
            .or_else(|| design.path_to_sig.get(&dotted))
            .copied()
            .or_else(|| {
                design
                    .signals
                    .iter()
                    .enumerate()
                    .find(|(_, info)| info.path.to_ascii_lowercase().ends_with(&dotted))
                    .map(|(idx, _)| SigId(idx as u32))
            });
        let Some(sig_id) = found else {
            return Ok(fail(format!("signal `{raw}` not found")));
        };
        resolved.push((design.signal(sig_id).path.clone(), sig_id));
    }

    // Branch cleanly via CoW from `initial_state` (or active state if already <= from_fs)
    let start_fs = from_fs.unwrap_or(0);
    if to_fs <= start_fs {
        return Ok(fail("`to` must be strictly greater than `from`"));
    }
    let mut sim = if sess.active_state().now_fs <= start_fs {
        Simulator::from_snapshot_with_plan(design, plan, sess.active_state().clone())
    } else if let Some((_, snap)) = sess
        .auto_ring
        .iter()
        .rev()
        .find(|(t, _)| *t <= start_fs)
    {
        Simulator::from_snapshot_with_plan(design, plan, snap.clone())
    } else {
        Simulator::with_plan(design, plan)
    };
    sim.set_quiet(true);
    if start_fs > sim.state.now_fs {
        sim.run_until(start_fs);
    }

    let step_fs = ((to_fs - start_fs) / (samples as u64)).max(1);
    let mut timelines: Vec<Vec<(u64, String)>> = vec![Vec::with_capacity(samples + 1); resolved.len()];

    for step in 0..=samples {
        let t = (start_fs + step as u64 * step_fs).min(to_fs);
        if t > sim.state.now_fs {
            sim.run_until(t);
        }
        for (idx, &(_, sig_id)) in resolved.iter().enumerate() {
            let info = design.signal(sig_id);
            let bs = decode_signal(info, sim.state.sig_bytes(design, sig_id)).to_bit_string();
            timelines[idx].push((sim.state.now_fs / 1_000_000, bs));
        }
    }

    let mut wave_rows = Vec::with_capacity(resolved.len());
    for ((path, sig_id), pts) in resolved.into_iter().zip(timelines) {
        let info = design.signal(sig_id);
        let is_1bit = matches!(info.layout, ValueLayout::Logic9) || info.is_boolean;
        let sparkline = if is_1bit {
            pts.iter()
                .map(|(_, v)| match v.as_str() {
                    "1" | "H" | "true" => '█',
                    "0" | "L" | "false" => '▁',
                    "Z" => '─',
                    _ => '╳',
                })
                .collect::<String>()
        } else {
            let mut dedup = Vec::new();
            for (_, v) in &pts {
                if dedup.last() != Some(v) {
                    dedup.push(v.clone());
                }
            }
            dedup.join(" → ")
        };
        let mut transitions = Vec::new();
        let mut prev: Option<&str> = None;
        for (t_ns, v) in &pts {
            if prev != Some(v.as_str()) {
                transitions.push(Json::obj(vec![
                    ("t_ns", Json::UInt(*t_ns)),
                    ("val", Json::from(v.as_str())),
                ]));
                prev = Some(v.as_str());
            }
        }
        wave_rows.push(Json::obj(vec![
            ("path", Json::from(path)),
            ("sparkline", Json::from(sparkline)),
            ("transitions", Json::Array(transitions)),
        ]));
    }

    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("session_id", Json::from(sid)),
        ("from_ns", Json::UInt(start_fs / 1_000_000)),
        ("to_ns", Json::UInt(to_fs / 1_000_000)),
        ("samples", Json::from(samples)),
        ("waves", Json::Array(wave_rows)),
    ]))
}

pub(super) fn tool_formal_btor2(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &["session_id", "session", "target", "check_psl", "strict"],
    )?;
    let sid = req_session_id(obj)?;
    let check_psl = opt_bool(obj, "check_psl")?.unwrap_or(false);
    let strict = opt_bool(obj, "strict")?.unwrap_or(false);
    let target = match opt_str(obj, "target")? {
        Some(raw) => {
            let Some((p, v)) = raw.split_once('=') else {
                return Err("`target` must be in `PATH=VAL` format".to_owned());
            };
            Some((p.trim().to_owned(), v.trim().to_owned()))
        }
        None => None,
    };

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let cfg = forkline_formal::FormalConfig {
        target,
        check_psl,
        strict,
        ..Default::default()
    };
    match forkline_formal::lower_to_btor2(&sess.compiled.design, &cfg) {
        Ok(bt) => Ok(Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("session_id", Json::from(sid)),
            ("num_inputs", Json::from(bt.num_inputs)),
            ("num_states", Json::from(bt.num_states)),
            ("num_bad", Json::from(bt.num_bad)),
            (
                "warnings",
                Json::Array(bt.warnings.into_iter().map(Json::from).collect()),
            ),
            ("btor2", Json::from(bt.btor2)),
        ])),
        Err(e) => Ok(fail(e)),
    }
}

pub(super) fn tool_cdc(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &["session_id", "session", "ignore", "async_inputs"],
    )?;
    let sid = req_session_id(obj)?;
    let check_async_inputs = opt_bool(obj, "async_inputs")?.unwrap_or(false);
    let ignore_globs = match lookup(obj, "ignore") {
        Some(Json::Array(arr)) => {
            let mut out = Vec::with_capacity(arr.len());
            for item in arr {
                if let Some(s) = item.as_str() {
                    out.push(s.to_owned());
                }
            }
            out
        }
        Some(Json::Str(s)) => vec![s.clone()],
        _ => Vec::new(),
    };

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let cfg = forkline_elab::CdcConfig {
        ignore_globs,
        check_async_inputs,
        ..Default::default()
    };
    let rep = forkline_elab::analyze_cdc(&sess.compiled.design, &cfg);
    Ok(rep.to_json())
}

pub(super) fn tool_chaos(
    server: &mut McpServer,
    args: &Json,
    default_xprop: bool,
) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "scope",
            "at",
            "stop",
            "xprop",
            "rdw",
            "seeds",
            "isolate",
            "no_auto_qual",
            "observe",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let mut cfg = forkline_sim::ChaosConfig {
        scope: opt_str(obj, "scope")?,
        ..Default::default()
    };
    if let Some(at_s) = opt_str(obj, "at")? {
        cfg.at_fs = time_to_fs(&at_s)?;
    }
    if let Some(stop_s) = opt_str(obj, "stop")? {
        cfg.stop_fs = time_to_fs(&stop_s)?;
    }
    let xprop = opt_bool(obj, "xprop")?.unwrap_or(default_xprop);
    if xprop {
        cfg.seed_pairs = vec![(0x00, 0xFF)];
    }
    cfg.rdw = opt_bool(obj, "rdw")?.unwrap_or(false);
    cfg.isolate = opt_bool(obj, "isolate")?.unwrap_or(true);
    cfg.no_auto_qual = opt_bool(obj, "no_auto_qual")?.unwrap_or(false);
    if let Some(Json::UInt(n)) = lookup(obj, "seeds") {
        cfg.add_random_seed_pairs((*n as usize).min(16));
    } else if let Some(Json::Int(n)) = lookup(obj, "seeds")
        && *n > 0
    {
        cfg.add_random_seed_pairs((*n as usize).min(16));
    }
    if let Some(Json::Array(arr)) = lookup(obj, "observe") {
        for item in arr {
            if let Some(s) = item.as_str() {
                cfg.observe.push(s.to_owned());
            }
        }
    }

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let rep = forkline_sim::run_chaos_campaign(&sess.compiled.design, &cfg);
    Ok(rep.to_json())
}

pub(super) fn tool_mine(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "scope",
            "clock",
            "reset",
            "start",
            "stop",
            "rank_mutants",
            "max_mutants",
            "emit_hw_monitor",
            "top_n",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let mut cfg = forkline_sim::MineConfig {
        scope: opt_str(obj, "scope")?,
        clock: opt_str(obj, "clock")?,
        reset: opt_str(obj, "reset")?,
        ..Default::default()
    };
    if let Some(s) = opt_str(obj, "start")? {
        cfg.start_fs = time_to_fs(&s)?;
    }
    if let Some(s) = opt_str(obj, "stop")? {
        cfg.stop_fs = time_to_fs(&s)?;
    }
    cfg.rank_mutants = opt_bool(obj, "rank_mutants")?.unwrap_or(false);
    if let Some(n) = lookup(obj, "max_mutants").and_then(Json::as_u64) {
        cfg.max_mutants = (n as usize).clamp(1, 256);
    }
    let emit_mon = opt_bool(obj, "emit_hw_monitor")?.unwrap_or(false);
    let top_n = match lookup(obj, "top_n") {
        Some(Json::UInt(n)) => (*n as usize).clamp(1, 64),
        Some(Json::Int(n)) if *n >= 1 => (*n as usize).clamp(1, 64),
        _ => 8,
    };

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let rep = forkline_sim::mine_invariants(&sess.compiled.design, &cfg);
    let mut j = rep.to_json();
    if emit_mon {
        let ent = format!("{}_hw_monitor", sess.compiled.design.top_name);
        let vhdl = forkline_sim::emit_hw_monitor_vhdl(&rep, &ent, top_n);
        if let Json::Object(ref mut pairs) = j {
            pairs.push(("hw_monitor_entity".to_owned(), Json::from(ent)));
            pairs.push(("hw_monitor_vhdl".to_owned(), Json::from(vhdl)));
        }
    }
    Ok(j)
}

pub(super) fn tool_hw_replay(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "capture",
            "scope",
            "tick_ns",
            "skip_samples",
            "port_map",
            "emit_tb",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let raw_cap = opt_str(obj, "capture")?
        .ok_or_else(|| "`capture` file path is required".to_owned())?;
    let cap_path = server
        .jail
        .confine(&raw_cap, true)
        .map_err(|e| e.to_string())?;
    let scope = opt_str(obj, "scope")?;
    let tick_ns = match lookup(obj, "tick_ns") {
        Some(Json::UInt(n)) if *n >= 1 => *n,
        Some(Json::Int(n)) if *n >= 1 => *n as u64,
        _ => 10,
    };
    let mut cfg = forkline_sim::HwReplayConfig::default();
    if let Some(n) = lookup(obj, "skip_samples").and_then(Json::as_u64) {
        cfg.skip_samples = n as usize;
    }
    if let Some(Json::Object(map_entries)) = lookup(obj, "port_map") {
        for (cap_sig, dut_port) in map_entries {
            if let Some(p) = dut_port.as_str() {
                cfg.port_map.push((cap_sig.clone(), p.to_owned()));
            }
        }
    }
    let emit_tb = opt_bool(obj, "emit_tb")?.unwrap_or(false);

    let capture = match forkline_sim::load_capture_file(&cap_path, scope.as_deref(), tick_ns) {
        Ok(c) => c,
        Err(e) => return Ok(fail(e)),
    };
    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let rep = forkline_sim::replay_capture_on_dut(&sess.compiled.design, &capture, &cfg);
    let mut j = rep.to_json();
    if emit_tb {
        let tb_name = format!("tb_{}_hw_replay", sess.compiled.design.top_name);
        let tb_vhdl = forkline_sim::emit_hw_replay_tb_vhdl(&sess.compiled.design, &capture, &rep, &tb_name);
        if let Json::Object(ref mut pairs) = j {
            pairs.push(("tb_vhdl".to_owned(), Json::from(tb_vhdl)));
        }
    }
    Ok(j)
}

pub(super) fn tool_fuzz(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "budget_ms",
            "max_iters",
            "seed",
            "clock",
            "reset",
            "reset_active_low",
            "xguard",
            "target",
            "keep_going",
            "emit_tb",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let mut cfg = forkline_sim::FuzzConfig::default();
    if let Some(v) = lookup(obj, "budget_ms").and_then(Json::as_u64) {
        cfg.budget_ms = v.clamp(1, 60_000);
    }
    if let Some(v) = lookup(obj, "max_iters").and_then(Json::as_u64) {
        cfg.max_iters = usize::try_from(v).unwrap_or(usize::MAX).min(100_000);
    }
    if let Some(v) = lookup(obj, "seed").and_then(Json::as_u64) {
        cfg.seed = v;
    }
    cfg.clock_port = opt_str(obj, "clock")?;
    cfg.reset_port = opt_str(obj, "reset")?;
    cfg.reset_active_low = opt_bool(obj, "reset_active_low")?;
    cfg.xguard = opt_bool(obj, "xguard")?.unwrap_or(false);
    cfg.keep_going = opt_bool(obj, "keep_going")?.unwrap_or(false);
    if let Some(t) = opt_str(obj, "target")? {
        let Some((p, val)) = t.split_once('=') else {
            return Err(format!("expected PATH=VAL for target, got `{t}`"));
        };
        cfg.target = Some((p.trim().to_owned(), val.trim().to_owned()));
    }
    let emit_tb = opt_bool(obj, "emit_tb")?.unwrap_or(false);

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let rep = match forkline_sim::run_cow_fuzz_campaign(
        &sess.compiled.design,
        Some(&sess.compiled.db),
        &cfg,
    ) {
        Ok(r) => r,
        Err(e) => return Ok(fail(e)),
    };
    let mut j = rep.to_json();
    if let Json::Object(ref mut pairs) = j {
        pairs.insert(0, ("ok".to_owned(), Json::Bool(true)));
        if emit_tb && let Some(first) = rep.findings.first() {
            let tb_name = format!("tb_{}_fuzz_repro", sess.compiled.design.top_name);
            let vhdl =
                forkline_sim::emit_fuzz_repro_vhdl(&sess.compiled.design, &rep, first, &tb_name);
            pairs.push(("tb_vhdl".to_owned(), Json::from(vhdl)));
        }
    }
    Ok(j)
}

pub(super) fn tool_formal_prove(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "cycles",
            "clock",
            "allow_partial",
            "solver",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let cycles = lookup(obj, "cycles")
        .and_then(Json::as_u64)
        .unwrap_or(10)
        .clamp(1, 100) as usize;
    let clock = opt_str(obj, "clock")?;
    let allow_partial = opt_bool(obj, "allow_partial")?.unwrap_or(false);
    let solver = opt_str(obj, "solver")?.unwrap_or_else(|| "z3".to_owned());
    if !forkline_formal::is_allowed_solver(&solver) {
        return Err(format!("unsupported solver `{solver}`"));
    }
    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let fcfg = forkline_formal::FormalConfig {
        cycles,
        check_psl: true,
        clock,
        strict: !allow_partial,
        ..forkline_formal::FormalConfig::default()
    };
    let rep = match forkline_formal::run_kinduction_proof(
        &sess.compiled.design,
        &fcfg,
        &solver,
        forkline_formal::DEFAULT_SOLVER_TIMEOUT_MS,
    ) {
        Ok(r) => r,
        Err(e) => return Ok(fail(e)),
    };
    let mut j = rep.to_json();
    if let Json::Object(ref mut pairs) = j {
        pairs.insert(0, ("ok".to_owned(), Json::Bool(true)));
    }
    Ok(j)
}

pub(super) fn tool_formal_atpg(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "cycles",
            "prove",
            "models",
            "signals",
            "outputs",
            "include_prefix",
            "max_faults",
            "clock",
            "allow_partial",
            "solver",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let cycles = lookup(obj, "cycles")
        .and_then(Json::as_u64)
        .unwrap_or(6)
        .clamp(1, 64) as usize;
    let prove = opt_bool(obj, "prove")?.unwrap_or(false);
    let clock = opt_str(obj, "clock")?;
    let include_prefix = opt_str(obj, "include_prefix")?.unwrap_or_default();
    let max_faults = lookup(obj, "max_faults")
        .and_then(Json::as_u64)
        .unwrap_or(64) as usize;
    let allow_partial = opt_bool(obj, "allow_partial")?.unwrap_or(false);
    let solver = opt_str(obj, "solver")?.unwrap_or_else(|| "z3".to_owned());
    if !forkline_formal::is_allowed_solver(&solver) {
        return Err(format!("unsupported solver `{solver}`"));
    }

    let mut models = Vec::new();
    if let Some(Json::Array(arr)) = lookup(obj, "models") {
        for v in arr {
            if let Some(s) = v.as_str() {
                models.push(forkline_formal::FormalFaultKind::parse(s)?);
            }
        }
    }
    if models.is_empty() {
        models = vec![
            forkline_formal::FormalFaultKind::StuckAt0,
            forkline_formal::FormalFaultKind::StuckAt1,
        ];
    }

    let mut target_signals = Vec::new();
    if let Some(Json::Array(arr)) = lookup(obj, "signals") {
        for v in arr {
            if let Some(s) = v.as_str() {
                target_signals.push(s.to_owned());
            }
        }
    }

    let mut outputs = Vec::new();
    if let Some(Json::Array(arr)) = lookup(obj, "outputs") {
        for v in arr {
            if let Some(s) = v.as_str() {
                outputs.push(s.to_owned());
            }
        }
    }

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let cfg = forkline_formal::AtpgConfig {
        cycles,
        prove,
        models,
        clock,
        strict: !allow_partial,
        outputs,
        target_signals,
        include_prefix,
        max_faults,
        ..forkline_formal::AtpgConfig::default()
    };
    match forkline_formal::run_atpg_campaign(&sess.compiled.design, &cfg, &solver) {
        Ok(rep) => Ok(rep.to_json()),
        Err(e) => Ok(fail(e)),
    }
}

pub(super) fn tool_why(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "stop",
            "scope",
            "sig",
            "max_trials",
            "include_clocks",
            "whatif",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let stop_fs = match opt_str(obj, "stop")? {
        Some(s) => crate::session::parse_time_fs(&s)?,
        None => 10_000_000_000,
    };
    let scope = opt_str(obj, "scope")?;
    let focus_sig = opt_str(obj, "sig")?;
    let max_trials = lookup(obj, "max_trials")
        .and_then(Json::as_u64)
        .unwrap_or(256)
        .clamp(1, 2048) as usize;
    let include_clocks = opt_bool(obj, "include_clocks")?.unwrap_or(false);

    let mut whatifs = Vec::new();
    if let Some(Json::Array(arr)) = lookup(obj, "whatif") {
        for item in arr {
            let Json::Object(pairs) = item else {
                return Err("each `whatif` entry must be an object".to_owned());
            };
            let sig = lookup(pairs, "signal")
                .and_then(Json::as_str)
                .ok_or_else(|| "whatif entry missing `signal`".to_owned())?;
            let val = lookup(pairs, "value")
                .and_then(Json::as_str)
                .ok_or_else(|| "whatif entry missing `value`".to_owned())?;
            let at_s = lookup(pairs, "at")
                .and_then(Json::as_str)
                .ok_or_else(|| "whatif entry missing `at`".to_owned())?;
            let at_fs = crate::session::parse_time_fs(at_s)?;
            let release_fs = match lookup(pairs, "release").and_then(Json::as_str) {
                Some(rs) => Some(crate::session::parse_time_fs(rs)?),
                None => None,
            };
            let is_deposit = lookup(pairs, "deposit")
                .and_then(Json::as_bool)
                .unwrap_or(false);
            whatifs.push(forkline_sim::WhatIfIntervention {
                signal_path: sig.to_owned(),
                value_str: val.to_owned(),
                at_fs,
                release_fs,
                is_deposit,
            });
        }
    }

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    if !whatifs.is_empty() {
        match forkline_sim::run_whatif(&sess.compiled.design, &whatifs, stop_fs, false) {
            Ok(rep) => Ok(rep.to_json()),
            Err(e) => Ok(fail(e)),
        }
    } else {
        let cfg = forkline_sim::WhyConfig {
            stop_fs,
            scope,
            focus_sig,
            max_trials,
            include_clocks,
            ..forkline_sim::WhyConfig::default()
        };
        match forkline_sim::run_why_root_cause(
            &sess.compiled.design,
            Some(&sess.compiled.db),
            &cfg,
        ) {
            Ok(rep) => Ok(rep.to_json()),
            Err(e) => Ok(fail(e)),
        }
    }
}

pub(super) fn tool_fix(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "stop",
            "scope",
            "file_filter",
            "psl",
            "cycles",
            "max_candidates",
            "all",
            "solver",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let stop_fs = match opt_str(obj, "stop")? {
        Some(s) => crate::session::parse_time_fs(&s)?,
        None => 10_000_000_000,
    };
    let scope = opt_str(obj, "scope")?;
    let file_filter = opt_str(obj, "file_filter")?;
    let psl = opt_bool(obj, "psl")?.unwrap_or(false);
    let cycles = lookup(obj, "cycles")
        .and_then(Json::as_u64)
        .unwrap_or(6)
        .clamp(1, 32) as usize;
    let max_candidates = lookup(obj, "max_candidates")
        .and_then(Json::as_u64)
        .unwrap_or(96)
        .clamp(1, 512) as usize;
    let find_all = opt_bool(obj, "all")?.unwrap_or(false);
    let solver = opt_str(obj, "solver")?.unwrap_or_else(|| "z3".to_owned());
    if psl && !forkline_formal::is_allowed_solver(&solver) {
        return Err(format!("unsupported solver `{solver}`"));
    }

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let sources: Vec<(std::path::PathBuf, String, String)> = sess
        .compiled
        .db
        .files()
        .iter()
        .map(|sf| (sf.path.clone(), "work".to_owned(), sf.text.clone()))
        .collect();
    let cfg = forkline_sim::FixConfig {
        top: sess.compiled.design.top_name.clone(),
        stop_fs,
        scope,
        file_filter,
        max_candidates,
        find_all,
        formal_only: psl,
        ..forkline_sim::FixConfig::default()
    };

    let res = if psl {
        let solver_name = solver;
        forkline_sim::run_cegar_fix(
            &sources,
            &cfg,
            Some(move |d: &forkline_elab::ElaboratedDesign| {
                let fcfg = forkline_formal::FormalConfig {
                    cycles,
                    check_psl: true,
                    strict: false,
                    ..forkline_formal::FormalConfig::default()
                };
                match forkline_formal::run_kinduction_proof(
                    d,
                    &fcfg,
                    &solver_name,
                    forkline_formal::DEFAULT_SOLVER_TIMEOUT_MS,
                ) {
                    Ok(kr) => match kr.outcome {
                        forkline_formal::ProofOutcome::Proved { k } => {
                            forkline_sim::FormalPatchVerdict::Proved { k }
                        }
                        forkline_formal::ProofOutcome::Falsified { k } => {
                            forkline_sim::FormalPatchVerdict::Falsified { k }
                        }
                        forkline_formal::ProofOutcome::BoundedSafe { max_k } => {
                            forkline_sim::FormalPatchVerdict::BoundedSafe { max_k }
                        }
                        forkline_formal::ProofOutcome::Unknown { reason, .. } => {
                            forkline_sim::FormalPatchVerdict::Failed(reason)
                        }
                    },
                    Err(e) => forkline_sim::FormalPatchVerdict::Failed(e),
                }
            }),
        )
    } else {
        forkline_sim::run_cegar_fix::<fn(&forkline_elab::ElaboratedDesign) -> forkline_sim::FormalPatchVerdict>(
            &sources,
            &cfg,
            None,
        )
    };
    match res {
        Ok(rep) => Ok(rep.to_json()),
        Err(e) => Ok(fail(e)),
    }
}

pub(super) fn tool_mutate(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "dut",
            "stop",
            "file_filter",
            "max_mutants",
            "elim_equiv",
            "eq_cycles",
            "solver",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let dut = opt_str(obj, "dut")?;
    let stop_fs = match opt_str(obj, "stop")? {
        Some(s) => crate::session::parse_time_fs(&s)?,
        None => 10_000_000_000,
    };
    let file_filter = opt_str(obj, "file_filter")?;
    let max_mutants = lookup(obj, "max_mutants")
        .and_then(Json::as_u64)
        .unwrap_or(64)
        .clamp(1, 512) as usize;
    let elim_equiv = opt_bool(obj, "elim_equiv")?.unwrap_or(false);
    let eq_cycles = lookup(obj, "eq_cycles")
        .and_then(Json::as_u64)
        .unwrap_or(6)
        .clamp(1, 32) as usize;
    let solver = opt_str(obj, "solver")?.unwrap_or_else(|| "z3".to_owned());
    if elim_equiv && !forkline_formal::is_allowed_solver(&solver) {
        return Err(format!("unsupported solver `{solver}`"));
    }

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let sources: Vec<(std::path::PathBuf, String, String)> = sess
        .compiled
        .db
        .files()
        .iter()
        .map(|sf| (sf.path.clone(), "work".to_owned(), sf.text.clone()))
        .collect();
    let cfg = forkline_sim::MutateConfig {
        top: sess.compiled.design.top_name.clone(),
        dut,
        stop_fs,
        file_filter,
        max_mutants,
        ..forkline_sim::MutateConfig::default()
    };

    let res = if elim_equiv {
        let solver_name = solver;
        forkline_sim::run_mutation_campaign(
            &sources,
            &cfg,
            Some(
                move |gold: &forkline_elab::ElaboratedDesign,
                      mutd: &forkline_elab::ElaboratedDesign| {
                    let ecfg = forkline_formal::EquivConfig {
                        cycles: eq_cycles,
                        prove: true,
                        strict: false,
                        emit_model: false,
                        ..forkline_formal::EquivConfig::default()
                    };
                    match forkline_formal::run_equiv_check(gold, mutd, &ecfg, &solver_name) {
                        Ok(er) => match er.outcome {
                            forkline_formal::EquivOutcome::ProvedEquivalent { k } => {
                                forkline_sim::MutantEquivVerdict::ProvedEquivalent { k }
                            }
                            forkline_formal::EquivOutcome::BoundedEquivalent { cycles } => {
                                forkline_sim::MutantEquivVerdict::BoundedEquivalent { cycles }
                            }
                            forkline_formal::EquivOutcome::NotEquivalent { k } => {
                                forkline_sim::MutantEquivVerdict::NotEquivalent { k }
                            }
                            forkline_formal::EquivOutcome::Unknown { reason, .. } => {
                                forkline_sim::MutantEquivVerdict::Unknown(reason)
                            }
                        },
                        Err(e) => forkline_sim::MutantEquivVerdict::Unknown(e),
                    }
                },
            ),
        )
    } else {
        forkline_sim::run_mutation_campaign::<
            fn(&forkline_elab::ElaboratedDesign, &forkline_elab::ElaboratedDesign) -> forkline_sim::MutantEquivVerdict,
        >(&sources, &cfg, None)
    };
    match res {
        Ok(rep) => Ok(rep.to_json()),
        Err(e) => Ok(fail(e)),
    }
}
