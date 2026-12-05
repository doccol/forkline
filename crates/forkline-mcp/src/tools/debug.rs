use std::sync::Arc;

use forkline_base::Json;
use forkline_elab::{ElaboratedDesign, SigId};
use forkline_sim::{
    Simulator, SliceHop, WriteKind, backward_slice, diff_recorded_states, lockstep_until_diverge,
    root_sites,
};

use crate::server::McpServer;
use crate::session::parse_time_fs;

use super::{
    expect_obj, fail, is_signal, is_time, lookup, opt_alias, opt_bool, opt_str, req_alias,
    req_nonneg, req_session_id, time_to_fs,
};

pub(super) fn tool_slice(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "session", "path", "signal", "at", "depth"])?;
    let sid = req_session_id(obj)?;
    let path = req_alias(obj, &["path", "signal"])?;
    if !is_signal(&path) {
        return Err(format!("path is not a signal path: '{path}'"));
    }
    let at = opt_str(obj, "at")?;
    if let Some(at) = &at
        && !is_time(at)
    {
        return Err(format!("at is not a time: '{at}'"));
    }
    let at_fs = match &at {
        Some(raw) => Some(time_to_fs(raw)?),
        None => None,
    };
    let depth = match lookup(obj, "depth") {
        None => 0usize,
        Some(v) => req_nonneg(v, "depth")? as usize,
    };
    let (compiled, state) = match server.sessions.session(&sid) {
        Ok(sess) => (Arc::clone(&sess.compiled), sess.active_state().clone()),
        Err(err) => return Ok(fail(err)),
    };
    if state.provenance.is_none() {
        return Ok(fail(
            "provenance is not enabled; reload the session with provenance true (enabling it now would record an empty history)",
        ));
    }
    let sim = Simulator::from_snapshot_with_plan(
        &compiled.design,
        Arc::clone(&compiled.plan),
        state,
    );
    let sig = match lookup_sig(&compiled.design, &path) {
        Ok(sig) => sig,
        Err(err) => return Ok(fail(err)),
    };
    let hops = match backward_slice(&compiled.design, Some(&compiled.db), &sim, sig, at_fs, depth) {
        Ok(hops) => hops,
        Err(err) => return Ok(fail(err)),
    };
    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("cmd", Json::from("slice")),
        ("sig", Json::from(path)),
        ("hops", Json::Array(hops.iter().map(hop_json).collect())),
    ]))
}

pub(super) fn tool_diff(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "inject",
            "path",
            "bit",
            "at",
            "until",
            "stop",
            "to",
            "sig",
            "signal",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let inject = req_alias(obj, &["inject", "path"])?;
    if !is_signal(&inject) {
        return Err(format!("inject is not a signal path: '{inject}'"));
    }
    let bit = match lookup(obj, "bit") {
        None => 0usize,
        Some(v) => req_nonneg(v, "bit")? as usize,
    };
    let at_raw = req_alias(obj, &["at"])?;
    if !is_time(&at_raw) {
        return Err(format!("at is not a time: '{at_raw}'"));
    }
    let until_raw = req_alias(obj, &["until", "stop", "to"])?;
    if !is_time(&until_raw) {
        return Err(format!("until is not a time: '{until_raw}'"));
    }
    let slice_path = opt_alias(obj, &["sig", "signal"])?;
    if let Some(p) = &slice_path
        && !is_signal(p)
    {
        return Err(format!("sig is not a signal path: '{p}'"));
    }
    let inject_fs = time_to_fs(&at_raw)?;
    let stop_fs = time_to_fs(&until_raw)?;
    let compiled = match server.sessions.session(&sid) {
        Ok(sess) => Arc::clone(&sess.compiled),
        Err(err) => return Ok(fail(err)),
    };
    let design = &compiled.design;
    let inject_sig = match lookup_sig(design, &inject) {
        Ok(sig) => sig,
        Err(err) => return Ok(fail(err)),
    };
    if let Some(p) = &slice_path
        && let Err(err) = lookup_sig(design, p)
    {
        return Ok(fail(err));
    }
    let mut golden = Simulator::with_plan(design, Arc::clone(&compiled.plan));
    golden.set_quiet(true);
    golden.enable_provenance();
    golden.run_until(inject_fs);
    let mut other = Simulator::from_snapshot_with_plan(design, Arc::clone(&compiled.plan), golden.snapshot());
    other.set_quiet(true);
    if other.inject_bit_flip(inject_sig, bit, false).is_none() {
        return Ok(fail(format!(
            "cannot deposit-flip bit {bit} of {inject} (not a 0/1 logic bit)"
        )));
    }
    finish_diff(design, &compiled.db, &mut golden, &mut other, stop_fs, slice_path.as_deref())
}

pub(super) fn tool_diff_branches(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "left",
            "from",
            "right",
            "to",
            "until",
            "stop",
            "sig",
            "signal",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let left_name = match opt_alias(obj, &["left", "from"])? {
        Some(n) => n,
        None => "main".to_owned(),
    };
    let until_raw = opt_alias(obj, &["until", "stop"])?;
    if let Some(raw) = &until_raw
        && !is_time(raw)
    {
        return Err(format!("until is not a time: '{raw}'"));
    }
    let slice_path = opt_alias(obj, &["sig", "signal"])?;
    if let Some(p) = &slice_path
        && !is_signal(p)
    {
        return Err(format!("sig is not a signal path: '{p}'"));
    }
    let until_fs = match &until_raw {
        Some(raw) => Some(time_to_fs(raw)?),
        None => None,
    };

    let prepared = {
        let sess = match server.sessions.session(&sid) {
            Ok(s) => s,
            Err(err) => return Ok(fail(err)),
        };
        let right_name = match opt_alias(obj, &["right", "to"])? {
            Some(n) => n,
            None => sess.active_branch.clone(),
        };
        let Some(left) = sess.branches.get(&left_name) else {
            return Ok(fail(format!("unknown branch: {left_name}")));
        };
        let Some(right) = sess.branches.get(&right_name) else {
            return Ok(fail(format!("unknown branch: {right_name}")));
        };
        (
            Arc::clone(&sess.compiled),
            left.state.clone(),
            right.state.clone(),
            slice_path,
        )
    };
    let (compiled, left_state, right_state, slice_path) = prepared;
    if let Some(p) = &slice_path
        && let Err(err) = lookup_sig(&compiled.design, p)
    {
        return Ok(fail(err));
    }
    let stop_fs = left_state
        .now_fs
        .max(right_state.now_fs)
        .max(until_fs.unwrap_or(0));

    if left_state.provenance.is_none() || right_state.provenance.is_none() {
        return Ok(fail(
            "provenance is not enabled on both branches; reload the session with provenance true",
        ));
    }
    let mut golden = Simulator::from_snapshot_with_plan(
        &compiled.design,
        Arc::clone(&compiled.plan),
        left_state,
    );
    golden.set_quiet(true);
    let mut other = Simulator::from_snapshot_with_plan(
        &compiled.design,
        Arc::clone(&compiled.plan),
        right_state,
    );
    other.set_quiet(true);

    // If the branches already diverged (the normal checkpoint -> branch -> force -> step flow),
    // align them to the same timestamp if needed and extract the earliest causal divergence directly
    // from their recorded provenance logs!
    let target_align = golden.state.now_fs.max(other.state.now_fs);
    if golden.state.now_fs < target_align {
        golden.run_until(target_align);
    }
    if other.state.now_fs < target_align {
        other.run_until(target_align);
    }
    if let Some((div, roots)) =
        diff_recorded_states(&compiled.design, Some(&compiled.db), &golden, &other)
    {
        return format_diff_result(
            &compiled.design,
            &compiled.db,
            &other,
            div,
            roots,
            slice_path.as_deref(),
        );
    }
    finish_diff(
        &compiled.design,
        &compiled.db,
        &mut golden,
        &mut other,
        stop_fs,
        slice_path.as_deref(),
    )
}

fn finish_diff(
    design: &ElaboratedDesign,
    db: &forkline_base::SourceDb,
    golden: &mut Simulator<'_>,
    other: &mut Simulator<'_>,
    stop_fs: u64,
    slice_path: Option<&str>,
) -> Result<Json, String> {
    let Some(div) = lockstep_until_diverge(golden, other, stop_fs) else {
        return Ok(Json::obj(vec![
            ("ok", Json::Bool(false)),
            (
                "err",
                Json::from(format!("no divergence before {stop_fs} fs")),
            ),
            ("cmd", Json::from("diff")),
        ]));
    };
    let roots = root_sites(design, Some(db), golden, other, &div);
    format_diff_result(design, db, other, div, roots, slice_path)
}

fn format_diff_result(
    design: &ElaboratedDesign,
    db: &forkline_base::SourceDb,
    other: &Simulator<'_>,
    div: forkline_sim::Divergence,
    roots: Vec<SliceHop>,
    slice_path: Option<&str>,
) -> Result<Json, String> {
    let root_hop = if let Some(hop) = roots.first() {
        hop.clone()
    } else {
        let sig = div.sigs[0];
        SliceHop {
            time_fs: div.time_fs,
            delta: div.delta,
            path: design.signal(sig).path.clone(),
            value: None,
            kind: WriteKind::Normal,
            assign: forkline_sim::NO_ASSIGN,
            file: None,
            line: None,
            col: None,
            snippet: None,
        }
    };
    let class = match root_hop.kind {
        WriteKind::Force | WriteKind::Deposit => "injected",
        _ => "assign",
    };
    let slice_sig = if let Some(path) = slice_path {
        lookup_sig(design, path)?
    } else if let Some(hop) = roots.first() {
        lookup_sig(design, &hop.path).unwrap_or(div.sigs[0])
    } else {
        div.sigs[0]
    };
    let slice_at = if slice_path.is_some() {
        None
    } else {
        Some(div.time_fs)
    };
    let chain = backward_slice(design, Some(db), other, slice_sig, slice_at, 64).unwrap_or_default();
    let divergent = div
        .sigs
        .iter()
        .map(|sig| Json::from(design.signal(*sig).path.as_str()))
        .collect();
    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("cmd", Json::from("diff")),
        ("t_div_ns", Json::Float(div.time_fs as f64 / 1_000_000.0)),
        ("t_div_fs", Json::UInt(div.time_fs)),
        ("root", root_json(&root_hop)),
        ("chain", Json::Array(chain.iter().map(hop_json).collect())),
        ("class", Json::from(class)),
        ("confidence", Json::from("high")),
        ("divergent_at_t", Json::Array(divergent)),
    ]))
}

fn lookup_sig(design: &ElaboratedDesign, path: &str) -> Result<SigId, String> {
    let map = &design.path_to_sig;
    let low = path.to_ascii_lowercase();
    if let Some(id) = map.get(&low) {
        return Ok(*id);
    }
    if let Some(stripped) = low.strip_prefix('.') {
        if let Some(id) = map.get(stripped) {
            return Ok(*id);
        }
    } else {
        let dotted = format!(".{low}");
        if let Some(id) = map.get(&dotted) {
            return Ok(*id);
        }
    }
    let suffix = if low.starts_with('.') {
        low.clone()
    } else {
        format!(".{low}")
    };
    let mut hits: Vec<(&String, SigId)> = map
        .iter()
        .filter(|(k, _)| k.ends_with(&suffix))
        .map(|(k, id)| (k, *id))
        .collect();
    hits.sort_by(|a, b| a.0.cmp(b.0));
    match hits.len() {
        1 => Ok(hits[0].1),
        0 => Err(format!("unknown path: {path}")),
        _ => {
            let sample: Vec<&str> = hits.iter().take(4).map(|(k, _)| k.as_str()).collect();
            Err(format!(
                "ambiguous path '{path}' matches {} signals ({})",
                hits.len(),
                sample.join(", ")
            ))
        }
    }
}

fn kind_name(kind: WriteKind) -> &'static str {
    match kind {
        WriteKind::Normal => "normal",
        WriteKind::Force => "force",
        WriteKind::Deposit => "deposit",
        WriteKind::PortLink => "port_link",
    }
}

fn hop_json(hop: &SliceHop) -> Json {
    Json::obj(vec![
        ("time_ns", Json::Float(hop.time_fs as f64 / 1_000_000.0)),
        ("time_fs", Json::UInt(hop.time_fs)),
        ("path", Json::from(hop.path.as_str())),
        ("kind", Json::from(kind_name(hop.kind))),
        ("file", opt_json_str(hop.file.as_deref())),
        ("line", opt_json_u32(hop.line)),
        ("col", opt_json_u32(hop.col)),
        ("snippet", opt_json_str(hop.snippet.as_deref())),
        ("value", opt_json_str(hop.value.as_deref())),
    ])
}

fn root_json(hop: &SliceHop) -> Json {
    Json::obj(vec![
        ("path", Json::from(hop.path.as_str())),
        ("t_ns", Json::Float(hop.time_fs as f64 / 1_000_000.0)),
        ("t_fs", Json::UInt(hop.time_fs)),
        ("file", opt_json_str(hop.file.as_deref())),
        ("line", opt_json_u32(hop.line)),
        ("col", opt_json_u32(hop.col)),
        ("snippet", opt_json_str(hop.snippet.as_deref())),
        ("kind", Json::from(kind_name(hop.kind))),
    ])
}

fn opt_json_str(v: Option<&str>) -> Json {
    match v {
        Some(s) => Json::from(s),
        None => Json::Null,
    }
}

fn opt_json_u32(v: Option<u32>) -> Json {
    match v {
        Some(n) => Json::UInt(u64::from(n)),
        None => Json::Null,
    }
}


pub(super) fn tool_cov_report(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "session", "until"])?;
    let sid = req_session_id(obj)?;
    let until_fs = match opt_str(obj, "until")? {
        Some(t) => Some(parse_time_fs(&t)?),
        None => None,
    };
    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    // If live coverage is enabled on the session, report directly from the active branch
    // (preserving any forces/deposits/branch history!) instead of re-simulating from t=0.
    if let (Some((plan, bc)), Some(cov_state)) =
        (sess.cov.as_ref(), sess.active_state().coverage.as_deref())
    {
        let now_fs = sess.now_fs();
        if until_fs.is_none_or(|t| t <= now_fs) {
            let cov_json = forkline_sim::coverage_to_json(
                &sess.compiled.design,
                Some(&sess.compiled.db),
                plan,
                cov_state,
            );
            return Ok(Json::obj(vec![
                ("ok", Json::Bool(true)),
                ("session_id", Json::from(sid)),
                ("time_fs", Json::UInt(now_fs)),
                ("live_branch", Json::Bool(true)),
                ("coverage", cov_json),
            ]));
        }
        // Advance a read-only clone of the active branch to `until_fs` with precompiled coverage.
        let mut sim = Simulator::from_snapshot_with_plan(
            &sess.compiled.design,
            Arc::clone(&sess.compiled.plan),
            sess.active_state().clone(),
        );
        sim.attach_precompiled_coverage(Arc::clone(plan), Arc::clone(bc));
        sim.set_quiet(true);
        sim.run_until(until_fs.unwrap());
        let cov_json = sim
            .state
            .coverage
            .as_deref()
            .map(|cs| {
                forkline_sim::coverage_to_json(
                    &sess.compiled.design,
                    Some(&sess.compiled.db),
                    plan,
                    cs,
                )
            })
            .unwrap_or(Json::Null);
        return Ok(Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("session_id", Json::from(sid)),
            ("time_fs", Json::UInt(sim.state.now_fs)),
            ("live_branch", Json::Bool(true)),
            ("coverage", cov_json),
        ]));
    }

    let stop_fs = until_fs.unwrap_or_else(|| sess.now_fs());
    let mut sim = Simulator::with_plan(&sess.compiled.design, Arc::clone(&sess.compiled.plan));
    sim.set_quiet(true);
    let plan = sim.enable_coverage(Some(&sess.compiled.db));
    sim.run_until(stop_fs);
    let cov_json = if let Some(cov_state) = sim.state.coverage.as_deref() {
        forkline_sim::coverage_to_json(&sess.compiled.design, Some(&sess.compiled.db), &plan, cov_state)
    } else {
        Json::Null
    };
    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("session_id", Json::from(sid)),
        ("time_fs", Json::UInt(sim.state.now_fs)),
        ("live_branch", Json::Bool(false)),
        ("coverage", cov_json),
    ]))
}

pub(super) fn tool_psl_status(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "session"])?;
    let sid = req_session_id(obj)?;
    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let st = sess.active_state();
    let props: Vec<Json> = sess
        .compiled
        .design
        .psl_asserts
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let kind = match p.kind {
                forkline_elab::ElabPslKind::Always { next_cycle: true, .. } => "assert_always_next",
                forkline_elab::ElabPslKind::Always { next_cycle: false, .. } => "assert_always",
                forkline_elab::ElabPslKind::Never { .. } => "assert_never",
                forkline_elab::ElabPslKind::Cover { .. } => "cover",
            };
            Json::obj(vec![
                ("label", Json::from(p.label.as_str())),
                ("kind", Json::from(kind)),
                ("cover_hits", Json::UInt(st.psl_cover_hits.get(i).copied().unwrap_or(0) as u64)),
            ])
        })
        .collect();
    let psl_errors: Vec<Json> = st
        .output_lines
        .iter()
        .filter(|l| l.contains("PSL assert"))
        .map(|l| Json::from(l.as_str()))
        .collect();
    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("session_id", Json::from(sid)),
        ("time_fs", Json::UInt(st.now_fs)),
        ("total_errors", Json::UInt(st.errors as u64)),
        ("psl_errors", Json::Array(psl_errors)),
        ("properties", Json::Array(props)),
    ]))
}

pub(super) fn tool_formal_smt2(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "cycles",
            "target",
            "check_psl",
            "solver",
            "allow_partial",
            "strict",
        ],
    )?;
    let sid = req_session_id(obj)?;
    let cycles = match lookup(obj, "cycles") {
        None => 8usize,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| "cycles must be a positive integer".to_owned())?
            .max(1) as usize,
    };
    let target = match opt_str(obj, "target")? {
        Some(t) => {
            let (sig, val) = t
                .split_once('=')
                .ok_or_else(|| format!("target must be PATH=VALUE, got `{t}`"))?;
            Some((sig.trim().to_owned(), val.trim().to_owned()))
        }
        None => None,
    };
    let check_psl = opt_bool(obj, "check_psl")?.unwrap_or(target.is_none());
    let allow_partial = opt_bool(obj, "allow_partial")?.unwrap_or(false);
    let strict = opt_bool(obj, "strict")?.unwrap_or(!allow_partial);
    let solver = opt_str(obj, "solver")?;
    if let Some(ref bin) = solver
        && !forkline_formal::is_allowed_solver(bin)
    {
        return Err(format!(
            "unsupported solver `{bin}` (allowed: {})",
            forkline_formal::ALLOWED_SOLVERS.join(", ")
        ));
    }

    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let cfg = forkline_formal::FormalConfig {
        cycles,
        target,
        check_psl,
        emit_model: true,
        strict,
        ..Default::default()
    };
    let res = match forkline_formal::lower_to_smt2(&sess.compiled.design, &cfg) {
        Ok(r) => r,
        Err(e) => return Ok(fail(e)),
    };

    let mut entries = vec![
        ("ok", Json::Bool(true)),
        ("session_id", Json::from(sid)),
        ("cycles", Json::UInt(res.cycles as u64)),
        ("num_signals", Json::UInt(res.num_signals as u64)),
        ("num_state_regs", Json::UInt(res.num_state_regs as u64)),
        ("num_psl_props", Json::UInt(res.num_psl_props as u64)),
        (
            "target_resolved",
            res.target_resolved
                .as_ref()
                .map(|s| Json::from(s.as_str()))
                .unwrap_or(Json::Null),
        ),
        ("partial_model", Json::Bool(!res.is_complete())),
        (
            "warnings",
            Json::Array(res.warnings.iter().cloned().map(Json::Str).collect()),
        ),
        ("smt2_bytes", Json::UInt(res.smt2.len() as u64)),
        ("smt2", Json::from(res.smt2.as_str())),
    ];
    if let Some(ref bin) = solver {
        match forkline_formal::solve_smt2(&res.smt2, bin) {
            Ok(mut sr) => {
                if sr.status == "unsat" && !res.is_complete() {
                    sr.status = "incomplete".to_owned();
                }
                entries.push(("solver", Json::from(sr.solver.as_str())));
                entries.push(("status", Json::from(sr.status.as_str())));
                if sr.status == "sat" {
                    let wt = forkline_formal::parse_smt2_model(&sr.raw_output, &sess.compiled.design);
                    entries.push(("witness", forkline_formal::witness_to_json(&wt)));
                }
            }
            Err(e) => entries.push(("solver_err", Json::from(e))),
        }
    }
    Ok(Json::obj(entries))
}

pub(super) fn tool_tbf_xguard(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "session", "arm", "scope"])?;
    let sid = req_session_id(obj)?;
    let arm = opt_bool(obj, "arm")?;
    let scope = opt_str(obj, "scope")?;
    let sess = match server.sessions.session_mut(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let branch_name = sess.active_branch.clone();
    let head = sess.branches.get_mut(&branch_name).expect("active branch");
    if let Some(a) = arm {
        head.state.tbf.xguard_armed = a;
    }
    if let Some(sc) = scope {
        head.state.tbf.xguard_filter = sc.to_ascii_lowercase();
    }
    let viols: Vec<Json> = head
        .state
        .tbf
        .xguard_violations
        .iter()
        .map(|&(t_fs, sig)| {
            Json::obj(vec![
                ("time_fs", Json::UInt(t_fs)),
                ("signal", Json::from(sess.compiled.design.signal(sig).path.as_str())),
            ])
        })
        .collect();
    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("session_id", Json::from(sid)),
        ("armed", Json::Bool(head.state.tbf.xguard_armed)),
        ("scope", Json::from(head.state.tbf.xguard_filter.as_str())),
        ("violations", Json::Array(viols)),
    ]))
}

