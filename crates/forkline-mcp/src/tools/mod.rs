//! Resident MCP tool schemas and dispatch.
//!
//! `Err` from [`dispatch`] means the arguments or the tool name are invalid.
//! Tool-level failures return `Ok` with `"ok": false`.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use forkline_base::Json;
use forkline_elab::to_static_model_json;
mod debug;
mod schema;
mod v3;
#[cfg(test)]
mod tests;

use debug::{
    tool_cov_report, tool_diff, tool_diff_branches, tool_formal_smt2, tool_psl_status, tool_slice,
    tool_tbf_xguard,
};
use schema::build_specs;
use v3::{
    tool_cdc, tool_chaos, tool_close_holes, tool_fault_campaign, tool_fix, tool_formal_atpg,
    tool_formal_btor2, tool_formal_prove, tool_fuzz, tool_hw_replay, tool_mine, tool_mutate,
    tool_wave_sparkline, tool_why,
};

use forkline_sim::{Simulator, VcdWriter};

use crate::session::parse_time_fs;
use crate::server::McpServer;

pub struct ToolSpec {
    pub name: &'static str,
    pub description: &'static str,
    pub input_schema: Json,
    pub annotations: Json,
}

pub fn tool_specs() -> &'static [ToolSpec] {
    use std::sync::OnceLock;
    static SPECS: OnceLock<Vec<ToolSpec>> = OnceLock::new();
    SPECS.get_or_init(build_specs)
}

pub fn find_spec(name: &str) -> Option<&'static ToolSpec> {
    tool_specs().iter().find(|s| s.name == name)
}

pub fn dispatch(server: &mut McpServer, name: &str, args: &Json) -> Result<Json, String> {
    match name {
        "forkline_load" => tool_load(server, args),
        "forkline_close" => tool_close(server, args),
        "forkline_tree" => tool_tree(server, args),
        "forkline_find" => tool_find(server, args),
        "forkline_static_model" => tool_static_model(server, args),
        "forkline_run" => tool_run(server, args, false),
        "forkline_step" => tool_run(server, args, true),
        "forkline_checkpoint" => tool_checkpoint(server, args),
        "forkline_rewind" => tool_rewind(server, args),
        "forkline_branch" => tool_branch(server, args),
        "forkline_get" => tool_get(server, args),
        "forkline_when" => tool_when(server, args),
        "forkline_changes" => tool_changes(server, args),
        "forkline_force" => tool_force(server, args),
        "forkline_deposit" => tool_deposit(server, args),
        "forkline_release" => tool_release(server, args),
        "forkline_vcd" | "forkline_wave_window" => tool_vcd(server, args),
        "forkline_diff" | "probe_diff" | "probe_diff_last_pass" => tool_diff(server, args),
        "forkline_diff_branches" => tool_diff_branches(server, args),
        "forkline_slice" => tool_slice(server, args),
        "forkline_cov_report" => tool_cov_report(server, args),
        "forkline_psl_status" => tool_psl_status(server, args),
        "forkline_formal_smt2" => tool_formal_smt2(server, args),
        "forkline_formal_btor2" => tool_formal_btor2(server, args),
        "forkline_formal_prove" => tool_formal_prove(server, args),
        "forkline_formal_atpg" => tool_formal_atpg(server, args),
        "forkline_why" | "forkline_whatif" => tool_why(server, args),
        "forkline_fix" => tool_fix(server, args),
        "forkline_mutate" => tool_mutate(server, args),
        "forkline_fault_campaign" => tool_fault_campaign(server, args),
        "forkline_fuzz" => tool_fuzz(server, args),
        "forkline_cdc" | "probe_cdc" => tool_cdc(server, args),
        "forkline_chaos" | "probe_chaos" => tool_chaos(server, args, false),
        "probe_xprop" => tool_chaos(server, args, true),
        "forkline_mine" | "probe_mine" => tool_mine(server, args),
        "forkline_hw_replay" | "probe_hw_replay" => tool_hw_replay(server, args),
        "forkline_close_holes" => tool_close_holes(server, args),
        "forkline_wave_sparkline" => tool_wave_sparkline(server, args),
        "forkline_tbf_xguard" => tool_tbf_xguard(server, args),
        "probe_run" => tool_probe_run(server, args),
        "probe_get" => tool_get(server, args),
        "probe_when" => tool_when(server, args),
        "probe_changes" => tool_changes(server, args),
        "probe_tree" => tool_tree(server, args),
        "probe_find" => tool_find(server, args),
        "probe_setup" => tool_probe_setup(server, args),
        other => Err(format!("unknown tool: {other}")),
    }
}

pub(super) fn fail(err: impl Into<String>) -> Json {
    Json::obj(vec![
        ("ok", Json::Bool(false)),
        ("err", Json::from(err.into())),
    ])
}

fn tool_load(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "top",
            "src",
            "generics",
            "auto_checkpoint_ns",
            "session_id",
            "provenance",
            "coverage",
        ],
    )?;
    let top = req_str(obj, "top")?;
    if !is_ident(&top) {
        return Err(format!("top must be an identifier, got '{top}'"));
    }
    let src = req_str_array(obj, "src", 64)?;
    let generics = match lookup(obj, "generics") {
        None => Vec::new(),
        Some(v) => parse_generics(v)?,
    };
    let auto = match lookup(obj, "auto_checkpoint_ns") {
        None => 0,
        Some(v) => parse_auto_checkpoint(v)?,
    };
    let provenance = opt_bool(obj, "provenance")?.unwrap_or_default();
    let coverage = opt_bool(obj, "coverage")?.unwrap_or_default();
    let files = expand_sources(server, &src)?;
    let compiled = match server.sessions.compile_or_get(&top, &generics, &files) {
        Ok(c) => c,
        Err(err) => return Ok(fail(err)),
    };
    let id = match server
        .sessions
        .open_session_with_options(compiled, auto, provenance, coverage)
    {
        Ok(id) => id,
        Err(err) => return Ok(fail(err)),
    };
    let sess = server.sessions.session(&id).map_err(fail_err)?;
    let rel_files: Vec<Json> = sess
        .compiled
        .files
        .iter()
        .map(|p| Json::from(relative_slash(server.jail.root(), p)))
        .collect();
    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("session_id", Json::from(id)),
        ("top", Json::from(top)),
        ("files", Json::Array(rel_files)),
        ("time_fs", Json::UInt(sess.now_fs())),
        ("provenance", Json::Bool(provenance)),
        ("coverage", Json::Bool(coverage)),
    ]))
}

fn tool_close(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "session"])?;
    let sid = req_session_id(obj)?;
    match server.sessions.close_session(&sid) {
        Ok(()) => Ok(Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("session_id", Json::from(sid)),
        ])),
        Err(err) => Ok(fail(err)),
    }
}

fn tool_tree(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "session"])?;
    let sid = req_session_id(obj)?;
    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let mut paths: Vec<&String> = sess.compiled.design.path_to_sig.keys().collect();
    paths.sort();
    let truncated = paths.len() > 10_000;
    let paths: Vec<Json> = paths
        .into_iter()
        .take(10_000)
        .map(|p| Json::from(p.as_str()))
        .collect();
    let mut entries = vec![
        ("ok", Json::Bool(true)),
        ("paths", Json::Array(paths)),
    ];
    if truncated {
        entries.push(("truncated", Json::Bool(true)));
    }
    Ok(Json::obj(entries))
}

fn tool_find(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "session", "regex", "pattern", "query"])?;
    let sid = req_session_id(obj)?;
    let pat = req_alias(obj, &["regex", "pattern", "query"])?;
    if !is_regex_pat(&pat) {
        return Err(format!("regex must match the pattern schema, got '{pat}'"));
    }
    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let mut keys: Vec<&String> = sess.compiled.design.path_to_sig.keys().collect();
    keys.sort();
    let mut matches = Vec::new();
    let mut truncated = false;
    for key in keys {
        if !find_match(&pat, key) {
            continue;
        }
        if matches.len() >= 10_000 {
            truncated = true;
            break;
        }
        matches.push(Json::from(key.as_str()));
    }
    let mut entries = vec![
        ("ok", Json::Bool(true)),
        ("matches", Json::Array(matches)),
    ];
    if truncated {
        entries.push(("truncated", Json::Bool(true)));
    }
    Ok(Json::obj(entries))
}

fn tool_static_model(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id"])?;
    let sid = req_session_id(obj)?;
    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let model = to_static_model_json(&sess.compiled.design);
    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("model", model),
    ]))
}

fn tool_run(server: &mut McpServer, args: &Json, is_step: bool) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "until", "cycles", "clock", "time"])?;
    let sid = req_session_id(obj)?;
    let until_raw = opt_alias(obj, &["until", "time"])?;
    let cycles = match lookup(obj, "cycles") {
        None => None,
        Some(v) => Some(req_pos_int(v, "cycles")?),
    };
    let clock = match lookup(obj, "clock") {
        None => None,
        Some(v) => {
            let s = v.as_str().ok_or_else(|| "clock must be a string".to_owned())?;
            if !is_signal(s) {
                return Err(format!("clock is not a signal path: '{s}'"));
            }
            Some(s.to_owned())
        }
    };
    if cycles.is_some() && clock.is_none() {
        return Err("clock is required when cycles is set".to_owned());
    }
    if !is_step && until_raw.is_none() && cycles.is_none() {
        return Err("forkline_run requires until or cycles".to_owned());
    }
    run_session(server, &sid, until_raw.as_deref(), cycles, clock.as_deref(), is_step)
}

fn tool_probe_run(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &[
            "session_id",
            "session",
            "until",
            "time",
            "cycles",
            "clock",
            "top",
            "toplevel",
            "src",
            "files",
            "sources",
            "generics",
            "auto_checkpoint_ns",
        ],
    )?;
    let sid = if lookup(obj, "session_id").is_some() || lookup(obj, "session").is_some() {
        req_session_id(obj)?
    } else {
        let top = opt_alias(obj, &["top", "toplevel"])?;
        let src_present = lookup(obj, "src").is_some()
            || lookup(obj, "files").is_some()
            || lookup(obj, "sources").is_some();
        match top {
            Some(top) if src_present => {
                let loaded = load_from_aliases(server, obj, top)?;
                if loaded.get("ok").and_then(Json::as_bool) != Some(true) {
                    return Ok(loaded);
                }
                loaded
                    .get("session_id")
                    .and_then(Json::as_str)
                    .ok_or_else(|| "load did not return session_id".to_owned())?
                    .to_owned()
            }
            _ => {
                return Err(
                    "probe_run requires session_id, or top and src to load a design".to_owned(),
                );
            }
        }
    };
    let until_raw = opt_alias(obj, &["until", "time"])?.or(Some("20us".to_owned()));
    let cycles = match lookup(obj, "cycles") {
        None => None,
        Some(v) => Some(req_pos_int(v, "cycles")?),
    };
    let clock = match lookup(obj, "clock") {
        None => None,
        Some(v) => {
            let s = v.as_str().ok_or_else(|| "clock must be a string".to_owned())?;
            if !is_signal(s) {
                return Err(format!("clock is not a signal path: '{s}'"));
            }
            Some(s.to_owned())
        }
    };
    if cycles.is_some() && clock.is_none() {
        return Err("clock is required when cycles is set".to_owned());
    }
    run_session(
        server,
        &sid,
        until_raw.as_deref(),
        cycles,
        clock.as_deref(),
        false,
    )
}

pub(super) fn load_from_aliases(
    server: &mut McpServer,
    obj: &[(String, Json)],
    top: String,
) -> Result<Json, String> {
    let src_val = lookup(obj, "src")
        .or_else(|| lookup(obj, "files"))
        .or_else(|| lookup(obj, "sources"))
        .ok_or_else(|| "src is required".to_owned())?;
    let mut synthetic = vec![
        ("top".to_owned(), Json::from(top)),
        ("src".to_owned(), src_val.clone()),
    ];
    if let Some(g) = lookup(obj, "generics") {
        synthetic.push(("generics".to_owned(), g.clone()));
    }
    if let Some(a) = lookup(obj, "auto_checkpoint_ns") {
        synthetic.push(("auto_checkpoint_ns".to_owned(), a.clone()));
    }
    tool_load(server, &Json::Object(synthetic))
}

fn run_session(
    server: &mut McpServer,
    sid: &str,
    until_raw: Option<&str>,
    cycles: Option<u64>,
    clock: Option<&str>,
    default_step: bool,
) -> Result<Json, String> {
    if let Some(raw) = until_raw
        && !is_time(raw)
    {
        return Err(format!("until is not a time: '{raw}'"));
    }
    let until_fs = match until_raw {
        Some(raw) => Some(time_to_fs(raw)?),
        None => None,
    };
    let sess = match server.sessions.session_mut(sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let mut stop = until_fs;
    if default_step && stop.is_none() && cycles.is_none() {
        stop = Some(sess.now_fs().saturating_add(1_000_000));
    }
    let outcome = if let Some(n) = cycles {
        let clock = clock.ok_or_else(|| "clock is required when cycles is set".to_owned())?;
        sess.run_cycles_fast(n, clock, stop)
    } else if let Some(stop_fs) = stop {
        sess.run_until(stop_fs).map(|()| true)
    } else {
        Err("no run bound".to_owned())
    };
    match outcome {
        Err(err) => Ok(fail(err)),
        Ok(finished_cycles) => {
            if !finished_cycles {
                return Ok(fail("clock did not complete the requested cycles"));
            }
            Ok(run_status(sess))
        }
    }
}

fn run_status(sess: &crate::session::SimSession) -> Json {
    let state = sess.active_state();
    let start = state.output_lines.len().saturating_sub(200);
    let output: Vec<Json> = state.output_lines[start..]
        .iter()
        .map(|s| Json::from(s.as_str()))
        .collect();
    Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("time_fs", Json::UInt(state.now_fs)),
        ("errors", Json::from(state.errors)),
        ("exit_code", Json::from(state.exit_code as i64)),
        ("checks", Json::from(state.probe.checks)),
        ("output", Json::Array(output)),
    ])
}

fn tool_checkpoint(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "name", "note"])?;
    let sid = req_session_id(obj)?;
    let name = req_str(obj, "name")?;
    if !is_checkpoint_name(&name) {
        return Err(format!("checkpoint name is invalid: '{name}'"));
    }
    let note = match lookup(obj, "note") {
        None => "",
        Some(v) => v
            .as_str()
            .ok_or_else(|| "note must be a string".to_owned())?,
    };
    let sess = match server.sessions.session_mut(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    match sess.checkpoint(&name, note) {
        Ok(()) => Ok(Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("name", Json::from(name.as_str())),
            ("time_fs", Json::UInt(sess.now_fs())),
        ])),
        Err(err) => Ok(fail(err)),
    }
}

fn tool_rewind(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "name", "at"])?;
    let sid = req_session_id(obj)?;
    let name = opt_str(obj, "name")?;
    let at = opt_str(obj, "at")?;
    match (&name, &at) {
        (Some(_), Some(_)) => return Err("rewind accepts name or at, not both".to_owned()),
        (None, None) => return Err("rewind requires name or at".to_owned()),
        _ => {}
    }
    if let Some(name) = &name
        && !is_checkpoint_name(name)
    {
        return Err(format!("checkpoint name is invalid: '{name}'"));
    }
    if let Some(at) = &at
        && !is_time(at)
    {
        return Err(format!("at is not a time: '{at}'"));
    }
    let at_fs = match &at {
        Some(raw) => Some(time_to_fs(raw)?),
        None => None,
    };
    let sess = match server.sessions.session_mut(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let result = if let Some(name) = name {
        sess.rewind(&name)
    } else {
        sess.rewind_to_time(at_fs.unwrap())
    };
    match result {
        Ok(()) => Ok(Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("time_fs", Json::UInt(sess.now_fs())),
        ])),
        Err(err) => Ok(fail(err)),
    }
}

fn tool_branch(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "name", "from"])?;
    let sid = req_session_id(obj)?;
    let name = req_str(obj, "name")?;
    if !is_checkpoint_name(&name) && !is_ident(&name) {
        return Err(format!("branch name is invalid: '{name}'"));
    }
    let from = opt_str(obj, "from")?;
    if let Some(from) = &from
        && !is_checkpoint_name(from)
    {
        return Err(format!("checkpoint name is invalid: '{from}'"));
    }
    let sess = match server.sessions.session_mut(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    match sess.branch(&name, from.as_deref()) {
        Ok(()) => Ok(Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("branch", Json::from(name)),
            ("time_fs", Json::UInt(sess.now_fs())),
        ])),
        Err(err) => Ok(fail(err)),
    }
}

fn tool_get(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "session", "path", "signal", "at"])?;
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
    let sess = match server.sessions.session(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let res = if let Some(at_fs) = at_fs {
        sess.read_path_at(&path, at_fs)
    } else {
        sess.read_path(&path).map(|v| (v, sess.now_fs()))
    };
    match res {
        Ok((value, t_fs)) => Ok(Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("path", Json::from(path)),
            ("value", Json::from(value)),
            ("time_fs", Json::UInt(t_fs)),
        ])),
        Err(err) => Ok(fail(err)),
    }
}

fn tool_when(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &["session_id", "session", "expr", "expression", "from", "to"],
    )?;
    let sid = req_session_id(obj)?;
    let expr = req_alias(obj, &["expr", "expression"])?;
    if !is_expr(&expr) {
        return Err("expr does not match the expression schema".to_owned());
    }
    let pred = parse_pred(&expr)?;
    let (from_fs, to_fs) = window(server, &sid, obj)?;
    let sess = match server.sessions.session_mut(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let saved_state = sess.active_state().clone();
    let saved_ring = sess.auto_ring.clone();
    let res = (|| -> Result<Json, String> {
        if let Err(err) = seek_to(sess, from_fs) {
            return Ok(fail(err));
        }
        let mut times = Vec::new();
        let mut truncated = false;
        let mut prev = false;
        let mut guard = 0u64;
        loop {
            let now = sess.now_fs();
            if now > to_fs {
                break;
            }
            let cur = match eval_pred(sess, &pred) {
                Ok(v) => v,
                Err(err) => return Ok(fail(err)),
            };
            if cur && !prev {
                if times.len() >= 10_000 {
                    truncated = true;
                    break;
                }
                times.push(Json::UInt(now));
            }
            prev = cur;
            if now >= to_fs {
                break;
            }
            guard += 1;
            if guard > 2_000_000 {
                truncated = true;
                break;
            }
            let next = now.saturating_add(1_000_000).min(to_fs);
            if next == now {
                break;
            }
            if let Err(err) = sess.run_until(next) {
                return Ok(fail(err));
            }
            if sess.now_fs() == now {
                break;
            }
        }
        let mut entries = vec![
            ("ok", Json::Bool(true)),
            ("times", Json::Array(times)),
        ];
        if truncated {
            entries.push(("truncated", Json::Bool(true)));
        }
        Ok(Json::obj(entries))
    })();
    sess.restore_state_and_ring(saved_state, saved_ring);
    res
}

fn tool_changes(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(
        args,
        &["session_id", "session", "path", "signal", "from", "to"],
    )?;
    let sid = req_session_id(obj)?;
    let path = req_alias(obj, &["path", "signal"])?;
    if !is_signal(&path) {
        return Err(format!("path is not a signal path: '{path}'"));
    }
    let (from_fs, to_fs) = window(server, &sid, obj)?;
    let sess = match server.sessions.session_mut(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let saved_state = sess.active_state().clone();
    let saved_ring = sess.auto_ring.clone();
    let res = (|| -> Result<Json, String> {
        if let Err(err) = seek_to(sess, from_fs) {
            return Ok(fail(err));
        }
        let mut changes = Vec::new();
        let mut truncated = false;
        let mut prev: Option<String> = None;
        let mut guard = 0u64;
        loop {
            let now = sess.now_fs();
            if now > to_fs {
                break;
            }
            let value = match sess.read_path(&path) {
                Ok(v) => v,
                Err(err) => return Ok(fail(err)),
            };
            let changed = match &prev {
                None => false,
                Some(p) => p != &value,
            };
            if changed {
                if changes.len() >= 10_000 {
                    truncated = true;
                    break;
                }
                changes.push(Json::obj(vec![
                    ("time_fs", Json::UInt(now)),
                    ("value", Json::from(value.clone())),
                ]));
            }
            prev = Some(value);
            if now >= to_fs {
                break;
            }
            guard += 1;
            if guard > 2_000_000 {
                truncated = true;
                break;
            }
            let next = now.saturating_add(1_000_000).min(to_fs);
            if next == now {
                break;
            }
            if let Err(err) = sess.run_until(next) {
                return Ok(fail(err));
            }
            if sess.now_fs() == now {
                break;
            }
        }
        let mut entries = vec![
            ("ok", Json::Bool(true)),
            ("changes", Json::Array(changes)),
        ];
        if truncated {
            entries.push(("truncated", Json::Bool(true)));
        }
        Ok(Json::obj(entries))
    })();
    sess.restore_state_and_ring(saved_state, saved_ring);
    res
}

fn tool_force(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "path", "value", "bit", "for"])?;
    let sid = req_session_id(obj)?;
    let path = req_str(obj, "path")?;
    if !is_signal(&path) {
        return Err(format!("path is not a signal path: '{path}'"));
    }
    let value = req_str(obj, "value")?;
    let bit = match lookup(obj, "bit") {
        None => None,
        Some(v) => Some(req_nonneg(v, "bit")? as usize),
    };
    let dur = opt_str(obj, "for")?;
    if let Some(dur) = &dur
        && !is_time(dur)
    {
        return Err(format!("for is not a time: '{dur}'"));
    }
    let dur_fs = match &dur {
        Some(raw) => Some(time_to_fs(raw)?),
        None => None,
    };
    let sess = match server.sessions.session_mut(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    let release_at = match dur_fs {
        Some(d) => Some(
            sess.now_fs()
                .checked_add(d)
                .ok_or_else(|| "release time overflow".to_owned())?,
        ),
        None => None,
    };
    match sess.force_path(&path, &value, bit, release_at) {
        Ok(()) => Ok(Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("path", Json::from(path)),
            ("time_fs", Json::UInt(sess.now_fs())),
        ])),
        Err(err) => Ok(fail(err)),
    }
}

fn tool_deposit(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "path", "value", "bit"])?;
    let sid = req_session_id(obj)?;
    let path = req_str(obj, "path")?;
    if !is_signal(&path) {
        return Err(format!("path is not a signal path: '{path}'"));
    }
    let value = req_str(obj, "value")?;
    let bit = match lookup(obj, "bit") {
        None => None,
        Some(v) => Some(req_nonneg(v, "bit")? as usize),
    };
    let sess = match server.sessions.session_mut(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    match sess.deposit_path(&path, &value, bit) {
        Ok(()) => Ok(Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("path", Json::from(path)),
            ("time_fs", Json::UInt(sess.now_fs())),
        ])),
        Err(err) => Ok(fail(err)),
    }
}

fn tool_release(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "path"])?;
    let sid = req_session_id(obj)?;
    let path = req_str(obj, "path")?;
    if !is_signal(&path) {
        return Err(format!("path is not a signal path: '{path}'"));
    }
    let sess = match server.sessions.session_mut(&sid) {
        Ok(s) => s,
        Err(err) => return Ok(fail(err)),
    };
    match sess.release_path(&path) {
        Ok(()) => Ok(Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("path", Json::from(path)),
            ("time_fs", Json::UInt(sess.now_fs())),
        ])),
        Err(err) => Ok(fail(err)),
    }
}

fn tool_vcd(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    let obj = expect_obj(args, &["session_id", "session", "from", "to"])?;
    let sid = req_session_id(obj)?;
    let from_raw = req_str(obj, "from")?;
    let to_raw = req_str(obj, "to")?;
    if !is_time(&from_raw) || !is_time(&to_raw) {
        return Err("from and to must be time strings".to_owned());
    }
    let from_fs = time_to_fs(&from_raw)?;
    let to_fs = time_to_fs(&to_raw)?;
    if to_fs < from_fs {
        return Err("to is before from".to_owned());
    }
    // Verify session exists BEFORE creating any directory on disk!
    if let Err(err) = server.sessions.session(&sid) {
        return Ok(fail(err));
    }
    let wave_dir = match server.jail.confine("build/mcp/waves", false) {
        Ok(d) => d,
        Err(err) => return Ok(fail(format!("confine wave dir: {err}"))),
    };
    fs::create_dir_all(&wave_dir).map_err(|e| format!("create wave dir: {e}"))?;
    let rel = format!("build/mcp/waves/{sid}_{from_fs}_{to_fs}.vcd");
    let abs = match server.jail.confine(&rel, false) {
        Ok(p) => p,
        Err(err) => return Ok(fail(format!("confine wave file: {err}"))),
    };
    {
        let sess = match server.sessions.session_mut(&sid) {
            Ok(s) => s,
            Err(err) => return Ok(fail(err)),
        };
        let saved_state = sess.active_state().clone();
        let saved_ring = sess.auto_ring.clone();
        if let Err(err) = seek_to(sess, from_fs) {
            sess.restore_state_and_ring(saved_state, saved_ring);
            return Ok(fail(err));
        }
        let compiled = Arc::clone(&sess.compiled);
        let state = sess.active_state().clone();
        sess.restore_state_and_ring(saved_state, saved_ring);

        let design = &compiled.design;
        let plan = Arc::clone(&compiled.plan);
        let write_result = (|| -> Result<(), String> {
            let mut sim = Simulator::from_snapshot_with_plan(design, plan, state);
            crate::session::configure_session_sim(&mut sim, Some(&server.jail));
            let writer = VcdWriter::create(&abs, design, from_fs)
                .map_err(|e| format!("create vcd: {e}"))?;
            sim.attach_vcd(writer);
            sim.run_until(to_fs);
            sim.finish_vcd();
            Ok(())
        })();
        if let Err(err) = write_result {
            return Ok(fail(err));
        }
    }
    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        ("path", Json::from(rel)),
        ("from_fs", Json::UInt(from_fs)),
        ("to_fs", Json::UInt(to_fs)),
    ]))
}

fn tool_probe_setup(server: &mut McpServer, args: &Json) -> Result<Json, String> {
    expect_obj(args, &[])?;
    let mut files = Vec::new();
    collect_hdl(server.jail.root(), server.jail.root(), &mut files)?;
    files.sort();
    files.truncate(256);
    Ok(Json::obj(vec![
        ("ok", Json::Bool(true)),
        (
            "files",
            Json::Array(files.into_iter().map(Json::from).collect()),
        ),
    ]))
}

fn collect_hdl(root: &Path, dir: &Path, out: &mut Vec<String>) -> Result<(), String> {
    if out.len() >= 256 {
        return Ok(());
    }
    let rd = match fs::read_dir(dir) {
        Ok(rd) => rd,
        Err(err) => return Err(format!("read {}: {err}", dir.display())),
    };
    for ent in rd {
        if out.len() >= 256 {
            break;
        }
        let ent = ent.map_err(|e| format!("read dir entry: {e}"))?;
        let ft = ent.file_type().map_err(|e| format!("file type: {e}"))?;
        if ft.is_symlink() {
            continue;
        }
        let path = ent.path();
        if ft.is_dir() {
            if is_ignored_dir(&path) {
                continue;
            }
            collect_hdl(root, &path, out)?;
        } else if ft.is_file() {
            let ext = path
                .extension()
                .and_then(|e| e.to_str())
                .unwrap_or("")
                .to_ascii_lowercase();
            if ext == "vhd" || ext == "vhdl" {
                out.push(relative_slash(root, &path));
            }
        }
    }
    Ok(())
}

fn window(
    server: &McpServer,
    sid: &str,
    obj: &[(String, Json)],
) -> Result<(u64, u64), String> {
    let from_raw = opt_str(obj, "from")?;
    let to_raw = opt_str(obj, "to")?;
    if let Some(raw) = &from_raw
        && !is_time(raw)
    {
        return Err(format!("from is not a time: '{raw}'"));
    }
    if let Some(raw) = &to_raw
        && !is_time(raw)
    {
        return Err(format!("to is not a time: '{raw}'"));
    }
    let sess = server.sessions.session(sid)?;
    let now = sess.now_fs();
    if to_raw.is_none() && now == 0 {
        return Err("no time window".to_owned());
    }
    let from_fs = match from_raw {
        Some(raw) => time_to_fs(&raw)?,
        None => 0,
    };
    let to_fs = match to_raw {
        Some(raw) => time_to_fs(&raw)?,
        None => now,
    };
    if to_fs < from_fs {
        return Err("to is before from".to_owned());
    }
    Ok((from_fs, to_fs))
}

fn seek_to(sess: &mut crate::session::SimSession, at_fs: u64) -> Result<(), String> {
    if sess.now_fs() == at_fs {
        return Ok(());
    }
    if sess.now_fs() < at_fs && sess.checkpoints.is_empty() && sess.auto_ring.is_empty() {
        return sess.run_until(at_fs);
    }
    sess.rewind_to_time(at_fs)
}

fn expand_sources(server: &McpServer, src: &[String]) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    for raw in src {
        if raw.chars().any(|c| matches!(c, '*' | '?' | '[')) {
            let mut found = Vec::new();
            walk_files(server.jail.root(), &mut found)?;
            let mut matched = Vec::new();
            for path in found {
                let rel = relative_slash(server.jail.root(), &path);
                if glob_match(raw, &rel) {
                    let confined = server
                        .jail
                        .confine(&rel, true)
                        .map_err(|e| e.to_string())?;
                    matched.push(confined);
                }
            }
            matched.sort();
            if matched.is_empty() {
                return Err(format!("glob '{raw}' matched no files inside the project root"));
            }
            files.extend(matched);
        } else {
            let path = server
                .jail
                .confine(raw, true)
                .map_err(|e| e.to_string())?;
            files.push(path);
        }
        if files.len() > 64 {
            return Err("src expands to more than 64 files".to_owned());
        }
    }
    if files.is_empty() {
        return Err("src must list at least one file".to_owned());
    }
    Ok(files)
}

fn is_ignored_dir(path: &Path) -> bool {
    matches!(
        path.file_name().and_then(|s| s.to_str()),
        Some(".git" | "target" | "build" | "node_modules" | "__pycache__")
    )
}

fn walk_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let rd = fs::read_dir(dir).map_err(|e| format!("read {}: {e}", dir.display()))?;
    for ent in rd {
        let ent = ent.map_err(|e| format!("dir entry: {e}"))?;
        let ft = ent.file_type().map_err(|e| format!("file type: {e}"))?;
        if ft.is_symlink() {
            continue;
        }
        let path = ent.path();
        if ft.is_dir() {
            if is_ignored_dir(&path) {
                continue;
            }
            walk_files(&path, out)?;
        } else if ft.is_file() {
            out.push(path);
        }
    }
    Ok(())
}

fn glob_match(pat: &str, path: &str) -> bool {
    let pat_parts: Vec<&str> = pat.split(['/', '\\']).filter(|s| !s.is_empty()).collect();
    let text_parts: Vec<&str> = path.split(['/', '\\']).filter(|s| !s.is_empty()).collect();
    match_parts(&pat_parts, &text_parts)
}

fn match_parts(pat: &[&str], text: &[&str]) -> bool {
    let mut pi = 0usize;
    let mut ti = 0usize;
    let mut star_next_pi: Option<usize> = None;
    let mut star_ti = 0usize;

    while ti < text.len() {
        if pi < pat.len() {
            if pat[pi] == "**" {
                while pi < pat.len() && pat[pi] == "**" {
                    pi += 1;
                }
                star_next_pi = Some(pi);
                star_ti = ti;
                continue;
            }
            if comp_match(pat[pi], text[ti]) {
                pi += 1;
                ti += 1;
                continue;
            }
        }
        if let Some(s_pi) = star_next_pi {
            pi = s_pi;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while pi < pat.len() && pat[pi] == "**" {
        pi += 1;
    }
    pi == pat.len()
}

fn comp_match(pat: &str, text: &str) -> bool {
    let p = pat.as_bytes();
    let t = text.as_bytes();
    let mut pi = 0usize;
    let mut ti = 0usize;
    let mut star_next_pi: Option<usize> = None;
    let mut star_ti = 0usize;

    while ti < t.len() {
        if pi < p.len() {
            match p[pi] {
                b'*' => {
                    while pi < p.len() && p[pi] == b'*' {
                        pi += 1;
                    }
                    star_next_pi = Some(pi);
                    star_ti = ti;
                    continue;
                }
                b'?' => {
                    pi += 1;
                    ti += 1;
                    continue;
                }
                b'[' => {
                    let Some(rel_close) = p[pi + 1..].iter().position(|&c| c == b']') else {
                        return false;
                    };
                    let close = pi + 1 + rel_close;
                    if class_has(&p[pi + 1..close], t[ti]) {
                        pi = close + 1;
                        ti += 1;
                        continue;
                    }
                }
                c if c == t[ti] => {
                    pi += 1;
                    ti += 1;
                    continue;
                }
                _ => {}
            }
        }
        if let Some(s_pi) = star_next_pi {
            pi = s_pi;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == b'*' {
        pi += 1;
    }
    pi == p.len()
}

fn class_has(class: &[u8], ch: u8) -> bool {
    if class.is_empty() {
        return false;
    }
    let (neg, class) = if class[0] == b'!' || class[0] == b'^' {
        (true, &class[1..])
    } else {
        (false, class)
    };
    let mut i = 0;
    let mut hit = false;
    while i < class.len() {
        if i + 2 < class.len() && class[i + 1] == b'-' {
            let a = class[i];
            let b = class[i + 2];
            if ch >= a && ch <= b {
                hit = true;
                break;
            }
            i += 3;
        } else {
            if class[i] == ch {
                hit = true;
                break;
            }
            i += 1;
        }
    }
    if neg {
        !hit
    } else {
        hit
    }
}

fn find_match(pat: &str, text: &str) -> bool {
    if pat.contains('*') {
        star_match(pat, text)
    } else {
        text.contains(pat)
    }
}

fn star_match(pat: &str, text: &str) -> bool {
    let p = pat.as_bytes();
    let t = text.as_bytes();
    let mut pi = 0usize;
    let mut ti = 0usize;
    let mut star_next_pi: Option<usize> = None;
    let mut star_ti = 0usize;

    while ti < t.len() {
        if pi < p.len() && p[pi] == b'*' {
            while pi < p.len() && p[pi] == b'*' {
                pi += 1;
            }
            star_next_pi = Some(pi);
            star_ti = ti;
        } else if pi < p.len() && p[pi] == t[ti] {
            pi += 1;
            ti += 1;
        } else if let Some(s_pi) = star_next_pi {
            pi = s_pi;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == b'*' {
        pi += 1;
    }
    pi == p.len()
}

#[derive(Debug)]
enum Pred {
    Cmp {
        path: String,
        eq: bool,
        value: String,
    },
    And(Box<Pred>, Box<Pred>),
    Or(Box<Pred>, Box<Pred>),
}

fn parse_pred(expr: &str) -> Result<Pred, String> {
    let parts = split_kw(expr, "or")?;
    if parts.is_empty() {
        return Err("empty expr".to_owned());
    }
    let mut acc = parse_and(&parts[0])?;
    for part in parts.iter().skip(1) {
        acc = Pred::Or(Box::new(acc), Box::new(parse_and(part)?));
    }
    Ok(acc)
}

fn parse_and(expr: &str) -> Result<Pred, String> {
    let parts = split_kw(expr, "and")?;
    if parts.is_empty() {
        return Err("empty expr".to_owned());
    }
    let mut acc = parse_term(parts[0].trim())?;
    for part in parts.iter().skip(1) {
        acc = Pred::And(Box::new(acc), Box::new(parse_term(part.trim())?));
    }
    Ok(acc)
}

fn parse_term(term: &str) -> Result<Pred, String> {
    let bytes = term.as_bytes();
    let mut i = 0;
    let mut in_quote: Option<u8> = None;
    while i < bytes.len() {
        let c = bytes[i];
        if let Some(q) = in_quote {
            if c == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        if c == b'\'' || c == b'"' {
            in_quote = Some(c);
            i += 1;
            continue;
        }
        let rest = &term[i..];
        let (op, len, eq) = if rest.starts_with("==") {
            ("==", 2, true)
        } else if rest.starts_with("!=") {
            ("!=", 2, false)
        } else if rest.starts_with("/=") {
            ("/=", 2, false)
        } else if rest.starts_with('=') {
            ("=", 1, true)
        } else {
            i += 1;
            continue;
        };
        let path = term[..i].trim();
        let value = term[i + len..].trim();
        if path.is_empty() || value.is_empty() {
            return Err(format!("bad comparison '{term}'"));
        }
        if !is_signal(path) {
            return Err(format!("expr path is not a signal: '{path}'"));
        }
        let value = unquote(value);
        if value.is_empty() {
            return Err(format!("empty compare value in '{term}'"));
        }
        let _ = op;
        return Ok(Pred::Cmp {
            path: path.to_owned(),
            eq,
            value,
        });
    }
    Err(format!("expr term needs a comparison: '{term}'"))
}

fn unquote(raw: &str) -> String {
    let s = raw.trim();
    let b = s.as_bytes();
    if b.len() >= 2
        && ((b[0] == b'\'' && b[b.len() - 1] == b'\'') || (b[0] == b'"' && b[b.len() - 1] == b'"'))
    {
        s[1..s.len() - 1].to_owned()
    } else {
        s.to_owned()
    }
}

fn split_kw(expr: &str, kw: &str) -> Result<Vec<String>, String> {
    let bytes = expr.as_bytes();
    let mut out = Vec::new();
    let mut start = 0;
    let mut i = 0;
    let mut in_quote: Option<u8> = None;
    let needle = format!(" {kw} ");
    let nb = needle.as_bytes();
    while i < bytes.len() {
        let c = bytes[i];
        if let Some(q) = in_quote {
            if c == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        if c == b'\'' || c == b'"' {
            in_quote = Some(c);
            i += 1;
            continue;
        }
        if i + nb.len() <= bytes.len() && &bytes[i..i + nb.len()] == nb {
            out.push(expr[start..i].to_owned());
            i += nb.len();
            start = i;
            continue;
        }
        i += 1;
    }
    out.push(expr[start..].to_owned());
    if out.iter().any(|p| p.trim().is_empty()) {
        return Err(format!("empty '{kw}' operand in expr"));
    }
    Ok(out)
}

fn eval_pred(sess: &crate::session::SimSession, pred: &Pred) -> Result<bool, String> {
    match pred {
        Pred::Cmp { path, eq, value } => {
            let got = sess.read_path(path)?;
            let same = values_eq(&got, value);
            Ok(if *eq { same } else { !same })
        }
        Pred::And(a, b) => Ok(eval_pred(sess, a)? && eval_pred(sess, b)?),
        Pred::Or(a, b) => Ok(eval_pred(sess, a)? || eval_pred(sess, b)?),
    }
}

fn values_eq(got: &str, want: &str) -> bool {
    let g = got.trim().trim_matches('"').trim_matches('\'');
    let w = want.trim();
    if g == w {
        return true;
    }
    g.eq_ignore_ascii_case(w)
}

fn parse_generics(v: &Json) -> Result<Vec<(String, String)>, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| "generics must be an array of NAME=VAL strings".to_owned())?;
    let mut out = Vec::new();
    for item in arr {
        let s = item
            .as_str()
            .ok_or_else(|| "generics entries must be strings".to_owned())?;
        let (name, val) = s
            .split_once('=')
            .ok_or_else(|| format!("generic must be NAME=VAL, got '{s}'"))?;
        if !is_ident(name) {
            return Err(format!("generic name is not an identifier: '{name}'"));
        }
        if val.is_empty() || val.len() > 200 {
            return Err(format!("generic value is invalid: '{val}'"));
        }
        out.push((name.to_owned(), val.to_owned()));
    }
    Ok(out)
}

fn parse_auto_checkpoint(v: &Json) -> Result<u64, String> {
    if let Some(s) = v.as_str() {
        if !is_time(s) {
            return Err(format!("auto_checkpoint_ns is not a time: '{s}'"));
        }
        return time_to_fs(s);
    }
    if let Some(n) = v.as_u64() {
        return n
            .checked_mul(1_000_000)
            .ok_or_else(|| "auto_checkpoint_ns overflow".to_owned());
    }
    if let Json::Float(f) = v {
        if !f.is_finite() || *f < 0.0 {
            return Err("auto_checkpoint_ns must be non-negative".to_owned());
        }
        let fs = f * 1_000_000.0;
        if fs > u64::MAX as f64 {
            return Err("auto_checkpoint_ns overflow".to_owned());
        }
        return Ok(fs.round() as u64);
    }
    Err("auto_checkpoint_ns must be a number or time string".to_owned())
}

pub(super) fn time_to_fs(raw: &str) -> Result<u64, String> {
    if !raw.contains('.') {
        return parse_time_fs(raw);
    }
    let split = raw
        .find(|c: char| c.is_ascii_alphabetic())
        .unwrap_or(raw.len());
    let (num, suf) = raw.split_at(split);
    let mag: f64 = num
        .parse()
        .map_err(|_| format!("bad time magnitude '{num}'"))?;
    if !mag.is_finite() || mag < 0.0 {
        return Err(format!("bad time '{raw}'"));
    }
    let mult: f64 = if suf.is_empty() {
        1_000_000.0
    } else {
        match suf.to_ascii_lowercase().as_str() {
            "fs" => 1.0,
            "ps" => 1_000.0,
            "ns" => 1_000_000.0,
            "us" => 1_000_000_000.0,
            "ms" => 1_000_000_000_000.0,
            "s" => 1_000_000_000_000_000.0,
            other => return Err(format!("unknown time suffix '{other}'")),
        }
    };
    let fs = mag * mult;
    if !fs.is_finite() || fs > u64::MAX as f64 {
        return Err(format!("time overflow '{raw}'"));
    }
    Ok(fs.round() as u64)
}


pub(super) fn expect_obj<'a>(args: &'a Json, allowed: &[&str]) -> Result<&'a [(String, Json)], String> {
    let obj = args
        .as_object()
        .ok_or_else(|| "arguments must be an object".to_owned())?;
    for (k, _) in obj {
        if !allowed.contains(&k.as_str()) {
            return Err(format!("unknown argument '{k}'"));
        }
    }
    Ok(obj)
}

pub(super) fn lookup<'a>(obj: &'a [(String, Json)], key: &str) -> Option<&'a Json> {
    obj.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v)
}

pub(super) fn req_str(obj: &[(String, Json)], key: &str) -> Result<String, String> {
    match lookup(obj, key) {
        Some(v) => v
            .as_str()
            .map(|s| s.to_owned())
            .ok_or_else(|| format!("{key} must be a string")),
        None => Err(format!("missing required argument '{key}'")),
    }
}

pub(super) fn opt_bool(obj: &[(String, Json)], key: &str) -> Result<Option<bool>, String> {
    match lookup(obj, key) {
        None => Ok(None),
        Some(Json::Bool(b)) => Ok(Some(*b)),
        Some(_) => Err(format!("{key} must be a boolean")),
    }
}

pub(super) fn opt_str(obj: &[(String, Json)], key: &str) -> Result<Option<String>, String> {
    match lookup(obj, key) {
        None => Ok(None),
        Some(v) => v
            .as_str()
            .map(|s| Some(s.to_owned()))
            .ok_or_else(|| format!("{key} must be a string")),
    }
}

pub(super) fn req_alias(obj: &[(String, Json)], keys: &[&str]) -> Result<String, String> {
    for key in keys {
        if let Some(v) = lookup(obj, key) {
            return v
                .as_str()
                .map(|s| s.to_owned())
                .ok_or_else(|| format!("{key} must be a string"));
        }
    }
    Err(format!("missing required argument '{}'", keys[0]))
}

pub(super) fn opt_alias(obj: &[(String, Json)], keys: &[&str]) -> Result<Option<String>, String> {
    for key in keys {
        if let Some(v) = lookup(obj, key) {
            return v
                .as_str()
                .map(|s| Some(s.to_owned()))
                .ok_or_else(|| format!("{key} must be a string"));
        }
    }
    Ok(None)
}

pub(super) fn req_session_id(obj: &[(String, Json)]) -> Result<String, String> {
    let sid = req_alias(obj, &["session_id", "session"])?;
    if !is_valid_session_id(&sid) {
        return Err(format!("invalid session_id '{sid}'"));
    }
    Ok(sid)
}

pub(super) fn is_valid_session_id(sid: &str) -> bool {
    !sid.is_empty()
        && sid.len() <= 64
        && sid
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

fn req_str_array(obj: &[(String, Json)], key: &str, max: usize) -> Result<Vec<String>, String> {
    let v = lookup(obj, key).ok_or_else(|| format!("missing required argument '{key}'"))?;
    let arr = v
        .as_array()
        .ok_or_else(|| format!("{key} must be an array of strings"))?;
    if arr.is_empty() {
        return Err(format!("{key} must not be empty"));
    }
    if arr.len() > max {
        return Err(format!("{key} has more than {max} entries"));
    }
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let s = item
            .as_str()
            .ok_or_else(|| format!("{key} entries must be strings"))?;
        if s.is_empty() {
            return Err(format!("{key} entries must be non-empty"));
        }
        out.push(s.to_owned());
    }
    Ok(out)
}

fn req_pos_int(v: &Json, name: &str) -> Result<u64, String> {
    let n = v
        .as_u64()
        .ok_or_else(|| format!("{name} must be an integer >= 1"))?;
    if n < 1 {
        return Err(format!("{name} must be an integer >= 1"));
    }
    Ok(n)
}

pub(super) fn req_nonneg(v: &Json, name: &str) -> Result<u64, String> {
    v.as_u64()
        .ok_or_else(|| format!("{name} must be an integer >= 0"))
}

fn fail_err(err: String) -> String {
    err
}

pub(super) fn is_ident(s: &str) -> bool {
    let b = s.as_bytes();
    if b.is_empty() || b.len() > 64 {
        return false;
    }
    if !(b[0].is_ascii_alphabetic() || b[0] == b'_') {
        return false;
    }
    b[1..]
        .iter()
        .all(|c| c.is_ascii_alphanumeric() || *c == b'_')
}

pub(super) fn is_signal(s: &str) -> bool {
    let n = s.chars().count();
    (1..=256).contains(&n)
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | ':' | '(' | ')' | '[' | ']' | '*' | '/'))
}

pub(super) fn is_time(s: &str) -> bool {
    let b = s.as_bytes();
    if b.is_empty() {
        return false;
    }
    let mut i = 0;
    if !b[i].is_ascii_digit() {
        return false;
    }
    while i < b.len() && b[i].is_ascii_digit() {
        i += 1;
    }
    if i < b.len() && b[i] == b'.' {
        i += 1;
        if i >= b.len() || !b[i].is_ascii_digit() {
            return false;
        }
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
    }
    let suf = &s[i..];
    matches!(suf, "" | "fs" | "ps" | "ns" | "us" | "ms" | "s" | "FS" | "PS" | "NS" | "US" | "MS" | "S")
}

fn is_regex_pat(s: &str) -> bool {
    let n = s.chars().count();
    (1..=200).contains(&n) && s.chars().all(|c| !c.is_control())
}

fn is_expr(s: &str) -> bool {
    let n = s.chars().count();
    (1..=200).contains(&n)
        && s.chars().all(|c| {
            c.is_ascii_alphanumeric()
                || matches!(
                    c,
                    '_' | '.' | ':' | '(' | ')' | '[' | ']' | '*' | '<' | '>' | '=' | '!' | '&'
                        | '|' | ' ' | '\'' | '"' | '~' | '+' | '-' | '/'
                )
        })
}

pub(super) fn is_checkpoint_name(s: &str) -> bool {
    let n = s.chars().count();
    (1..=64).contains(&n)
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-'))
}

fn relative_slash(root: &Path, path: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let mut out = String::new();
    for (i, c) in rel.components().enumerate() {
        if i > 0 {
            out.push('/');
        }
        out.push_str(&c.as_os_str().to_string_lossy());
    }
    out
}

