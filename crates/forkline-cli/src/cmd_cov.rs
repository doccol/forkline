use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use forkline_base::Json;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sim::{
    Simulator, StopReason, apply_coverage_waivers, coverage_to_cobertura_xml, coverage_to_lcov,
    merge_coverage_reports,
};

use crate::{parse_common_args, parse_time_fs};

pub(crate) fn cmd_cov(args: &[String]) -> ExitCode {
    if args.is_empty() {
        eprintln!(
            "Usage:\n  forkline cov merge <in1.fcov.json>... -o <out.fcov.json>\n  forkline cov report <file.fcov.json> [--uncovered] [--json]"
        );
        return ExitCode::FAILURE;
    }
    match args[0].as_str() {
        "merge" => {
            let mut inputs = Vec::new();
            let mut out_path: Option<PathBuf> = None;
            let mut i = 1;
            while i < args.len() {
                if args[i] == "-o" || args[i] == "--out" {
                    i += 1;
                    if let Some(v) = args.get(i) {
                        out_path = Some(PathBuf::from(v));
                    }
                } else if let Some(v) = args[i].strip_prefix("--out=") {
                    out_path = Some(PathBuf::from(v));
                } else {
                    inputs.push(PathBuf::from(&args[i]));
                }
                i += 1;
            }
            if inputs.is_empty() {
                eprintln!("forkline cov merge: at least one input .fcov.json is required");
                return ExitCode::FAILURE;
            }
            let mut parsed = Vec::with_capacity(inputs.len());
            for p in &inputs {
                let text = match std::fs::read_to_string(p) {
                    Ok(t) => t,
                    Err(e) => {
                        eprintln!("forkline cov merge: cannot read `{}`: {e}", p.display());
                        return ExitCode::FAILURE;
                    }
                };
                match Json::parse(&text) {
                    Ok(j) => parsed.push(j),
                    Err(e) => {
                        eprintln!("forkline cov merge: invalid JSON `{}`: {e}", p.display());
                        return ExitCode::FAILURE;
                    }
                }
            }
            let merged = match merge_coverage_reports(&parsed) {
                Ok(m) => m,
                Err(e) => {
                    eprintln!("forkline cov merge: {e}");
                    return ExitCode::FAILURE;
                }
            };
            if let Some(op) = out_path {
                if let Err(e) = std::fs::write(&op, merged.to_string_pretty()) {
                    eprintln!("forkline cov merge: write `{}` failed: {e}", op.display());
                    return ExitCode::FAILURE;
                }
                println!("forkline cov merge: merged {} files -> {}", inputs.len(), op.display());
            } else {
                println!("{}", merged.to_string_compact());
            }
            ExitCode::SUCCESS
        }
        "report" => {
            let mut file: Option<PathBuf> = None;
            let mut uncovered_only = false;
            let mut json_mode = false;
            let mut waivers_path: Option<PathBuf> = None;
            let mut lcov_path: Option<PathBuf> = None;
            let mut cobertura_path: Option<PathBuf> = None;
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--uncovered" => uncovered_only = true,
                    "--json" => json_mode = true,
                    "--waivers" => {
                        i += 1;
                        if let Some(v) = args.get(i) {
                            waivers_path = Some(PathBuf::from(v));
                        }
                    }
                    "--lcov" => {
                        i += 1;
                        if let Some(v) = args.get(i) {
                            lcov_path = Some(PathBuf::from(v));
                        }
                    }
                    "--cobertura" => {
                        i += 1;
                        if let Some(v) = args.get(i) {
                            cobertura_path = Some(PathBuf::from(v));
                        }
                    }
                    other => file = Some(PathBuf::from(other)),
                }
                i += 1;
            }
            let Some(file) = file else {
                eprintln!("forkline cov report: input .fcov.json is required");
                return ExitCode::FAILURE;
            };
            let text = match std::fs::read_to_string(&file) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("forkline cov report: cannot read `{}`: {e}", file.display());
                    return ExitCode::FAILURE;
                }
            };
            let mut rep = match Json::parse(&text) {
                Ok(j) => j,
                Err(e) => {
                    eprintln!("forkline cov report: invalid JSON `{}`: {e}", file.display());
                    return ExitCode::FAILURE;
                }
            };
            if let Some(ref wp) = waivers_path {
                let wtxt = match std::fs::read_to_string(wp) {
                    Ok(t) => t,
                    Err(e) => {
                        eprintln!("forkline cov report: cannot read waivers `{}`: {e}", wp.display());
                        return ExitCode::FAILURE;
                    }
                };
                let wj = match Json::parse(&wtxt) {
                    Ok(j) => j,
                    Err(e) => {
                        eprintln!("forkline cov report: invalid waivers JSON `{}`: {e}", wp.display());
                        return ExitCode::FAILURE;
                    }
                };
                rep = match apply_coverage_waivers(&rep, &wj) {
                    Ok(applied) => applied,
                    Err(e) => {
                        eprintln!("forkline cov report: {e}");
                        return ExitCode::FAILURE;
                    }
                };
            }
            if let Some(ref lp) = lcov_path
                && let Err(e) = std::fs::write(lp, coverage_to_lcov(&rep))
            {
                eprintln!("forkline cov report: write LCOV `{}` failed: {e}", lp.display());
                return ExitCode::FAILURE;
            }
            if let Some(ref cp) = cobertura_path
                && let Err(e) = std::fs::write(cp, coverage_to_cobertura_xml(&rep))
            {
                eprintln!("forkline cov report: write Cobertura `{}` failed: {e}", cp.display());
                return ExitCode::FAILURE;
            }
            if json_mode {
                if uncovered_only {
                    let out = Json::obj(vec![
                        ("ok", Json::Bool(true)),
                        ("top", rep.get("top").cloned().unwrap_or(Json::Null)),
                        ("summary", rep.get("summary").cloned().unwrap_or(Json::Null)),
                        (
                            "uncovered",
                            rep.get("uncovered")
                                .cloned()
                                .unwrap_or_else(|| Json::Array(Vec::new())),
                        ),
                    ]);
                    println!("{}", out.to_string_compact());
                } else {
                    println!("{}", rep.to_string_compact());
                }
            } else {
                let top = rep.get("top").and_then(Json::as_str).unwrap_or("?");
                if let Some(sum) = rep.get("summary") {
                    for k in ["statements", "branches", "toggles", "fsm_edges"] {
                        if let Some(m) = sum.get(k) {
                            let h = m.get("hit").and_then(Json::as_u64).unwrap_or(0);
                            let t = m.get("total").and_then(Json::as_u64).unwrap_or(0);
                            let pct = match m.get("pct") {
                                Some(Json::Float(f)) => *f,
                                Some(Json::UInt(u)) => *u as f64,
                                _ => 0.0,
                            };
                            println!("{top} {k:11}: {h}/{t} ({pct:.2}%)");
                        }
                    }
                }
                if uncovered_only
                    && let Some(arr) = rep.get("uncovered").and_then(Json::as_array)
                {
                    println!("Uncovered holes ({}):", arr.len());
                    for item in arr {
                        let kind = item.get("kind").and_then(Json::as_str).unwrap_or("?");
                        let f = item.get("f").and_then(Json::as_str).unwrap_or("");
                        let r = item.get("r").and_then(Json::as_str).unwrap_or("");
                        let g = item
                            .get("guard")
                            .or_else(|| item.get("s"))
                            .and_then(Json::as_str)
                            .unwrap_or("");
                        println!("  [{kind}] {f}:{r}  {g}");
                    }
                }
            }
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("forkline cov: unknown subcommand `{other}` (expected `merge` or `report`)");
            ExitCode::FAILURE
        }
    }
}


fn glob_matches(pattern: &str, text: &str) -> bool {
    let p = pattern.to_ascii_lowercase();
    let t = text.to_ascii_lowercase();
    let pb = p.as_bytes();
    let tb = t.as_bytes();
    let (mut pi, mut ti) = (0usize, 0usize);
    let (mut star_pi, mut star_ti) = (None, 0usize);
    while ti < tb.len() {
        if pi < pb.len() && (pb[pi] == b'?' || pb[pi] == tb[ti]) {
            pi += 1;
            ti += 1;
        } else if pi < pb.len() && pb[pi] == b'*' {
            star_pi = Some(pi);
            star_ti = ti;
            pi += 1;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while pi < pb.len() && pb[pi] == b'*' {
        pi += 1;
    }
    pi == pb.len()
}

fn filter_matches(filter: &str, text: &str) -> bool {
    if filter.contains('*') || filter.contains('?') {
        glob_matches(filter, text)
    } else {
        text.to_ascii_lowercase()
            .contains(&filter.to_ascii_lowercase())
    }
}

pub(crate) fn cmd_test(args: &[String]) -> ExitCode {
    let mut jobs: usize = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    let mut stop_fs_opt: Option<u64> = None;
    let mut filters: Vec<String> = Vec::new();
    let mut explicit_tops: Vec<String> = Vec::new();
    let mut fail_on_timeout: Option<bool> = None;
    let mut require_finish: Option<bool> = None;
    let mut verbose = false;
    let mut rest: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a == "-j" || a == "--jobs" {
            i += 1;
            if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                jobs = v.max(1);
            }
        } else if let Some(v) = a.strip_prefix("--jobs=").or_else(|| a.strip_prefix("-j")) {
            if let Ok(n) = v.parse::<usize>() {
                jobs = n.max(1);
            }
        } else if a == "--stop" {
            i += 1;
            let Some(v) = args.get(i) else {
                eprintln!("forkline test: expected time after --stop");
                return ExitCode::FAILURE;
            };
            match parse_time_fs(v) {
                Ok(fs) => stop_fs_opt = Some(fs),
                Err(e) => {
                    eprintln!("forkline test: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else if let Some(v) = a.strip_prefix("--stop=") {
            match parse_time_fs(v) {
                Ok(fs) => stop_fs_opt = Some(fs),
                Err(e) => {
                    eprintln!("forkline test: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else if a == "--pattern" {
            i += 1;
            let Some(v) = args.get(i) else {
                eprintln!("forkline test: expected glob after --pattern");
                return ExitCode::FAILURE;
            };
            for part in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                if part.contains('*') || part.contains('?') {
                    filters.push(part.to_owned());
                } else {
                    filters.push(format!("*{part}*"));
                }
            }
        } else if let Some(v) = a.strip_prefix("--pattern=") {
            for part in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                if part.contains('*') || part.contains('?') {
                    filters.push(part.to_owned());
                } else {
                    filters.push(format!("*{part}*"));
                }
            }
        } else if a == "--filter" || a == "-F" {
            i += 1;
            let Some(v) = args.get(i) else {
                eprintln!("forkline test: expected substring or glob after {a}");
                return ExitCode::FAILURE;
            };
            for part in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                filters.push(part.to_owned());
            }
        } else if let Some(v) = a.strip_prefix("--filter=") {
            for part in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                filters.push(part.to_owned());
            }
        } else if a == "--fail-on-timeout" {
            fail_on_timeout = Some(true);
        } else if a == "--allow-timeout" {
            fail_on_timeout = Some(false);
        } else if a == "--require-finish" {
            require_finish = Some(true);
        } else if a == "--verbose" || a == "-v" || a == "--notes" {
            verbose = true;
        } else if a == "--top" {
            i += 1;
            if let Some(v) = args.get(i) {
                for part in v.split(',') {
                    let s = part.trim();
                    if !s.is_empty() {
                        explicit_tops.push(s.to_owned());
                    }
                }
            }
        } else if let Some(v) = a.strip_prefix("--top=") {
            for part in v.split(',') {
                let s = part.trim();
                if !s.is_empty() {
                    explicit_tops.push(s.to_owned());
                }
            }
        } else {
            rest.push(a.clone());
        }
        i += 1;
    }

    let common = match parse_common_args(&rest) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("forkline test: {e}");
            return ExitCode::FAILURE;
        }
    };
    let stop_fs = match stop_fs_opt {
        Some(fs) => fs,
        None => match common.manifest_sim_stop.as_deref() {
            Some(s) => match parse_time_fs(s) {
                Ok(fs) => fs,
                Err(e) => {
                    eprintln!("forkline test (manifest): {e}");
                    return ExitCode::FAILURE;
                }
            },
            None => 10_000_000_000_000, // 10 ms default
        },
    };
    let fail_on_timeout = fail_on_timeout.unwrap_or(common.manifest_fail_on_timeout);
    let require_finish = require_finish.unwrap_or(common.manifest_require_finish);
    if filters.is_empty()
        && let Some(ref mf) = common.manifest_test_filter
    {
        filters.push(mf.clone());
    }

    let t0 = Instant::now();
    let (db, mut ws, _, _) = common.load();
    let analyze_ms = t0.elapsed().as_secs_f64() * 1000.0;

    // Discover zero-port testbench entities if `--top` was not specified
    let targets: Vec<String> = if !explicit_tops.is_empty() {
        explicit_tops
            .into_iter()
            .filter(|name| filters.is_empty() || filters.iter().any(|f| filter_matches(f, name)))
            .collect()
    } else {
        let mut discovered = Vec::new();
        for (&(_, ename), &uref) in &ws.entities {
            if let forkline_hir::UnitKind::Entity(e) = &ws.files[uref.file_idx].units[uref.unit_idx].unit
                && e.ports.is_empty()
            {
                let name = ws.interner.resolve(ename).to_owned();
                if filters.is_empty() || filters.iter().any(|f| filter_matches(f, &name)) {
                    discovered.push(name);
                }
            }
        }
        discovered.sort();
        discovered.dedup();
        discovered
    };

    if targets.is_empty() {
        eprintln!("forkline test: no matching testbench entities found");
        return ExitCode::FAILURE;
    }

    let mut opts = ElabOptions::new();
    opts.arch_override = common.arch.clone();
    opts.strict_entities = common.strict_entities;
    for (k, v) in &common.generics {
        opts.top_generics.insert(k.clone(), v.clone());
    }

    // Elaborate sequentially against the single shared SemaWorkspace (fast, zero re-parse!)
    let mut prepared: Vec<(String, Result<forkline_elab::ElaboratedDesign, String>)> =
        Vec::with_capacity(targets.len());
    for name in &targets {
        match elaborate(&mut ws, &db, name, &opts) {
            Ok(d) => prepared.push((name.clone(), Ok(d))),
            Err(diags) => {
                let msg = diags
                    .items()
                    .first()
                    .map(|d| d.format(&db))
                    .unwrap_or_else(|| "elaboration error".to_owned());
                prepared.push((name.clone(), Err(msg)));
            }
        }
    }

    struct BenchOutcome {
        name: String,
        passed: bool,
        stop_reason: StopReason,
        checks: usize,
        errors: usize,
        exit_code: i32,
        sim_ns: u64,
        wall_ms: f64,
        detail: String,
        notes: Vec<String>,
    }

    let t_sim = Instant::now();
    let n_benches = prepared.len();
    let n_threads = jobs.min(n_benches).max(1);
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let results: std::sync::Mutex<Vec<(usize, BenchOutcome)>> =
        std::sync::Mutex::new(Vec::with_capacity(n_benches));

    std::thread::scope(|scope| {
        for _ in 0..n_threads {
            scope.spawn(|| {
                loop {
                    let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= n_benches {
                        break;
                    }
                    let (ref name, ref design_res) = prepared[idx];
                    let tb_t0 = Instant::now();
                    let outcome = match design_res {
                        Ok(design) => {
                            let mut sim = Simulator::new(design);
                            sim.set_quiet(true);
                            sim.run_until(stop_fs);
                            let stop_reason = sim.state.stop_reason;
                            let mut errors = sim.state.errors;
                            let mut timeout_msg: Option<String> = None;
                            if errors == 0 && sim.state.exit_code == 0 {
                                if require_finish && stop_reason != StopReason::Finished {
                                    errors += 1;
                                    timeout_msg = Some(format!(
                                        "did not call std.env.finish/stop before {} ns (stop={})",
                                        sim.state.now_fs / 1_000_000,
                                        stop_reason.as_str()
                                    ));
                                } else if fail_on_timeout && stop_reason == StopReason::TimeLimit {
                                    errors += 1;
                                    timeout_msg = Some(format!(
                                        "timed out at --stop={} ns with pending events",
                                        sim.state.now_fs / 1_000_000
                                    ));
                                }
                            }
                            let passed = errors == 0 && sim.state.exit_code == 0;
                            let last_note = sim.state.output_lines.last().cloned();
                            let detail = if passed {
                                if stop_reason == StopReason::TimeLimit {
                                    "stopped=time_limit".to_owned()
                                } else {
                                    String::new()
                                }
                            } else if let Some(tm) = timeout_msg {
                                match last_note {
                                    Some(n) => format!("{tm}; last report: {n}"),
                                    None => tm,
                                }
                            } else {
                                let first_err = sim
                                    .state
                                    .output_lines
                                    .iter()
                                    .find(|l| {
                                        l.contains("Error")
                                            || l.contains("Failure")
                                            || l.contains("FAIL")
                                    })
                                    .cloned();
                                match first_err {
                                    Some(first) if errors > 1 => {
                                        format!("{errors} errors; first: {first}")
                                    }
                                    Some(first) => first,
                                    None => last_note.unwrap_or_else(|| {
                                        format!(
                                            "errors={}, exit_code={}",
                                            errors, sim.state.exit_code
                                        )
                                    }),
                                }
                            };
                            BenchOutcome {
                                name: name.clone(),
                                passed,
                                stop_reason,
                                checks: sim.state.probe.checks,
                                errors,
                                exit_code: sim.state.exit_code,
                                sim_ns: sim.state.now_fs / 1_000_000,
                                wall_ms: tb_t0.elapsed().as_secs_f64() * 1000.0,
                                detail,
                                notes: if verbose {
                                    sim.state.output_lines.clone()
                                } else {
                                    Vec::new()
                                },
                            }
                        }
                        Err(msg) => BenchOutcome {
                            name: name.clone(),
                            passed: false,
                            stop_reason: StopReason::Fatal,
                            checks: 0,
                            errors: 1,
                            exit_code: 1,
                            sim_ns: 0,
                            wall_ms: tb_t0.elapsed().as_secs_f64() * 1000.0,
                            detail: msg.clone(),
                            notes: Vec::new(),
                        },
                    };
                    results.lock().unwrap().push((idx, outcome));
                }
            });
        }
    });

    let mut outcomes = results.into_inner().unwrap();
    outcomes.sort_by_key(|(idx, _)| *idx);
    let sim_wall_ms = t_sim.elapsed().as_secs_f64() * 1000.0;
    let total_wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let passed_count = outcomes.iter().filter(|(_, o)| o.passed).count();

    if common.json {
        let items: Vec<Json> = outcomes
            .iter()
            .map(|(_, o)| {
                Json::obj(vec![
                    ("name", Json::from(o.name.clone())),
                    ("passed", Json::from(o.passed)),
                    ("stop_reason", Json::from(o.stop_reason.as_str())),
                    ("checks", Json::from(o.checks)),
                    ("errors", Json::from(o.errors)),
                    ("exit_code", Json::from(o.exit_code as i64)),
                    ("sim_ns", Json::UInt(o.sim_ns)),
                    ("wall_ms", Json::Float(o.wall_ms)),
                    ("detail", Json::from(o.detail.clone())),
                ])
            })
            .collect();
        let report = Json::obj(vec![
            ("ok", Json::from(passed_count == n_benches)),
            ("passed", Json::from(passed_count)),
            ("total", Json::from(n_benches)),
            ("jobs", Json::from(n_threads)),
            ("analyze_ms", Json::Float(analyze_ms)),
            ("sim_ms", Json::Float(sim_wall_ms)),
            ("wall_ms", Json::Float(total_wall_ms)),
            ("benches", Json::Array(items)),
        ]);
        println!(
            "{}",
            if common.pretty {
                report.to_string_pretty()
            } else {
                report.to_string_compact()
            }
        );
    } else {
        for (_, o) in &outcomes {
            let tag = if o.passed { "PASS" } else { "FAIL" };
            if o.detail.is_empty() {
                println!(
                    "  [{tag}] {:<28} {:>8} ns  {:>7.2} ms",
                    o.name, o.sim_ns, o.wall_ms
                );
            } else {
                println!(
                    "  [{tag}] {:<28} {:>8} ns  {:>7.2} ms  ({})",
                    o.name, o.sim_ns, o.wall_ms, o.detail
                );
            }
            for n in &o.notes {
                println!("         {n}");
            }
        }
        println!(
            "forkline test: {passed_count}/{n_benches} passed in {total_wall_ms:.2} ms (analyze {analyze_ms:.2} ms, sim {sim_wall_ms:.2} ms, jobs={n_threads})"
        );
    }

    if passed_count == n_benches {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

