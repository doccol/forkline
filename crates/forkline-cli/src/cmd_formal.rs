use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use forkline_base::Json;
use forkline_elab::{ElabOptions, ElaboratedDesign, ValueLayout, elaborate};
use forkline_sim::value::{Logic9, SimVal, decode_signal, encode_signal};
use forkline_sim::Simulator;

use crate::parse_common_args;

fn is_known_solver(name: &str) -> bool {
    matches!(name, "z3" | "bitwuzla" | "cvc5")
}

fn looks_like_flag_or_source_arg(tok: &str) -> bool {
    tok.starts_with('-')
        || tok.ends_with(".vhd")
        || tok.ends_with(".vhdl")
        || tok.contains('/')
        || tok.contains('\\')
        || std::path::Path::new(tok).exists()
}

pub(crate) fn cmd_formal(args: &[String]) -> ExitCode {
    let mut cycles_opt: Option<usize> = None;
    let mut target: Option<(String, String)> = None;
    let mut check_psl = false;
    let mut prove = false;
    let mut from_sim_cycles: Option<usize> = None;
    let mut clock: Option<String> = None;
    let mut strict = true;
    let mut btor2_out: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut solver: Option<String> = None;
    let mut verify_witness = false;
    let mut pass = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a == "--cycles" {
            i += 1;
            let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) else {
                eprintln!("forkline formal: expected integer after --cycles");
                return ExitCode::FAILURE;
            };
            cycles_opt = Some(v);
        } else if let Some(v) = a.strip_prefix("--cycles=") {
            let Ok(n) = v.parse::<usize>() else {
                eprintln!("forkline formal: invalid --cycles={v}");
                return ExitCode::FAILURE;
            };
            cycles_opt = Some(n);
        } else if a == "--target" {
            i += 1;
            let Some(v) = args.get(i) else {
                eprintln!("forkline formal: expected PATH=VAL after --target");
                return ExitCode::FAILURE;
            };
            let Some((p, val)) = v.split_once('=') else {
                eprintln!("forkline formal: --target expects PATH=VAL, got `{v}`");
                return ExitCode::FAILURE;
            };
            target = Some((p.to_owned(), val.to_owned()));
        } else if let Some(v) = a.strip_prefix("--target=") {
            let Some((p, val)) = v.split_once('=') else {
                eprintln!("forkline formal: --target= expects PATH=VAL, got `{v}`");
                return ExitCode::FAILURE;
            };
            target = Some((p.to_owned(), val.to_owned()));
        } else if a == "--psl" {
            check_psl = true;
        } else if a == "--prove" {
            prove = true;
            check_psl = true;
        } else if a == "--from-sim-cycles" {
            i += 1;
            let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) else {
                eprintln!("forkline formal: expected integer after --from-sim-cycles");
                return ExitCode::FAILURE;
            };
            from_sim_cycles = Some(v);
        } else if let Some(v) = a.strip_prefix("--from-sim-cycles=") {
            let Ok(n) = v.parse::<usize>() else {
                eprintln!("forkline formal: invalid --from-sim-cycles={v}");
                return ExitCode::FAILURE;
            };
            from_sim_cycles = Some(n);
        } else if a == "--strict" {
            strict = true;
        } else if a == "--allow-partial" {
            strict = false;
        } else if a == "--clock" {
            i += 1;
            if let Some(v) = args.get(i) {
                clock = Some(v.clone());
            }
        } else if let Some(v) = a.strip_prefix("--clock=") {
            clock = Some(v.to_owned());
        } else if a == "--btor2" {
            i += 1;
            if let Some(v) = args.get(i) {
                btor2_out = Some(PathBuf::from(v));
            }
        } else if let Some(v) = a.strip_prefix("--btor2=") {
            btor2_out = Some(PathBuf::from(v));
        } else if a == "-o" || a == "--out" {
            i += 1;
            let Some(v) = args.get(i) else {
                eprintln!("forkline formal: expected path after {a}");
                return ExitCode::FAILURE;
            };
            out_path = Some(PathBuf::from(v));
        } else if a == "--solve" {
            if let Some(next) = args.get(i + 1) {
                if is_known_solver(next) {
                    i += 1;
                    solver = Some(next.clone());
                } else if looks_like_flag_or_source_arg(next) {
                    solver = Some("z3".to_owned());
                } else {
                    eprintln!(
                        "forkline formal: unknown solver `{next}` (expected z3, bitwuzla, or cvc5)"
                    );
                    return ExitCode::FAILURE;
                }
            } else {
                solver = Some("z3".to_owned());
            }
        } else if let Some(v) = a.strip_prefix("--solve=") {
            if !is_known_solver(v) {
                eprintln!(
                    "forkline formal: unknown solver `{v}` (expected z3, bitwuzla, or cvc5)"
                );
                return ExitCode::FAILURE;
            }
            solver = Some(v.to_owned());
        } else if a == "--verify-witness" {
            verify_witness = true;
        } else {
            pass.push(a.clone());
        }
        i += 1;
    }

    let common = match parse_common_args(&pass) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("forkline formal: {e}");
            return ExitCode::FAILURE;
        }
    };
    let cycles = cycles_opt.or(common.manifest_formal_cycles).unwrap_or(10);
    if clock.is_none() {
        clock = common.manifest_formal_clock.clone();
    }
    if solver.is_none() {
        solver = common.manifest_formal_solver.clone();
    }
    let Some(top) = common.top.as_deref() else {
        eprintln!("forkline formal: missing required --top <ENTITY>");
        return ExitCode::FAILURE;
    };
    let t0 = Instant::now();
    let (db, mut ws, _, _) = common.load();
    let mut opts = ElabOptions::new();
    for (k, v) in &common.generics {
        opts.top_generics.insert(k.clone(), v.clone());
    }
    opts.arch_override = common.arch.clone();
    let design = match elaborate(&mut ws, &db, top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("error[{}]: {}", d.code, d.message);
            }
            return ExitCode::FAILURE;
        }
    };

    let init_state_overrides = if let Some(sim_cycs) = from_sim_cycles {
        let fz = forkline_sim::FuzzConfig {
            clock_port: clock.clone(),
            ..Default::default()
        };
        match forkline_sim::boot_dut_cycles_snapshot(&design, &fz, sim_cycs) {
            Ok((_, ov)) => ov,
            Err(e) => {
                eprintln!("forkline formal (--from-sim-cycles): {e}");
                return ExitCode::FAILURE;
            }
        }
    } else {
        Vec::new()
    };

    let fcfg = forkline_formal::FormalConfig {
        cycles,
        target,
        check_psl,
        emit_model: true,
        clock,
        strict,
        unconstrained_init: false,
        init_state_overrides,
        psl_inductive_step: false,
        smt_prefix: String::new(),
        fault_injection: None,
    };

    if prove {
        let prove_solver = solver.as_deref().unwrap_or("z3");
        let rep = match forkline_formal::run_kinduction_proof(
            &design,
            &fcfg,
            prove_solver,
            forkline_formal::DEFAULT_SOLVER_TIMEOUT_MS,
        ) {
            Ok(r) => r,
            Err(e) => {
                eprintln!("forkline formal --prove: {e}");
                return ExitCode::FAILURE;
            }
        };
        if let Some(ref p) = out_path
            && let Err(e) = std::fs::write(p, &rep.last_smt2)
        {
            eprintln!("forkline formal: write {}: {e}", p.display());
            return ExitCode::FAILURE;
        }
        if common.json {
            let j = rep.to_json();
            if common.pretty {
                println!("{}", j.to_string_pretty());
            } else {
                println!("{}", j.to_string_compact());
            }
        } else {
            match &rep.outcome {
                forkline_formal::ProofOutcome::Proved { k } => {
                    println!(
                        "forkline formal --prove `{}`: PROVED FOR ALL TIME (k={k}, {} PSL props, {} base / {} step checks, {} ms via {})",
                        rep.top, rep.num_psl_props, rep.base_checks, rep.step_checks, rep.wall_ms, rep.solver
                    );
                }
                forkline_formal::ProofOutcome::Falsified { k } => {
                    println!(
                        "forkline formal --prove `{}`: FALSIFIED at k={k} ({} ms via {})",
                        rep.top, rep.wall_ms, rep.solver
                    );
                }
                forkline_formal::ProofOutcome::BoundedSafe { max_k } => {
                    println!(
                        "forkline formal --prove `{}`: BOUNDED SAFE up to k={max_k} (inductive step inconclusive, {} ms via {})",
                        rep.top, rep.wall_ms, rep.solver
                    );
                }
                forkline_formal::ProofOutcome::Unknown { k, reason } => {
                    println!(
                        "forkline formal --prove `{}`: UNKNOWN at k={k} ({reason}, {} ms via {})",
                        rep.top, rep.wall_ms, rep.solver
                    );
                }
            }
        }
        return match rep.outcome {
            forkline_formal::ProofOutcome::Proved { .. } => ExitCode::SUCCESS,
            _ => ExitCode::FAILURE,
        };
    }
    if let Some(ref bp) = btor2_out {
        match forkline_formal::lower_to_btor2(&design, &fcfg) {
            Ok(bt) => {
                if let Err(e) = std::fs::write(bp, &bt.btor2) {
                    eprintln!("forkline formal: write BTOR2 `{}` failed: {e}", bp.display());
                    return ExitCode::FAILURE;
                }
            }
            Err(e) => {
                eprintln!("forkline formal (btor2): {e}");
                return ExitCode::FAILURE;
            }
        }
    }
    let res = match forkline_formal::lower_to_smt2(&design, &fcfg) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("forkline formal: {e}");
            return ExitCode::FAILURE;
        }
    };

    if let Some(ref p) = out_path
        && let Err(e) = std::fs::write(p, &res.smt2)
    {
        eprintln!("forkline formal: write {}: {e}", p.display());
        return ExitCode::FAILURE;
    }

    let solve_out = if let Some(ref bin) = solver {
        match forkline_formal::solve_smt2(&res.smt2, bin) {
            Ok(mut sr) => {
                // Soundness guard: NEVER claim UNSAT/PROVED on a partial model!
                if sr.status == "unsat" && !res.is_complete() {
                    sr.status = "incomplete".to_owned();
                }
                Some(sr)
            }
            Err(e) => {
                eprintln!("forkline formal: {e}");
                return ExitCode::FAILURE;
            }
        }
    } else {
        None
    };

    let mut witness_verified: Option<bool> = None;
    if verify_witness
        && let Some(ref sr) = solve_out
        && sr.status == "sat"
    {
        let wt = forkline_formal::parse_smt2_model(&sr.raw_output, &design);
        let clk_port = detect_top_clock_port(&design);
        let ok = if let Some((ref t_sig, ref t_val)) = fcfg.target {
            replay_witness_in_sim(&design, &wt, t_sig, t_val, &clk_port)
        } else if fcfg.check_psl {
            replay_psl_counterexample_in_sim(&design, &wt, &clk_port)
        } else {
            true
        };
        witness_verified = Some(ok);
        if !ok {
            eprintln!(
                "error[E_WITNESS_MISMATCH]: formal SAT witness for `{}` did not reproduce in Simulator (VERIFY_VM=1)",
                design.top_name
            );
            return ExitCode::FAILURE;
        }
    }

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    if common.json {
        let mut entries = vec![
            ("top", Json::Str(design.top_name.clone())),
            ("cycles", Json::UInt(res.cycles as u64)),
            ("signals", Json::UInt(res.num_signals as u64)),
            ("state_regs", Json::UInt(res.num_state_regs as u64)),
            ("psl_props", Json::UInt(res.num_psl_props as u64)),
            (
                "target",
                res.target_resolved
                    .as_ref()
                    .map(|s| Json::Str(s.clone()))
                    .unwrap_or(Json::Null),
            ),
            ("partial_model", Json::Bool(!res.is_complete())),
            (
                "warnings",
                Json::Array(res.warnings.iter().cloned().map(Json::Str).collect()),
            ),
            ("smt2_bytes", Json::UInt(res.smt2.len() as u64)),
            ("elapsed_ms", Json::Float(elapsed_ms)),
        ];
        if let Some(n) = from_sim_cycles {
            entries.push(("from_sim_cycles", Json::UInt(n as u64)));
            entries.push((
                "snapshot_regs_frozen",
                Json::UInt(fcfg.init_state_overrides.len() as u64),
            ));
        }
        if let Some(ref sr) = solve_out {
            entries.push(("solver", Json::Str(sr.solver.clone())));
            entries.push(("status", Json::Str(sr.status.clone())));
            entries.push(("solver_status", Json::Str(sr.status.clone())));
        }
        if let Some(wv) = witness_verified {
            entries.push(("witness_verified", Json::Bool(wv)));
        }
        println!("{}", Json::obj(entries).to_string_pretty());
    } else if let Some(ref sr) = solve_out {
        for w in &res.warnings {
            eprintln!("warning: {w}");
        }
        let wv_tag = match witness_verified {
            Some(true) => ", witness_verified=true",
            Some(false) => ", witness_verified=false",
            None => "",
        };
        println!(
            "forkline formal `{}` (cycles={}, regs={}, psl={}, solver={}{}): {} ({:.2} ms)",
            design.top_name,
            res.cycles,
            res.num_state_regs,
            res.num_psl_props,
            sr.solver,
            wv_tag,
            sr.status.to_uppercase(),
            elapsed_ms
        );
    } else if let Some(ref p) = out_path {
        for w in &res.warnings {
            eprintln!("warning: {w}");
        }
        println!(
            "forkline formal `{}`: wrote {} ({} B, cycles={}, signals={}, regs={}, psl={}, {:.2} ms)",
            design.top_name,
            p.display(),
            res.smt2.len(),
            res.cycles,
            res.num_signals,
            res.num_state_regs,
            res.num_psl_props,
            elapsed_ms
        );
    } else {
        print!("{}", res.smt2);
    }
    ExitCode::SUCCESS
}

/// Automated coverage-hole closure (`forkline close`): reads uncovered FSM transitions from
/// a `forkline cov` JSON report, lowers each reachability query to `QF_BV` SMT-LIB2, and
/// optionally invokes `z3`/`bitwuzla` to synthesize concrete stimulus witnesses!
pub(crate) fn cmd_close(args: &[String]) -> ExitCode {
    let mut cov_path: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut cycles: usize = 10;
    let mut solver: Option<String> = None;
    let mut rest: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a == "--cov" {
            i += 1;
            if let Some(v) = args.get(i) {
                cov_path = Some(PathBuf::from(v));
            }
        } else if let Some(v) = a.strip_prefix("--cov=") {
            cov_path = Some(PathBuf::from(v));
        } else if a == "--out-dir" || a == "-o" {
            i += 1;
            if let Some(v) = args.get(i) {
                out_dir = Some(PathBuf::from(v));
            }
        } else if let Some(v) = a.strip_prefix("--out-dir=") {
            out_dir = Some(PathBuf::from(v));
        } else if a == "--cycles" {
            i += 1;
            if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                cycles = v.max(1);
            }
        } else if let Some(v) = a.strip_prefix("--cycles=") {
            if let Ok(n) = v.parse::<usize>() {
                cycles = n.max(1);
            }
        } else if a == "--solve" {
            if let Some(next) = args.get(i + 1) {
                if is_known_solver(next) {
                    solver = Some(next.clone());
                    i += 1;
                } else if looks_like_flag_or_source_arg(next) {
                    solver = Some("z3".to_owned());
                } else {
                    eprintln!(
                        "forkline close: unknown solver `{next}` (expected z3, bitwuzla, or cvc5)"
                    );
                    return ExitCode::FAILURE;
                }
            } else {
                solver = Some("z3".to_owned());
            }
        } else if let Some(v) = a.strip_prefix("--solve=") {
            if !is_known_solver(v) {
                eprintln!(
                    "forkline close: unknown solver `{v}` (expected z3, bitwuzla, or cvc5)"
                );
                return ExitCode::FAILURE;
            }
            solver = Some(v.to_owned());
        } else {
            rest.push(a.clone());
        }
        i += 1;
    }

    let Some(cov_file) = cov_path else {
        eprintln!("forkline close: --cov <file.fcov.json> is required");
        return ExitCode::FAILURE;
    };
    let common = match parse_common_args(&rest) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("forkline close: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(ref top) = common.top else {
        eprintln!("forkline close: --top <DUT> is required");
        return ExitCode::FAILURE;
    };

    let cov_text = match std::fs::read_to_string(&cov_file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("forkline close: read {}: {e}", cov_file.display());
            return ExitCode::FAILURE;
        }
    };
    let cov_json = match Json::parse(&cov_text) {
        Ok(j) => j,
        Err(e) => {
            eprintln!("forkline close: parse {}: {e}", cov_file.display());
            return ExitCode::FAILURE;
        }
    };

    // Extract uncovered FSM target states (`fsm_edges` with hits == 0)
    let mut holes: Vec<(String, String)> = Vec::new();
    if let Some(Json::Array(edges)) = cov_json.get("fsm_edges") {
        for edge in edges {
            let hits = edge.get("hits").and_then(Json::as_u64).unwrap_or(1);
            if hits == 0
                && let (Some(raw_sig), Some(to_state)) = (
                    edge.get("path")
                        .or_else(|| edge.get("signal"))
                        .and_then(Json::as_str),
                    edge.get("to").and_then(Json::as_str),
                )
            {
                let leaf = raw_sig.rsplit('.').next().unwrap_or(raw_sig);
                let pair = (leaf.to_owned(), to_state.to_owned());
                if !holes.contains(&pair) {
                    holes.push(pair);
                }
            }
        }
    }

    // Also extract uncovered 1-bit toggle holes (`toggles` where rise==0 or fall==0)
    if let Some(Json::Array(toggles)) = cov_json.get("toggles") {
        for tog in toggles {
            let width = tog.get("width").and_then(Json::as_u64).unwrap_or(1);
            if width != 1 {
                continue;
            }
            let rise = tog.get("rise").and_then(Json::as_u64).unwrap_or(1);
            let fall = tog.get("fall").and_then(Json::as_u64).unwrap_or(1);
            if let Some(raw_sig) = tog.get("path").and_then(Json::as_str) {
                let leaf = raw_sig.rsplit('.').next().unwrap_or(raw_sig);
                if rise == 0 {
                    let pair = (leaf.to_owned(), "1".to_owned());
                    if !holes.contains(&pair) {
                        holes.push(pair);
                    }
                }
                if fall == 0 {
                    let pair = (leaf.to_owned(), "0".to_owned());
                    if !holes.contains(&pair) {
                        holes.push(pair);
                    }
                }
            }
        }
    }

    let t0 = Instant::now();
    let (db, mut ws, _, _) = common.load();
    let mut opts = ElabOptions::new();
    opts.arch_override = common.arch.clone();
    opts.strict_entities = common.strict_entities;
    for (k, v) in &common.generics {
        opts.top_generics.insert(k.clone(), v.clone());
    }
    let design = match elaborate(&mut ws, &db, top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("{}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };

    if let Some(ref dir) = out_dir {
        let _ = std::fs::create_dir_all(dir);
    }

    let mut hole_reports: Vec<Json> = Vec::new();
    let mut sat_count = 0usize;
    let mut replay_verified_count = 0usize;
    let mut unsat_count = 0usize;
    let clk_port = detect_top_clock_port(&design);
    for (idx, (sig, state)) in holes.iter().enumerate() {
        let fcfg = forkline_formal::FormalConfig {
            cycles,
            target: Some((sig.clone(), state.clone())),
            check_psl: false,
            emit_model: true,
            strict: false,
            ..Default::default()
        };
        let smt_res = forkline_formal::lower_to_smt2(&design, &fcfg);
        match smt_res {
            Ok(lowered) => {
                let stem = format!("hole_{idx}_{state}");
                if let Some(ref dir) = out_dir {
                    let _ = std::fs::write(dir.join(format!("{stem}.smt2")), &lowered.smt2);
                }
                let mut status = "emitted".to_owned();
                let mut witness_json = Json::Null;
                let mut replay_verified: Option<bool> = None;
                if let Some(ref bin) = solver {
                    match forkline_formal::solve_smt2(&lowered.smt2, bin) {
                        Ok(sr) => {
                            status = sr.status.clone();
                            if status == "sat" {
                                sat_count += 1;
                                let wt = forkline_formal::parse_smt2_model(&sr.raw_output, &design);
                                let verified =
                                    replay_witness_in_sim(&design, &wt, sig, state, &clk_port);
                                replay_verified = Some(verified);
                                if verified {
                                    replay_verified_count += 1;
                                }
                                witness_json = forkline_formal::witness_to_json(&wt);
                                if let Some(ref dir) = out_dir {
                                    let _ = std::fs::write(
                                        dir.join(format!("{stem}.witness.json")),
                                        witness_json.to_string_pretty(),
                                    );
                                    let vhdl =
                                        forkline_formal::witness_to_vhdl_stimulus(&wt, &design);
                                    let _ = std::fs::write(
                                        dir.join(format!("{stem}.stimulus.vhd")),
                                        vhdl,
                                    );
                                    let coco = forkline_formal::witness_to_cocotb_py(
                                        &wt, &design, &clk_port,
                                    );
                                    let _ = std::fs::write(
                                        dir.join(format!("{stem}.cocotb.py")),
                                        coco,
                                    );
                                    let ctb = forkline_formal::witness_to_custom_tb_py(
                                        &wt, &design, &clk_port,
                                    );
                                    let _ = std::fs::write(
                                        dir.join(format!("{stem}.custom_tb.py")),
                                        ctb,
                                    );
                                }
                            } else if status == "unsat" {
                                if !lowered.is_complete() {
                                    status = "incomplete".to_owned();
                                } else {
                                    unsat_count += 1;
                                }
                            }
                        }
                        Err(e) => {
                            eprintln!("forkline close: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
                hole_reports.push(Json::obj(vec![
                    ("signal", Json::from(sig.as_str())),
                    ("target_state", Json::from(state.as_str())),
                    ("status", Json::from(status)),
                    (
                        "replay_verified",
                        replay_verified.map(Json::Bool).unwrap_or(Json::Null),
                    ),
                    ("smt2_bytes", Json::UInt(lowered.smt2.len() as u64)),
                    ("witness", witness_json),
                ]));
            }
            Err(err) => {
                hole_reports.push(Json::obj(vec![
                    ("signal", Json::from(sig.as_str())),
                    ("target_state", Json::from(state.as_str())),
                    ("status", Json::from("error")),
                    ("error", Json::from(err)),
                ]));
            }
        }
    }

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    if common.json {
        let out = Json::obj(vec![
            ("top", Json::from(design.top_name.as_str())),
            ("holes_found", Json::UInt(holes.len() as u64)),
            ("sat_witnesses", Json::UInt(sat_count as u64)),
            ("replay_verified", Json::UInt(replay_verified_count as u64)),
            ("unsat_unreachable", Json::UInt(unsat_count as u64)),
            ("cycles", Json::UInt(cycles as u64)),
            ("elapsed_ms", Json::Float(elapsed_ms)),
            ("holes", Json::Array(hole_reports)),
        ]);
        println!("{}", out.to_string_pretty());
    } else {
        println!(
            "forkline close `{}`: {} uncovered hole(s) analyzed (sat={}, replay_verified={}, unsat={}, cycles={}, {:.2} ms)",
            design.top_name,
            holes.len(),
            sat_count,
            replay_verified_count,
            unsat_count,
            cycles,
            elapsed_ms
        );
    }
    ExitCode::SUCCESS
}

pub(crate) fn detect_top_clock_port(design: &ElaboratedDesign) -> String {
    for p in &design.instance(design.top).ports {
        let low = p.name.to_ascii_lowercase();
        if low.contains("clk") || low.contains("clock") {
            return p.name.clone();
        }
    }
    "i_clk".to_owned()
}

/// Closed-loop simulation replay: drives a formal SAT witness through `forkline-sim`'s full
/// 9-state kernel and confirms that `target_sig` actually reaches `target_val`.
pub(crate) fn replay_witness_in_sim(
    design: &ElaboratedDesign,
    witness: &forkline_formal::WitnessTrace,
    target_sig: &str,
    target_val: &str,
    clk_port: &str,
) -> bool {
    let tgt_low = target_sig.trim().to_ascii_lowercase();
    let Some((&_, &tgt_sid)) = design.path_to_sig.iter().find(|(p, _)| {
        *p == &tgt_low || p.ends_with(&format!(".{tgt_low}"))
    }) else {
        return false;
    };
    let clk_low = clk_port.to_ascii_lowercase();
    let clk_sid = design
        .path_to_sig
        .get(&format!(".{}.{clk_low}", design.top_name))
        .copied();

    let mut sim = Simulator::new(design);
    sim.set_quiet(true);
    sim.set_verify_vm(true);

    let check_hit = |sim: &Simulator<'_>| -> bool {
        let info = design.signal(tgt_sid);
        let val = decode_signal(info, sim.state.sig_bytes(design, tgt_sid));
        match (&info.layout, &val) {
            (ValueLayout::Enum { variants }, SimVal::Enum(idx, _)) => variants
                .get(*idx)
                .is_some_and(|v| v.eq_ignore_ascii_case(target_val)),
            _ => {
                let bs = val.to_bit_string();
                if bs.eq_ignore_ascii_case(target_val) {
                    true
                } else if let (Ok(want), Some(got)) = (target_val.parse::<i64>(), val.to_int()) {
                    want == got
                } else {
                    false
                }
            }
        }
    };

    if check_hit(&sim) {
        return true;
    }

    let mut t_fs = 0u64;
    for cyc in &witness.cycles {
        for (pname, bits) in &cyc.inputs {
            if pname.eq_ignore_ascii_case(clk_port) {
                continue;
            }
            let p_low = pname.to_ascii_lowercase();
            if let Some(&sid) = design
                .path_to_sig
                .get(&format!(".{}.{p_low}", design.top_name))
            {
                let info = design.signal(sid);
                let sv = if bits.len() == 1 {
                    Logic9::from_char(bits.chars().next().unwrap())
                        .map(SimVal::Logic)
                        .unwrap_or(SimVal::Logic(Logic9::Zero))
                } else {
                    SimVal::from_bin_str(bits, info.is_signed)
                        .unwrap_or_else(|| SimVal::Str(bits.clone()))
                };
                sim.deposit_signal(sid, encode_signal(info, &sv));
            }
        }
        if let Some(csid) = clk_sid {
            let cinfo = design.signal(csid);
            sim.deposit_signal(csid, encode_signal(cinfo, &SimVal::Logic(Logic9::Zero)));
            t_fs += 5_000_000;
            sim.run_until(t_fs);
            sim.deposit_signal(csid, encode_signal(cinfo, &SimVal::Logic(Logic9::One)));
            t_fs += 5_000_000;
            sim.run_until(t_fs);
        } else {
            t_fs += 10_000_000;
            sim.run_until(t_fs);
        }
        if check_hit(&sim) {
            return true;
        }
    }
    false
}

/// Closed-loop PSL counterexample replay: drives a formal SAT counterexample through
/// `forkline-sim` (with `VERIFY_VM=1`) and confirms a PSL/VHDL assertion genuinely fails.
pub(crate) fn replay_psl_counterexample_in_sim(
    design: &ElaboratedDesign,
    witness: &forkline_formal::WitnessTrace,
    clk_port: &str,
) -> bool {
    let clk_low = clk_port.to_ascii_lowercase();
    let clk_sid = design
        .path_to_sig
        .get(&format!(".{}.{clk_low}", design.top_name))
        .copied();
    let mut sim = Simulator::new(design);
    sim.set_quiet(true);
    sim.set_verify_vm(true);

    let mut t_fs = 0u64;
    for cyc in &witness.cycles {
        for (pname, bits) in &cyc.inputs {
            if pname.eq_ignore_ascii_case(clk_port) {
                continue;
            }
            let p_low = pname.to_ascii_lowercase();
            if let Some(&sid) = design
                .path_to_sig
                .get(&format!(".{}.{p_low}", design.top_name))
            {
                let info = design.signal(sid);
                let sv = if bits.len() == 1 {
                    Logic9::from_char(bits.chars().next().unwrap())
                        .map(SimVal::Logic)
                        .unwrap_or(SimVal::Logic(Logic9::Zero))
                } else {
                    SimVal::from_bin_str(bits, info.is_signed)
                        .unwrap_or_else(|| SimVal::Str(bits.clone()))
                };
                sim.deposit_signal(sid, encode_signal(info, &sv));
            }
        }
        if let Some(csid) = clk_sid {
            let cinfo = design.signal(csid);
            sim.deposit_signal(csid, encode_signal(cinfo, &SimVal::Logic(Logic9::Zero)));
            t_fs += 5_000_000;
            sim.run_until(t_fs);
            sim.deposit_signal(csid, encode_signal(cinfo, &SimVal::Logic(Logic9::One)));
            t_fs += 5_000_000;
            sim.run_until(t_fs);
        } else {
            t_fs += 10_000_000;
            sim.run_until(t_fs);
        }
        if sim.state.errors > 0 {
            return true;
        }
    }
    sim.state.errors > 0
}

/// Formal sequential & combinational equivalence checking (`forkline eq`).
pub(crate) fn cmd_eq(args: &[String]) -> ExitCode {
    let mut ref_top: Option<String> = None;
    let mut impl_top: Option<String> = None;
    let mut ref_arch: Option<String> = None;
    let mut impl_arch: Option<String> = None;
    let mut cycles: usize = 10;
    let mut prove = false;
    let mut clock: Option<String> = None;
    let mut strict = true;
    let mut solver = "z3".to_owned();
    let mut solve_enabled = true;
    let mut out_path: Option<PathBuf> = None;
    let mut outputs: Vec<String> = Vec::new();
    let mut pass = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--ref" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline eq: expected entity name after --ref");
                    return ExitCode::FAILURE;
                };
                ref_top = Some(v.clone());
            }
            "--impl" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline eq: expected entity name after --impl");
                    return ExitCode::FAILURE;
                };
                impl_top = Some(v.clone());
            }
            "--ref-arch" => {
                i += 1;
                ref_arch = args.get(i).cloned();
            }
            "--impl-arch" => {
                i += 1;
                impl_arch = args.get(i).cloned();
            }
            "--cycles" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) else {
                    eprintln!("forkline eq: expected integer after --cycles");
                    return ExitCode::FAILURE;
                };
                cycles = v;
            }
            "--prove" => prove = true,
            "--clock" => {
                i += 1;
                clock = args.get(i).cloned();
            }
            "--allow-partial" => strict = false,
            "--strict" => strict = true,
            "--no-solve" => solve_enabled = false,
            "--solve" => {
                solve_enabled = true;
                if let Some(next) = args.get(i + 1)
                    && is_known_solver(next)
                {
                    i += 1;
                    solver = next.clone();
                }
            }
            "--output" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    outputs.push(v.clone());
                }
            }
            "-o" | "--out" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline eq: expected path after {a}");
                    return ExitCode::FAILURE;
                };
                out_path = Some(PathBuf::from(v));
            }
            _ => {
                if let Some(v) = a.strip_prefix("--ref=") {
                    ref_top = Some(v.to_owned());
                } else if let Some(v) = a.strip_prefix("--impl=") {
                    impl_top = Some(v.to_owned());
                } else if let Some(v) = a.strip_prefix("--cycles=") {
                    let Ok(n) = v.parse::<usize>() else {
                        eprintln!("forkline eq: invalid --cycles={v}");
                        return ExitCode::FAILURE;
                    };
                    cycles = n;
                } else if let Some(v) = a.strip_prefix("--solve=") {
                    if !is_known_solver(v) {
                        eprintln!("forkline eq: unknown solver `{v}`");
                        return ExitCode::FAILURE;
                    }
                    solve_enabled = true;
                    solver = v.to_owned();
                } else {
                    pass.push(args[i].clone());
                }
            }
        }
        i += 1;
    }

    let Some(ref ref_ent) = ref_top else {
        eprintln!("forkline eq: --ref <ENTITY> is required");
        return ExitCode::FAILURE;
    };
    let Some(ref impl_ent) = impl_top else {
        eprintln!("forkline eq: --impl <ENTITY> is required");
        return ExitCode::FAILURE;
    };
    let common = match parse_common_args(&pass) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("forkline eq: {e}");
            return ExitCode::FAILURE;
        }
    };

    let (db, mut ws, _, _) = common.load();
    if !common.permissive_sema && ws.diags.has_errors() {
        for d in ws.diags.items() {
            eprintln!("{}", d.format(&db));
        }
        return ExitCode::FAILURE;
    }

    let mut ref_opts = ElabOptions::new();
    ref_opts.arch_override = ref_arch;
    ref_opts.strict_entities = common.strict_entities;
    for (k, v) in &common.generics {
        ref_opts.top_generics.insert(k.clone(), v.clone());
    }
    let ref_design = match elaborate(&mut ws, &db, ref_ent, &ref_opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("{}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };

    let mut impl_opts = ElabOptions::new();
    impl_opts.arch_override = impl_arch;
    impl_opts.strict_entities = common.strict_entities;
    for (k, v) in &common.generics {
        impl_opts.top_generics.insert(k.clone(), v.clone());
    }
    let impl_design = match elaborate(&mut ws, &db, impl_ent, &impl_opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("{}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };

    let ecfg = forkline_formal::EquivConfig {
        cycles,
        prove,
        clock,
        strict,
        emit_model: true,
        outputs,
        timeout_ms: forkline_formal::DEFAULT_SOLVER_TIMEOUT_MS,
    };

    if !solve_enabled {
        let low = match forkline_formal::lower_equiv_to_smt2(&ref_design, &impl_design, &ecfg, false) {
            Ok(l) => l,
            Err(e) => {
                eprintln!("forkline eq: {e}");
                return ExitCode::FAILURE;
            }
        };
        if let Some(ref p) = out_path {
            if let Err(e) = std::fs::write(p, &low.smt2) {
                eprintln!("forkline eq: write {}: {e}", p.display());
                return ExitCode::FAILURE;
            }
        } else {
            println!("{}", low.smt2);
        }
        return ExitCode::SUCCESS;
    }

    let rep = match forkline_formal::run_equiv_check(&ref_design, &impl_design, &ecfg, &solver) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("forkline eq: {e}");
            return ExitCode::FAILURE;
        }
    };
    if let Some(ref p) = out_path
        && let Err(e) = std::fs::write(p, &rep.smt2)
    {
        eprintln!("forkline eq: write {}: {e}", p.display());
        return ExitCode::FAILURE;
    }

    if common.json {
        let j = rep.to_json();
        if common.pretty {
            println!("{}", j.to_string_pretty());
        } else {
            println!("{}", j.to_string_compact());
        }
    } else {
        match &rep.outcome {
            forkline_formal::EquivOutcome::ProvedEquivalent { k } => {
                println!(
                    "forkline eq `{}` == `{}`: PROVED EQUIVALENT FOR ALL TIME (k={k}, {} in / {} out, {} ms via {})",
                    rep.ref_top,
                    rep.impl_top,
                    rep.matched_inputs.len(),
                    rep.matched_outputs.len(),
                    rep.wall_ms,
                    rep.solver
                );
            }
            forkline_formal::EquivOutcome::BoundedEquivalent { cycles } => {
                println!(
                    "forkline eq `{}` == `{}`: EQUIVALENT up to {cycles} cycles ({} in / {} out, {} ms via {})",
                    rep.ref_top,
                    rep.impl_top,
                    rep.matched_inputs.len(),
                    rep.matched_outputs.len(),
                    rep.wall_ms,
                    rep.solver
                );
            }
            forkline_formal::EquivOutcome::NotEquivalent { k } => {
                println!(
                    "forkline eq `{}` != `{}`: NOT EQUIVALENT (distinguishing trace within k={k}, {} ms via {})",
                    rep.ref_top, rep.impl_top, rep.wall_ms, rep.solver
                );
            }
            forkline_formal::EquivOutcome::Unknown { k, reason } => {
                println!(
                    "forkline eq `{}` vs `{}`: UNKNOWN at k={k} ({reason}, {} ms via {})",
                    rep.ref_top, rep.impl_top, rep.wall_ms, rep.solver
                );
            }
        }
    }

    match rep.outcome {
        forkline_formal::EquivOutcome::ProvedEquivalent { .. }
        | forkline_formal::EquivOutcome::BoundedEquivalent { .. } => ExitCode::SUCCESS,
        _ => ExitCode::FAILURE,
    }
}

/// Formal fault equivalence prover & symbolic ATPG (`forkline atpg`):
/// mathematically proves redundant/TMR/dead faults unobservable (`--prove`) and synthesizes
/// minimal concrete killer test vectors for every detectable register fault bit.
pub(crate) fn cmd_atpg(args: &[String]) -> ExitCode {
    let mut cfg = forkline_formal::AtpgConfig::default();
    let mut solver = "z3".to_owned();
    let mut emit_tb: Option<PathBuf> = None;
    let mut rest: Vec<String> = Vec::new();
    let mut custom_models: Vec<forkline_formal::FormalFaultKind> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--cycles" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    cfg.cycles = v.max(1);
                }
            }
            "--prove" => cfg.prove = true,
            "--allow-partial" => cfg.strict = false,
            "--models" | "--model" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    for part in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                        match forkline_formal::FormalFaultKind::parse(part) {
                            Ok(m) => custom_models.push(m),
                            Err(e) => {
                                eprintln!("forkline atpg: {e}");
                                return ExitCode::FAILURE;
                            }
                        }
                    }
                }
            }
            "--clock" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    cfg.clock = Some(v.clone());
                }
            }
            "--outputs" | "--output" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    for part in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                        cfg.outputs.push(part.to_owned());
                    }
                }
            }
            "--target-sig" | "--signal" | "--signals" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    for part in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                        cfg.target_signals.push(part.to_owned());
                    }
                }
            }
            "--include" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    cfg.include_prefix = v.clone();
                }
            }
            "--exclude" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    for part in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                        cfg.exclude_substrings.push(part.to_owned());
                    }
                }
            }
            "--max-faults" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    cfg.max_faults = v;
                }
            }
            "--solve" | "--solver" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    if !is_known_solver(v) {
                        eprintln!(
                            "forkline atpg: unknown solver `{v}` (expected z3, bitwuzla, or cvc5)"
                        );
                        return ExitCode::FAILURE;
                    }
                    solver = v.clone();
                }
            }
            "--emit-tb" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    emit_tb = Some(PathBuf::from(v));
                }
            }
            other => {
                if let Some(v) = other.strip_prefix("--cycles=") {
                    if let Ok(n) = v.parse::<usize>() {
                        cfg.cycles = n.max(1);
                    }
                } else if let Some(v) = other
                    .strip_prefix("--solve=")
                    .or_else(|| other.strip_prefix("--solver="))
                {
                    if !is_known_solver(v) {
                        eprintln!(
                            "forkline atpg: unknown solver `{v}` (expected z3, bitwuzla, or cvc5)"
                        );
                        return ExitCode::FAILURE;
                    }
                    solver = v.to_owned();
                } else if let Some(v) = other
                    .strip_prefix("--models=")
                    .or_else(|| other.strip_prefix("--model="))
                {
                    for part in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                        match forkline_formal::FormalFaultKind::parse(part) {
                            Ok(m) => custom_models.push(m),
                            Err(e) => {
                                eprintln!("forkline atpg: {e}");
                                return ExitCode::FAILURE;
                            }
                        }
                    }
                } else if let Some(v) = other.strip_prefix("--emit-tb=") {
                    emit_tb = Some(PathBuf::from(v));
                } else {
                    rest.push(other.to_owned());
                }
            }
        }
        i += 1;
    }

    if !custom_models.is_empty() {
        cfg.models = custom_models;
    }

    let common = match parse_common_args(&rest) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("forkline atpg: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(ref top) = common.top else {
        eprintln!("forkline atpg: --top <ENTITY> is required");
        return ExitCode::FAILURE;
    };

    let (db, mut ws, _files, parse_errs) = common.load();
    if parse_errs > 0 {
        eprintln!("forkline atpg: {parse_errs} parse error(s)");
        return ExitCode::FAILURE;
    }
    let mut opts = ElabOptions::new();
    opts.arch_override = common.arch.clone();
    opts.top_generics = common.generics.iter().cloned().collect();
    opts.strict_entities = common.strict_entities;
    let design = match elaborate(&mut ws, &db, top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("{}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };

    let rep = match forkline_formal::run_atpg_campaign(&design, &cfg, &solver) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("forkline atpg: {e}");
            return ExitCode::FAILURE;
        }
    };

    if let Some(ref tb_path) = emit_tb {
        let clk = cfg
            .clock
            .clone()
            .unwrap_or_else(|| detect_top_clock_port(&design));
        let vhdl = forkline_formal::emit_atpg_vhdl_testbench(&design, &rep, &clk);
        if let Err(e) = std::fs::write(tb_path, vhdl) {
            eprintln!("forkline atpg: failed to write {}: {e}", tb_path.display());
            return ExitCode::FAILURE;
        }
    }

    if common.json {
        let j = rep.to_json();
        if common.pretty {
            println!("{}", j.to_string_pretty());
        } else {
            println!("{}", j.to_string_compact());
        }
    } else {
        println!(
            "forkline atpg `{}` [solver={}, cycles={}, prove={}]: {} faults -> detectable={}, proved_safe={}, bounded_safe={}, unknown={} | resolved={:.1}% ({} ms)",
            rep.top,
            rep.solver,
            rep.cycles,
            rep.prove_mode,
            rep.total_faults,
            rep.detectable,
            rep.proved_safe,
            rep.bounded_safe,
            rep.unknown,
            rep.resolved_pct,
            rep.wall_ms
        );
        for r in &rep.results {
            let tag = match &r.outcome {
                forkline_formal::AtpgOutcome::Detectable { cycles, seu_cycle } => {
                    if let Some(sc) = seu_cycle {
                        format!("DETECTABLE (cycles={cycles}, seu@{sc}, witness synthesized)")
                    } else {
                        format!("DETECTABLE (cycles={cycles}, witness synthesized)")
                    }
                }
                forkline_formal::AtpgOutcome::ProvedSafe { k } => {
                    format!("PROVED SAFE FOR ALL TIME (k={k})")
                }
                forkline_formal::AtpgOutcome::BoundedSafe { cycles } => {
                    format!("BOUNDED SAFE (up to {cycles} cycles)")
                }
                forkline_formal::AtpgOutcome::Unknown { reason } => format!("UNKNOWN ({reason})"),
            };
            println!(
                "  {}[{}] ({}): {tag} ({} ms)",
                r.signal_path,
                r.bit,
                r.model.as_str(),
                r.wall_ms
            );
        }
    }
    ExitCode::SUCCESS
}
