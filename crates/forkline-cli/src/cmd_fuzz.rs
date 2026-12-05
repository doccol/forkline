use std::path::PathBuf;
use std::process::ExitCode;

use forkline_base::Json;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sim::{
    CoveragePlan, FuzzConfig, FuzzFindingKind, emit_fuzz_repro_vhdl, replay_finding_to_wave,
    run_cow_fuzz_campaign, write_coverage_json,
};

use crate::{parse_common_args, parse_time_fs};

fn parse_duration_ms(s: &str) -> Result<u64, String> {
    let t = s.trim().to_ascii_lowercase();
    if let Some(v) = t.strip_suffix("ms") {
        v.trim()
            .parse::<u64>()
            .map_err(|_| format!("invalid millisecond duration `{s}`"))
    } else if let Some(v) = t.strip_suffix('s') {
        v.trim()
            .parse::<f64>()
            .map(|secs| (secs * 1000.0).max(0.0) as u64)
            .map_err(|_| format!("invalid second duration `{s}`"))
    } else {
        t.parse::<u64>()
            .map_err(|_| format!("invalid duration `{s}` (use e.g. 5s or 2000ms)"))
    }
}

fn parse_seed(s: &str) -> Result<u64, String> {
    let t = s.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hex seed `{s}`"))
    } else {
        t.parse::<u64>().map_err(|_| format!("invalid seed `{s}`"))
    }
}

pub(crate) fn cmd_fuzz(args: &[String]) -> ExitCode {
    let mut cfg = FuzzConfig::default();
    let mut emit_tb: Option<PathBuf> = None;
    let mut emit_wave: Option<PathBuf> = None;
    let mut cov_out: Option<PathBuf> = None;
    let mut concolic_solver: Option<String> = None;
    let mut concolic_cycles: usize = 8;
    let mut common_args: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--budget" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected duration after --budget");
                    return ExitCode::FAILURE;
                };
                match parse_duration_ms(v) {
                    Ok(ms) => cfg.budget_ms = ms,
                    Err(e) => {
                        eprintln!("forkline fuzz: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            "--iters" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected integer after --iters");
                    return ExitCode::FAILURE;
                };
                match v.parse::<usize>() {
                    Ok(n) => cfg.max_iters = n,
                    Err(_) => {
                        eprintln!("forkline fuzz: invalid --iters `{v}`");
                        return ExitCode::FAILURE;
                    }
                }
            }
            "-j" | "--jobs" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected thread count after -j/--jobs");
                    return ExitCode::FAILURE;
                };
                match v.parse::<usize>() {
                    Ok(n) => cfg.jobs = n,
                    Err(_) => {
                        eprintln!("forkline fuzz: invalid --jobs `{v}`");
                        return ExitCode::FAILURE;
                    }
                }
            }
            "--seed" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected seed after --seed");
                    return ExitCode::FAILURE;
                };
                match parse_seed(v) {
                    Ok(sd) => cfg.seed = sd,
                    Err(e) => {
                        eprintln!("forkline fuzz: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            "--clock" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected port name after --clock");
                    return ExitCode::FAILURE;
                };
                if let Some((cname, ratio_s)) = v.split_once(':') {
                    let Ok(ratio) = ratio_s.trim().parse::<usize>() else {
                        eprintln!("forkline fuzz: invalid secondary clock ratio in `--clock {v}`");
                        return ExitCode::FAILURE;
                    };
                    cfg.extra_clocks.push((cname.trim().to_owned(), ratio.max(1)));
                } else {
                    cfg.clock_port = Some(v.clone());
                }
            }
            "--pin" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected PORT=VAL after --pin");
                    return ExitCode::FAILURE;
                };
                let Some((p, val)) = v.split_once('=') else {
                    eprintln!("forkline fuzz: expected PORT=VAL for --pin, got `{v}`");
                    return ExitCode::FAILURE;
                };
                cfg.pinned_inputs.push((p.trim().to_owned(), val.trim().to_owned()));
            }
            "--concolic" => {
                if let Some(next) = args.get(i + 1)
                    && forkline_formal::is_allowed_solver(next)
                {
                    i += 1;
                    concolic_solver = Some(next.clone());
                } else {
                    concolic_solver = Some("z3".to_owned());
                }
            }
            "--concolic-cycles" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) else {
                    eprintln!("forkline fuzz: expected integer after --concolic-cycles");
                    return ExitCode::FAILURE;
                };
                concolic_cycles = v.max(1);
            }
            "--reset" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected port name after --reset");
                    return ExitCode::FAILURE;
                };
                cfg.reset_port = Some(v.clone());
            }
            "--reset-active-low" => cfg.reset_active_low = Some(true),
            "--reset-active-high" => cfg.reset_active_low = Some(false),
            "--reset-cycles" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected integer after --reset-cycles");
                    return ExitCode::FAILURE;
                };
                match v.parse::<usize>() {
                    Ok(n) => cfg.reset_cycles = n,
                    Err(_) => {
                        eprintln!("forkline fuzz: invalid --reset-cycles `{v}`");
                        return ExitCode::FAILURE;
                    }
                }
            }
            "--clock-period" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected time after --clock-period");
                    return ExitCode::FAILURE;
                };
                match parse_time_fs(v) {
                    Ok(fs) if fs >= 2 => cfg.clock_period_fs = fs,
                    _ => {
                        eprintln!("forkline fuzz: invalid --clock-period `{v}`");
                        return ExitCode::FAILURE;
                    }
                }
            }
            "--burst" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected MIN..MAX or N after --burst");
                    return ExitCode::FAILURE;
                };
                if let Some((lo, hi)) = v.split_once("..") {
                    match (lo.parse::<usize>(), hi.parse::<usize>()) {
                        (Ok(a), Ok(b)) if a >= 1 && b >= a => {
                            cfg.min_burst_cycles = a;
                            cfg.max_burst_cycles = b;
                        }
                        _ => {
                            eprintln!("forkline fuzz: invalid --burst `{v}`");
                            return ExitCode::FAILURE;
                        }
                    }
                } else if let Ok(n) = v.parse::<usize>()
                    && n >= 1
                {
                    cfg.min_burst_cycles = n;
                    cfg.max_burst_cycles = n;
                } else {
                    eprintln!("forkline fuzz: invalid --burst `{v}`");
                    return ExitCode::FAILURE;
                }
            }
            "--max-depth" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected integer after --max-depth");
                    return ExitCode::FAILURE;
                };
                match v.parse::<usize>() {
                    Ok(n) if n >= 1 => cfg.max_depth_cycles = n,
                    _ => {
                        eprintln!("forkline fuzz: invalid --max-depth `{v}`");
                        return ExitCode::FAILURE;
                    }
                }
            }
            "--max-corpus" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected integer after --max-corpus");
                    return ExitCode::FAILURE;
                };
                match v.parse::<usize>() {
                    Ok(n) if n >= 1 => cfg.max_corpus = n,
                    _ => {
                        eprintln!("forkline fuzz: invalid --max-corpus `{v}`");
                        return ExitCode::FAILURE;
                    }
                }
            }
            "--xguard" => cfg.xguard = true,
            "--target" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected PATH=VAL after --target");
                    return ExitCode::FAILURE;
                };
                let Some((p, val)) = v.split_once('=') else {
                    eprintln!("forkline fuzz: expected PATH=VAL for --target, got `{v}`");
                    return ExitCode::FAILURE;
                };
                cfg.target = Some((p.trim().to_owned(), val.trim().to_owned()));
            }
            "--keep-going" => cfg.keep_going = true,
            "--fuzz-unknowns" => cfg.fuzz_unknowns = true,
            "--no-shrink" => cfg.no_shrink = true,
            "--emit-tb" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected output path after --emit-tb");
                    return ExitCode::FAILURE;
                };
                emit_tb = Some(PathBuf::from(v));
            }
            "--emit-wave" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected output path after --emit-wave");
                    return ExitCode::FAILURE;
                };
                emit_wave = Some(PathBuf::from(v));
            }
            "--cov" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fuzz: expected output path after --cov");
                    return ExitCode::FAILURE;
                };
                cov_out = Some(PathBuf::from(v));
            }
            _ => {
                if let Some(v) = a.strip_prefix("--budget=") {
                    match parse_duration_ms(v) {
                        Ok(ms) => cfg.budget_ms = ms,
                        Err(e) => {
                            eprintln!("forkline fuzz: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                } else if let Some(v) = a.strip_prefix("--iters=") {
                    match v.parse::<usize>() {
                        Ok(n) => cfg.max_iters = n,
                        Err(_) => {
                            eprintln!("forkline fuzz: invalid --iters `{v}`");
                            return ExitCode::FAILURE;
                        }
                    }
                } else if let Some(v) = a.strip_prefix("--seed=") {
                    match parse_seed(v) {
                        Ok(sd) => cfg.seed = sd,
                        Err(e) => {
                            eprintln!("forkline fuzz: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                } else if let Some(v) = a.strip_prefix("--target=") {
                    let Some((p, val)) = v.split_once('=') else {
                        eprintln!("forkline fuzz: expected PATH=VAL for --target=, got `{v}`");
                        return ExitCode::FAILURE;
                    };
                    cfg.target = Some((p.trim().to_owned(), val.trim().to_owned()));
                } else if let Some(v) = a.strip_prefix("--emit-tb=") {
                    emit_tb = Some(PathBuf::from(v));
                } else if let Some(v) = a.strip_prefix("--emit-wave=") {
                    emit_wave = Some(PathBuf::from(v));
                } else if let Some(v) = a.strip_prefix("--cov=") {
                    cov_out = Some(PathBuf::from(v));
                } else {
                    common_args.push(args[i].clone());
                }
            }
        }
        i += 1;
    }

    let parsed = match parse_common_args(&common_args) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("forkline fuzz: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(ref top) = parsed.top else {
        eprintln!("forkline fuzz: --top <DUT> is required");
        return ExitCode::FAILURE;
    };

    let (db, mut ws, _, _) = parsed.load();
    if !parsed.permissive_sema && ws.diags.has_errors() {
        for d in ws.diags.items() {
            eprintln!("{}", d.format(&db));
        }
        return ExitCode::FAILURE;
    }

    let mut opts = ElabOptions::new();
    opts.arch_override = parsed.arch.clone();
    opts.strict_entities = parsed.strict_entities;
    for (k, v) in &parsed.generics {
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

    let mut report = match run_cow_fuzz_campaign(&design, Some(&db), &cfg) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("forkline fuzz: {e}");
            return ExitCode::FAILURE;
        }
    };

    // Concolic "Driller" fallback: if pure CoW fuzzing didn't reach `--target` (or PSL violation)
    // and `--concolic` was requested, freeze `report.best_snapshot` as concrete `s_0` in QF_BV SMT
    // and ask the solver for a witness sequence forward from that deep CoW state!
    let mut concolic_solved = false;
    if let Some(ref csolver) = concolic_solver
        && report.findings.is_empty()
        && (cfg.target.is_some() || !design.psl_asserts.is_empty())
    {
        let overrides = forkline_sim::snapshot_state_overrides(&design, &report.best_snapshot);
        let fcfg = forkline_formal::FormalConfig {
            cycles: concolic_cycles,
            target: cfg.target.clone(),
            check_psl: cfg.target.is_none() && !design.psl_asserts.is_empty(),
            emit_model: true,
            clock: report.clock_port.clone(),
            strict: false,
            unconstrained_init: false,
            init_state_overrides: overrides,
            psl_inductive_step: false,
            smt_prefix: String::new(),
            fault_injection: None,
        };
        if let Ok(low) = forkline_formal::lower_to_smt2(&design, &fcfg)
            && let Ok(sr) = forkline_formal::solve_smt2(&low.smt2, csolver)
            && sr.status == "sat"
        {
            let wt = forkline_formal::parse_smt2_model(&sr.raw_output, &design);
            let mut combined_frames = report.best_prefix_frames.clone();
            for cyc in &wt.cycles {
                let mut fr = Vec::with_capacity(report.fuzz_ports.len());
                for p in &report.fuzz_ports {
                    let bits_opt = cyc
                        .inputs
                        .iter()
                        .find(|(k, _)| k.eq_ignore_ascii_case(&p.name))
                        .map(|(_, b)| b.as_str());
                    let pv = match (&p.kind, bits_opt) {
                        (forkline_sim::FuzzPortKind::Logic1, Some(b)) => {
                            let ch = b.chars().next().unwrap_or('0');
                            forkline_sim::PortVal::Logic(
                                forkline_sim::Logic9::from_char(ch)
                                    .unwrap_or(forkline_sim::Logic9::Zero),
                            )
                        }
                        (&forkline_sim::FuzzPortKind::LogicVec { width, .. }, Some(b)) => {
                            let mut v: Vec<forkline_sim::Logic9> = b
                                .chars()
                                .filter_map(forkline_sim::Logic9::from_char)
                                .collect();
                            while v.len() < width {
                                v.insert(0, forkline_sim::Logic9::Zero);
                            }
                            v.truncate(width);
                            forkline_sim::PortVal::Bits(v)
                        }
                        (forkline_sim::FuzzPortKind::Int { .. }, Some(b)) => {
                            let u = u64::from_str_radix(b, 2).unwrap_or(0);
                            forkline_sim::PortVal::Int(u as i64)
                        }
                        (forkline_sim::FuzzPortKind::Enum { variants, .. }, Some(b)) => {
                            let u = usize::from_str_radix(b, 2).unwrap_or(0);
                            forkline_sim::PortVal::Enum(u.min(variants.len().saturating_sub(1)))
                        }
                        (forkline_sim::FuzzPortKind::Logic1, None) => {
                            forkline_sim::PortVal::Logic(forkline_sim::Logic9::Zero)
                        }
                        (&forkline_sim::FuzzPortKind::LogicVec { width, .. }, None) => {
                            forkline_sim::PortVal::Bits(vec![forkline_sim::Logic9::Zero; width])
                        }
                        (forkline_sim::FuzzPortKind::Int { .. }, None) => {
                            forkline_sim::PortVal::Int(0)
                        }
                        (forkline_sim::FuzzPortKind::Enum { .. }, None) => {
                            forkline_sim::PortVal::Enum(0)
                        }
                    };
                    fr.push(pv);
                }
                combined_frames.push(fr);
            }
            let kind = if let Some((ref tp, ref tv)) = cfg.target {
                FuzzFindingKind::TargetReached {
                    path: low.target_resolved.unwrap_or_else(|| tp.clone()),
                    value: format!("{tv} (via concolic {csolver})"),
                }
            } else {
                FuzzFindingKind::AssertionFailure {
                    message: format!("PSL violation found via concolic {csolver} from CoW snapshot"),
                }
            };
            let n_cyc = combined_frames.len();
            report.findings.push(forkline_sim::FuzzFinding {
                kind,
                found_at_iter: report.iterations,
                original_cycles: n_cyc,
                shrunk_cycles: n_cyc,
                frames: combined_frames,
            });
            concolic_solved = true;
        }
    }
    let _ = concolic_solved;

    let mut tb_written: Option<String> = None;
    let mut wave_written: Option<String> = None;
    if let Some(first) = report.findings.first() {
        if let Some(ref tb_path) = emit_tb {
            let tb_name = tb_path
                .file_stem()
                .and_then(|s| s.to_str())
                .filter(|s| !s.is_empty())
                .unwrap_or("tb_fuzz_repro");
            let vhdl = emit_fuzz_repro_vhdl(&design, &report, first, tb_name);
            if let Err(e) = std::fs::write(tb_path, vhdl) {
                eprintln!(
                    "forkline fuzz: failed to write reproducer `{}`: {e}",
                    tb_path.display()
                );
                return ExitCode::FAILURE;
            }
            tb_written = Some(tb_path.display().to_string());
        }
        if let Some(ref wpath) = emit_wave {
            if let Err(e) = replay_finding_to_wave(&design, &cfg, first, wpath) {
                eprintln!("forkline fuzz: {e}");
                return ExitCode::FAILURE;
            }
            wave_written = Some(wpath.display().to_string());
        }
    }

    if let Some(ref cpath) = cov_out {
        let plan = CoveragePlan::build(&design, Some(&db));
        let mut f = match std::fs::File::create(cpath) {
            Ok(f) => std::io::BufWriter::new(f),
            Err(e) => {
                eprintln!(
                    "forkline fuzz: failed to create coverage `{}`: {e}",
                    cpath.display()
                );
                return ExitCode::FAILURE;
            }
        };
        if let Err(e) = write_coverage_json(&mut f, &design, Some(&db), &plan, &report.merged_coverage) {
            eprintln!(
                "forkline fuzz: failed to write coverage `{}`: {e}",
                cpath.display()
            );
            return ExitCode::FAILURE;
        }
    }

    if parsed.json {
        let mut obj = match report.to_json() {
            Json::Object(kvs) => kvs,
            _ => Vec::new(),
        };
        if let Some(ref p) = tb_written {
            obj.push(("emitted_tb".to_owned(), Json::from(p.as_str())));
        }
        if let Some(ref p) = wave_written {
            obj.push(("emitted_wave".to_owned(), Json::from(p.as_str())));
        }
        let j = Json::Object(obj);
        if parsed.pretty {
            println!("{}", j.to_string_pretty());
        } else {
            println!("{}", j.to_string_compact());
        }
    } else {
        let exec_s = if report.wall_ms > 0 {
            (report.iterations as f64) * 1000.0 / (report.wall_ms as f64)
        } else {
            report.iterations as f64
        };
        println!(
            "forkline fuzz `{}`: {} iters ({:.0} iter/s), {} cycles, {} CoW snapshots, {} dict values in {} ms",
            report.top_entity,
            report.iterations,
            exec_s,
            report.total_cycles_simulated,
            report.corpus_size,
            report.dictionary_size,
            report.wall_ms
        );
        let ic = &report.initial_coverage;
        let fc = &report.final_coverage;
        println!(
            "  coverage: stmts {}->{} / {}, branches {}->{} / {}, fsm {}->{} / {}, toggles {}->{} / {}",
            ic.stmt_hit,
            fc.stmt_hit,
            fc.stmt_total,
            ic.br_hit,
            fc.br_hit,
            fc.br_total,
            ic.fsm_hit,
            fc.fsm_hit,
            fc.fsm_total,
            ic.tog_hit,
            fc.tog_hit,
            fc.tog_total,
        );
        if report.findings.is_empty() {
            if cfg.target.is_some() {
                println!("  target NOT reached within budget");
            } else {
                println!("  0 bugs found (clean)");
            }
        } else {
            for (idx, f) in report.findings.iter().enumerate() {
                println!(
                    "  [FINDING #{}] {} (iter {}, shrunk {} -> {} cycles)",
                    idx + 1,
                    f.kind.summary(),
                    f.found_at_iter,
                    f.original_cycles,
                    f.shrunk_cycles
                );
            }
            if let Some(ref p) = tb_written {
                println!("  reproducer TB: {p}");
            }
            if let Some(ref p) = wave_written {
                println!("  reproducer wave: {p}");
            }
        }
    }

    if cfg.target.is_some() {
        if report
            .findings
            .iter()
            .any(|f| matches!(f.kind, FuzzFindingKind::TargetReached { .. }))
        {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        }
    } else if report.findings.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
