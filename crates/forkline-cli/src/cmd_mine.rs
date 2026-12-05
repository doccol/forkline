//! CLI subcommands for native invariant mining + VHDL-2008 HW monitor emission (`forkline mine`)
//! and native hardware waveform replay (`forkline hw-replay`).

use std::path::PathBuf;
use std::process::ExitCode;

use forkline_base::Json;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sim::{
    HwReplayConfig, MineConfig, emit_hw_monitor_vhdl, emit_hw_replay_tb_vhdl, load_capture_file,
    mine_invariants, replay_capture_on_dut,
};

use crate::{parse_common_args, parse_time_fs};

pub(crate) fn cmd_mine(args: &[String]) -> ExitCode {
    let mut cfg = MineConfig::default();
    let mut emit_mon_path: Option<PathBuf> = None;
    let mut mon_entity: Option<String> = None;
    let mut top_n: usize = 8;
    let mut out_json_path: Option<PathBuf> = None;
    let mut rest: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--scope" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    cfg.scope = Some(v.clone());
                }
            }
            "--clock" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    cfg.clock = Some(v.clone());
                }
            }
            "--reset" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    cfg.reset = Some(v.clone());
                }
            }
            "--start" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.start_fs = fs,
                        Err(e) => {
                            eprintln!("forkline mine: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            "--stop" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.stop_fs = fs,
                        Err(e) => {
                            eprintln!("forkline mine: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            "--rank-mutants" => cfg.rank_mutants = true,
            "--max-mutants" => {
                i += 1;
                if let Some(v) = args.get(i)
                    && let Ok(n) = v.parse::<usize>()
                {
                    cfg.max_mutants = n.max(1);
                }
            }
            "--emit-hw-monitor" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    emit_mon_path = Some(PathBuf::from(v));
                }
            }
            "--monitor-entity" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    mon_entity = Some(v.clone());
                }
            }
            "--top-n" => {
                i += 1;
                if let Some(v) = args.get(i)
                    && let Ok(n) = v.parse::<usize>()
                {
                    top_n = n.max(1);
                }
            }
            "-o" | "--out" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    out_json_path = Some(PathBuf::from(v));
                }
            }
            other => {
                if let Some(v) = other.strip_prefix("--emit-hw-monitor=") {
                    emit_mon_path = Some(PathBuf::from(v));
                } else if let Some(v) = other.strip_prefix("--top-n=") {
                    if let Ok(n) = v.parse::<usize>() {
                        top_n = n.max(1);
                    }
                } else if let Some(v) = other.strip_prefix("--stop=") {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.stop_fs = fs,
                        Err(e) => {
                            eprintln!("forkline mine: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                } else {
                    rest.push(other.to_owned());
                }
            }
        }
        i += 1;
    }

    let parsed = match parse_common_args(&rest) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline mine: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(top) = parsed.top.as_deref() else {
        eprintln!("forkline mine: missing required --top <TB>");
        return ExitCode::FAILURE;
    };

    let (db, mut ws, _n_files, parse_errs) = parsed.load();
    if parse_errs > 0 {
        eprintln!("forkline mine: {parse_errs} parse error(s)");
        return ExitCode::FAILURE;
    }

    let mut opts = ElabOptions::new();
    opts.arch_override = parsed.arch.clone();
    opts.top_generics = parsed.generics.iter().cloned().collect();
    opts.strict_entities = parsed.strict_entities;
    let design = match elaborate(&mut ws, &db, top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("forkline mine: {}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };

    let rep = mine_invariants(&design, &cfg);

    if let Some(ref p) = out_json_path {
        if let Some(parent) = p.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = std::fs::create_dir_all(parent);
        }
        if let Err(e) = std::fs::write(p, rep.to_json().to_string_pretty()) {
            eprintln!("forkline mine: failed to write `{}`: {e}", p.display());
            return ExitCode::FAILURE;
        }
    }

    if let Some(ref mon_path) = emit_mon_path {
        let ent = mon_entity.unwrap_or_else(|| format!("{}_hw_monitor", design.top_name));
        let vhdl = emit_hw_monitor_vhdl(&rep, &ent, top_n);
        if let Some(parent) = mon_path.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = std::fs::create_dir_all(parent);
        }
        if let Err(e) = std::fs::write(mon_path, &vhdl) {
            eprintln!(
                "forkline mine: failed to write monitor `{}`: {e}",
                mon_path.display()
            );
            return ExitCode::FAILURE;
        }
        if !parsed.json {
            println!(
                "forkline mine: wrote synthesizable VHDL-2008 monitor `{ent}` (top {top_n}) -> {}",
                mon_path.display()
            );
        }
    }

    if parsed.json {
        println!("{}", rep.to_json().to_string_compact());
    } else {
        print!("{}", rep.format_human());
    }
    ExitCode::SUCCESS
}

pub(crate) fn cmd_hw_replay(args: &[String]) -> ExitCode {
    let mut capture_path: Option<PathBuf> = None;
    let mut scope: Option<String> = None;
    let mut tick_ns: u64 = 10;
    let mut cfg = HwReplayConfig::default();
    let mut emit_tb_path: Option<PathBuf> = None;
    let mut export_capture_json: Option<PathBuf> = None;
    let mut rest: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--capture" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    capture_path = Some(PathBuf::from(v));
                }
            }
            "--scope" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    scope = Some(v.clone());
                }
            }
            "--tick-ns" => {
                i += 1;
                if let Some(v) = args.get(i)
                    && let Ok(n) = v.parse::<u64>()
                {
                    tick_ns = n.max(1);
                }
            }
            "--map" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    if let Some((cap, port)) = v.split_once('=') {
                        cfg.port_map.push((cap.trim().to_owned(), port.trim().to_owned()));
                    } else {
                        eprintln!("forkline hw-replay: invalid --map `{v}` (expected CAPTURE=PORT)");
                        return ExitCode::FAILURE;
                    }
                }
            }
            "--skip" => {
                i += 1;
                if let Some(v) = args.get(i)
                    && let Ok(n) = v.parse::<usize>()
                {
                    cfg.skip_samples = n;
                }
            }
            "--start" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.start_fs = fs,
                        Err(e) => {
                            eprintln!("forkline hw-replay: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            "--emit-tb" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    emit_tb_path = Some(PathBuf::from(v));
                }
            }
            "--export-capture" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    export_capture_json = Some(PathBuf::from(v));
                }
            }
            other => {
                if let Some(v) = other.strip_prefix("--capture=") {
                    capture_path = Some(PathBuf::from(v));
                } else if let Some(v) = other.strip_prefix("--scope=") {
                    scope = Some(v.to_owned());
                } else if let Some(v) = other.strip_prefix("--emit-tb=") {
                    emit_tb_path = Some(PathBuf::from(v));
                } else {
                    rest.push(other.to_owned());
                }
            }
        }
        i += 1;
    }

    let Some(cap_file) = capture_path else {
        eprintln!("forkline hw-replay: missing required --capture <file.vcd|file.csv|capture.json>");
        return ExitCode::FAILURE;
    };

    let capture = match load_capture_file(&cap_file, scope.as_deref(), tick_ns) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("forkline hw-replay: {e}");
            return ExitCode::FAILURE;
        }
    };

    if let Some(ref exp_path) = export_capture_json
        && let Err(e) = std::fs::write(exp_path, capture.to_probe_json().to_string_pretty())
    {
        eprintln!(
            "forkline hw-replay: failed to write `{}`: {e}",
            exp_path.display()
        );
        return ExitCode::FAILURE;
    }

    let parsed = match parse_common_args(&rest) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline hw-replay: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(top) = parsed.top.as_deref() else {
        // Capture-only import mode when no --top DUT is supplied!
        if parsed.json {
            println!("{}", capture.to_probe_json().to_string_compact());
        } else {
            println!(
                "forkline hw-replay import `{}` ({}): {} signals, {} samples (end={} ns)",
                capture.source,
                capture.format,
                capture.signals.len(),
                capture.sample_times_fs.len(),
                capture.end_fs / 1_000_000
            );
        }
        return ExitCode::SUCCESS;
    };

    let (db, mut ws, _n_files, parse_errs) = parsed.load();
    if parse_errs > 0 {
        eprintln!("forkline hw-replay: {parse_errs} parse error(s)");
        return ExitCode::FAILURE;
    }

    let mut opts = ElabOptions::new();
    opts.arch_override = parsed.arch.clone();
    opts.top_generics = parsed.generics.iter().cloned().collect();
    opts.strict_entities = parsed.strict_entities;
    let design = match elaborate(&mut ws, &db, top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("forkline hw-replay: {}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };

    let rep = replay_capture_on_dut(&design, &capture, &cfg);

    if let Some(ref tb_path) = emit_tb_path {
        let tb_name = format!("tb_{}_hw_replay", design.top_name);
        let vhdl = emit_hw_replay_tb_vhdl(&design, &capture, &rep, &tb_name);
        if let Some(parent) = tb_path.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = std::fs::create_dir_all(parent);
        }
        if let Err(e) = std::fs::write(tb_path, &vhdl) {
            eprintln!(
                "forkline hw-replay: failed to write TB `{}`: {e}",
                tb_path.display()
            );
            return ExitCode::FAILURE;
        }
    }

    if parsed.json {
        let mut j = rep.to_json();
        if let (Some(p), Json::Object(pairs)) = (emit_tb_path.as_ref(), &mut j) {
            pairs.push(("tb_out".to_owned(), Json::from(p.display().to_string())));
        }
        println!("{}", j.to_string_compact());
    } else {
        print!("{}", rep.format_human());
    }
    if rep.ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
