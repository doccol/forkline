//! CLI subcommands for static Clock-Domain-Crossing (`forkline cdc`) and
//! CoW Power-Up Chaos / X-Prop / BRAM-RDW verification (`forkline chaos`).

use std::process::ExitCode;

use forkline_elab::{CdcConfig, ElabOptions, analyze_cdc, elaborate};
use forkline_sim::{ChaosConfig, QualifierSpec, run_chaos_campaign};

use crate::{parse_common_args, parse_time_fs};

pub(crate) fn cmd_cdc(args: &[String]) -> ExitCode {
    let mut ignore_globs: Vec<String> = Vec::new();
    let mut related_specs: Vec<String> = Vec::new();
    let mut sdc_paths: Vec<std::path::PathBuf> = Vec::new();
    let mut check_async_inputs = false;
    let mut rest: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--ignore" | "--waive" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    ignore_globs.push(v.clone());
                }
            }
            "--related-clocks" | "--clk-group" | "--sync-group" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    related_specs.push(v.clone());
                }
            }
            "--sdc" | "--pdc" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    sdc_paths.push(std::path::PathBuf::from(v));
                }
            }
            "--async-inputs" => check_async_inputs = true,
            other => {
                if let Some(v) = other
                    .strip_prefix("--ignore=")
                    .or_else(|| other.strip_prefix("--waive="))
                {
                    ignore_globs.push(v.to_owned());
                } else if let Some(v) = other
                    .strip_prefix("--related-clocks=")
                    .or_else(|| other.strip_prefix("--clk-group="))
                    .or_else(|| other.strip_prefix("--sync-group="))
                {
                    related_specs.push(v.to_owned());
                } else if let Some(v) = other
                    .strip_prefix("--sdc=")
                    .or_else(|| other.strip_prefix("--pdc="))
                {
                    sdc_paths.push(std::path::PathBuf::from(v));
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
            eprintln!("forkline cdc: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(top) = parsed.top.as_deref() else {
        eprintln!("forkline cdc: missing required --top <ENTITY>");
        return ExitCode::FAILURE;
    };

    let (db, mut ws, _n_files, parse_errs) = parsed.load();
    if parse_errs > 0 {
        eprintln!("forkline cdc: {parse_errs} parse error(s)");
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
                eprintln!("forkline cdc: {}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };

    let mut cfg = CdcConfig {
        ignore_globs: parsed.manifest_cdc_waives.clone(),
        check_async_inputs: check_async_inputs || parsed.manifest_cdc_async_inputs,
        ..Default::default()
    };
    cfg.ignore_globs.extend(ignore_globs);
    for spec in parsed
        .manifest_cdc_related_clocks
        .iter()
        .chain(related_specs.iter())
    {
        cfg.add_related_clock_spec(spec);
    }
    if let Some(ref mp) = parsed.manifest_cdc_sdc {
        sdc_paths.insert(0, mp.clone());
    }
    for sp in &sdc_paths {
        match std::fs::read_to_string(sp) {
            Ok(txt) => cfg.apply_sdc_text(&txt),
            Err(e) => {
                eprintln!("forkline cdc: failed to read SDC `{}`: {e}", sp.display());
                return ExitCode::FAILURE;
            }
        }
    }
    for sf in db.files() {
        cfg.collect_inline_waives(&sf.path.to_string_lossy(), &sf.text);
    }
    let rep = analyze_cdc(&design, &cfg);
    if parsed.json {
        println!("{}", rep.to_json().to_string_compact());
    } else {
        print!("{}", rep.format_human());
    }
    if rep.ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

pub(crate) fn cmd_chaos(args: &[String]) -> ExitCode {
    let mut cfg = ChaosConfig::default();
    let mut xprop_mode = false;
    let mut random_seeds = 0usize;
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
            "--at" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.at_fs = fs,
                        Err(e) => {
                            eprintln!("forkline chaos: {e}");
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
                            eprintln!("forkline chaos: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            "--seeds" => {
                i += 1;
                if let Some(v) = args.get(i)
                    && let Ok(n) = v.parse::<usize>()
                {
                    random_seeds = n;
                }
            }
            "--xprop" => xprop_mode = true,
            "--rdw" => cfg.rdw = true,
            "--no-isolate" => cfg.isolate = false,
            "--no-auto-qual" => cfg.no_auto_qual = true,
            "--observe" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    for part in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                        cfg.observe.push(part.to_owned());
                    }
                }
            }
            "--qual" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    if let Some(spec) = parse_qual_spec(v) {
                        cfg.qualifiers.push(spec);
                    } else {
                        eprintln!("forkline chaos: invalid --qual `{v}` (expected DATA=QUAL[:0|1])");
                        return ExitCode::FAILURE;
                    }
                }
            }
            other => {
                if let Some(v) = other.strip_prefix("--scope=") {
                    cfg.scope = Some(v.to_owned());
                } else if let Some(v) = other.strip_prefix("--at=") {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.at_fs = fs,
                        Err(e) => {
                            eprintln!("forkline chaos: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                } else if let Some(v) = other.strip_prefix("--stop=") {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.stop_fs = fs,
                        Err(e) => {
                            eprintln!("forkline chaos: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                } else if let Some(v) = other.strip_prefix("--seeds=") {
                    if let Ok(n) = v.parse::<usize>() {
                        random_seeds = n;
                    }
                } else {
                    rest.push(other.to_owned());
                }
            }
        }
        i += 1;
    }

    if xprop_mode {
        cfg.seed_pairs = vec![(0x00, 0xFF)];
    }
    if random_seeds > 0 {
        cfg.add_random_seed_pairs(random_seeds);
    }

    let parsed = match parse_common_args(&rest) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline chaos: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(top) = parsed.top.as_deref() else {
        eprintln!("forkline chaos: missing required --top <TB>");
        return ExitCode::FAILURE;
    };

    let (db, mut ws, _n_files, parse_errs) = parsed.load();
    if parse_errs > 0 {
        eprintln!("forkline chaos: {parse_errs} parse error(s)");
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
                eprintln!("forkline chaos: {}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };

    let rep = run_chaos_campaign(&design, &cfg);
    if parsed.json {
        println!("{}", rep.to_json().to_string_compact());
    } else {
        print!("{}", rep.format_human());
    }
    if rep.ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn parse_qual_spec(raw: &str) -> Option<QualifierSpec> {
    let (data_part, qual_part) = raw.split_once('=')?;
    let (qual_path, active_high) = if let Some((qp, pol)) = qual_part.rsplit_once(':') {
        match pol.trim() {
            "0" => (qp, false),
            "1" => (qp, true),
            _ => (qual_part, true),
        }
    } else {
        (qual_part, true)
    };
    Some(QualifierSpec {
        data_pattern: data_part.trim().to_owned(),
        qual_path: qual_path.trim().to_owned(),
        active_high,
    })
}
