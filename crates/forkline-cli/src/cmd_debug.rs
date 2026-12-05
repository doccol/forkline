use std::path::PathBuf;
use std::process::ExitCode;

use forkline_base::Json;
use forkline_elab::{ElabOptions, SigId, elaborate};
use forkline_sim::{
    FaultConfig, FaultModel, Simulator, SliceHop, WriteKind, backward_slice,
    lockstep_until_diverge, root_sites, run_cow_fault_campaign,
};

use crate::{parse_common_args, parse_time_fs, parse_time_ns};

pub(crate) fn cmd_fault(args: &[String]) -> ExitCode {
    let mut scope = String::new();
    let mut include_prefix = "r_".to_owned();
    let mut exclude_substrings: Vec<String> = Vec::new();
    let mut times_ns: Vec<u64> = Vec::new();
    let mut stop_ns: u64 = 10_000;
    let mut detect_substr = "FI_ALARM".to_owned();
    let mut out_substr = "FI_OUT".to_owned();
    let mut force_mode = false;
    let mut early_stop = true;
    let mut threads = 0usize;
    let mut provenance = false;
    let mut model = FaultModel::Seu;
    let mut coi_prune = false;
    let mut seed: u64 = 1;
    let mut manifest_out: Option<PathBuf> = None;
    let mut csv_out: Option<PathBuf> = None;
    let mut html_out: Option<PathBuf> = None;
    let mut formal_prove_solver: Option<String> = None;
    let mut formal_dut: Option<String> = None;
    let mut formal_cycles: usize = 6;
    let mut filtered = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--scope" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    scope = v.clone();
                }
            }
            "--include" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    include_prefix = v.clone();
                }
            }
            "--exclude" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    for part in v.split(',') {
                        if !part.trim().is_empty() {
                            exclude_substrings.push(part.trim().to_owned());
                        }
                    }
                }
            }
            "--at" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fault: --at requires a time value");
                    return ExitCode::FAILURE;
                };
                for part in v.split(',') {
                    if !part.trim().is_empty() {
                        match parse_time_ns(part) {
                            Ok(ns) => times_ns.push(ns),
                            Err(e) => {
                                eprintln!("forkline fault: invalid --at `{part}`: {e}");
                                return ExitCode::FAILURE;
                            }
                        }
                    }
                }
            }
            "--stop" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline fault: --stop requires a time value");
                    return ExitCode::FAILURE;
                };
                match parse_time_ns(v) {
                    Ok(ns) => stop_ns = ns,
                    Err(e) => {
                        eprintln!("forkline fault: invalid --stop `{v}`: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            s if s.starts_with("--at=") => {
                let v = &s[5..];
                for part in v.split(',') {
                    if !part.trim().is_empty() {
                        match parse_time_ns(part) {
                            Ok(ns) => times_ns.push(ns),
                            Err(e) => {
                                eprintln!("forkline fault: invalid --at `{part}`: {e}");
                                return ExitCode::FAILURE;
                            }
                        }
                    }
                }
            }
            s if s.starts_with("--stop=") => {
                let v = &s[7..];
                match parse_time_ns(v) {
                    Ok(ns) => stop_ns = ns,
                    Err(e) => {
                        eprintln!("forkline fault: invalid --stop `{v}`: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            "--detect" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    detect_substr = v.clone();
                }
            }
            "--out" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    out_substr = v.clone();
                }
            }
            "--force" => force_mode = true,
            "--provenance" => provenance = true,
            "--no-early-stop" => early_stop = false,
            "--coi-prune" => coi_prune = true,
            "--model" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match FaultModel::parse(v) {
                        Ok(m) => model = m,
                        Err(e) => {
                            eprintln!("forkline fault: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            "--seed" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    seed = v.parse().unwrap_or(1);
                }
            }
            "--manifest-out" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    manifest_out = Some(PathBuf::from(v));
                }
            }
            "--csv" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    csv_out = Some(PathBuf::from(v));
                }
            }
            "--html" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    html_out = Some(PathBuf::from(v));
                }
            }
            "--formal-prove" => {
                if let Some(next) = args.get(i + 1)
                    && forkline_formal::is_allowed_solver(next)
                {
                    i += 1;
                    formal_prove_solver = Some(next.clone());
                } else {
                    formal_prove_solver = Some("z3".to_owned());
                }
            }
            "--formal-dut" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    formal_dut = Some(v.clone());
                }
            }
            "--formal-cycles" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    formal_cycles = v.max(1);
                }
            }
            "-j" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    threads = v.parse().unwrap_or(0);
                }
            }
            _ => filtered.push(args[i].clone()),
        }
        i += 1;
    }

    let parsed_args = match parse_common_args(&filtered) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline fault: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(ref top) = parsed_args.top else {
        eprintln!("forkline fault: --top <TB> is required");
        return ExitCode::FAILURE;
    };
    if times_ns.is_empty() {
        times_ns.push(100);
    }

    let (db, mut ws, _, _) = parsed_args.load();
    let mut opts = ElabOptions::new();
    opts.arch_override = parsed_args.arch;
    let design = match elaborate(&mut ws, &db, top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("{}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };
    if scope.is_empty() {
        scope = format!(".{}.u_dut", design.top_name);
    }

    let cfg = FaultConfig {
        scope,
        include_prefix,
        exclude_substrings,
        inject_times_ns: times_ns,
        stop_ns,
        detect_substr,
        out_substr,
        force_mode,
        early_stop,
        threads,
        provenance,
        model,
        coi_prune,
        seed,
        ..FaultConfig::default()
    };
    let rep = run_cow_fault_campaign(&design, &cfg);

    if let Some(ref mp) = manifest_out {
        let j = rep.to_manifest_json(&design, Some(&db), &cfg);
        if let Err(e) = std::fs::write(mp, j.to_string_pretty()) {
            eprintln!("forkline fault: failed to write manifest `{}`: {e}", mp.display());
            return ExitCode::FAILURE;
        }
    }
    if let Some(ref cp) = csv_out
        && let Err(e) = std::fs::write(cp, rep.to_csv())
    {
        eprintln!("forkline fault: failed to write CSV `{}`: {e}", cp.display());
        return ExitCode::FAILURE;
    }
    if let Some(ref hp) = html_out
        && let Err(e) = std::fs::write(hp, rep.to_html(&design, Some(&db), &cfg))
    {
        eprintln!("forkline fault: failed to write HTML `{}`: {e}", hp.display());
        return ExitCode::FAILURE;
    }

    // Optional formal residual-fault proof pass (`--formal-prove [SOLVER]`):
    // checks every simulation-undetected fault via k-induction miter to either prove it
    // formally unobservable (`formally_safe`) or synthesize an ATPG killer vector!
    let mut formal_proved_safe = 0usize;
    let mut formal_bounded_safe = 0usize;
    let mut formal_detectable = 0usize;
    let mut formal_entries: Vec<Json> = Vec::new();
    if let Some(ref fsolver) = formal_prove_solver {
        let dut_design_owned = if let Some(ref dut_name) = formal_dut {
            let mut fopts = ElabOptions::new();
            fopts.top_generics = parsed_args.generics.iter().cloned().collect();
            match elaborate(&mut ws, &db, dut_name, &fopts) {
                Ok(d) => Some(d),
                Err(diags) => {
                    for d in diags.items() {
                        eprintln!("{}", d.format(&db));
                    }
                    return ExitCode::FAILURE;
                }
            }
        } else {
            None
        };
        let target_design = dut_design_owned.as_ref().unwrap_or(&design);
        let atpg_cfg = forkline_formal::AtpgConfig {
            cycles: formal_cycles,
            prove: true,
            strict: false,
            ..forkline_formal::AtpgConfig::default()
        };
        let mut seen = std::collections::HashSet::new();
        for row in &rep.rows {
            if !matches!(
                row.class,
                forkline_sim::FaultClass::Undetected | forkline_sim::FaultClass::Masked
            ) {
                continue;
            }
            let leaf = row
                .path
                .rsplit('.')
                .next()
                .unwrap_or(&row.path)
                .to_ascii_lowercase();
            let Some(&dut_sid) = target_design.path_to_sig.iter().find_map(|(p, sid)| {
                if p.eq_ignore_ascii_case(&row.path)
                    || p.rsplit('.')
                        .next()
                        .is_some_and(|l| l.eq_ignore_ascii_case(&leaf))
                {
                    Some(sid)
                } else {
                    None
                }
            }) else {
                continue;
            };
            let fkind = match row.model {
                FaultModel::StuckAt0 => forkline_formal::FormalFaultKind::StuckAt0,
                FaultModel::StuckAt1 => forkline_formal::FormalFaultKind::StuckAt1,
                _ => forkline_formal::FormalFaultKind::SeuAnyCycle,
            };
            if !seen.insert((dut_sid.0, row.bit, fkind.as_str())) {
                continue;
            }
            let fspec = forkline_formal::FormalFaultSpec {
                sig: dut_sid,
                bit: row.bit,
                kind: fkind,
            };
            if let Ok(fr) =
                forkline_formal::check_fault_miter(target_design, &fspec, &atpg_cfg, fsolver)
            {
                match &fr.outcome {
                    forkline_formal::AtpgOutcome::ProvedSafe { .. } => formal_proved_safe += 1,
                    forkline_formal::AtpgOutcome::BoundedSafe { .. } => formal_bounded_safe += 1,
                    forkline_formal::AtpgOutcome::Detectable { .. } => formal_detectable += 1,
                    forkline_formal::AtpgOutcome::Unknown { .. } => {}
                }
                formal_entries.push(fr.to_json());
            }
        }
    }

    if parsed_args.json {
        let mut fields = vec![
            ("ok", Json::from(true)),
            ("top", Json::from(design.top_name)),
            ("model", Json::from(cfg.model.as_str())),
            ("coi_prune", Json::from(cfg.coi_prune)),
            ("total_faults", Json::from(rep.total_faults)),
            ("detected", Json::from(rep.detected)),
            ("undetected", Json::from(rep.undetected)),
            ("masked", Json::from(rep.masked)),
            ("pruned_coi", Json::from(rep.pruned_coi)),
            ("skipped", Json::from(rep.skipped)),
            ("clusters", Json::from(rep.clusters.len())),
            ("coverage_pct", Json::Float(rep.coverage_pct)),
            ("state_bytes", Json::from(rep.state_bytes)),
            ("golden_ms", Json::Float(rep.golden_ms)),
            ("campaign_ms", Json::Float(rep.campaign_ms)),
        ];
        if formal_prove_solver.is_some() {
            fields.push(("formal_proved_safe", Json::from(formal_proved_safe)));
            fields.push(("formal_bounded_safe", Json::from(formal_bounded_safe)));
            fields.push(("formal_detectable", Json::from(formal_detectable)));
            fields.push(("formal_results", Json::Array(formal_entries)));
        }
        let out = Json::obj(fields);
        println!("{}", out.to_string_compact());
    } else {
        println!(
            "forkline fault `{}` [{}]: {} faults -> detected={}, undetected={}, masked={}, pruned_coi={}, skipped={} | coverage={:.2}%",
            design.top_name,
            cfg.model.as_str(),
            rep.total_faults,
            rep.detected,
            rep.undetected,
            rep.masked,
            rep.pruned_coi,
            rep.skipped,
            rep.coverage_pct,
        );
        if let Some(ref fsolver) = formal_prove_solver {
            println!(
                "  Formal residual proof ({fsolver}, cycles={formal_cycles}): proved_safe={formal_proved_safe}, bounded_safe={formal_bounded_safe}, atpg_detectable={formal_detectable}"
            );
        }
        println!(
            "  CoW snapshot size={} B | golden={:.2} ms | {} timeline forks={:.2} ms ({:.3} ms/fault)",
            rep.state_bytes,
            rep.golden_ms,
            rep.total_faults,
            rep.campaign_ms,
            if rep.total_faults > 0 {
                rep.campaign_ms / rep.total_faults as f64
            } else {
                0.0
            }
        );
    }
    ExitCode::SUCCESS
}

pub(crate) fn cmd_slice(args: &[String]) -> ExitCode {
    let mut sig_path: Option<String> = None;
    let mut at_fs: Option<u64> = None;
    let mut stop_fs: u64 = 10_000_000_000;
    let mut depth: usize = 64;
    let mut inject_path: Option<String> = None;
    let mut bit: usize = 0;
    let mut at_inject_fs: Option<u64> = None;
    let mut filtered = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--sig" {
            i += 1;
            if let Some(v) = args.get(i) {
                sig_path = Some(v.clone());
            }
        } else if let Some(v) = args[i].strip_prefix("--sig=") {
            sig_path = Some(v.to_owned());
        } else if args[i] == "--at" {
            i += 1;
            if let Some(v) = args.get(i) {
                match parse_time_fs(v) {
                    Ok(fs) => at_fs = Some(fs),
                    Err(e) => {
                        eprintln!("forkline slice: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
        } else if let Some(v) = args[i].strip_prefix("--at=") {
            match parse_time_fs(v) {
                Ok(fs) => at_fs = Some(fs),
                Err(e) => {
                    eprintln!("forkline slice: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else if args[i] == "--stop" {
            i += 1;
            if let Some(v) = args.get(i) {
                match parse_time_fs(v) {
                    Ok(fs) => stop_fs = fs,
                    Err(e) => {
                        eprintln!("forkline slice: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
        } else if let Some(v) = args[i].strip_prefix("--stop=") {
            match parse_time_fs(v) {
                Ok(fs) => stop_fs = fs,
                Err(e) => {
                    eprintln!("forkline slice: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else if args[i] == "--depth" {
            i += 1;
            if let Some(v) = args.get(i) {
                depth = v.parse().unwrap_or(64);
            }
        } else if let Some(v) = args[i].strip_prefix("--depth=") {
            depth = v.parse().unwrap_or(64);
        } else if args[i] == "--inject" {
            i += 1;
            if let Some(v) = args.get(i) {
                inject_path = Some(v.clone());
            }
        } else if let Some(v) = args[i].strip_prefix("--inject=") {
            inject_path = Some(v.to_owned());
        } else if args[i] == "--bit" {
            i += 1;
            if let Some(v) = args.get(i) {
                bit = v.parse().unwrap_or(0);
            }
        } else if let Some(v) = args[i].strip_prefix("--bit=") {
            bit = v.parse().unwrap_or(0);
        } else if args[i] == "--at-inject" {
            i += 1;
            if let Some(v) = args.get(i) {
                match parse_time_fs(v) {
                    Ok(fs) => at_inject_fs = Some(fs),
                    Err(e) => {
                        eprintln!("forkline slice: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
        } else if let Some(v) = args[i].strip_prefix("--at-inject=") {
            match parse_time_fs(v) {
                Ok(fs) => at_inject_fs = Some(fs),
                Err(e) => {
                    eprintln!("forkline slice: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else {
            filtered.push(args[i].clone());
        }
        i += 1;
    }

    let parsed_args = match parse_common_args(&filtered) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline slice: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(ref top) = parsed_args.top else {
        eprintln!("forkline slice: --top <TB> is required");
        return ExitCode::FAILURE;
    };
    let Some(sig_path) = sig_path else {
        eprintln!("forkline slice: --sig <PATH> is required");
        return ExitCode::FAILURE;
    };
    if inject_path.is_some() && at_inject_fs.is_none() {
        eprintln!("forkline slice: --at-inject TIME is required with --inject");
        return ExitCode::FAILURE;
    }

    let (db, mut ws, _, _) = parsed_args.load();
    let mut opts = ElabOptions::new();
    opts.arch_override = parsed_args.arch;
    opts.strict_entities = parsed_args.strict_entities;
    for (k, v) in parsed_args.generics {
        opts.top_generics.insert(k, v);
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
    if !parsed_args.json {
        for w in &design.warnings {
            eprintln!("{w}");
        }
    }
    let sig = match lookup_sig(&design, &sig_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("forkline slice: {e}");
            return ExitCode::FAILURE;
        }
    };

    let mut sim = Simulator::new(&design);
    sim.enable_provenance();
    sim.set_quiet(true);
    if let Some(ref inj) = inject_path {
        let inj_sig = match lookup_sig(&design, inj) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("forkline slice: {e}");
                return ExitCode::FAILURE;
            }
        };
        let t_inj_fs = at_inject_fs.unwrap_or(0);
        sim.run_until(t_inj_fs);
        if sim.inject_bit_flip(inj_sig, bit, false).is_none() {
            eprintln!("forkline slice: could not flip bit {bit} of `{inj}`");
            return ExitCode::FAILURE;
        }
    }
    sim.run_until(stop_fs);
    let hops = match backward_slice(&design, Some(&db), &sim, sig, at_fs, depth) {
        Ok(h) => h,
        Err(e) => {
            eprintln!("forkline slice: {e}");
            return ExitCode::FAILURE;
        }
    };

    if parsed_args.json {
        let out = Json::obj(vec![
            ("ok", Json::from(true)),
            ("cmd", Json::from("slice")),
            ("sig", Json::from(design.signal(sig).path.clone())),
            ("hops", Json::Array(hops.iter().map(hop_json).collect())),
        ]);
        println!("{}", out.to_string_compact());
    } else {
        for h in &hops {
            println!("{}", hop_line(h));
        }
    }
    ExitCode::SUCCESS
}

pub(crate) fn cmd_diff(args: &[String]) -> ExitCode {
    let mut inject_path: Option<String> = None;
    let mut bit: usize = 0;
    let mut inject_fs: Option<u64> = None;
    let mut stop_fs: Option<u64> = None;
    let mut sig_path: Option<String> = None;
    let mut filtered = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--inject" {
            i += 1;
            if let Some(v) = args.get(i) {
                inject_path = Some(v.clone());
            }
        } else if let Some(v) = args[i].strip_prefix("--inject=") {
            inject_path = Some(v.to_owned());
        } else if args[i] == "--bit" {
            i += 1;
            if let Some(v) = args.get(i) {
                bit = v.parse().unwrap_or(0);
            }
        } else if let Some(v) = args[i].strip_prefix("--bit=") {
            bit = v.parse().unwrap_or(0);
        } else if args[i] == "--at" {
            i += 1;
            if let Some(v) = args.get(i) {
                match parse_time_fs(v) {
                    Ok(fs) => inject_fs = Some(fs),
                    Err(e) => {
                        eprintln!("forkline diff: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
        } else if let Some(v) = args[i].strip_prefix("--at=") {
            match parse_time_fs(v) {
                Ok(fs) => inject_fs = Some(fs),
                Err(e) => {
                    eprintln!("forkline diff: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else if args[i] == "--stop" {
            i += 1;
            if let Some(v) = args.get(i) {
                match parse_time_fs(v) {
                    Ok(fs) => stop_fs = Some(fs),
                    Err(e) => {
                        eprintln!("forkline diff: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
        } else if let Some(v) = args[i].strip_prefix("--stop=") {
            match parse_time_fs(v) {
                Ok(fs) => stop_fs = Some(fs),
                Err(e) => {
                    eprintln!("forkline diff: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else if args[i] == "--sig" {
            i += 1;
            if let Some(v) = args.get(i) {
                sig_path = Some(v.clone());
            }
        } else if let Some(v) = args[i].strip_prefix("--sig=") {
            sig_path = Some(v.to_owned());
        } else {
            filtered.push(args[i].clone());
        }
        i += 1;
    }

    let parsed_args = match parse_common_args(&filtered) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline diff: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(ref top) = parsed_args.top else {
        eprintln!("forkline diff: --top <TB> is required");
        return ExitCode::FAILURE;
    };
    let Some(inject_path) = inject_path else {
        eprintln!("forkline diff: --inject PATH is required");
        return ExitCode::FAILURE;
    };
    let Some(inject_fs) = inject_fs else {
        eprintln!("forkline diff: --at TIME is required");
        return ExitCode::FAILURE;
    };
    let Some(stop_fs) = stop_fs else {
        eprintln!("forkline diff: --stop TIME is required");
        return ExitCode::FAILURE;
    };

    let (db, mut ws, _, _) = parsed_args.load();
    let mut opts = ElabOptions::new();
    opts.arch_override = parsed_args.arch;
    opts.strict_entities = parsed_args.strict_entities;
    for (k, v) in parsed_args.generics {
        opts.top_generics.insert(k, v);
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
    if !parsed_args.json {
        for w in &design.warnings {
            eprintln!("{w}");
        }
    }
    let inj_sig = match lookup_sig(&design, &inject_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("forkline diff: {e}");
            return ExitCode::FAILURE;
        }
    };

    let mut golden = Simulator::new(&design);
    golden.enable_provenance();
    golden.set_quiet(true);
    golden.run_until(inject_fs);
    let mut other =
        Simulator::from_snapshot_with_plan(&design, golden.plan.clone(), golden.snapshot());
    other.set_quiet(true);
    if other.inject_bit_flip(inj_sig, bit, false).is_none() {
        eprintln!("forkline diff: could not flip bit {bit} of `{inject_path}`");
        return ExitCode::FAILURE;
    }
    let div = lockstep_until_diverge(&mut golden, &mut other, stop_fs);

    let Some(div) = div else {
        if golden.state.now_fs < stop_fs {
            golden.run_until(stop_fs);
        }
        if other.state.now_fs < stop_fs {
            other.run_until(stop_fs);
        }
        if parsed_args.json {
            let out = Json::obj(vec![
                ("ok", Json::from(false)),
                ("cmd", Json::from("diff")),
                ("note", Json::from("no divergence before stop")),
                ("t_div_ns", Json::Null),
                ("t_div_fs", Json::Null),
                ("chain", Json::Array(Vec::new())),
                ("divergent_at_t", Json::Array(Vec::new())),
            ]);
            println!("{}", out.to_string_compact());
        } else {
            println!("forkline diff: no divergence by {} ns", stop_fs / 1_000_000);
        }
        return ExitCode::SUCCESS;
    };

    let roots = root_sites(&design, Some(&db), &golden, &other, &div);
    let root_sig = if let Some(h) = roots.first() {
        lookup_sig(&design, &h.path).unwrap_or(div.sigs[0])
    } else {
        div.sigs[0]
    };
    let slice_sig = if let Some(ref p) = sig_path {
        match lookup_sig(&design, p) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("forkline diff: {e}");
                return ExitCode::FAILURE;
            }
        }
    } else {
        root_sig
    };

    // Only advance to `stop_fs` when slicing a caller-requested downstream `--sig`;
    // when slicing the root itself, slice at `div.time_fs` so later clocks don't overwrite it!
    let slice_at_fs = if sig_path.is_some() {
        if golden.state.now_fs < stop_fs {
            golden.run_until(stop_fs);
        }
        if other.state.now_fs < stop_fs {
            other.run_until(stop_fs);
        }
        None
    } else {
        Some(div.time_fs)
    };
    let chain = match backward_slice(&design, Some(&db), &other, slice_sig, slice_at_fs, 64) {
        Ok(h) => h,
        Err(e) => {
            eprintln!("forkline diff: {e}");
            return ExitCode::FAILURE;
        }
    };

    let root_hop = roots.into_iter().next();
    let (root_path, root_kind, root_file, root_line, root_col, root_snip, root_t_fs) =
        if let Some(h) = &root_hop {
            (
                h.path.clone(),
                write_kind_str(h.kind).to_owned(),
                h.file.clone(),
                h.line,
                h.col,
                h.snippet.clone(),
                h.time_fs,
            )
        } else {
            (
                design.signal(root_sig).path.clone(),
                "assign".to_owned(),
                None,
                None,
                None,
                None,
                div.time_fs,
            )
        };
    let class = if root_kind == "force" || root_kind == "deposit" {
        "injected"
    } else {
        "assign"
    };
    let divergent: Vec<Json> = div
        .sigs
        .iter()
        .map(|s| Json::from(design.signal(*s).path.clone()))
        .collect();

    if parsed_args.json {
        let root = Json::obj(vec![
            ("path", Json::from(root_path)),
            ("t_ns", Json::UInt(root_t_fs / 1_000_000)),
            ("t_fs", Json::UInt(root_t_fs)),
            ("file", opt_str(root_file)),
            ("line", opt_u32(root_line)),
            ("col", opt_u32(root_col)),
            ("snippet", opt_str(root_snip)),
            ("kind", Json::from(root_kind)),
        ]);
        let out = Json::obj(vec![
            ("ok", Json::from(true)),
            ("cmd", Json::from("diff")),
            ("t_div_ns", Json::UInt(div.time_fs / 1_000_000)),
            ("t_div_fs", Json::UInt(div.time_fs)),
            ("root", root),
            ("chain", Json::Array(chain.iter().map(hop_json).collect())),
            ("class", Json::from(class)),
            ("confidence", Json::from("high")),
            ("divergent_at_t", Json::Array(divergent)),
        ]);
        println!("{}", out.to_string_compact());
    } else {
        let file = root_file.as_deref().unwrap_or("");
        let line = root_line.map(|n| n.to_string()).unwrap_or_else(|| "-".into());
        let col = root_col.map(|n| n.to_string()).unwrap_or_else(|| "-".into());
        let snip = root_snip.as_deref().unwrap_or("");
        println!(
            "t_div {} ns ({} fs)",
            div.time_fs / 1_000_000,
            div.time_fs
        );
        println!("root {root_path} {file}:{line}:{col} {snip}");
        for h in &chain {
            println!("{}", hop_line(h));
        }
    }
    ExitCode::SUCCESS
}

fn lookup_sig(design: &forkline_elab::ElaboratedDesign, path: &str) -> Result<SigId, String> {
    let low = path.to_ascii_lowercase();
    if let Some(id) = design.path_to_sig.get(&low) {
        return Ok(*id);
    }
    if !low.starts_with('.') {
        let dotted = format!(".{low}");
        if let Some(id) = design.path_to_sig.get(&dotted) {
            return Ok(*id);
        }
    }
    Err(format!("unknown signal `{path}`"))
}

fn write_kind_str(kind: WriteKind) -> &'static str {
    match kind {
        WriteKind::Normal => "normal",
        WriteKind::Force => "force",
        WriteKind::Deposit => "deposit",
        WriteKind::PortLink => "port_link",
    }
}

fn opt_u32(v: Option<u32>) -> Json {
    match v {
        Some(n) => Json::UInt(n as u64),
        None => Json::Null,
    }
}

fn opt_str(v: Option<String>) -> Json {
    match v {
        Some(s) => Json::from(s),
        None => Json::Null,
    }
}

fn hop_json(h: &SliceHop) -> Json {
    Json::obj(vec![
        ("time_ns", Json::UInt(h.time_fs / 1_000_000)),
        ("time_fs", Json::UInt(h.time_fs)),
        ("path", Json::from(h.path.clone())),
        ("kind", Json::from(write_kind_str(h.kind))),
        ("file", opt_str(h.file.clone())),
        ("line", opt_u32(h.line)),
        ("col", opt_u32(h.col)),
        ("snippet", opt_str(h.snippet.clone())),
        ("value", opt_str(h.value.clone())),
    ])
}

fn hop_line(h: &SliceHop) -> String {
    let file = h.file.as_deref().unwrap_or("");
    let line = h.line.map(|n| n.to_string()).unwrap_or_else(|| "-".into());
    let col = h.col.map(|n| n.to_string()).unwrap_or_else(|| "-".into());
    let snip = h.snippet.as_deref().unwrap_or("");
    format!(
        "{}  {}  {}  {file}:{line}:{col}  {snip}",
        h.time_fs / 1_000_000,
        h.path,
        write_kind_str(h.kind)
    )
}

fn parse_whatif_spec(raw: &str) -> Result<forkline_sim::WhatIfIntervention, String> {
    let Some((lhs, time_part)) = raw.rsplit_once('@') else {
        return Err(format!(
            "invalid --whatif `{raw}` (expected SIG=VAL@TIME[..RELEASE] or SIG:=VAL@TIME)"
        ));
    };
    let (sig_part, val_part, is_deposit) = if let Some((s, v)) = lhs.split_once(":=") {
        (s.trim(), v.trim(), true)
    } else if let Some((s, v)) = lhs.split_once('=') {
        (s.trim(), v.trim(), false)
    } else {
        return Err(format!(
            "invalid --whatif `{raw}` (missing `=` or `:=` between signal and value)"
        ));
    };
    if sig_part.is_empty() || val_part.is_empty() {
        return Err(format!("invalid --whatif `{raw}` (empty signal or value)"));
    }
    let (at_fs, release_fs) = if let Some((t1, t2)) = time_part.split_once("..") {
        (parse_time_fs(t1)?, Some(parse_time_fs(t2)?))
    } else {
        (parse_time_fs(time_part)?, None)
    };
    Ok(forkline_sim::WhatIfIntervention {
        signal_path: sig_part.to_owned(),
        value_str: val_part.to_owned(),
        at_fs,
        release_fs,
        is_deposit,
    })
}

/// Counterfactual time-travel root-cause localizer & explicit what-if simulator (`forkline why` / `whatif`).
pub(crate) fn cmd_why(args: &[String]) -> ExitCode {
    let mut cfg = forkline_sim::WhyConfig::default();
    let mut whatifs: Vec<forkline_sim::WhatIfIntervention> = Vec::new();
    let mut emit_wave: Option<PathBuf> = None;
    let mut filtered: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--stop" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.stop_fs = fs,
                        Err(e) => {
                            eprintln!("forkline why: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            "--scope" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    cfg.scope = Some(v.clone());
                }
            }
            "--sig" | "--focus" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    cfg.focus_sig = Some(v.clone());
                }
            }
            "--window" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.window_fs = fs,
                        Err(e) => {
                            eprintln!("forkline why: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            "--max-trials" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    cfg.max_trials = v.max(1);
                }
            }
            "--include-clocks" => cfg.include_clocks = true,
            "--no-verify-to-stop" => cfg.verify_to_stop = false,
            "--whatif" | "--if" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("forkline why: expected SIG=VAL@TIME after --whatif");
                    return ExitCode::FAILURE;
                };
                match parse_whatif_spec(v) {
                    Ok(iv) => whatifs.push(iv),
                    Err(e) => {
                        eprintln!("forkline why: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            "--emit-wave" | "--wave" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    emit_wave = Some(PathBuf::from(v));
                }
            }
            other => {
                if let Some(v) = other.strip_prefix("--whatif=") {
                    match parse_whatif_spec(v) {
                        Ok(iv) => whatifs.push(iv),
                        Err(e) => {
                            eprintln!("forkline why: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                } else if let Some(v) = other.strip_prefix("--stop=") {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.stop_fs = fs,
                        Err(e) => {
                            eprintln!("forkline why: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                } else if let Some(v) = other.strip_prefix("--scope=") {
                    cfg.scope = Some(v.to_owned());
                } else if let Some(v) = other.strip_prefix("--sig=") {
                    cfg.focus_sig = Some(v.to_owned());
                } else if let Some(v) = other.strip_prefix("--emit-wave=") {
                    emit_wave = Some(PathBuf::from(v));
                } else {
                    filtered.push(other.to_owned());
                }
            }
        }
        i += 1;
    }

    let parsed = match parse_common_args(&filtered) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline why: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(ref top) = parsed.top else {
        eprintln!("forkline why: --top <TB> is required");
        return ExitCode::FAILURE;
    };

    let (db, mut ws, _, parse_errs) = parsed.load();
    if parse_errs > 0 {
        eprintln!("forkline why: {parse_errs} parse error(s)");
        return ExitCode::FAILURE;
    }
    let mut opts = ElabOptions::new();
    opts.arch_override = parsed.arch.clone();
    opts.strict_entities = parsed.strict_entities;
    opts.top_generics = parsed.generics.iter().cloned().collect();
    let design = match elaborate(&mut ws, &db, top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("{}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };

    if !whatifs.is_empty() {
        let rep = match forkline_sim::run_whatif(&design, &whatifs, cfg.stop_fs, emit_wave.is_some())
        {
            Ok(r) => r,
            Err(e) => {
                eprintln!("forkline why: {e}");
                return ExitCode::FAILURE;
            }
        };
        if let (Some(wpath), Some(vcd)) = (&emit_wave, &rep.dual_vcd)
            && let Err(e) = std::fs::write(wpath, vcd)
        {
            eprintln!("forkline why: failed to write {}: {e}", wpath.display());
            return ExitCode::FAILURE;
        }
        if parsed.json {
            let j = rep.to_json();
            if parsed.pretty {
                println!("{}", j.to_string_pretty());
            } else {
                println!("{}", j.to_string_compact());
            }
        } else {
            let verdict = if rep.cured {
                "CURED FAILURE!"
            } else if rep.whatif_errors == 0 && rep.orig_errors == 0 {
                "BOTH PASS"
            } else {
                "STILL FAILS"
            };
            println!(
                "forkline why --whatif `{}`: {verdict} (orig_errors={}, whatif_errors={}, diverged_signals={}, {} ms)",
                rep.top,
                rep.orig_errors,
                rep.whatif_errors,
                rep.diffs_at_stop.len(),
                rep.wall_ms
            );
            if let Some(t) = rep.first_div_fs {
                println!("  first divergence: {:.3} ns", t as f64 / 1_000_000.0);
            }
            for d in rep.diffs_at_stop.iter().take(16) {
                println!("  {} : orig={} -> whatif={}", d.path, d.orig_val, d.whatif_val);
            }
            if let Some(ref wp) = emit_wave {
                println!("  dual-universe VCD written to {}", wp.display());
            }
        }
        return ExitCode::SUCCESS;
    }

    // Auto-Root-Cause Counterfactual Mode
    let rep = match forkline_sim::run_why_root_cause(&design, Some(&db), &cfg) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("forkline why: {e}");
            return ExitCode::FAILURE;
        }
    };

    if parsed.json {
        let j = rep.to_json();
        if parsed.pretty {
            println!("{}", j.to_string_pretty());
        } else {
            println!("{}", j.to_string_compact());
        }
    } else if !rep.failed {
        println!(
            "forkline why `{}`: testbench passed with 0 errors up to {:.3} ns ({} ms)",
            rep.top,
            cfg.stop_fs as f64 / 1_000_000.0,
            rep.wall_ms
        );
    } else {
        let t_ns = rep.fail_time_fs.unwrap_or(0) as f64 / 1_000_000.0;
        println!(
            "forkline why `{}`: failed at {:.3} ns ({} candidates, {} CoW trials, {} curing root cause(s), {} ms)",
            rep.top,
            t_ns,
            rep.candidates_scanned,
            rep.trials_run,
            rep.causes.len(),
            rep.wall_ms
        );
        if let Some(ref msg) = rep.fail_message {
            println!("  failure: {msg}");
        }
        for (idx, c) in rep.causes.iter().take(10).enumerate() {
            let loc = match (&c.file, c.line) {
                (Some(f), Some(l)) => format!(" @ {f}:{l}"),
                _ => String::new(),
            };
            let snip = c
                .snippet
                .as_deref()
                .map(|s| format!(" | {s}"))
                .unwrap_or_default();
            let scope_tag = if c.cured_to_stop { "CURED_FULL" } else { "CURED_FAIL" };
            println!(
                "  #{}: [{scope_tag}] t={:.3} ns {} ({}: {} -> {}){loc}{snip}",
                idx + 1,
                c.time_fs as f64 / 1_000_000.0,
                c.signal_path,
                c.intervention_kind,
                c.original_val,
                c.counterfactual_val,
            );
        }
    }
    ExitCode::SUCCESS
}

/// Counterexample-Guided Automated VHDL Repair (`forkline fix`):
/// localizes bugs via counterfactual time-travel (`forkline why`) or `--psl` formal checks,
/// synthesizes minimal 1-line VHDL patches purely in memory, verifies them via simulation
/// and/or Z3 k-induction (`--psl --solve z3`), emits a unified diff, and optionally `--apply`s.
pub(crate) fn cmd_fix(args: &[String]) -> ExitCode {
    let mut cfg = forkline_sim::FixConfig::default();
    let mut psl_mode = false;
    let mut formal_solver: Option<String> = None;
    let mut formal_cycles: usize = 6;
    let mut apply = false;
    let mut filtered: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--stop" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.stop_fs = fs,
                        Err(e) => {
                            eprintln!("forkline fix: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            "--scope" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    cfg.scope = Some(v.clone());
                }
            }
            "--file" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    cfg.file_filter = Some(v.clone());
                }
            }
            "--max-candidates" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    cfg.max_candidates = v.max(1);
                }
            }
            "--all" => cfg.find_all = true,
            "--apply" => apply = true,
            "--psl" | "--prove" => {
                psl_mode = true;
                cfg.formal_only = true;
                if formal_solver.is_none() {
                    formal_solver = Some("z3".to_owned());
                }
            }
            "--solve" | "--solver" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    if !forkline_formal::is_allowed_solver(v) {
                        eprintln!(
                            "forkline fix: unsupported solver `{v}` (expected z3, bitwuzla, or cvc5)"
                        );
                        return ExitCode::FAILURE;
                    }
                    formal_solver = Some(v.clone());
                }
            }
            "--cycles" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    formal_cycles = v.max(1);
                }
            }
            other => {
                if let Some(v) = other.strip_prefix("--stop=") {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.stop_fs = fs,
                        Err(e) => {
                            eprintln!("forkline fix: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                } else if let Some(v) = other
                    .strip_prefix("--solve=")
                    .or_else(|| other.strip_prefix("--solver="))
                {
                    if !forkline_formal::is_allowed_solver(v) {
                        eprintln!("forkline fix: unsupported solver `{v}`");
                        return ExitCode::FAILURE;
                    }
                    formal_solver = Some(v.to_owned());
                } else if let Some(v) = other.strip_prefix("--cycles=") {
                    if let Ok(n) = v.parse::<usize>() {
                        formal_cycles = n.max(1);
                    }
                } else {
                    filtered.push(other.to_owned());
                }
            }
        }
        i += 1;
    }

    let parsed = match parse_common_args(&filtered) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline fix: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(ref top) = parsed.top else {
        eprintln!("forkline fix: --top <TB|DUT> is required");
        return ExitCode::FAILURE;
    };

    let (db, _ws, _, parse_errs) = parsed.load();
    if parse_errs > 0 {
        eprintln!("forkline fix: {parse_errs} parse error(s) in initial source");
        return ExitCode::FAILURE;
    }
    let sources: Vec<(PathBuf, String, String)> = db
        .files()
        .iter()
        .map(|sf| (sf.path.clone(), "work".to_owned(), sf.text.clone()))
        .collect();
    if sources.is_empty() {
        eprintln!("forkline fix: no VHDL source files provided");
        return ExitCode::FAILURE;
    }

    cfg.top = top.clone();
    cfg.arch = parsed.arch.clone();
    cfg.generics = parsed.generics.iter().cloned().collect();
    cfg.strict_entities = parsed.strict_entities;

    let rep_res = if let Some(ref fsolver) = formal_solver
        && psl_mode
    {
        let solver_name = fsolver.clone();
        forkline_sim::run_cegar_fix(
            &sources,
            &cfg,
            Some(move |d: &forkline_elab::ElaboratedDesign| {
                let fcfg = forkline_formal::FormalConfig {
                    cycles: formal_cycles,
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

    let rep = match rep_res {
        Ok(r) => r,
        Err(e) => {
            eprintln!("forkline fix: {e}");
            return ExitCode::FAILURE;
        }
    };

    if apply
        && let Some(first) = rep.patches.first()
        && let Err(e) = std::fs::write(&first.file_path, &first.patched_file_text)
    {
        eprintln!(
            "forkline fix: failed to apply patch to `{}`: {e}",
            first.file_path
        );
        return ExitCode::FAILURE;
    }

    if parsed.json {
        let j = rep.to_json();
        if parsed.pretty {
            println!("{}", j.to_string_pretty());
        } else {
            println!("{}", j.to_string_compact());
        }
    } else if rep.already_passing {
        println!(
            "forkline fix `{}`: already passing (0 edits needed, {} ms)",
            rep.top, rep.wall_ms
        );
    } else if rep.patches.is_empty() {
        println!(
            "forkline fix `{}`: no single-line verified repair found ({} candidates tested in {} ms)",
            rep.top, rep.candidates_tested, rep.wall_ms
        );
    } else {
        println!(
            "forkline fix `{}`: FOUND {} VERIFIED PATCH(ES) ({} tested in {} ms){}",
            rep.top,
            rep.patches.len(),
            rep.candidates_tested,
            rep.wall_ms,
            if apply { " [APPLIED]" } else { "" }
        );
        for (idx, p) in rep.patches.iter().enumerate() {
            let badge = match p.formal_proved_k {
                Some(k) => format!("Z3 PROVED FOR ALL TIME (k={k})"),
                None => "SIM VERIFIED (0 errors)".to_owned(),
            };
            println!("--- Patch #{} [{} | rule={}] ---", idx + 1, badge, p.rule);
            print!("{}", p.unified_diff);
        }
    }

    if rep.already_passing || !rep.patches.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Formal-aware parallel in-memory VHDL mutation testing (`forkline mutate`):
/// measures true testbench bug-killing strength and eliminates equivalent mutants via
/// `forkline eq` (`--elim-equiv [z3|bitwuzla|cvc5] --dut <ENTITY>`).
pub(crate) fn cmd_mutate(args: &[String]) -> ExitCode {
    let mut cfg = forkline_sim::MutateConfig::default();
    let mut elim_equiv_solver: Option<String> = None;
    let mut eq_cycles: usize = 6;
    let mut eq_prove = true;
    let mut min_score: Option<f64> = None;
    let mut filtered: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--dut" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    cfg.dut = Some(v.clone());
                }
            }
            "--stop" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.stop_fs = fs,
                        Err(e) => {
                            eprintln!("forkline mutate: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            "--file" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    cfg.file_filter = Some(v.clone());
                }
            }
            "--max-mutants" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    cfg.max_mutants = v;
                }
            }
            "-j" | "--jobs" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    cfg.jobs = v;
                }
            }
            "--elim-equiv" => {
                if let Some(next) = args.get(i + 1)
                    && forkline_formal::is_allowed_solver(next)
                {
                    i += 1;
                    elim_equiv_solver = Some(next.clone());
                } else {
                    elim_equiv_solver = Some("z3".to_owned());
                }
            }
            "--eq-cycles" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    eq_cycles = v.max(1);
                }
            }
            "--eq-bounded" => eq_prove = false,
            "--min-score" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse::<f64>().ok()) {
                    min_score = Some(v);
                }
            }
            other => {
                if let Some(v) = other.strip_prefix("--dut=") {
                    cfg.dut = Some(v.to_owned());
                } else if let Some(v) = other.strip_prefix("--stop=") {
                    match parse_time_fs(v) {
                        Ok(fs) => cfg.stop_fs = fs,
                        Err(e) => {
                            eprintln!("forkline mutate: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                } else if let Some(v) = other.strip_prefix("--elim-equiv=") {
                    if !forkline_formal::is_allowed_solver(v) {
                        eprintln!("forkline mutate: unsupported solver `{v}`");
                        return ExitCode::FAILURE;
                    }
                    elim_equiv_solver = Some(v.to_owned());
                } else if let Some(v) = other.strip_prefix("--min-score=") {
                    if let Ok(s) = v.parse::<f64>() {
                        min_score = Some(s);
                    }
                } else {
                    filtered.push(other.to_owned());
                }
            }
        }
        i += 1;
    }

    let parsed = match parse_common_args(&filtered) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline mutate: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(ref top) = parsed.top else {
        eprintln!("forkline mutate: --top <TB> is required");
        return ExitCode::FAILURE;
    };

    let (db, _ws, _, parse_errs) = parsed.load();
    if parse_errs > 0 {
        eprintln!("forkline mutate: {parse_errs} parse error(s)");
        return ExitCode::FAILURE;
    }
    let sources: Vec<(PathBuf, String, String)> = db
        .files()
        .iter()
        .map(|sf| (sf.path.clone(), "work".to_owned(), sf.text.clone()))
        .collect();
    if sources.is_empty() {
        eprintln!("forkline mutate: no VHDL source files provided");
        return ExitCode::FAILURE;
    }

    cfg.top = top.clone();
    cfg.arch = parsed.arch.clone();
    cfg.generics = parsed.generics.iter().cloned().collect();
    cfg.strict_entities = parsed.strict_entities;

    let rep_res = if let Some(ref solver) = elim_equiv_solver {
        let solver_name = solver.clone();
        forkline_sim::run_mutation_campaign(
            &sources,
            &cfg,
            Some(
                move |gold: &forkline_elab::ElaboratedDesign,
                      mutd: &forkline_elab::ElaboratedDesign| {
                    let ecfg = forkline_formal::EquivConfig {
                        cycles: eq_cycles,
                        prove: eq_prove,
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

    let rep = match rep_res {
        Ok(r) => r,
        Err(e) => {
            eprintln!("forkline mutate: {e}");
            return ExitCode::FAILURE;
        }
    };

    if parsed.json {
        let j = rep.to_json();
        if parsed.pretty {
            println!("{}", j.to_string_pretty());
        } else {
            println!("{}", j.to_string_compact());
        }
    } else {
        println!(
            "forkline mutate `{}`: {} mutants -> killed={}, survived={}, survived_distinguishable={}, equivalent_proved={}, equivalent_bounded={}, compile_err={} | score={:.1}% ({} ms)",
            rep.top,
            rep.total_mutants,
            rep.killed,
            rep.survived,
            rep.survived_distinguishable,
            rep.equivalent_proved,
            rep.equivalent_bounded,
            rep.compile_errors,
            rep.mutation_score_pct,
            rep.wall_ms
        );
        for r in &rep.results {
            match &r.status {
                forkline_sim::MutantStatus::Survived
                | forkline_sim::MutantStatus::SurvivedDistinguishable { .. } => {
                    let tag = match &r.status {
                        forkline_sim::MutantStatus::SurvivedDistinguishable { k } => {
                            format!("BLIND SPOT (distinguishable at k={k})")
                        }
                        _ => "SURVIVED".to_owned(),
                    };
                    println!(
                        "  #{} [{tag}] {}:{} ({}): `{}` -> `{}`",
                        r.id,
                        r.file_path,
                        r.line,
                        r.operator,
                        r.original_line.trim(),
                        r.mutated_line.trim()
                    );
                }
                _ => {}
            }
        }
    }

    if let Some(min_s) = min_score
        && rep.mutation_score_pct < min_s
    {
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

