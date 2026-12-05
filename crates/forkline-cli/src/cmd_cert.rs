//! `forkline cert` — Safety-Certification Evidence Pack CLI (`pack`, `verify`, `check`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use forkline_base::{Json, SourceDb, Symbol, sha256_file, sha256_hex};
use forkline_elab::{ElabOptions, elaborate};
use forkline_hir::{ConcStmt, UnitKind};
use forkline_sema::{ConstVal, SemaWorkspace};
use forkline_sim::cert::{
    BundleOptions, CompileUnit, ReplayPolicy, SafetyPlan, build_cert_evidence,
    clopper_pearson_lower, refresh_bundle_reports_after_verify, verify_bundle_integrity,
    verify_bundle_integrity_with_opts, write_evidence_bundle_with_opts,
};
use forkline_sim::fault::FaultTargetMode;

use crate::parse_common_args;

const GIT_SHA: &str = env!("FORKLINE_GIT_SHA");

pub(crate) fn cmd_cert(args: &[String]) -> ExitCode {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_cert_usage();
        return ExitCode::SUCCESS;
    }
    match args[0].as_str() {
        "pack" => cmd_cert_pack(&args[1..]),
        "verify" => cmd_cert_verify(&args[1..]),
        "check" => cmd_cert_check(&args[1..]),
        other => {
            eprintln!("forkline cert: unknown subcommand `{other}` (expected: pack, verify, check)");
            print_cert_usage();
            ExitCode::FAILURE
        }
    }
}

fn print_cert_usage() {
    eprintln!(
        "Usage:\n\
         \x20 forkline cert pack --plan <safety_plan.toml> --out <bundle_dir> [--strict-traceability] [--check-latent-dual] [--attach-coverage] [--target-mode prefix|registers|all] [--policy all|critical-plus-sample|cluster-representatives] [--json] <vhdl_files...>\n\
         \x20 forkline cert verify <bundle_dir> --oracle <questa|nvc|both> [--questa-bin PATH] [--nvc-bin PATH] [--license PATH] [-j N] [--json]\n\
         \x20 forkline cert check <bundle_dir> [--require-verified] [--check-sources] [--json]"
    );
}

fn cmd_cert_pack(args: &[String]) -> ExitCode {
    let mut plan_path: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut strict_traceability = false;
    let mut force_latent_dual = false;
    let mut force_attach_cov = false;
    let mut target_mode_override: Option<FaultTargetMode> = None;
    let mut policy_override: Option<ReplayPolicy> = None;
    let mut filtered = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--plan" | "-p" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    plan_path = Some(PathBuf::from(v));
                }
            }
            "--out" | "-o" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    out_dir = Some(PathBuf::from(v));
                }
            }
            "--strict-traceability" => strict_traceability = true,
            "--check-latent-dual" => force_latent_dual = true,
            "--attach-coverage" => force_attach_cov = true,
            "--target-mode" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match FaultTargetMode::parse(v) {
                        Ok(m) => target_mode_override = Some(m),
                        Err(e) => {
                            eprintln!("forkline cert pack: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            "--policy" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match ReplayPolicy::parse(v) {
                        Ok(p) => policy_override = Some(p),
                        Err(e) => {
                            eprintln!("forkline cert pack: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            _ => filtered.push(args[i].clone()),
        }
        i += 1;
    }

    let parsed = match parse_common_args(&filtered) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline cert pack: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(pp) = plan_path else {
        eprintln!("forkline cert pack: --plan <safety_plan.toml> is required");
        return ExitCode::FAILURE;
    };
    let Some(od) = out_dir else {
        eprintln!("forkline cert pack: --out <bundle_dir> is required");
        return ExitCode::FAILURE;
    };

    let (mut plan, raw_toml) = match SafetyPlan::load_toml(&pp) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("forkline cert pack: {e}");
            return ExitCode::FAILURE;
        }
    };
    if let Some(ref t) = parsed.top {
        plan.top = t.clone();
    }
    if force_latent_dual {
        plan.latent_dual_check = true;
    }
    if force_attach_cov {
        plan.attach_coverage = true;
    }
    if let Some(tm) = target_mode_override {
        plan.target_mode = tm;
    }
    if let Some(pol) = policy_override {
        plan.replay_policy = pol;
    }

    let t0 = Instant::now();
    let (db, mut ws, _, parse_errs) = parsed.load();
    if parse_errs > 0 {
        eprintln!("forkline cert pack: aborting due to {parse_errs} parse/analysis error(s)");
        return ExitCode::FAILURE;
    }
    let mut opts = ElabOptions::new();
    opts.arch_override = parsed.arch;
    let formatted_generics: Vec<(String, String)> = parsed
        .generics
        .iter()
        .map(|(k, v)| (k.clone(), format_generic_val(v)))
        .collect();
    opts.top_generics = parsed.generics.into_iter().collect();
    let design = match elaborate(&mut ws, &db, &plan.top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("{}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };

    let bundle = build_cert_evidence(&design, Some(&db), &plan, raw_toml);
    if strict_traceability && !bundle.unmapped_signals.is_empty() {
        eprintln!(
            "forkline cert pack: --strict-traceability failed: {} unmapped register(s): {}",
            bundle.unmapped_signals.len(),
            bundle.unmapped_signals.join(", ")
        );
        return ExitCode::FAILURE;
    }

    let plan_dir = pp.parent().unwrap_or_else(|| Path::new("."));
    let mut resolved_data_files: Vec<(String, String, String)> = Vec::new();
    for rel in &plan.data_files {
        let rel_norm = rel.replace('\\', "/");
        let cand_plan = plan_dir.join(rel);
        let cand_cwd = PathBuf::from(rel);
        let found = if cand_plan.is_file() {
            cand_plan
        } else if cand_cwd.is_file() {
            cand_cwd
        } else {
            eprintln!(
                "forkline cert pack: data_file `{rel}` not found (checked `{}` and `{}`)",
                cand_plan.display(),
                cand_cwd.display()
            );
            return ExitCode::FAILURE;
        };
        let abs = clean_abs_path(&found);
        let sha = match sha256_file(&abs) {
            Ok(h) => h,
            Err(e) => {
                eprintln!("forkline cert pack: failed to hash data_file `{}`: {e}", abs.display());
                return ExitCode::FAILURE;
            }
        };
        resolved_data_files.push((rel_norm, abs.display().to_string(), sha));
    }

    let bundle_opts = BundleOptions {
        compile_units: compute_compile_units(&ws, &db),
        top_generics: formatted_generics,
        data_files: resolved_data_files,
    };
    let manifest = match write_evidence_bundle_with_opts(
        &od,
        &bundle,
        &design,
        Some(&db),
        GIT_SHA,
        None,
        &bundle_opts,
    ) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("forkline cert pack: {e}");
            return ExitCode::FAILURE;
        }
    };
    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

    if parsed.json {
        let out = Json::obj(vec![
            ("ok", Json::from(true)),
            ("out_dir", Json::from(od.display().to_string())),
            ("wall_ms", Json::Float(wall_ms)),
            ("replays_generated", Json::from(bundle.replay_selected_indices.len())),
            ("unmapped_signals", Json::from(bundle.unmapped_signals.len())),
            ("manifest", manifest),
        ]);
        println!("{}", out.to_string_compact());
    } else {
        let m = &bundle.metrics;
        println!(
            "forkline cert pack `{}` -> {} ({:.1} ms)",
            plan.project,
            od.display(),
            wall_ms
        );
        println!(
            "  Standards: {} ({} / {}) | Faults: {} -> detected={}, residual={}, latent={}, masked={}, pruned_coi={}, skipped={}",
            plan.standard.as_str(),
            plan.asil,
            plan.dal,
            m.total_faults,
            m.detected,
            m.residual,
            m.latent,
            m.masked,
            m.pruned_coi,
            m.skipped
        );
        println!(
            "  Metrics: SPFM={:.2}% (target {:.2}%) | LFM={:.2}% (target {:.2}%) | Unmapped={} | Replays={}",
            m.spfm_pct,
            plan.spfm_target_pct,
            m.lfm_pct,
            plan.lfm_target_pct,
            bundle.unmapped_signals.len(),
            bundle.replay_selected_indices.len()
        );
    }
    ExitCode::SUCCESS
}

fn cmd_cert_check(args: &[String]) -> ExitCode {
    let mut bundle_dir: Option<PathBuf> = None;
    let mut require_verified = false;
    let mut check_sources = false;
    let mut json_mode = false;

    for arg in args {
        match arg.as_str() {
            "--require-verified" => require_verified = true,
            "--check-sources" => check_sources = true,
            "--json" => json_mode = true,
            other if !other.starts_with('-') => bundle_dir = Some(PathBuf::from(other)),
            other => {
                eprintln!("forkline cert check: unknown flag `{other}`");
                return ExitCode::FAILURE;
            }
        }
    }
    let Some(dir) = bundle_dir else {
        eprintln!("forkline cert check: <bundle_dir> is required");
        return ExitCode::FAILURE;
    };

    let rep = match verify_bundle_integrity_with_opts(&dir, check_sources) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("forkline cert check: {e}");
            return ExitCode::FAILURE;
        }
    };
    let verified_ok = !require_verified
        || (rep.oracle_status == "verified" && rep.oracle_mismatched == 0);
    let pass = rep.ok && verified_ok;

    if json_mode {
        let out = Json::obj(vec![
            ("ok", Json::from(pass)),
            ("integrity_ok", Json::from(rep.ok)),
            ("files_checked", Json::from(rep.files_checked)),
            ("manifest_tampered", Json::from(rep.manifest_tampered)),
            (
                "tampered_files",
                Json::Array(rep.tampered_files.iter().map(|s| Json::from(s.as_str())).collect()),
            ),
            (
                "missing_files",
                Json::Array(rep.missing_files.iter().map(|s| Json::from(s.as_str())).collect()),
            ),
            (
                "extra_files",
                Json::Array(rep.extra_files.iter().map(|s| Json::from(s.as_str())).collect()),
            ),
            (
                "consistency_errors",
                Json::Array(
                    rep.consistency_errors
                        .iter()
                        .map(|s| Json::from(s.as_str()))
                        .collect(),
                ),
            ),
            (
                "tampered_sources",
                Json::Array(
                    rep.tampered_sources
                        .iter()
                        .map(|s| Json::from(s.as_str()))
                        .collect(),
                ),
            ),
            ("oracle_status", Json::from(rep.oracle_status.as_str())),
            ("oracle_mismatched", Json::UInt(rep.oracle_mismatched)),
            ("require_verified", Json::from(require_verified)),
            ("check_sources", Json::from(check_sources)),
        ]);
        println!("{}", out.to_string_compact());
    } else if pass {
        println!(
            "forkline cert check [PASS]: {} files verified (SHA-256 + manifest.sha256 clean) | oracle_status={} (mismatched={})",
            rep.files_checked, rep.oracle_status, rep.oracle_mismatched
        );
    } else {
        eprintln!(
            "forkline cert check [FAIL]: integrity_ok={}, manifest_tampered={}, tampered={:?}, missing={:?}, extra={:?}, consistency={:?}, tampered_sources={:?}, oracle_status={}, mismatched={}",
            rep.ok,
            rep.manifest_tampered,
            rep.tampered_files,
            rep.missing_files,
            rep.extra_files,
            rep.consistency_errors,
            rep.tampered_sources,
            rep.oracle_status,
            rep.oracle_mismatched
        );
    }

    if pass {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn cmd_cert_verify(args: &[String]) -> ExitCode {
    let mut bundle_dir: Option<PathBuf> = None;
    let mut oracle_mode = "questa".to_owned();
    let mut questa_bin: Option<PathBuf> = None;
    let mut nvc_bin: Option<PathBuf> = None;
    let mut license: Option<String> = None;
    let mut jobs: usize = 0;
    let mut json_mode = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--oracle" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    oracle_mode = v.to_ascii_lowercase();
                }
            }
            "--questa-bin" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    questa_bin = Some(PathBuf::from(v));
                }
            }
            "--nvc-bin" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    nvc_bin = Some(PathBuf::from(v));
                }
            }
            "--license" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    license = Some(v.clone());
                }
            }
            "-j" | "--jobs" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    match v.parse::<usize>() {
                        Ok(n) if n > 0 => jobs = n,
                        _ => {
                            eprintln!("forkline cert verify: invalid -j value `{v}`");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            "--json" => json_mode = true,
            other if !other.starts_with('-') => bundle_dir = Some(PathBuf::from(other)),
            other => {
                eprintln!("forkline cert verify: unknown flag `{other}`");
                return ExitCode::FAILURE;
            }
        }
        i += 1;
    }

    let Some(dir) = bundle_dir else {
        eprintln!("forkline cert verify: <bundle_dir> is required");
        return ExitCode::FAILURE;
    };
    if !matches!(oracle_mode.as_str(), "questa" | "nvc" | "both") {
        eprintln!("forkline cert verify: --oracle must be questa, nvc, or both");
        return ExitCode::FAILURE;
    }

    // Refuse to verify a tampered bundle!
    match verify_bundle_integrity(&dir) {
        Ok(rep) if rep.ok => {}
        Ok(rep) => {
            eprintln!(
                "forkline cert verify: bundle integrity check FAILED before replay (manifest_tampered={}, tampered={:?}, missing={:?}, extra={:?}, consistency={:?})",
                rep.manifest_tampered,
                rep.tampered_files,
                rep.missing_files,
                rep.extra_files,
                rep.consistency_errors
            );
            return ExitCode::FAILURE;
        }
        Err(e) => {
            eprintln!("forkline cert verify: {e}");
            return ExitCode::FAILURE;
        }
    }

    let manifest_raw = match std::fs::read_to_string(dir.join("manifest.json")) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("forkline cert verify: failed to read manifest.json: {e}");
            return ExitCode::FAILURE;
        }
    };
    let manifest = match Json::parse(&manifest_raw) {
        Ok(j) => j,
        Err(e) => {
            eprintln!("forkline cert verify: invalid manifest.json: {e}");
            return ExitCode::FAILURE;
        }
    };
    let (plan, _) = match SafetyPlan::load_toml(&dir.join("safety_plan.toml")) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("forkline cert verify: {e}");
            return ExitCode::FAILURE;
        }
    };
    let replay_raw = match std::fs::read_to_string(dir.join("replays").join("replay_index.json")) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("forkline cert verify: failed to read replay_index.json: {e}");
            return ExitCode::FAILURE;
        }
    };
    let replay_idx = match Json::parse(&replay_raw) {
        Ok(j) => j,
        Err(e) => {
            eprintln!("forkline cert verify: invalid replay_index.json: {e}");
            return ExitCode::FAILURE;
        }
    };

    // Collect & verify topologically ordered VHDL compile units from manifest.json
    // (falling back to `source_files` in library `work` for v1 bundles).
    let mut compile_units: Vec<(String, PathBuf)> = Vec::new();
    let unit_arr = manifest
        .get("compile_units")
        .and_then(|v| match v {
            Json::Array(a) if !a.is_empty() => Some(a),
            _ => None,
        })
        .or_else(|| {
            manifest.get("source_files").and_then(|v| match v {
                Json::Array(a) => Some(a),
                _ => None,
            })
        });
    if let Some(arr) = unit_arr {
        for item in arr {
            if let Some(p) = item.get("path").and_then(Json::as_str) {
                let lib = item
                    .get("library")
                    .and_then(Json::as_str)
                    .unwrap_or("work")
                    .to_owned();
                let pb = PathBuf::from(p);
                if let Some(expected) = item.get("sha256").and_then(Json::as_str)
                    && sha256_file(&pb).ok().as_deref() != Some(expected)
                {
                    eprintln!(
                        "forkline cert verify: RTL source `{}` changed since bundle creation!",
                        pb.display()
                    );
                    return ExitCode::FAILURE;
                }
                compile_units.push((lib, pb));
            }
        }
    }
    if compile_units.is_empty() {
        eprintln!("forkline cert verify: manifest.json lists no compile_units or source_files");
        return ExitCode::FAILURE;
    }

    let mut top_generics: Vec<(String, String)> = Vec::new();
    if let Some(Json::Array(g_arr)) = manifest.get("top_generics") {
        for item in g_arr {
            if let (Some(n), Some(v)) = (
                item.get("name").and_then(Json::as_str),
                item.get("value").and_then(Json::as_str),
            ) {
                top_generics.push((n.to_owned(), v.to_owned()));
            }
        }
    }

    let mut data_files: Vec<(String, PathBuf)> = Vec::new();
    if let Some(Json::Array(d_arr)) = manifest.get("data_files") {
        for item in d_arr {
            if let (Some(rel), Some(p)) = (
                item.get("rel").and_then(Json::as_str),
                item.get("path").and_then(Json::as_str),
            ) {
                let pb = PathBuf::from(p);
                if let Some(expected) = item.get("sha256").and_then(Json::as_str)
                    && sha256_file(&pb).ok().as_deref() != Some(expected)
                {
                    eprintln!(
                        "forkline cert verify: TB data_file `{}` changed since bundle creation!",
                        pb.display()
                    );
                    return ExitCode::FAILURE;
                }
                data_files.push((rel.to_owned(), pb));
            }
        }
    }

    let entries = match replay_idx.get("entries") {
        Some(Json::Array(arr)) => arr,
        _ => {
            eprintln!("forkline cert verify: replay_index.json missing entries");
            return ExitCode::FAILURE;
        }
    };

    let want_questa = matches!(oracle_mode.as_str(), "questa" | "both");
    let want_nvc = matches!(oracle_mode.as_str(), "nvc" | "both");

    let mut oracle_names: Vec<String> = Vec::new();
    let mut verdict_rows: Vec<Json> = Vec::new();
    let mut total_replayed: u64 = 0;
    let mut total_matched: u64 = 0;
    let mut total_mismatched: u64 = 0;
    let t0 = Instant::now();

    let tmp_root = std::env::temp_dir().join(format!(
        "forkline_cert_verify_{}_{}",
        std::process::id(),
        t0.elapsed().as_nanos()
    ));
    let _ = std::fs::create_dir_all(&tmp_root);

    if want_questa {
        let Some(vsim) = resolve_questa_bin(questa_bin.as_deref()) else {
            eprintln!("forkline cert verify: Questa `vsim` not found (pass --questa-bin or set QUESTA_BIN)");
            let _ = std::fs::remove_dir_all(&tmp_root);
            return ExitCode::FAILURE;
        };
        let lic = license
            .clone()
            .or_else(|| std::env::var("LM_LICENSE_FILE").ok())
            .or_else(|| std::env::var("SALT_LICENSE_SERVER").ok());
        match run_questa_oracle(
            &vsim,
            lic.as_deref(),
            &dir,
            &tmp_root,
            &compile_units,
            &top_generics,
            &data_files,
            &plan,
            entries,
        ) {
            Ok((ver, rows, rep, mat, mis)) => {
                oracle_names.push(ver);
                verdict_rows.extend(rows);
                total_replayed += rep;
                total_matched += mat;
                total_mismatched += mis;
            }
            Err(e) => {
                eprintln!("forkline cert verify (questa): {e}");
                let _ = std::fs::remove_dir_all(&tmp_root);
                return ExitCode::FAILURE;
            }
        }
    }

    if want_nvc {
        let Some(nvc) = resolve_nvc_bin(nvc_bin.as_deref()) else {
            eprintln!("forkline cert verify: NVC `nvc` not found (pass --nvc-bin or set NVC_BIN)");
            let _ = std::fs::remove_dir_all(&tmp_root);
            return ExitCode::FAILURE;
        };
        let eff_jobs = if jobs > 0 {
            jobs
        } else {
            std::thread::available_parallelism()
                .map(|n| n.get().min(8))
                .unwrap_or(4)
        };
        match run_nvc_oracle(
            &nvc,
            &dir,
            &tmp_root,
            &compile_units,
            &top_generics,
            &data_files,
            &plan,
            entries,
            eff_jobs,
        ) {
            Ok((ver, rows, rep, mat, mis)) => {
                oracle_names.push(ver);
                verdict_rows.extend(rows);
                total_replayed += rep;
                total_matched += mat;
                total_mismatched += mis;
            }
            Err(e) => {
                eprintln!("forkline cert verify (nvc): {e}");
                let _ = std::fs::remove_dir_all(&tmp_root);
                return ExitCode::FAILURE;
            }
        }
    }

    let _ = std::fs::remove_dir_all(&tmp_root);
    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let status = if total_replayed > 0 && total_mismatched == 0 {
        "verified"
    } else {
        "mismatch_detected"
    };
    let oracle_label = oracle_names.join(" + ");
    let cp95 = clopper_pearson_lower(total_replayed, total_matched, 0.95) * 100.0;
    let cp99 = clopper_pearson_lower(total_replayed, total_matched, 0.99) * 100.0;

    // Write oracle_verdicts.json
    let verdicts_doc = Json::obj(vec![
        ("status", Json::from(status)),
        ("oracle", Json::from(oracle_label.as_str())),
        ("replayed", Json::UInt(total_replayed)),
        ("matched", Json::UInt(total_matched)),
        ("mismatched", Json::UInt(total_mismatched)),
        ("confidence_95_lower_pct", Json::Float(cp95)),
        ("confidence_99_lower_pct", Json::Float(cp99)),
        ("wall_ms", Json::Float(wall_ms)),
        ("verdicts", Json::Array(verdict_rows)),
    ]);
    let verdicts_path = dir.join("oracle_verdicts.json");
    if let Err(e) = std::fs::write(&verdicts_path, verdicts_doc.to_string_pretty()) {
        eprintln!("forkline cert verify: failed to write oracle_verdicts.json: {e}");
        return ExitCode::FAILURE;
    }
    let verdicts_sha256 = sha256_file(&verdicts_path).unwrap_or_default();

    // Atomically refresh checklist.json, dossier.html, manifest.json, and manifest.sha256!
    let oracle_summary = Json::obj(vec![
        ("status", Json::from(status)),
        ("oracle", Json::from(oracle_label.as_str())),
        ("replayed", Json::UInt(total_replayed)),
        ("matched", Json::UInt(total_matched)),
        ("mismatched", Json::UInt(total_mismatched)),
        ("confidence_95_lower_pct", Json::Float(cp95)),
        ("confidence_99_lower_pct", Json::Float(cp99)),
        ("wall_ms", Json::Float(wall_ms)),
        ("verdicts_sha256", Json::from(verdicts_sha256)),
    ]);
    if let Err(e) = refresh_bundle_reports_after_verify(&dir, &oracle_summary) {
        eprintln!("forkline cert verify: failed to refresh bundle reports: {e}");
        return ExitCode::FAILURE;
    }

    if json_mode {
        println!("{}", oracle_summary.to_string_compact());
    } else {
        println!(
            "forkline cert verify [{}]: oracle=`{}` | replayed={}, matched={}, mismatched={} ({:.1} ms)",
            status.to_ascii_uppercase(),
            oracle_label,
            total_replayed,
            total_matched,
            total_mismatched,
            wall_ms
        );
    }

    if status == "verified" {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn expected_observable(expected_class: &str) -> &'static str {
    match expected_class {
        "detected" => "detected",
        "residual" | "undetected" => "residual",
        _ => "silent",
    }
}

fn classify_oracle_output(
    combined_out: &str,
    golden_out_lines: &[String],
    detect_substr: &str,
    out_substr: &str,
) -> &'static str {
    if combined_out.contains("(vsim-4008)") {
        return "force_error";
    }
    if !detect_substr.is_empty() && combined_out.contains(detect_substr) {
        return "detected";
    }
    let filtered = extract_oracle_report_lines(combined_out, out_substr);
    if filtered != golden_out_lines {
        return "residual";
    }
    "silent"
}

fn extract_oracle_report_lines(combined_out: &str, out_substr: &str) -> Vec<String> {
    if !out_substr.is_empty() {
        return combined_out
            .lines()
            .filter(|l| l.contains(out_substr))
            .map(normalize_oracle_line)
            .collect();
    }
    // Empty out_substr fallback: extract & normalize VHDL report/assertion lines from
    // Questa (`# ** Note: ...`, `# ** Error: ...`) and NVC (`** Note: 25ns+0: (report note): ...`).
    let mut out = Vec::new();
    for raw in combined_out.lines() {
        let stripped = raw.trim().trim_start_matches('#').trim();
        let rest = stripped
            .strip_prefix("** Note:")
            .map(|r| ("NOTE", r))
            .or_else(|| stripped.strip_prefix("** Warning:").map(|r| ("WARN", r)))
            .or_else(|| stripped.strip_prefix("** Error:").map(|r| ("ERR", r)))
            .or_else(|| stripped.strip_prefix("** Failure:").map(|r| ("FAIL", r)));
        if let Some((sev, payload)) = rest {
            let p = payload.trim();
            // Strip NVC's `<time>+<delta>: (report|assertion ...): ` prefix so payloads match cleanly.
            let body = if let Some(idx) = p.find("): ") {
                p[idx + 3..].trim()
            } else {
                p
            };
            // Ignore simulator boilerplate like Questa's `** Note: (vsim-...)`
            if body.starts_with("(vsim-") || body.starts_with("(vcom-") {
                continue;
            }
            out.push(format!("{sev}:{body}"));
        }
    }
    out
}

fn normalize_oracle_line(line: &str) -> String {
    line.trim().trim_start_matches('#').trim().to_owned()
}

fn clean_abs_path(p: &Path) -> PathBuf {
    let abs = std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let s = abs.display().to_string();
    if let Some(stripped) = s.strip_prefix(r"\\?\") {
        PathBuf::from(stripped)
    } else {
        abs
    }
}

fn stage_data_files(dst_dir: &Path, data_files: &[(String, PathBuf)]) -> Result<(), String> {
    for (rel, src) in data_files {
        let target = dst_dir.join(rel);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        std::fs::copy(src, &target).map_err(|e| {
            format!(
                "failed to stage data_file `{}` -> `{}`: {e}",
                src.display(),
                target.display()
            )
        })?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn run_questa_oracle(
    vsim: &Path,
    license: Option<&str>,
    bundle_dir: &Path,
    tmp_root: &Path,
    compile_units: &[(String, PathBuf)],
    top_generics: &[(String, String)],
    data_files: &[(String, PathBuf)],
    plan: &SafetyPlan,
    entries: &[Json],
) -> Result<(String, Vec<Json>, u64, u64, u64), String> {
    let qbin = vsim
        .parent()
        .ok_or_else(|| "cannot determine Questa bin directory".to_owned())?;
    let vlib = qbin.join(if cfg!(windows) { "vlib.exe" } else { "vlib" });
    let vcom = qbin.join(if cfg!(windows) { "vcom.exe" } else { "vcom" });
    let work = tmp_root.join("questa_work");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    stage_data_files(&work, data_files)?;

    let mk_cmd = |bin: &Path| {
        let mut c = Command::new(bin);
        c.current_dir(&work);
        if let Some(lic) = license {
            c.env("LM_LICENSE_FILE", lic);
            c.env("SALT_LICENSE_SERVER", lic);
        }
        c
    };

    let ver_out = mk_cmd(vsim).arg("-version").output().ok();
    let ver_str = ver_out
        .map(|o| {
            String::from_utf8_lossy(&o.stdout)
                .lines()
                .next()
                .unwrap_or("questa")
                .trim()
                .to_owned()
        })
        .unwrap_or_else(|| "questa".to_owned());

    // Create every referenced library (`work` plus any custom `--lib` libraries).
    let mut created_libs: BTreeSet<String> = BTreeSet::new();
    created_libs.insert("work".to_owned());
    for (lib, _) in compile_units {
        created_libs.insert(lib.clone());
    }
    for lib in &created_libs {
        let out_vlib = mk_cmd(&vlib).arg(lib).output().map_err(|e| e.to_string())?;
        if !out_vlib.status.success() {
            return Err(format!(
                "vlib {lib} failed: {}",
                String::from_utf8_lossy(&out_vlib.stderr)
            ));
        }
    }

    // Compile units in topological dependency order (grouped by consecutive library).
    let mut idx = 0;
    while idx < compile_units.len() {
        let cur_lib = &compile_units[idx].0;
        let mut vcom_cmd = mk_cmd(&vcom);
        vcom_cmd.args(["-2008", "-quiet", "-work", cur_lib]);
        while idx < compile_units.len() && compile_units[idx].0 == *cur_lib {
            let abs = clean_abs_path(&compile_units[idx].1);
            vcom_cmd.arg(abs.display().to_string().replace('\\', "/"));
            idx += 1;
        }
        let out_vcom = vcom_cmd.output().map_err(|e| e.to_string())?;
        if !out_vcom.status.success() {
            return Err(format!(
                "vcom -work {cur_lib} failed: {}{}",
                String::from_utf8_lossy(&out_vcom.stdout),
                String::from_utf8_lossy(&out_vcom.stderr)
            ));
        }
    }

    // Prefer executing the bundle's own standalone `replays/run_all_questa.do` directly
    // (proving zero-Forkline assessor reproducibility!), falling back to dynamic assembly for v1 bundles.
    let mut queued: Vec<(&str, &str, &str, &str, &str)> = Vec::new();
    for entry in entries {
        let Some(fid) = entry.get("fault_id").and_then(Json::as_str) else {
            continue;
        };
        let Some(qrel) = entry.get("questa_do").and_then(Json::as_str) else {
            continue;
        };
        let expected_cls = entry
            .get("expected_class")
            .and_then(Json::as_str)
            .unwrap_or("masked");
        let eff_det = entry
            .get("effective_detect_substr")
            .and_then(Json::as_str)
            .unwrap_or(plan.detect_substr.as_str());
        let eff_out = entry
            .get("effective_out_substr")
            .and_then(Json::as_str)
            .unwrap_or(plan.out_substr.as_str());
        queued.push((fid, qrel, expected_cls, eff_det, eff_out));
    }

    let standalone_run_all = bundle_dir.join("replays").join("run_all_questa.do");
    let use_standalone = standalone_run_all.is_file()
        && std::fs::read_to_string(&standalone_run_all)
            .ok()
            .is_some_and(|s| s.contains("===FL_FAULT_BEGIN GOLDEN==="));

    let batch_path = if use_standalone {
        standalone_run_all
    } else {
        let mut batch_tcl = String::with_capacity(queued.len() * 256 + 512);
        batch_tcl.push_str("onerror { resume }\n");
        batch_tcl.push_str("puts \"===FL_FAULT_BEGIN GOLDEN===\"\n");
        batch_tcl.push_str(&format!("run {} ns\n", plan.stop_ns));
        batch_tcl.push_str("puts \"===FL_FAULT_END GOLDEN===\"\n");
        for &(fid, qrel, _, _, _) in &queued {
            let do_src = std::fs::read_to_string(bundle_dir.join(qrel))
                .map_err(|e| format!("failed to read `{qrel}`: {e}"))?;
            batch_tcl.push_str("restart -f\n");
            batch_tcl.push_str(&format!("puts \"===FL_FAULT_BEGIN {fid}===\"\n"));
            for line in do_src.lines() {
                let trimmed = line.trim();
                if trimmed.is_empty()
                    || trimmed.starts_with('#')
                    || trimmed.starts_with("onerror")
                    || trimmed.starts_with("quit")
                {
                    continue;
                }
                batch_tcl.push_str(line);
                batch_tcl.push('\n');
            }
            batch_tcl.push_str(&format!("puts \"===FL_FAULT_END {fid}===\"\n"));
        }
        batch_tcl.push_str("quit -f\n");
        let p = work.join("batch_verify.do");
        std::fs::write(&p, &batch_tcl).map_err(|e| e.to_string())?;
        p
    };
    let batch_str = clean_abs_path(&batch_path)
        .display()
        .to_string()
        .replace('\\', "/");

    let mut vsim_cmd = mk_cmd(vsim);
    vsim_cmd.args(["-batch", "-quiet", "-voptargs=+acc"]);
    for (gname, gval) in top_generics {
        vsim_cmd.arg(format!("-g{gname}={gval}"));
    }
    vsim_cmd.args(["-do", &format!("do {{{batch_str}}}"), &format!("work.{}", plan.top)]);
    let out_b = vsim_cmd.output().map_err(|e| e.to_string())?;
    let comb_all = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out_b.stdout),
        String::from_utf8_lossy(&out_b.stderr)
    );

    // Split batch stdout into per-fault segments delimited by ===FL_FAULT_BEGIN/END===
    let mut segments: std::collections::HashMap<String, String> = std::collections::HashMap::new();
    let mut cur_id: Option<String> = None;
    let mut cur_buf = String::new();
    for line in comb_all.lines() {
        let clean = line.trim_start_matches('#').trim();
        if let Some(rest) = clean.strip_prefix("===FL_FAULT_BEGIN ")
            && let Some(id) = rest.strip_suffix("===")
        {
            cur_id = Some(id.trim().to_owned());
            cur_buf.clear();
            continue;
        }
        if let Some(rest) = clean.strip_prefix("===FL_FAULT_END ")
            && rest.ends_with("===")
        {
            if let Some(id) = cur_id.take() {
                segments.insert(id, std::mem::take(&mut cur_buf));
            }
            continue;
        }
        if cur_id.is_some() {
            cur_buf.push_str(line);
            cur_buf.push('\n');
        }
    }

    let golden_seg = segments.get("GOLDEN").map(String::as_str).unwrap_or("");
    let mut golden_cache: BTreeMap<String, Vec<String>> = BTreeMap::new();

    let mut rows = Vec::new();
    let mut replayed = 0u64;
    let mut matched = 0u64;
    let mut mismatched = 0u64;

    for (fid, qrel, expected_cls, eff_det, eff_out) in queued {
        let exp_obs = expected_observable(expected_cls);
        let seg = segments.get(fid).map(String::as_str).unwrap_or("");
        let golden_out_lines = golden_cache
            .entry(eff_out.to_owned())
            .or_insert_with(|| extract_oracle_report_lines(golden_seg, eff_out));
        let actual_obs = classify_oracle_output(seg, golden_out_lines, eff_det, eff_out);
        let ok = actual_obs == exp_obs;
        replayed += 1;
        if ok {
            matched += 1;
        } else {
            mismatched += 1;
        }
        rows.push(Json::obj(vec![
            ("fault_id", Json::from(fid)),
            ("oracle", Json::from("questa")),
            ("replay_file", Json::from(qrel)),
            ("expected_class", Json::from(expected_cls)),
            ("expected_observable", Json::from(exp_obs)),
            ("oracle_observable", Json::from(actual_obs)),
            ("matched", Json::from(ok)),
            ("exit_code", Json::from(out_b.status.code().unwrap_or(-1) as i64)),
        ]));
    }

    Ok((ver_str, rows, replayed, matched, mismatched))
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> Result<(), String> {
    std::fs::create_dir_all(dst).map_err(|e| e.to_string())?;
    let rd = std::fs::read_dir(src).map_err(|e| e.to_string())?;
    for entry in rd.flatten() {
        let p = entry.path();
        let target = dst.join(entry.file_name());
        if p.is_dir() {
            copy_dir_recursive(&p, &target)?;
        } else {
            std::fs::copy(&p, &target).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn run_nvc_oracle(
    nvc: &Path,
    bundle_dir: &Path,
    tmp_root: &Path,
    compile_units: &[(String, PathBuf)],
    top_generics: &[(String, String)],
    data_files: &[(String, PathBuf)],
    plan: &SafetyPlan,
    entries: &[Json],
    jobs: usize,
) -> Result<(String, Vec<Json>, u64, u64, u64), String> {
    let work = tmp_root.join("nvc_work");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    stage_data_files(&work, data_files)?;

    let ver_out = Command::new(nvc).arg("--version").output().ok();
    let ver_str = ver_out
        .map(|o| {
            String::from_utf8_lossy(&o.stdout)
                .lines()
                .next()
                .unwrap_or("nvc")
                .trim()
                .to_owned()
        })
        .unwrap_or_else(|| "nvc".to_owned());

    // 1. Analyze RTL/TB sources in topological order, honoring per-unit libraries.
    let mut idx = 0;
    while idx < compile_units.len() {
        let cur_lib = &compile_units[idx].0;
        let mut a_cmd = Command::new(nvc);
        a_cmd
            .current_dir(&work)
            .args([
                "--std=2008",
                "-L",
                ".",
                &format!("--work={cur_lib}"),
                "-a",
                "--relaxed",
            ]);
        while idx < compile_units.len() && compile_units[idx].0 == *cur_lib {
            a_cmd.arg(clean_abs_path(&compile_units[idx].1));
            idx += 1;
        }
        let out_a = a_cmd.output().map_err(|e| e.to_string())?;
        if !out_a.status.success() {
            return Err(format!(
                "nvc --work={cur_lib} -a failed: {}",
                String::from_utf8_lossy(&out_a.stderr)
            ));
        }
    }

    // 2. Golden run on NVC (with optional top generics)
    let mut ge_cmd = Command::new(nvc);
    ge_cmd.current_dir(&work).args(["--std=2008", "-L", ".", "-e"]);
    for (gname, gval) in top_generics {
        ge_cmd.arg(format!("-g{gname}={gval}"));
    }
    ge_cmd.arg(&plan.top);
    let out_ge = ge_cmd.output().map_err(|e| e.to_string())?;
    if !out_ge.status.success() {
        return Err(format!(
            "nvc -e golden failed: {}",
            String::from_utf8_lossy(&out_ge.stderr)
        ));
    }
    let stop_arg = format!("--stop-time={}ns", plan.stop_ns);
    let out_gr = Command::new(nvc)
        .current_dir(&work)
        .args(["--std=2008", "-L", ".", "-r", &plan.top, &stop_arg])
        .output()
        .map_err(|e| e.to_string())?;
    let g_comb = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out_gr.stdout),
        String::from_utf8_lossy(&out_gr.stderr)
    );

    // 3. Collect all VHDL-2008 replay wrappers and pre-cache golden lines per distinct `out_substr`.
    struct NvcTask<'a> {
        orig_idx: usize,
        fid: &'a str,
        vrel: &'a str,
        expected_cls: &'a str,
        eff_det: &'a str,
        eff_out: &'a str,
        ent_name: String,
        tb_path: PathBuf,
    }
    let mut tasks: Vec<NvcTask<'_>> = Vec::new();
    let mut golden_by_out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for entry in entries {
        let Some(fid) = entry.get("fault_id").and_then(Json::as_str) else {
            continue;
        };
        let Some(vrel) = entry.get("vhdl2008_tb").and_then(Json::as_str) else {
            continue;
        };
        let expected_cls = entry
            .get("expected_class")
            .and_then(Json::as_str)
            .unwrap_or("masked");
        let eff_det = entry
            .get("effective_detect_substr")
            .and_then(Json::as_str)
            .unwrap_or(plan.detect_substr.as_str());
        let eff_out = entry
            .get("effective_out_substr")
            .and_then(Json::as_str)
            .unwrap_or(plan.out_substr.as_str());
        golden_by_out
            .entry(eff_out.to_owned())
            .or_insert_with(|| extract_oracle_report_lines(&g_comb, eff_out));
        let orig_idx = tasks.len();
        tasks.push(NvcTask {
            orig_idx,
            fid,
            vrel,
            expected_cls,
            eff_det,
            eff_out,
            ent_name: format!("fl_replay_{}", fid.to_ascii_lowercase()),
            tb_path: clean_abs_path(&bundle_dir.join(vrel)),
        });
    }

    if tasks.is_empty() {
        return Ok((ver_str, Vec::new(), 0, 0, 0));
    }

    // 4. Batched `nvc -a` for all wrappers in ONE single process call (huge speedup!).
    //    Falls back to per-file analyze ONLY if the batch call fails.
    let mut results: Vec<Option<(Json, bool)>> = (0..tasks.len()).map(|_| None).collect();
    let mut runnable: Vec<&NvcTask<'_>> = Vec::with_capacity(tasks.len());

    let mut batch_a = Command::new(nvc);
    batch_a.current_dir(&work).args(["--std=2008", "-L", ".", "-a"]);
    for t in &tasks {
        batch_a.arg(&t.tb_path);
    }
    let batch_a_ok = batch_a.output().is_ok_and(|o| o.status.success());
    if batch_a_ok {
        runnable.extend(tasks.iter());
    } else {
        for t in &tasks {
            let out_ta = Command::new(nvc)
                .current_dir(&work)
                .args(["--std=2008", "-L", ".", "-a"])
                .arg(&t.tb_path)
                .output()
                .map_err(|e| e.to_string())?;
            if out_ta.status.success() {
                runnable.push(t);
            } else {
                let exp_obs = expected_observable(t.expected_cls);
                results[t.orig_idx] = Some((
                    Json::obj(vec![
                        ("fault_id", Json::from(t.fid)),
                        ("oracle", Json::from("nvc")),
                        ("replay_file", Json::from(t.vrel)),
                        ("expected_class", Json::from(t.expected_cls)),
                        ("expected_observable", Json::from(exp_obs)),
                        ("oracle_observable", Json::from("analyze_error")),
                        ("matched", Json::from(false)),
                        ("error", Json::from(String::from_utf8_lossy(&out_ta.stderr).trim())),
                    ]),
                    false,
                ));
            }
        }
    }

    // 5. Parallel combined `nvc -e <ent> -r --stop-time=...` across worker threads,
    //    each operating on its own copied `work/` dir while sharing `-L ..` read-only libraries.
    type NvcBatchResult = Vec<(usize, Json, bool)>;
    let n_workers = jobs.max(1).min(runnable.len().max(1));
    let src_work_lib = work.join("work");
    let mut worker_outputs: Vec<NvcBatchResult> = Vec::with_capacity(n_workers);

    if n_workers == 1 {
        let mut local = Vec::with_capacity(runnable.len());
        for t in &runnable {
            let (row, ok) = run_one_nvc_task(
                nvc,
                &work,
                ".",
                &stop_arg,
                t.fid,
                t.vrel,
                t.expected_cls,
                t.eff_det,
                t.eff_out,
                &t.ent_name,
                golden_by_out.get(t.eff_out).map(Vec::as_slice).unwrap_or(&[]),
            )?;
            local.push((t.orig_idx, row, ok));
        }
        worker_outputs.push(local);
    } else {
        let chunk_sz = runnable.len().div_ceil(n_workers);
        let thread_res: Result<Vec<NvcBatchResult>, String> = std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(n_workers);
            for (wid, chunk) in runnable.chunks(chunk_sz).enumerate() {
                let wdir = work.join(format!("worker_{wid}"));
                let dst_work_lib = wdir.join("work");
                copy_dir_recursive(&src_work_lib, &dst_work_lib)?;
                stage_data_files(&wdir, data_files)?;
                let stop_ref = &stop_arg;
                let golden_ref = &golden_by_out;
                handles.push(s.spawn(move || -> Result<NvcBatchResult, String> {
                    let mut local = Vec::with_capacity(chunk.len());
                    for t in chunk {
                        let (row, ok) = run_one_nvc_task(
                            nvc,
                            &wdir,
                            "..",
                            stop_ref,
                            t.fid,
                            t.vrel,
                            t.expected_cls,
                            t.eff_det,
                            t.eff_out,
                            &t.ent_name,
                            golden_ref.get(t.eff_out).map(Vec::as_slice).unwrap_or(&[]),
                        )?;
                        local.push((t.orig_idx, row, ok));
                    }
                    Ok(local)
                }));
            }
            let mut all = Vec::with_capacity(handles.len());
            for h in handles {
                all.push(h.join().map_err(|_| "nvc worker panicked".to_owned())??);
            }
            Ok(all)
        });
        worker_outputs = thread_res?;
    }

    for batch in worker_outputs {
        for (orig_idx, row, ok) in batch {
            results[orig_idx] = Some((row, ok));
        }
    }

    let mut rows = Vec::with_capacity(results.len());
    let mut replayed = 0u64;
    let mut matched = 0u64;
    let mut mismatched = 0u64;
    for (row, ok) in results.into_iter().flatten() {
        replayed += 1;
        if ok {
            matched += 1;
        } else {
            mismatched += 1;
        }
        rows.push(row);
    }

    Ok((ver_str, rows, replayed, matched, mismatched))
}

#[allow(clippy::too_many_arguments)]
fn run_one_nvc_task(
    nvc: &Path,
    cwd: &Path,
    lib_search_dir: &str,
    stop_arg: &str,
    fid: &str,
    vrel: &str,
    expected_cls: &str,
    eff_det: &str,
    eff_out: &str,
    ent_name: &str,
    golden_out_lines: &[String],
) -> Result<(Json, bool), String> {
    let exp_obs = expected_observable(expected_cls);
    let out_er = Command::new(nvc)
        .current_dir(cwd)
        .args([
            "--std=2008",
            "-L",
            lib_search_dir,
            "-e",
            ent_name,
            "-r",
            stop_arg,
        ])
        .output()
        .map_err(|e| e.to_string())?;
    let comb = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out_er.stdout),
        String::from_utf8_lossy(&out_er.stderr)
    );
    // If combined `-e -r` failed before emitting any simulation output, check `-e` alone to report `elab_error`.
    if !out_er.status.success()
        && !comb.contains("ns+")
        && !comb.contains("ps+")
        && !comb.contains("ms+")
        && !comb.contains("fs+")
        && (eff_det.is_empty() || !comb.contains(eff_det))
    {
        let out_te = Command::new(nvc)
            .current_dir(cwd)
            .args(["--std=2008", "-L", lib_search_dir, "-e", ent_name])
            .output()
            .map_err(|e| e.to_string())?;
        if !out_te.status.success() {
            return Ok((
                Json::obj(vec![
                    ("fault_id", Json::from(fid)),
                    ("oracle", Json::from("nvc")),
                    ("replay_file", Json::from(vrel)),
                    ("expected_class", Json::from(expected_cls)),
                    ("expected_observable", Json::from(exp_obs)),
                    ("oracle_observable", Json::from("elab_error")),
                    ("matched", Json::from(false)),
                    ("error", Json::from(String::from_utf8_lossy(&out_te.stderr).trim())),
                ]),
                false,
            ));
        }
    }
    let actual_obs = classify_oracle_output(&comb, golden_out_lines, eff_det, eff_out);
    let ok = actual_obs == exp_obs;
    let row = Json::obj(vec![
        ("fault_id", Json::from(fid)),
        ("oracle", Json::from("nvc")),
        ("replay_file", Json::from(vrel)),
        ("expected_class", Json::from(expected_cls)),
        ("expected_observable", Json::from(exp_obs)),
        ("oracle_observable", Json::from(actual_obs)),
        ("matched", Json::from(ok)),
        ("exit_code", Json::from(out_er.status.code().unwrap_or(-1) as i64)),
    ]);
    Ok((row, ok))
}

fn format_generic_val(v: &ConstVal) -> String {
    match v {
        ConstVal::Int(n) => n.to_string(),
        ConstVal::Real(r) => r.to_string(),
        ConstVal::Bool(b) => if *b { "true" } else { "false" }.to_owned(),
        ConstVal::TimeFs(fs) => format!("{fs} fs"),
        ConstVal::Enum { idx, .. } => idx.to_string(),
        ConstVal::Str(s) => s.clone(),
        ConstVal::Bits(s) => format!("\"{s}\""),
        ConstVal::Logic(c) => format!("'{c}'"),
        ConstVal::FloatBits { bits, .. } => format!("\"{bits}\""),
        ConstVal::Record(_) => "<record>".to_owned(),
        ConstVal::Array { elems, .. } => format!("[{} elems]", elems.len()),
    }
}

fn collect_inst_entity_deps(
    stmts: &[ConcStmt],
    file_lib: Symbol,
    work_sym: Symbol,
    ent_owner: &BTreeMap<(Symbol, Symbol), usize>,
    cur_file: usize,
    deps: &mut BTreeSet<usize>,
) {
    for st in stmts {
        match st {
            ConcStmt::Inst { target, .. } => {
                if target.len() >= 2 {
                    let lib = if target[0] == work_sym {
                        file_lib
                    } else {
                        target[0]
                    };
                    if let Some(&dep) = ent_owner.get(&(lib, target[1]))
                        && dep != cur_file
                    {
                        deps.insert(dep);
                    }
                } else if target.len() == 1
                    && let Some(&dep) = ent_owner.get(&(file_lib, target[0]))
                    && dep != cur_file
                {
                    deps.insert(dep);
                }
            }
            ConcStmt::ForGenerate { body, .. } => {
                collect_inst_entity_deps(&body.stmts, file_lib, work_sym, ent_owner, cur_file, deps);
            }
            ConcStmt::IfGenerate {
                branches,
                else_branch,
                ..
            } => {
                for br in branches {
                    collect_inst_entity_deps(
                        &br.body.stmts,
                        file_lib,
                        work_sym,
                        ent_owner,
                        cur_file,
                        deps,
                    );
                }
                if let Some(eb) = else_branch {
                    collect_inst_entity_deps(&eb.stmts, file_lib, work_sym, ent_owner, cur_file, deps);
                }
            }
            ConcStmt::CaseGenerate { branches, .. } => {
                for br in branches {
                    collect_inst_entity_deps(
                        &br.body.stmts,
                        file_lib,
                        work_sym,
                        ent_owner,
                        cur_file,
                        deps,
                    );
                }
            }
            ConcStmt::Block { stmts, .. } => {
                collect_inst_entity_deps(stmts, file_lib, work_sym, ent_owner, cur_file, deps);
            }
            _ => {}
        }
    }
}

/// Topologically sort all analyzed VHDL files across libraries so Questa (`vcom`) and NVC (`nvc -a`)
/// always compile packages -> package bodies -> entities -> architectures/configurations in valid order.
fn compute_compile_units(ws: &SemaWorkspace, db: &SourceDb) -> Vec<CompileUnit> {
    let n = ws.files.len();
    if n == 0 {
        return Vec::new();
    }
    let work_sym = ws.work_lib;

    let mut pkg_owner: BTreeMap<(Symbol, Symbol), usize> = BTreeMap::new();
    let mut ent_owner: BTreeMap<(Symbol, Symbol), usize> = BTreeMap::new();
    let mut ctx_owner: BTreeMap<(Symbol, Symbol), usize> = BTreeMap::new();
    let mut meta: Vec<(u8, u8, String, String, String)> = Vec::with_capacity(n);

    for i in 0..n {
        let flib = ws.file_libs[i];
        let lib_str = ws.interner.resolve(flib).to_owned();
        let sf = db.get(ws.files[i].file);
        let (path_str, sha) = match sf {
            Some(f) => (
                f.path.display().to_string(),
                sha256_file(&f.path).unwrap_or_else(|_| sha256_hex(f.text.as_bytes())),
            ),
            None => (format!("file_{i}.vhd"), String::new()),
        };
        let mut tier = 3u8;
        for u in &ws.files[i].units {
            match &u.unit {
                UnitKind::Context(c) => {
                    ctx_owner.insert((flib, c.name), i);
                    tier = 0;
                }
                UnitKind::Package(p) => {
                    pkg_owner.insert((flib, p.name), i);
                    tier = 0;
                }
                UnitKind::PackageInst(pi) => {
                    pkg_owner.insert((flib, pi.name), i);
                    tier = tier.min(1);
                }
                UnitKind::PackageBody(_) => {
                    tier = tier.min(1);
                }
                UnitKind::Entity(e) => {
                    ent_owner.insert((flib, e.name), i);
                    tier = tier.min(2);
                }
                UnitKind::Arch(_) | UnitKind::Config(_) => {}
            }
        }
        let is_work = u8::from(flib == work_sym);
        meta.push((is_work, tier, path_str, lib_str, sha));
    }

    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut indeg: Vec<usize> = vec![0; n];

    for (i, deg) in indeg.iter_mut().enumerate() {
        let flib = ws.file_libs[i];
        let mut deps: BTreeSet<usize> = BTreeSet::new();
        for u in &ws.files[i].units {
            for use_item in &u.context.uses {
                if use_item.path.len() >= 2 {
                    let ul = if use_item.path[0] == work_sym {
                        flib
                    } else {
                        use_item.path[0]
                    };
                    if let Some(&dep) = pkg_owner.get(&(ul, use_item.path[1]))
                        && dep != i
                    {
                        deps.insert(dep);
                    }
                }
            }
            for cpath in &u.context.contexts {
                if cpath.len() >= 2 {
                    let cl = if cpath[0] == work_sym { flib } else { cpath[0] };
                    if let Some(&dep) = ctx_owner.get(&(cl, cpath[1]))
                        && dep != i
                    {
                        deps.insert(dep);
                    }
                }
            }
            match &u.unit {
                UnitKind::PackageBody(pb) => {
                    if let Some(&dep) = pkg_owner.get(&(flib, pb.name))
                        && dep != i
                    {
                        deps.insert(dep);
                    }
                }
                UnitKind::PackageInst(pi) => {
                    if pi.uninst_pkg.len() >= 2 {
                        let pl = if pi.uninst_pkg[0] == work_sym {
                            flib
                        } else {
                            pi.uninst_pkg[0]
                        };
                        if let Some(&dep) = pkg_owner.get(&(pl, pi.uninst_pkg[1]))
                            && dep != i
                        {
                            deps.insert(dep);
                        }
                    } else if pi.uninst_pkg.len() == 1
                        && let Some(&dep) = pkg_owner.get(&(flib, pi.uninst_pkg[0]))
                        && dep != i
                    {
                        deps.insert(dep);
                    }
                }
                UnitKind::Arch(a) => {
                    if let Some(&ent_sym) = a.entity.last()
                        && let Some(&dep) = ent_owner.get(&(flib, ent_sym))
                        && dep != i
                    {
                        deps.insert(dep);
                    }
                    collect_inst_entity_deps(&a.stmts, flib, work_sym, &ent_owner, i, &mut deps);
                }
                UnitKind::Config(c) => {
                    if let Some(&ent_sym) = c.entity.last()
                        && let Some(&dep) = ent_owner.get(&(flib, ent_sym))
                        && dep != i
                    {
                        deps.insert(dep);
                    }
                }
                _ => {}
            }
        }
        for dep in deps {
            adj[dep].push(i);
            *deg += 1;
        }
    }

    // Kahn's topological sort with deterministic priority tie-break (non-work first, pkg->ent->arch, path).
    let mut ready: BTreeSet<(u8, u8, String, usize)> = BTreeSet::new();
    for i in 0..n {
        if indeg[i] == 0 {
            ready.insert((meta[i].0, meta[i].1, meta[i].2.clone(), i));
        }
    }
    let mut order: Vec<usize> = Vec::with_capacity(n);
    let mut placed = vec![false; n];
    while let Some(item) = ready.pop_first() {
        let u = item.3;
        placed[u] = true;
        order.push(u);
        for &v in &adj[u] {
            indeg[v] = indeg[v].saturating_sub(1);
            if indeg[v] == 0 {
                ready.insert((meta[v].0, meta[v].1, meta[v].2.clone(), v));
            }
        }
    }
    // Append any remaining cycle nodes deterministically.
    let mut rem: Vec<usize> = (0..n).filter(|&i| !placed[i]).collect();
    rem.sort_by(|&a, &b| {
        meta[a]
            .0
            .cmp(&meta[b].0)
            .then_with(|| meta[a].1.cmp(&meta[b].1))
            .then_with(|| meta[a].2.cmp(&meta[b].2))
    });
    order.extend(rem);

    order
        .into_iter()
        .map(|i| CompileUnit {
            library: meta[i].3.clone(),
            path: meta[i].2.clone(),
            sha256: meta[i].4.clone(),
        })
        .collect()
}

fn resolve_questa_bin(explicit: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = explicit {
        return p.is_file().then(|| p.to_path_buf());
    }
    if let Ok(env_p) = std::env::var("QUESTA_BIN") {
        let p = PathBuf::from(env_p);
        if p.is_file() {
            return Some(p);
        }
    }
    for cand in ["vsim", "vsim.exe"] {
        if Command::new(cand)
            .arg("-version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return Some(PathBuf::from(cand));
        }
    }
    None
}

fn resolve_nvc_bin(explicit: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = explicit {
        return p.is_file().then(|| p.to_path_buf());
    }
    if let Ok(env_p) = std::env::var("NVC_BIN") {
        let p = PathBuf::from(env_p);
        if p.is_file() {
            return Some(p);
        }
    }
    for cand in ["nvc", "nvc.exe"] {
        if Command::new(cand)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return Some(PathBuf::from(cand));
        }
    }
    None
}
