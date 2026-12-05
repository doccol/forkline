use std::path::PathBuf;

use forkline_base::Json;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_forkline")
}

/// True when an executable named `name` exists in one of the `path_list` directories.
fn solver_in_dirs(name: &str, path_list: &std::ffi::OsStr) -> bool {
    std::env::split_paths(path_list).any(|d| {
        let p = d.join(name);
        p.is_file() || p.with_extension("exe").is_file()
    })
}

/// z3 is reachable the same way forkline looks for it: `FORKLINE_SOLVER_DIR`, then `PATH`.
fn z3_available() -> bool {
    let dir = std::env::var_os("FORKLINE_SOLVER_DIR").unwrap_or_default();
    let path = std::env::var_os("PATH").unwrap_or_default();
    solver_in_dirs("z3", &dir) || solver_in_dirs("z3", &path)
}

#[test]
fn z3_probe_skips_when_absent_and_finds_fake_solver() {
    let tmp = std::env::temp_dir().join(format!("forkline_z3_probe_{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    assert!(!solver_in_dirs("z3", std::ffi::OsStr::new("")));
    assert!(!solver_in_dirs("z3", tmp.as_os_str()));
    std::fs::write(tmp.join("z3"), b"#!/bin/sh\n").unwrap();
    assert!(solver_in_dirs("z3", tmp.as_os_str()));
}

#[test]
fn corpus_parallel_test_suite_passes_all_clean_room_benches() {
    let corpus_dir = repo_root().join("corpus");
    // Numbered `corpus/NN_*` directories, not a hard-coded count: wave6 still has
    // 10 benches, this tree also has `11_soundness_regressions`.
    let expected = std::fs::read_dir(&corpus_dir)
        .expect("corpus dir")
        .filter_map(|e| e.ok())
        .filter(|e| {
            e.path().is_dir()
                && e.file_name()
                    .to_str()
                    .is_some_and(|n| n.chars().next().is_some_and(|c| c.is_ascii_digit()))
        })
        .count() as u64;
    assert!(expected > 0, "expected at least one corpus/NN_* bench directory");
    let out = cached_cmd(bin_path())
        .args(["test", "-j", "4", "--stop", "1ms", "--json"])
        .arg(&corpus_dir)
        .output()
        .expect("run forkline test corpus");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "forkline test corpus failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    let j = Json::parse(&stdout).expect("valid JSON from forkline test");
    assert_eq!(j.get("ok").and_then(Json::as_bool), Some(true), "{stdout}");
    assert_eq!(
        j.get("total").and_then(Json::as_u64),
        Some(expected),
        "expected all {expected} discovered clean-room corpus testbenches: {stdout}"
    );
    assert_eq!(
        j.get("passed").and_then(Json::as_u64),
        Some(expected),
        "all {expected} discovered corpus testbenches must pass: {stdout}"
    );
}

#[test]
fn corpus_fault_diff_formal_close_and_fst_end_to_end() {
    let corpus = repo_root().join("corpus");
    let tmp = std::env::temp_dir().join(format!("forkline_corpus_e2e_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    // 1. Deterministic CoW fault campaign on block 05 (parity pipeline)
    let fi_dir = corpus.join("05_parity_pipe_fi");
    let fault_out = cached_cmd(bin_path())
        .args([
            "fault",
            "--top",
            "tb_cr05_parity_pipe_fi",
            "--scope",
            ".tb_cr05_parity_pipe_fi.u_dut",
            "--include",
            "r_",
            "--at",
            "37ns",
            "--stop",
            "120ns",
            "--detect",
            "FAULT_DETECTED",
            "--out",
            "OUT_MISMATCH",
            "--json",
        ])
        .arg(&fi_dir)
        .output()
        .expect("run forkline fault");
    assert!(
        fault_out.status.success(),
        "fault failed: {}",
        String::from_utf8_lossy(&fault_out.stderr)
    );
    let fj = Json::parse(&String::from_utf8_lossy(&fault_out.stdout)).expect("fault json");
    let total_faults = fj.get("total_faults").and_then(Json::as_u64).unwrap_or(0);
    let detected = fj.get("detected").and_then(Json::as_u64).unwrap_or(0);
    assert!(total_faults >= 16, "expected >=16 fault sites, got {total_faults}");
    assert!(detected >= 8, "parity checker must detect stage1 faults, got {detected}");

    // 2. Causal diff on block 05 pinpoints exact injected register
    let diff_out = cached_cmd(bin_path())
        .args([
            "diff",
            "--top",
            "tb_cr05_parity_pipe_fi",
            "--inject",
            ".tb_cr05_parity_pipe_fi.u_dut.r_stage1",
            "--bit",
            "0",
            "--at",
            "37ns",
            "--stop",
            "120ns",
            "--json",
        ])
        .arg(&fi_dir)
        .output()
        .expect("run forkline diff");
    assert!(diff_out.status.success());
    let dj = Json::parse(&String::from_utf8_lossy(&diff_out.stdout)).expect("diff json");
    assert_eq!(dj.get("ok").and_then(Json::as_bool), Some(true));
    assert_eq!(
        dj.get("root").and_then(|r| r.get("path")).and_then(Json::as_str),
        Some(".tb_cr05_parity_pipe_fi.u_dut.r_stage1")
    );
    assert_eq!(
        dj.get("root").and_then(|r| r.get("kind")).and_then(Json::as_str),
        Some("deposit")
    );

    // 3. Coverage + `forkline close` on block 07 (formal coverage holes)
    let cov_path = tmp.join("cr07.fcov.json");
    let hole_dir = corpus.join("07_formal_cov_hole");
    let sim_cov = cached_cmd(bin_path())
        .args(["sim", "--top", "tb_cr07_formal_cov_hole", "--stop", "200ns", "--cov"])
        .arg(&cov_path)
        .arg(&hole_dir)
        .output()
        .expect("sim with cov");
    assert!(
        sim_cov.status.success(),
        "sim --cov failed: {}",
        String::from_utf8_lossy(&sim_cov.stderr)
    );
    assert!(cov_path.exists());

    let close_out = cached_cmd(bin_path())
        .args(["close", "--cov"])
        .arg(&cov_path)
        .args(["--top", "cr07_formal_lock", "--cycles", "6", "--json"])
        .arg(&hole_dir)
        .output()
        .expect("forkline close");
    assert!(
        close_out.status.success(),
        "close failed: {}",
        String::from_utf8_lossy(&close_out.stderr)
    );
    let cj = Json::parse(&String::from_utf8_lossy(&close_out.stdout)).expect("close json");
    assert!(
        cj.get("holes_found").and_then(Json::as_u64).unwrap_or(0) >= 2,
        "expected uncovered FSM holes (ST_STEP2/ST_UNLOCKED/ST_DEAD): {}",
        String::from_utf8_lossy(&close_out.stdout)
    );

    // 4. Native FST waveform export on block 03 (UART)
    let fst_path = tmp.join("cr03.fst");
    let uart_dir = corpus.join("03_uart_tx_rx");
    let sim_fst = cached_cmd(bin_path())
        .args(["sim", "--top", "tb_cr03_uart_tx_rx", "--stop", "600ns", "--wave"])
        .arg(&fst_path)
        .arg(&uart_dir)
        .output()
        .expect("sim --wave fst");
    assert!(sim_fst.status.success());
    let fst_bytes = std::fs::read(&fst_path).expect("read cr03.fst");
    assert!(fst_bytes.len() > 340 && fst_bytes[0] == 0);

    // 5. Formal PSL SMT-LIB2 lowering on block 06 (arbiter)
    let psl_dir = corpus.join("06_psl_arbiter");
    let smt_path = tmp.join("cr06.smt2");
    let formal_out = cached_cmd(bin_path())
        .args(["formal", "--top", "cr06_psl_arbiter", "--cycles", "5", "--psl", "-o"])
        .arg(&smt_path)
        .arg(&psl_dir)
        .output()
        .expect("forkline formal");
    assert!(formal_out.status.success());
    let smt_txt = std::fs::read_to_string(&smt_path).expect("read cr06.smt2");
    assert!(smt_txt.contains("(set-logic QF_BV)"));
    assert!(smt_txt.contains("(check-sat)"));

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn tvr_v2_qualification_bundle_verifies_all_six_gates_and_hashes() {
    let corpus = repo_root().join("corpus");
    let tmp = std::env::temp_dir().join(format!("forkline_tvr_v2_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let out_json = tmp.join("tvr.json");
    let out_html = tmp.join("tvr.html");

    let out = cached_cmd(bin_path())
        .args(["tvr", "--corpus"])
        .arg(&corpus)
        .args(["--out"])
        .arg(&out_json)
        .args(["--html"])
        .arg(&out_html)
        .arg("--json")
        .output()
        .expect("run forkline tvr");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "forkline tvr v3 failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    let j = Json::parse(&stdout).expect("valid TVR v3 JSON");
    assert_eq!(j.get("schema").and_then(Json::as_str), Some("forkline-tvr-v3"));
    assert_eq!(j.get("gates_total").and_then(Json::as_u64), Some(9));
    let gp = j.get("gates_passed").and_then(Json::as_u64).unwrap_or(0);
    let gs = j.get("gates_skipped").and_then(Json::as_u64).unwrap_or(99);
    assert_eq!(gp + gs, 9, "expected gates_passed + gates_skipped == 9: {stdout}");
    assert!(gp >= 8, "expected >=8 passed gates: {stdout}");
    assert_eq!(j.get("ok").and_then(Json::as_bool), Some(true), "{stdout}");
    assert_eq!(j.get("external_crates").and_then(Json::as_u64), Some(0));
    assert!(
        j.get("verify_vm_checks").and_then(Json::as_u64).unwrap_or(0) > 0,
        "expected >0 dual-verified VM activations in TVR v3"
    );
    let bin_sha = j
        .get("binary_sha256")
        .and_then(Json::as_str)
        .unwrap_or("");
    assert_eq!(bin_sha.len(), 64, "expected 64-hex binary SHA-256, got {bin_sha}");
    assert_eq!(
        j.get("reproducibility")
            .and_then(|r| r.get("ok"))
            .and_then(Json::as_bool),
        Some(true)
    );
    assert_eq!(
        j.get("coverage_parity")
            .and_then(|r| r.get("ok"))
            .and_then(Json::as_bool),
        Some(true)
    );
    assert_eq!(
        j.get("fault_determinism")
            .and_then(|r| r.get("coi_sound"))
            .and_then(Json::as_bool),
        Some(true)
    );
    assert_eq!(
        j.get("formal_verification")
            .and_then(|r| r.get("strict_deterministic"))
            .and_then(Json::as_bool),
        Some(true)
    );
    assert_eq!(
        j.get("negative_and_bounds_gate")
            .and_then(|r| r.get("ok"))
            .and_then(Json::as_bool),
        Some(true)
    );
    assert_eq!(
        j.get("formal_witness_replay")
            .and_then(|r| r.get("ok"))
            .and_then(Json::as_bool),
        Some(true)
    );
    assert_eq!(
        j.get("vm_fast_path_gate")
            .and_then(|r| r.get("ok"))
            .and_then(Json::as_bool),
        Some(true)
    );
    assert!(j.get("operational_envelope").is_some());
    assert!(out_json.exists() && out_html.exists());
    let html = std::fs::read_to_string(&out_html).unwrap();
    assert!(html.contains("Tool Verification Report v3"));
    assert!(html.contains(bin_sha));
    assert!(html.contains("Tool Operational Envelope"));

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_tvr_skip_require_solvers_solve_validation_and_femtosecond_stop() {
    let corpus = repo_root().join("corpus");
    let uart_corpus = corpus.join("03_uart_tx_rx");
    let tmp = std::env::temp_dir().join(format!("forkline_tvr_skip_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    // Verify honest 8/9 skip reporting and `--require-solvers` failure when no SMT solver is on PATH
    let empty_app = tmp.join("empty_localappdata");
    std::fs::create_dir_all(&empty_app).unwrap();
    let skip_html_path = tmp.join("tvr_skip.html");
    let skip_out = cached_cmd(bin_path())
        .env("PATH", "")
        .env("FORKLINE_SOLVER_DIR", "")
        .env("LOCALAPPDATA", &empty_app)
        .args(["tvr", "--corpus"])
        .arg(&uart_corpus)
        .args(["--html"])
        .arg(&skip_html_path)
        .output()
        .expect("run forkline tvr without solvers");
    assert!(skip_out.status.success());
    let skip_txt = String::from_utf8_lossy(&skip_out.stdout);
    assert!(
        skip_txt.contains("8/9 gates PASS (1 SKIP: no SMT solver on PATH)"),
        "expected honest 8/9 skip banner, got: {skip_txt}"
    );
    assert!(
        skip_txt.contains("witness_replay=SKIP (lowering_only)"),
        "expected witness_replay=SKIP (lowering_only), got: {skip_txt}"
    );
    let skip_html = std::fs::read_to_string(&skip_html_path).unwrap();
    assert!(skip_html.contains("8/9 gates PASS (1 SKIP: no SMT solver on PATH)"));
    assert!(skip_html.contains("<td class=\"skip\">SKIP</td>"));

    let req_fail = cached_cmd(bin_path())
        .env("PATH", "")
        .env("FORKLINE_SOLVER_DIR", "")
        .env("LOCALAPPDATA", &empty_app)
        .args(["tvr", "--corpus"])
        .arg(&uart_corpus)
        .args(["--require-solvers", "--json"])
        .output()
        .expect("run forkline tvr --require-solvers without solvers");
    assert!(
        !req_fail.status.success(),
        "--require-solvers must fail when no solver is available"
    );
    let rj = Json::parse(&String::from_utf8_lossy(&req_fail.stdout)).expect("tvr fail json");
    assert_eq!(rj.get("ok").and_then(Json::as_bool), Some(false));
    assert_eq!(rj.get("gates_passed").and_then(Json::as_u64), Some(8));
    assert_eq!(rj.get("gates_skipped").and_then(Json::as_u64), Some(0));
    assert_eq!(
        rj.get("formal_witness_replay")
            .and_then(|w| w.get("skipped"))
            .and_then(Json::as_bool),
        Some(false)
    );
    assert_eq!(
        rj.get("formal_witness_replay")
            .and_then(|w| w.get("ok"))
            .and_then(Json::as_bool),
        Some(false)
    );
    assert!(
        matches!(
            rj.get("formal_witness_replay")
                .and_then(|w| w.get("dual_solver_agreement")),
            Some(Json::Null)
        ),
        "dual_solver_agreement must be null when skipped"
    );

    // Also verify `--solve` unknown solver rejection and sub-nanosecond `--stop 500fs`
    let bad_solve = cached_cmd(bin_path())
        .args(["formal", "--top", "cr06_psl_arbiter", "--solve", "not_a_solver"])
        .arg(corpus.join("06_psl_arbiter"))
        .output()
        .expect("run formal with unknown solver");
    assert!(!bad_solve.status.success());

    // `--solve <dir>` launches a real SMT solver: skip that check cleanly when z3 is absent.
    if z3_available() {
        // And verify `--solve` followed by a directory path does NOT swallow `corpus/07_formal_cov_hole`
        let solve_dir_arg = cached_cmd(bin_path())
            .args([
                "formal",
                "--top",
                "cr07_formal_lock",
                "--cycles",
                "6",
                "--target",
                "r_state=ST_DEAD",
                "--solve",
            ])
            .arg(corpus.join("07_formal_cov_hole"))
            .arg("--json")
            .output()
            .expect("run formal --solve <dir>");
        assert!(
            solve_dir_arg.status.success(),
            "formal --solve <dir> failed: {}",
            String::from_utf8_lossy(&solve_dir_arg.stderr)
        );
    } else {
        eprintln!("SKIP: `formal --solve <dir>` check needs z3 on PATH or FORKLINE_SOLVER_DIR");
    }

    let fs_sim = cached_cmd(bin_path())
        .args(["sim", "--top", "tb_cr03_uart_tx_rx", "--stop", "500fs", "--json"])
        .arg(&uart_corpus)
        .output()
        .expect("run sim --stop 500fs");
    assert!(fs_sim.status.success());
    let fs_j = Json::parse(&String::from_utf8_lossy(&fs_sim.stdout)).expect("sim 500fs json");
    assert_eq!(
        fs_j.get("t_ns").and_then(Json::as_u64),
        Some(0),
        "--stop 500fs must stop at 500 fs (0 ns), NOT 500 s!"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cli_sim_vm_stats_reports_fast_path_json_and_text() {
    let corpus = repo_root().join("corpus").join("04_async_fifo_bram");
    let out = cached_cmd(env!("CARGO_BIN_EXE_forkline"))
        .args(["sim", "--top", "tb_cr04_async_fifo_bram", "--stop", "1ms", "--vm-stats", "--json"])
        .arg(&corpus)
        .output()
        .expect("run forkline sim --vm-stats --json");
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let j = Json::parse(stdout.trim()).expect("valid sim json");
    let vm = j.get("vm_stats").expect("vm_stats field");
    assert_eq!(vm.get("fallback_eval").and_then(Json::as_u64), Some(0));
    assert_eq!(vm.get("total_procs").and_then(Json::as_u64), Some(20));
    let pct = match vm.get("fast_path_pct") {
        Some(Json::Float(f)) => *f,
        Some(Json::UInt(u)) => *u as f64,
        Some(Json::Int(i)) => *i as f64,
        _ => 0.0,
    };
    assert!(pct >= 99.9, "expected 100% fast_path_pct on cr04, got {pct}");
}

#[test]
fn cli_cert_pack_and_check_end_to_end() {
    let fi_dir = repo_root().join("corpus").join("05_parity_pipe_fi");
    let plan = fi_dir.join("safety_plan.toml");
    let vhd = fi_dir.join("tb_cr05_parity_pipe_fi.vhd");
    let tmp = std::env::temp_dir().join(format!("forkline_cert_cli_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);

    let pack_out = cached_cmd(bin_path())
        .args(["cert", "pack", "--plan"])
        .arg(&plan)
        .args(["--out"])
        .arg(&tmp)
        .args(["--strict-traceability", "--json"])
        .arg(&vhd)
        .output()
        .expect("run forkline cert pack");
    assert!(
        pack_out.status.success(),
        "forkline cert pack failed: {}",
        String::from_utf8_lossy(&pack_out.stderr)
    );
    let pj = Json::parse(String::from_utf8_lossy(&pack_out.stdout).trim())
        .expect("valid cert pack json");
    assert_eq!(pj.get("ok").and_then(Json::as_bool), Some(true));
    assert_eq!(pj.get("unmapped_signals").and_then(Json::as_u64), Some(0));
    assert!(
        pj.get("replays_generated")
            .and_then(Json::as_u64)
            .unwrap_or(0)
            >= 30
    );
    assert!(tmp.join("manifest.json").is_file());
    assert!(tmp.join("manifest.sha256").is_file());
    assert!(tmp.join("faults.json").is_file());
    assert!(tmp.join("traceability.json").is_file());
    assert!(tmp.join("fmeda.csv").is_file());
    assert!(tmp.join("checklist.json").is_file());
    assert!(tmp.join("dossier.html").is_file());
    assert!(tmp.join("replays").join("replay_index.json").is_file());

    // Offline SHA-256 chain-of-custody + --check-sources check must PASS
    let chk_ok = cached_cmd(bin_path())
        .args(["cert", "check", "--check-sources", "--json"])
        .arg(&tmp)
        .output()
        .expect("run forkline cert check");
    assert!(chk_ok.status.success());
    let cj = Json::parse(String::from_utf8_lossy(&chk_ok.stdout).trim()).expect("valid check json");
    assert_eq!(cj.get("ok").and_then(Json::as_bool), Some(true));
    assert_eq!(cj.get("manifest_tampered").and_then(Json::as_bool), Some(false));

    // `--require-verified` must fail before oracle replay has run
    let req_ver = cached_cmd(bin_path())
        .args(["cert", "check", "--require-verified"])
        .arg(&tmp)
        .output()
        .expect("run forkline cert check --require-verified");
    assert!(!req_ver.status.success());

    // Untracked extra file inside bundle must fail offline check loudly
    let extra_p = tmp.join("rogue_extra.txt");
    std::fs::write(&extra_p, "unexpected").unwrap();
    let chk_extra = cached_cmd(bin_path())
        .args(["cert", "check", "--json"])
        .arg(&tmp)
        .output()
        .expect("run forkline cert check on extra file");
    assert!(!chk_extra.status.success());
    std::fs::remove_file(&extra_p).unwrap();

    // Tampering 1 byte in dossier.html must fail offline check loudly
    let html_p = tmp.join("dossier.html");
    let mut html = std::fs::read_to_string(&html_p).unwrap();
    html.push(' ');
    std::fs::write(&html_p, html).unwrap();
    let chk_bad = cached_cmd(bin_path())
        .args(["cert", "check", "--json"])
        .arg(&tmp)
        .output()
        .expect("run forkline cert check on tampered bundle");
    assert!(!chk_bad.status.success());

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn test_runner_reports_first_error_and_count() {
    let tmp = std::env::temp_dir().join(format!("forkline_first_err_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let tb = tmp.join("tb_multi_err.vhd");
    std::fs::write(
        &tb,
        r#"
entity tb_multi_err is end entity;
architecture sim of tb_multi_err is
begin
  process
  begin
    assert false report "ERR_FIRST" severity error;
    assert false report "ERR_SECOND" severity error;
    assert false report "ERR_THIRD" severity error;
    wait;
  end process;
end architecture;
"#,
    )
    .unwrap();

    let out = cached_cmd(bin_path())
        .args(["test", "--stop", "10ns"])
        .arg(&tb)
        .output()
        .expect("run forkline test on tb_multi_err");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let _ = std::fs::remove_dir_all(&tmp);

    assert!(!out.status.success(), "expected failure: {stdout}");
    assert!(
        stdout.contains("3 errors; first:") && stdout.contains("ERR_FIRST"),
        "expected first error + count in summary, got:\n{stdout}"
    );
    assert!(
        !stdout.contains("ERR_THIRD"),
        "summary should not print last error instead of first:\n{stdout}"
    );
}

/// Phase 0 (M27): route the on-disk `.forkline/cache` of every spawned CLI process into
/// cargo's per-target temp dir instead of the crate directory (cargo runs integration
/// tests with CWD = crate root, which previously littered `crates/forkline-cli/.forkline`).
fn cached_cmd<P: AsRef<std::ffi::OsStr>>(program: P) -> std::process::Command {
    let mut c = std::process::Command::new(program);
    c.env(
        "FORKLINE_CACHE_DIR",
        std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("forkline-cache"),
    );
    c
}