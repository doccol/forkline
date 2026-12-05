use std::io::Write;
use std::process::Stdio;

#[test]
fn mcp_cli_initialize_stdio() {
    let tmp = std::env::temp_dir().join(format!("forkline-mcp-cli-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let mut child = cached_cmd(env!("CARGO_BIN_EXE_forkline"))
        .args(["mcp", "--root", tmp.to_str().unwrap(), "--max-sessions", "2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn forkline mcp");
    {
        let mut sin = child.stdin.take().unwrap();
        writeln!(sin, "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"protocolVersion\":\"2025-11-25\"}}}}").unwrap();
        // close stdin to let serve_stdio hit EOF after the response is written
    }
    let out = child.wait_with_output().expect("wait");
    assert!(out.status.success(), "status {:?} stderr {}", out.status, String::from_utf8_lossy(&out.stderr));
    let line = String::from_utf8_lossy(&out.stdout);
    let first = line.lines().next().unwrap_or("");
    assert!(first.contains("protocolVersion") && first.contains("forkline"), "stdout was {first:?}");
    let _ = std::fs::remove_dir_all(&tmp);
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