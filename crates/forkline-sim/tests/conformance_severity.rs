//! Conformance fix 1: the bytecode VM must honour `assert ... severity` and `report` severity
//! exactly like the interpreter (NOTE/WARNING are not errors and never stop the simulation;
//! the default assert severity is ERROR; FAILURE stops with exit code 1).

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

const SRC: &str = r#"
entity sev_tb is end entity;
architecture sim of sev_tb is
  signal s : integer := 0;
begin
  p : process
    variable v : integer := 0;
  begin
    v := v + 1;
    assert v = 2 report "note-assert" severity NOTE;
    assert v = 2 report "warn-assert" severity WARNING;
    assert v = 2 report "default-assert";
    assert v = 2 report "error-assert" severity ERROR;
    report "plain-report";
    report "warn-report" severity warning;
    s <= v;
    wait for 1 ns;
    assert v = 2 report "fail-assert" severity FAILURE;
    report "unreachable" severity NOTE;
    wait;
  end process;
end architecture;
"#;

fn build(src: &str, top: &str) -> forkline_elab::ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file("sev.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab")
}

fn run(eval_only: bool) -> (usize, i32, bool, Vec<String>, usize) {
    let design = build(SRC, "sev_tb");
    let mut sim = if eval_only {
        Simulator::new_eval_only(&design)
    } else {
        Simulator::new(&design)
    };
    sim.set_quiet(true);
    let vm = sim.plan.bytecode.compiled_count;
    sim.run_until(10_000_000);
    (
        sim.state.errors,
        sim.state.exit_code,
        sim.state.stopped,
        sim.state.output_lines.clone(),
        vm,
    )
}

#[test]
fn vm_assert_and_report_severity_match_interpreter() {
    let (e_err, e_exit, e_stop, e_out, _) = run(true);
    let (v_err, v_exit, v_stop, v_out, vm) = run(false);
    assert!(vm >= 1, "process should compile on the VM");
    assert_eq!(v_out, e_out, "VM vs eval output");
    assert_eq!((v_err, v_exit, v_stop), (e_err, e_exit, e_stop));
    assert!(v_out.iter().any(|l| l.starts_with("** Note: note-assert")));
    assert!(v_out.iter().any(|l| l.starts_with("** Warning: warn-assert")));
    assert!(v_out.iter().any(|l| l.starts_with("** Error: default-assert")));
    assert!(v_out.iter().any(|l| l.starts_with("** Failure: fail-assert")));
    assert!(!v_out.iter().any(|l| l.contains("unreachable")));
    assert_eq!(v_err, 3, "default + error + failure asserts are the only errors");
    assert_eq!(v_exit, 1);
}

#[test]
fn vm_note_assert_alone_does_not_stop_or_count() {
    let src = r#"
entity n_tb is end entity;
architecture sim of n_tb is begin
  p : process begin
    assert false report "TEST PASSED" severity NOTE;
    assert false report "careful" severity WARNING;
    wait;
  end process;
end architecture;
"#;
    let design = build(src, "n_tb");
    let mut sim = Simulator::new(&design);
    sim.set_quiet(true);
    sim.run_until(1_000_000);
    assert_eq!(sim.state.errors, 0);
    assert_eq!(sim.state.exit_code, 0);
    assert!(!sim.state.stopped);
}
