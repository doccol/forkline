//! IEEE 1076 §14.7.5.1: a `wait on S for T` timeout cancelled by the signal is not
//! a resumption time, so it must not create a simulation cycle (tc1213).

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, top: &str, stop_ns: u64) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("g.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab");
    let mut sim = Simulator::new(&design);
    sim.run_until(stop_ns * 1_000_000);
    (sim.state.errors, sim.state.output_lines.clone())
}

fn assert_ok(src: &str) {
    let (errors, out) = run(src, "t", 1000);
    assert_eq!(errors, 0, "{out:?}");
    assert!(out.iter().any(|l| l.contains("DONE_OK")), "{out:?}");
}

#[test]
fn cancelled_wait_timeout_does_not_advance_time() {
    let src = r#"
entity t is end entity;
architecture a of t is
  signal a : bit;
begin
  process begin
    a <= '1' after 1 ns;
    wait on a for 20 ns;
    assert now = 1 ns report "woke at wrong time" severity error;
    report "DONE_OK";
    wait;
  end process;
end architecture;
"#;
    let mut db = SourceDb::new();
    let fid = db.add_file("w.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, "t", &ElabOptions::new()).expect("elab");
    for eval_only in [false, true] {
        let mut sim = if eval_only { Simulator::new_eval_only(&design) } else { Simulator::new(&design) };
        sim.run_until(u64::MAX / 2);
        assert_eq!(sim.state.errors, 0, "{:?}", sim.state.output_lines);
        assert!(sim.state.output_lines.iter().any(|l| l.contains("DONE_OK")));
        assert_eq!(sim.state.now_fs, 1_000_000, "final time (eval_only={eval_only})");
    }
    let _ = assert_ok;
}

/// issue664 shape: a zero-delay inertial assignment deletes the pending toggle; its
/// tick must not advance time past 100 ns.
#[test]
fn deleted_transaction_tick_does_not_advance_time() {
    let src = r#"
entity t is end entity;
architecture a of t is
  signal clk, fin : bit := '0';
begin
  clk <= not clk after 2500 ps when fin /= '1' else '0';
  process begin wait for 100 ns; fin <= '1'; wait; end process;
end architecture;
"#;
    let mut db = SourceDb::new();
    let fid = db.add_file("w.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, "t", &ElabOptions::new()).expect("elab");
    for eval_only in [false, true] {
        let mut sim = if eval_only { Simulator::new_eval_only(&design) } else { Simulator::new(&design) };
        sim.run_until(u64::MAX / 2);
        assert_eq!(sim.state.errors, 0, "{:?}", sim.state.output_lines);
        assert_eq!(sim.state.now_fs, 100_000_000, "final time (eval_only={eval_only})");
    }
}
