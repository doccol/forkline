//! IEEE 1076 §16.2.3 `S'TRANSACTION`: an implicit BIT signal that toggles in every
//! simulation cycle in which `S` is active, including transactions that do not change
//! the value. Initial value '1' (as GHDL and NVC). Each case runs on VM and eval-only.

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, top: &str, stop_fs: u64) -> Vec<String> {
    let mut db = SourceDb::new();
    let fid = db.add_file("tr.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab");
    let mut outs = Vec::new();
    for eval_only in [false, true] {
        let mut sim = if eval_only {
            Simulator::new_eval_only(&design)
        } else {
            Simulator::new(&design)
        };
        sim.run_until(stop_fs);
        assert_eq!(sim.state.errors, 0, "eval_only={eval_only}: {:?}", sim.state.output_lines);
        let lines: Vec<String> = sim
            .state
            .output_lines
            .iter()
            .filter(|l| l.contains("tr at"))
            .map(|l| l.split(" (@").next().unwrap_or(l).to_owned())
            .collect();
        outs.push(lines);
    }
    assert_eq!(outs[0], outs[1], "VM vs eval-only");
    outs.pop().unwrap()
}

fn notes(v: &[&str]) -> Vec<String> {
    v.iter().map(|s| format!("** Note: {s}")).collect()
}

/// Same-value assignments, `after`, and `s <= s` are all transactions (GHDL reference).
#[test]
fn same_value_after_and_self_assignment_toggle() {
    let src = r#"
entity t3 is end entity;
architecture a of t3 is
  signal s : bit := '0';
begin
  process begin wait for 10 ns; s <= '0'; wait for 10 ns; s <= '0' after 3 ns; wait for 10 ns; s <= s; wait; end process;
  process (s'transaction) begin report "s tr at " & time'image(now); end process;
end architecture;
"#;
    let got = run(src, "t3", 100_000_000);
    assert_eq!(
        got,
        notes(&["s tr at 0 fs", "s tr at 10000000 fs", "s tr at 23000000 fs", "s tr at 30000000 fs"])
    );
}

/// Concurrent conditional assignments that keep the value still make the target active.
#[test]
fn concurrent_conditional_same_value_toggles() {
    let src = r#"
entity t2 is end entity;
architecture a of t2 is
  signal s, go, h : bit := '0';
begin
  process begin wait for 10 ns; go <= '1'; wait for 10 ns; go <= '0'; wait; end process;
  s <= '0' when go = '1' else '0';
  h <= '0' when go = '1' else not h after 30 ns;
  process (s'transaction) begin report "s tr at " & time'image(now); end process;
  process (h'transaction) begin report "h tr at " & time'image(now); end process;
end architecture;
"#;
    let got = run(src, "t2", 80_000_000);
    let mut s: Vec<_> = got.iter().filter(|l| l.contains("s tr")).cloned().collect();
    let mut h: Vec<_> = got.iter().filter(|l| l.contains("h tr")).cloned().collect();
    s.dedup();
    h.dedup();
    assert_eq!(s, notes(&["s tr at 0 fs", "s tr at 10000000 fs", "s tr at 20000000 fs"]));
    assert_eq!(h, notes(&["h tr at 0 fs", "h tr at 10000000 fs", "h tr at 50000000 fs", "h tr at 80000000 fs"]));
}

/// The value toggles once per active cycle, starting at '1'; `wait on` works too.
#[test]
fn value_and_wait_on_transaction() {
    let src = r#"
entity t5 is end entity;
architecture a of t5 is
  signal s, u : bit := '0';
begin
  process begin
    report "tr at init s=" & bit'image(s'transaction) & " u=" & bit'image(u'transaction);
    wait for 0 ns;
    report "tr at d1 s=" & bit'image(s'transaction);
    s <= '0'; wait for 0 ns;
    report "tr at d2 s=" & bit'image(s'transaction);
    s <= '1' after 5 ns;
    wait on s'transaction;
    report "tr at woke " & time'image(now) & " s=" & bit'image(s'transaction);
    wait;
  end process;
end architecture;
"#;
    let got = run(src, "t5", 100_000_000);
    assert_eq!(
        got,
        notes(&["tr at init s='1' u='1'", "tr at d1 s='1'", "tr at d2 s='0'", "tr at woke 5000000 fs s='1'"])
    );
}

/// Element prefixes: only the assigned elements are active (nvc implicit7 shape).
#[test]
fn element_transaction_counts() {
    let src = r#"
entity t7 is end entity;
architecture a of t7 is
  signal x : bit_vector(1 to 3);
  type nv is array (natural range <>) of natural;
  signal count : nv(x'range);
begin
  g: for i in x'range generate
    p: process is begin wait on x(i)'transaction; count(i) <= count(i) + 1; end process;
  end generate;
  check: process is begin
    wait for 1 ns; assert count = (0, 0, 0) report "c0";
    x <= "100" after 1 ns; wait for 2 ns; assert count = (1, 1, 1) report "c1";
    x <= "100" after 1 ns; wait for 2 ns; assert count = (2, 2, 2) report "c2";
    x(3) <= '1' after 1 ns; wait for 2 ns; assert count = (2, 2, 3) report "c3";
    report "tr at done";
    wait;
  end process;
end architecture;
"#;
    assert_eq!(run(src, "t7", 100_000_000), notes(&["tr at done"]));
}

/// A whole-signal write (VM packed path) and an element write (byte path) to the same
/// signal in one cycle: every element is active, so every element `'TRANSACTION` toggles.
#[test]
fn whole_plus_element_write_same_cycle_marks_all_elements() {
    let src = r#"
entity tm is end entity;
architecture a of tm is
  signal x : bit_vector(1 to 3);
  type nv is array (natural range <>) of natural;
  signal count : nv(x'range);
begin
  g: for i in x'range generate
    p: process is begin wait on x(i)'transaction; count(i) <= count(i) + 1; end process;
  end generate;
  w: process is begin
    wait for 1 ns;
    x <= "000"; x(3) <= '1';
    wait for 1 ns; assert count = (1, 1, 1) report "both";
    x(2) <= '1';
    wait for 1 ns; assert count = (1, 2, 1) report "elem";
    x <= "011";
    wait for 1 ns; assert count = (2, 3, 2) report "whole";
    report "tr at done";
    wait;
  end process;
end architecture;
"#;
    assert_eq!(run(src, "tm", 100_000_000), notes(&["tr at done"]));
}

/// A concurrent assignment reading `x'TRANSACTION` is sensitive to it (GHDL reference).
#[test]
fn concurrent_assignment_reads_transaction() {
    let src = r#"
entity tc is end entity;
architecture a of tc is
  signal x, y : bit := '0';
begin
  y <= x'transaction;
  process (y) begin report "tr at " & time'image(now) & " y=" & bit'image(y); end process;
  process begin wait for 5 ns; x <= '0'; wait for 5 ns; x <= '1'; wait for 5 ns; x <= '1'; wait; end process;
end architecture;
"#;
    assert_eq!(
        run(src, "tc", 100_000_000),
        notes(&[
            "tr at 0 fs y='0'",
            "tr at 0 fs y='1'",
            "tr at 5000000 fs y='0'",
            "tr at 10000000 fs y='1'",
            "tr at 15000000 fs y='0'",
        ])
    );
}

fn elab_error(src: &str, top: &str) -> String {
    let mut db = SourceDb::new();
    let fid = db.add_file("tr.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    match elaborate(&mut ws, &db, top, &ElabOptions::new()) {
        Ok(_) => panic!("expected an elaboration error"),
        Err(d) => format!("{:?}", d.items()),
    }
}

/// Unsupported prefixes are rejected at elaboration, not simulated with a wrong answer.
#[test]
fn unsupported_transaction_prefixes_are_rejected() {
    let loop_idx = r#"
entity tl is end entity;
architecture a of tl is
  signal x : bit_vector(1 to 3);
begin
  process begin
    for i in 1 to 3 loop wait on x(i)'transaction; end loop;
    wait;
  end process;
  x <= "000" after 1 ns;
end architecture;
"#;
    assert!(elab_error(loop_idx, "tl").contains("E_TRANSACTION_UNSUPPORTED"));
    let all = r#"
entity ta is end entity;
architecture a of ta is
  signal x, y : bit;
begin
  process (all) begin y <= x'transaction; end process;
end architecture;
"#;
    assert!(elab_error(all, "ta").contains("E_TRANSACTION_UNSUPPORTED"));
}
