//! IEEE 1076 §11.5: selected signal assignment keeps its delay, waveform and
//! delay mechanism (tc1776), and a constant-selector equivalent process does not
//! wake on its own target.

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
fn selected_assign_after_delay_and_constant_selector() {
    assert_ok(r#"
entity t is end entity;
architecture a of t is
  subtype s4 is string(1 to 4);
  constant str : string(1 to 30) := "1234567890abcdefghijlkmnopqrst";
  signal s : bit;
  signal n : natural := 0;
begin
  with s4'(str(1 to 4)) select s <= '1' after 10 ns when "1234", '0' after 10 ns when others;
  process (s) begin n <= n + 1; end process;
  process begin
    wait for 5 ns;
    assert s = '0' report "s changed before 10 ns" severity error;
    wait for 10 ns;
    assert s = '1' report "s not 1 at 15 ns" severity error;
    wait for 100 ns;
    assert n = 2 report "process(s) woke " & integer'image(n) & " times" severity error;
    report "DONE_OK";
    wait;
  end process;
end architecture;
"#);
}

#[test]
fn selected_assign_multi_element_transport() {
    assert_ok(r#"
entity t is end entity;
architecture a of t is
  signal sel : bit := '0';
  signal s : integer := 0;
begin
  with sel select s <= transport 1 after 1 ns, 2 after 3 ns when '0', 9 when others;
  process begin
    wait for 2 ns;
    assert s = 1 report "s /= 1 at 2 ns" severity error;
    wait for 2 ns;
    assert s = 2 report "s /= 2 at 4 ns" severity error;
    report "DONE_OK";
    wait;
  end process;
end architecture;
"#);
}

/// tc3066 shape: a multi-element waveform on an element target (`v(i) <= '0', '1'
/// after i * 10 ns`) schedules every element, also inside generate/block.
#[test]
fn element_target_multi_element_waveform() {
    assert_ok(r#"
entity t is end entity;
architecture a of t is
  signal v, x : bit_vector(1 to 2);
begin
  fg : for i in v'range generate
    b : block begin v(i) <= '0', '1' after i * 10 ns; end block;
  end generate;
  x(1) <= '0', '1' after 10 ns, '0' after 30 ns;
  process begin
    wait for 15 ns;
    assert v = "10" and x(1) = '1' report "at 15 ns" severity error;
    wait for 10 ns;
    assert v = "11" report "at 25 ns" severity error;
    wait for 10 ns;
    assert x(1) = '0' report "x(1) third element" severity error;
    report "DONE_OK";
    wait;
  end process;
end architecture;
"#);
}
