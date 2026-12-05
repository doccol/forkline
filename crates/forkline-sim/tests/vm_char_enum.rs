//! Bytecode VM must not compile character literals as `std_ulogic` values when a
//! user character enum (e.g. `type lv is ('0','1','X')`) is in the design: its
//! signals decode as enum positions (tc1209: `RECSIG.R1 = 'X'` was false in the VM).

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, top: &str, stop_ns: u64) -> (usize, Vec<String>, forkline_sim::VmStats) {
    let mut db = SourceDb::new();
    let fid = db.add_file("ce.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab");
    let mut sim = Simulator::new(&design);
    let st = sim.plan.vm_stats();
    sim.run_until(stop_ns * 1_000_000);
    (sim.state.errors, sim.state.output_lines.clone(), st)
}

#[test]
fn user_char_enum_literals_compare_correctly() {
    let src = r#"
entity t is end;
architecture a of t is
  type lv is ('0','1','X');
  type rec is record f1 : lv; f2 : lv; end record;
  signal s : rec;
  signal b : lv;
begin
  process
    constant one : integer := 1;
  begin
    s.f1 <= 'X' after 1 ns;
    b <= 'X' after 1 ns;
    wait for 1 ns;
    assert b = 'X' report "b bad";
    assert s.f1 = 'X' report "f1 bad";
    assert s.f2 = '0' report "f2 bad";
    wait;
  end process;
end;
"#;
    let (errors, out, _) = run(src, "t", 10);
    assert_eq!(errors, 0, "{out:?}");
}

#[test]
fn wait_on_record_signal_wakes_and_stays_vm() {
    // Record signal in `wait on` compiles to WaitOnSigs and wakes on each field event.
    let src = r#"
entity t is end;
architecture a of t is
  type rec is record f1 : bit; f2 : integer; end record;
  signal s : rec;
begin
  process
    constant one : integer := 1;
  begin
    s.f1 <= '1' after 1 ns;
    s.f2 <= 7 after 2 ns;
    wait on s;
    assert now = 1 ns report "w1 time";
    wait on s;
    assert now = 2 ns report "w2 time";
    assert s.f2 = 7 report "f2";
    wait;
  end process;
end;
"#;
    let (errors, out, st) = run(src, "t", 10);
    assert_eq!(errors, 0, "{out:?}");
    assert_eq!(st.fallback_eval, 0, "reasons={:?}", st.fallback_reasons);
}

fn run_both(src: &str, top: &str, stop_ns: u64) -> (Vec<String>, forkline_sim::VmStats) {
    let mut db = SourceDb::new();
    let fid = db.add_file("ce.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab");
    let mut vm = Simulator::new(&design);
    let st = vm.plan.vm_stats();
    vm.run_until(stop_ns * 1_000_000);
    let mut ev = Simulator::new_eval_only(&design);
    ev.run_until(stop_ns * 1_000_000);
    assert_eq!(vm.state.errors, 0, "{:?}", vm.state.output_lines);
    assert_eq!(vm.state.output_lines, ev.state.output_lines, "VM vs eval-only");
    (vm.state.output_lines.clone(), st)
}

/// Step 3: character literals are encoded by the type they are compared with or
/// assigned to, so a design with a user character enum stays in the VM: 'X' of `lv`
/// is `Enum(2)`, while '1' compared with a std_ulogic signal is still logic '1'.
#[test]
fn char_literals_are_type_directed_in_the_vm() {
    let src = r#"
library ieee; use ieee.std_logic_1164.all;
entity t is end;
architecture a of t is
  type lv is ('0','1','X');
  type rec is record f1 : lv; f2 : lv; end record;
  signal s : rec;
  signal b : lv;
  signal l : std_ulogic := '0';
begin
  process
    constant one : integer := 1;
  begin
    s.f1 <= 'X' after 1 ns;
    b <= 'X' after 1 ns;
    l <= '1' after 1 ns;
    wait for 1 ns;
    if b = 'X' and s.f1 = 'X' and s.f2 = '0' and l = '1' and b /= '1' and l /= 'X' then
      report "typed ok";
    else
      report "typed BAD";
    end if;
    b <= '1';
    wait for 1 ns;
    if b = '1' and '1' = b then report "lv one ok"; else report "lv one BAD"; end if;
    wait;
  end process;
end;
"#;
    let (out, st) = run_both(src, "t", 10);
    assert!(out.iter().any(|l| l.contains("typed ok")), "{out:?}");
    assert!(out.iter().any(|l| l.contains("lv one ok")), "{out:?}");
    assert!(!out.iter().any(|l| l.contains("BAD")), "{out:?}");
    assert_eq!(st.fallback_eval, 0, "reasons={:?}", st.fallback_reasons);
}

/// A user character enum that shares no characters with std_ulogic no longer
/// disables std_ulogic literals in the VM.
#[test]
fn disjoint_user_char_enum_keeps_logic_literals_in_vm() {
    let src = r#"
library ieee; use ieee.std_logic_1164.all;
entity t2 is end;
architecture a of t2 is
  type ab is ('a','b');
  signal e : ab;
  signal l : std_ulogic := '0';
begin
  process
    constant one : integer := 1;
  begin
    l <= 'Z' after 1 ns;
    wait for 1 ns;
    if l = 'Z' then report "z ok"; else report "z BAD"; end if;
    wait;
  end process;
  e <= 'b' after 2 ns;
end;
"#;
    let (out, st) = run_both(src, "t2", 10);
    assert!(out.iter().any(|l| l.contains("z ok")), "{out:?}");
    assert_eq!(st.fallback_eval, 0, "reasons={:?}", st.fallback_reasons);
}
