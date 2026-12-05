//! Remaining NVC driver-suite cases (driver15, driver17, …), VM and eval-only.

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(top: &str, src: &str, eval_only: bool) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("c.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab");
    let mut sim = if eval_only {
        Simulator::new_eval_only(&design)
    } else {
        Simulator::new(&design)
    };
    sim.run_until(100_000_000_000);
    (sim.state.errors, sim.state.output_lines.clone())
}

fn check(top: &str, src: &str, want: &[&str]) {
    let (e_vm, vm) = run(top, src, false);
    let (e_ev, ev) = run(top, src, true);
    assert_eq!(vm, ev, "VM vs eval-only output differs");
    assert_eq!((e_vm, e_ev), (0, 0), "{vm:?}");
    for w in want {
        assert!(vm.iter().any(|l| l.contains(w)), "missing `{w}` in {vm:?}");
    }
}

/// NVC driver15: the resolver's first report is during initialization (`(init):`),
/// later reports are at 0 ns and 1 ns without that prefix.
#[test]
fn resolved_bit_reports_init_prefix_once() {
    check(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  function resolved (x : bit_vector) return bit is
    variable r : bit := '0';
  begin
    for i in x'range loop
      r := r or x(i);
    end loop;
    report "result is " & bit'image(r);
    return r;
  end function;
  subtype rbit is resolved bit;
  signal s : rbit;
begin
  p1: s <= '0';
  p2: process is
  begin
    wait for 1 ns;
    s <= '1';
    wait;
  end process;
end architecture;
"#,
        &["(init): result is '0'", "result is '1'"],
    );
    let (_, vm) = run(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  function resolved (x : bit_vector) return bit is
    variable r : bit := '0';
  begin
    for i in x'range loop
      r := r or x(i);
    end loop;
    report "result is " & bit'image(r);
    return r;
  end function;
  subtype rbit is resolved bit;
  signal s : rbit;
begin
  p1: s <= '0';
  p2: process is
  begin
    wait for 1 ns;
    s <= '1';
    wait;
  end process;
end architecture;
"#,
        false,
    );
    let init_notes: Vec<_> = vm
        .iter()
        .filter(|l| l.contains("result is"))
        .cloned()
        .collect();
    assert_eq!(init_notes.len(), 3, "{vm:?}");
    assert!(init_notes[0].contains("(init): result is '0'"), "{init_notes:?}");
    assert!(init_notes[1].contains("result is '0'") && !init_notes[1].contains("(init):"), "{init_notes:?}");
    assert!(init_notes[2].contains("result is '1'") && !init_notes[2].contains("(init):"), "{init_notes:?}");
}

/// NVC driver17 / tc3066: a multi-element waveform on an element or slice
/// target schedules every element (`s(4) <= '0' after 0 ns, '1' after 2 ns`).
#[test]
fn element_target_multi_element_waveform() {
    check(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  signal s : bit_vector(1 to 8);
begin
  p1: process is
  begin
    s <= X"00";
    for i in 1 to 8 loop
      s(i) <= '1';
    end loop;
    wait for 1 ns;
    assert s = X"ff";
    s(4) <= '0' after 0 ns, '1' after 2 ns;
    s(1 to 3) <= "111";
    wait for 1 ns;
    assert s = "11101111";
    s(5 to 8) <= X"f";
    wait for 1 ns;
    assert s = X"ff";
    report "DONE_OK";
    wait;
  end process;
end architecture;
"#,
        &["DONE_OK"],
    );
}

/// Same scheduling inside a generate/block, plus a three-element waveform.
#[test]
fn element_target_multi_element_waveform_in_generate() {
    check(
        "t",
        r#"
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
"#,
        &["DONE_OK"],
    );
}

/// NVC driver24: a `bus` signal's resolver is called with an empty array when
/// every driver is disconnected by a null transaction, and it can be
/// reconnected afterwards. Delayed nulls work too.
#[test]
fn guarded_bus_null_transaction_calls_resolver() {
    check(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  type word_array is array (natural range <>) of bit_vector(31 downto 0);
  function resolve (x : word_array) return bit_vector is
  begin
    if x'length = 0 then
      return X"ffffffff";
    end if;
    return x(x'left);
  end function;
  subtype word is resolve bit_vector(31 downto 0);
  signal s : word bus;
begin
  p1: process is
  begin
    s <= X"12121212";
    wait for 1 ns;
    assert s = X"12121212";
    s <= null;
    wait for 1 ns;
    assert s = X"ffffffff";
    s <= X"34343434";
    wait for 1 ns;
    assert s = X"34343434";
    s <= null after 1 ns;
    s <= null after 2 ns;
    wait for 3 ns;
    assert s = X"ffffffff";
    report "DONE_OK";
    wait;
  end process;
end architecture;
"#,
        &["DONE_OK"],
    );
}

/// NVC guard3: a `std_logic bus` with every driver disconnected by `<= null`
/// (immediate or delayed) has resolved value `'Z'`, not the last driven value.
#[test]
fn std_logic_bus_null_resolves_to_z() {
    check(
        "t",
        r#"
library ieee;
use ieee.std_logic_1164.all;
entity t is end entity;
architecture a of t is
  signal s : std_logic bus := 'H';
begin
  p1: process is
  begin
    assert s = 'H';
    s <= '0';
    wait for 1 ns;
    assert s = '0';
    s <= null after 5 ns;
    wait for 1 ns;
    assert s = '0';
    wait for 5 ns;
    assert s = 'Z';
    s <= '1' after 1 ns;
    wait for 0 ns;
    assert s = 'Z';
    wait for 1 ns;
    assert s = '1';
    report "GUARD3_OK";
    wait;
  end process;
end architecture;
"#,
        &["GUARD3_OK"],
    );
}

/// NVC guard2: a user-resolved `bus`/`register` driver is connected from the
/// start with its default (§14.7.3.2). `'driving` is true then, and false only
/// after an explicit null. A disconnected `bus` calls the resolver with a null
/// array; a `register` keeps its last value.
#[test]
fn resolved_integer_bus_register_driving_and_null() {
    check(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  type int_vec is array (natural range <>) of integer;
  function resolved (x : int_vec) return integer is
  begin
    return x'length;
  end function;
  subtype rint is resolved integer;
  signal vbus : rint bus;
  signal vreg : rint register;
begin
  check: process is
  begin
    assert vbus = 1;
    assert vbus'driving;
    vbus <= 100;
    wait for 1 ns;
    assert vbus = 1;
    vbus <= null;
    wait for 1 ns;
    assert vbus = 0;
    assert not vbus'driving;

    assert vreg = 1;
    assert vreg'driving;
    vreg <= 123;
    wait for 1 ns;
    assert vreg = 1;
    vreg <= null;
    wait for 1 ns;
    assert vreg = 1;
    assert not vreg'driving;
    report "GUARD2_OK";
    wait;
  end process;
end architecture;
"#,
        &["GUARD2_OK"],
    );
}
