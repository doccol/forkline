//! IEEE 1076 §6.4.2.3 / §10.5.2.2 / §11.6: guarded signal assignment, null transactions
//! (driver disconnect) and user resolution functions for bus / register signals.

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

const RES: &str = r#"
  function rf (s : bit_vector) return bit is
  begin
    for i in s'range loop
      if s(i) = '1' then return '1'; end if;
    end loop;
    return '0';
  end function;
"#;

#[test]
fn guarded_bus_disconnects_to_resolution_of_no_drivers() {
    // tc1747 / tc3153 style: GUARD false disconnects the driver; a bus with no
    // drivers takes rf("") = '0'.
    let src = format!(r#"
entity t is end;
architecture a of t is
{RES}
  signal b : rf bit bus;
  signal g : boolean := false;
begin
  blk : block (g)
  begin
    b <= guarded '1';
  end block;
  process
  begin
    g <= true;
    wait on b;
    assert b = '1' report "connected value";
    g <= false;
    wait on b;
    assert b = '0' report "disconnected bus value";
    report "DONE_OK";
    wait;
  end process;
end;
"#);
    assert_ok(&src);
}

#[test]
fn null_transaction_after_delay_disconnects_bus_driver() {
    // tc1328 style: `x <= null after 5 ns` turns the driver off at +5 ns.
    let src = format!(r#"
entity t is end;
architecture a of t is
{RES}
  signal x : rf bit bus;
begin
  process
  begin
    x <= '1';
    wait for 1 ns;
    assert x = '1' report "driven";
    x <= null after 5 ns;
    wait for 4 ns;
    assert x = '1' report "still connected before 5 ns";
    wait for 2 ns;
    assert x = '0' report "disconnected after 5 ns";
    report "DONE_OK";
    wait;
  end process;
end;
"#);
    assert_ok(&src);
}

#[test]
fn register_keeps_last_value_when_all_drivers_disconnect() {
    let src = format!(r#"
entity t is end;
architecture a of t is
{RES}
  signal r : rf bit register;
begin
  process
  begin
    r <= '1';
    wait for 1 ns;
    r <= null;
    wait for 1 ns;
    assert r = '1' report "register must keep its value";
    report "DONE_OK";
    wait;
  end process;
end;
"#);
    assert_ok(&src);
}

#[test]
fn guarded_assignment_to_plain_signal_holds_when_guard_false() {
    // tc1748 style: a guarded assignment to an unguarded signal only assigns while
    // GUARD is true; no transaction otherwise ('quiet stays true).
    let src = r#"
entity t is end;
architecture a of t is
  signal en, d, q : bit;
begin
  blk : block (en = '1')
  begin
    q <= guarded d;
  end block;
  process
  begin
    d <= '1';
    wait for 1 ns;
    assert q = '0' and q'quiet report "latched while disabled";
    en <= '1';
    wait for 1 ns;
    assert q = '1' report "follows when enabled";
    en <= '0';
    wait for 1 ns;
    d <= '0';
    wait for 1 ns;
    assert q = '1' report "holds when disabled";
    report "DONE_OK";
    wait;
  end process;
end;
"#;
    assert_ok(src);
}

#[test]
fn explicit_sensitivity_list_does_not_retrigger_on_quiet() {
    // VESTS tc1748: PROCESS(data_pass, data_latch) reads 'event/'quiet in the body.
    // Those implicit signals must not be added to the explicit list, or the process
    // wakes a second time in a later delta at the same time after 'event is cleared.
    let src = r#"
entity t is end;
architecture a of t is
  signal gate_1, gate_2, data_in, data_pass, data_latch : bit := '0';
begin
  gate_1 <= '1' after 10 ns, '0' after 20 ns;
  gate_2 <= gate_1 after 1 ns;
  data_in <= '1' after 5 ns;
  B: block ((gate_1 and gate_2) = '1')
  begin
    data_pass <= data_in;
    data_latch <= guarded data_in;
  end block;
  process(data_pass, data_latch)
    variable wakes_5, wakes_11 : integer := 0;
  begin
    if now = 5 ns then
      wakes_5 := wakes_5 + 1;
      assert wakes_5 = 1 report "retriggers at 5 ns after event cleared" severity failure;
      assert data_pass'event and data_pass = '1' and data_latch'quiet and data_latch = '0'
        report "fail at 5 ns" severity failure;
    elsif now = 11 ns then
      wakes_11 := wakes_11 + 1;
      assert wakes_11 = 1 report "retriggers at 11 ns after event cleared" severity failure;
      assert data_latch'event and data_latch = '1' and data_pass'quiet and data_pass = '1'
        report "fail at 11 ns" severity failure;
    end if;
  end process;
  process
  begin
    wait for 12 ns;
    report "DONE_OK";
    wait;
  end process;
end;
"#;
    assert_ok(src);
}

#[test]
fn guard_in_guard_expression_is_the_outer_guard() {
    // tc3155: `block (GUARD = TRUE)` reads the enclosing explicit GUARD signal.
    let src = format!(r#"
entity t is end;
architecture a of t is
{RES}
  signal s : rf bit bus;
  signal guard : boolean := false;
begin
  l1 : block (guard = true)
  begin
    s <= guarded '1';
  end block;
  process
  begin
    guard <= true;
    wait on s;
    assert s = '1' report "on";
    guard <= false;
    wait on s;
    assert s = '0' report "off";
    report "DONE_OK";
    wait;
  end process;
end;
"#);
    assert_ok(&src);
}

#[test]
fn stable_and_quiet_attributes() {
    let src = r#"
entity t is end;
architecture a of t is
  signal s, u : bit;
begin
  process
  begin
    s <= '1';
    wait on s;
    assert not s'stable and not s'quiet report "event now";
    assert u'stable and u'quiet report "untouched";
    wait for 10 ns;
    assert s'stable(5 ns) report "stable for 5 ns";
    assert not s'stable(20 ns) report "not stable for 20 ns";
    report "DONE_OK";
    wait;
  end process;
end;
"#;
    assert_ok(src);
}

/// tc478 shape: a single-driver signal of a user-resolved character subtype, driven
/// through an out port with a conversion function, keeps the driven value.
#[test]
fn single_driver_user_resolved_char_via_port_conversion() {
    let src = r#"
entity m is port (f : out integer := 97); end entity;
architecture a of m is begin f <= 115; end architecture;
entity t is end entity;
architecture a of t is
  function r4 (i : string) return character is begin return 's'; end function;
  subtype cs is r4 character;
  function i2c (x : integer) return cs is begin return character'val(x); end function;
  component m port (f : out integer := 97); end component;
  signal s1 : cs;
begin
  u : m port map (i2c(f) => s1);
  process begin
    wait for 1 ns;
    assert s1 = 's' report "bad s1" severity error;
    report "DONE_OK";
    wait;
  end process;
end architecture;
"#;
    assert_ok(src);
}
