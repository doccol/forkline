//! Per-element 'event, sliced waits/sensitivity, and delayed sub-assigns
//! (port of origin/fix/conformance-nvc 9ee41c4 tests).

//! NVC test/regress conformance fixes: each case runs on the VM and eval-only and the two must agree.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, top: &str, eval_only: bool, fs: u64) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("nvc_conf.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = if eval_only { Simulator::new_eval_only(&design) } else { Simulator::new(&design) };
    sim.set_quiet(true);
    sim.run_until(fs);
    (sim.state.errors, sim.state.output_lines.clone())
}

/// Run on the VM and on the interpreter; they must agree. Returns the VM output.
fn both(src: &str, top: &str, fs: u64) -> Vec<String> {
    let (ve, vm) = run(src, top, false, fs);
    let (ee, ev) = run(src, top, true, fs);
    assert_eq!(ve, ee, "error count differs: vm {vm:?} eval {ev:?}");
    assert_eq!(vm, ev, "vm output differs from eval-only");
    vm
}

#[test]
fn signal_formal_of_record_field() {
    // NVC record16: a record field actual is a live signal formal (`drive(r.y, 123)`),
    // and a locally declared `read` must be chosen over use-visible `std.textio.read`.
    let src = r#"
use std.textio.all;
entity tb is end entity;
architecture t of tb is
  type rec is record
    x : bit;
    y : integer;
  end record;
  signal r : rec := ('1', 0);
  procedure drive(signal s : out integer; value : in integer) is
  begin
    s <= value;
  end procedure;
  -- Local `read` is not a homograph of std.textio.read; both are visible, and
  -- the local must be selected for `read(r.y, x)` (IEEE 1076 overload / hiding).
  procedure read(signal s : in integer; value : out integer) is
  begin
    value := s;
  end procedure;
begin
  process is
    variable x : integer;
  begin
    drive(r.y, 123);
    wait for 1 ns;
    assert r.y = 123;
    read(r.y, x);
    assert x = 123;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

#[test]
fn character_literal_on_character_signal() {
    // NVC record22: character fields of a record signal (and a bare character
    // signal) must encode/decode the literal, not stay NUL.
    let src = r#"
package pack is
  type r1 is record
    x : integer;
    y : character;
  end record;
  type r1_vec is array (natural range <>) of r1;
  type r2 is record
    p : r1;
    q : r1_vec(1 to 2);
  end record;
end package;
use work.pack.all;
entity tb is end entity;
architecture t of tb is
  signal s : r2;
  signal c : character := 'Q';
begin
  process is
  begin
    assert c = 'Q';
    s <= ( ( 1, '2' ), ( ( 3, '4' ), ( 5, '6' ) ) );
    c <= 'Z';
    wait for 1 ns;
    assert s = ( ( 1, '2' ), ( ( 3, '4' ), ( 5, '6' ) ) );
    assert s.p.y = '2';
    assert c = 'Z';
    s.q(1).x <= 42;
    wait for 1 ns;
    assert s.q(1).x = 42;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

#[test]
fn record_field_event_is_per_element() {
    // NVC record11: after `r <= ('1', '0')`, `r.y` stays '0' so `r.y'event` is false,
    // while `r.y'active` and `r.x'event` are true.
    let src = r#"
entity tb is end entity;
architecture t of tb is
  type rec is record
    x, y : bit;
  end record;
  signal r : rec;
  signal a, b : bit;
begin
  process is
  begin
    r <= ( '1', '0' );
    wait for 0 ns;
    assert r.x'event;
    assert not r.y'event;
    assert r.y'active;
    assert r'event;
    wait for 1 ns;
    assert a'event;
    assert not b'event;
    assert b'active;
    assert a = '1';
    assert b = '0';
    r.y <= '1';
    wait for 1 ns;
    assert b = '1';
    wait;
  end process;
  a <= r.x after 1 ns;
  b <= r.y after 1 ns;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 3_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 3_000_000_000);
}

#[test]
fn indexed_element_wait_does_not_fire_at_t0_or_other_index() {
    // VESTS tc1205 / NVC vests43: `wait on A(1)` is sensitive only to an event on
    // that element, not to initialization at t=0 or to a later event on A(2).
    let src = r#"
entity tb is end entity;
architecture t of tb is
  signal A : bit_vector(1 to 2) := "00";
begin
  process is
  begin
    A(1) <= '1' after 10 ns;
    A(2) <= '1' after 5 ns;
    wait on A(1);
    assert now = 10 ns;
    assert A(1) = '1';
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 20_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 20_000_000_000);
}

#[test]
fn slice_sensitivity_list_ignores_other_elements() {
    // VESTS tc1719: `process (s(0 to 3))` must not run when only `s(6)` has an event.
    let src = r#"
entity tb is end entity;
architecture t of tb is
  signal s : bit_vector(0 to 7) := "00000000";
  signal ok : boolean := true;
begin
  s(6) <= '1' after 10 ns;
  process (s(0 to 3))
  begin
    if now > 0 ns then
      ok <= false;
    end if;
  end process;
  process
  begin
    wait for 10 ns;
    assert s(6) = '1';
    assert ok;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 20_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 20_000_000_000);
}
