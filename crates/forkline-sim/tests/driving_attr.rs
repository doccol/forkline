//! IEEE 1076 §16.2 `'driving` / `'driving_value`, VM and eval-only.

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
    sim.run_until(10_000_000_000);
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

/// Two drivers of a resolved integer: `'driving_value` is this process's
/// contribution, not the resolved sum; `'driving` is true in a driving process.
#[test]
fn driving_value_is_this_process_contribution() {
    check(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  type int_vec is array (natural range <>) of integer;
  function resolved (v : int_vec) return integer is
    variable result : integer := 0;
  begin
    for i in v'range loop
      result := result + v(i);
    end loop;
    return result;
  end function;
  subtype rint is resolved integer;
  signal x : rint := 0;
begin
  p1: process is
  begin
    x <= 1;
    assert x'driving_value = 0;
    wait for 1 ns;
    assert x = 3;
    assert x'driving;
    assert x'driving_value = 1;
    report "p1 dv=" & integer'image(x'driving_value);
    wait;
  end process;
  p2: process is
  begin
    x <= 2;
    assert x'driving_value = 0;
    wait for 1 ns;
    assert x'driving;
    assert x'driving_value = 2;
    report "p2 dv=" & integer'image(x'driving_value);
    wait;
  end process;
end architecture;
"#,
        &["p1 dv=1", "p2 dv=2"],
    );
}

/// A process that only drives one element of a composite does not `'driving`
/// the whole object. A process that drives every element does.
#[test]
fn driving_whole_array_requires_every_element() {
    check(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  type int_vec is array (natural range <>) of integer;
  function resolved (v : int_vec) return integer is
    variable result : integer := 0;
  begin
    for i in v'range loop
      result := result + v(i);
    end loop;
    return result;
  end function;
  subtype rint is resolved integer;
  type rint_vec is array (natural range <>) of rint;
  signal y : rint_vec(1 to 2) := (0, 0);
begin
  p3: process is
  begin
    y <= (1, 2);
    wait for 1 ns;
    assert y = (6, 2);
    assert y'driving;
    assert y'driving_value = (1, 2);
    report "p3 whole";
    wait;
  end process;
  p4: process is
  begin
    y(1) <= 5;
    wait for 1 ns;
    assert not y'driving;
    report "p4 partial";
    wait;
  end process;
end architecture;
"#,
        &["p3 whole", "p4 partial"],
    );
}

/// Unresolved single-driver signal: `'driving_value` tracks the driver, which
/// updates only after the wait, not immediately after the assignment.
#[test]
fn driving_value_of_unresolved_scalar() {
    check(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  signal z : natural;
begin
  p5: process is
  begin
    z <= 1;
    assert z = 0;
    assert z'driving_value = 0;
    wait for 1 ns;
    assert z'driving_value = 1;
    report "z dv=" & integer'image(z'driving_value);
    wait;
  end process;
end architecture;
"#,
        &["z dv=1"],
    );
}

/// NVC driver7: reading `'driving` in a process that has no driver is an error.
#[test]
fn driving_without_a_driver_is_an_error() {
    let src = r#"
entity t is end entity;
architecture a of t is
  type int_vec is array (natural range <>) of integer;
  function resolved (v : int_vec) return integer is
    variable result : integer := 0;
  begin
    for i in v'range loop
      result := result + v(i);
    end loop;
    return result;
  end function;
  subtype rint is resolved integer;
  signal x : rint := 0;
begin
  p1: process is
  begin
    x <= 1;
    wait;
  end process;
  p2: process is
  begin
    assert x'driving;
    wait;
  end process;
end architecture;
"#;
    let (e_vm, vm) = run("t", src, false);
    let (e_ev, ev) = run("t", src, true);
    assert_eq!(vm, ev, "VM vs eval-only output differs");
    assert!(e_vm >= 1 && e_ev >= 1, "{vm:?}");
    assert!(
        vm.iter()
            .any(|l| l.contains("process :t:p2 does not contain a driver for X")),
        "missing NVC no-driver wording in {vm:?}"
    );
}
