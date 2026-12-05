//! User resolution functions: IEEE 1076 §14.7.3.2 requires the resolver to be
//! called even when a resolved signal has a single driver (a driving value C
//! can resolve to B). Also covers a port type-conversion into a single-driver
//! resolved character subtype, on both the VM and eval-only paths.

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

/// A single driver of a user-resolved scalar still goes through the resolver.
/// Driving C onto a signal whose resolver returns B if no driver is A yields B.
#[test]
fn single_driver_of_resolved_signal_is_resolved() {
    check(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  type u is (A, B, C);
  type uv is array (natural range <>) of u;
  function func (x : uv) return u is
  begin
    for i in x'range loop
      if x(i) = A then
        return A;
      end if;
    end loop;
    return B;
  end function;
  subtype r is func u;
  signal k : r := C;
begin
  process
  begin
    k <= C;
    wait for 1 ns;
    assert k = B report "single driver C was not resolved to B" severity error;
    report "k=" & u'image(k);
    wait;
  end process;
end architecture;
"#,
        &["k=b"],
    );
}

/// Two drivers, plus a later cycle where only one is active: A wins whenever
/// it is present; otherwise the resolver returns B.
#[test]
fn two_drivers_of_resolved_signal() {
    check(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  type u is (A, B, C);
  type uv is array (natural range <>) of u;
  function func (x : uv) return u is
  begin
    for i in x'range loop
      if x(i) = A then
        return A;
      end if;
    end loop;
    return B;
  end function;
  subtype r is func u;
  signal s : r := B;
begin
  process
  begin
    assert s = B;
    s <= A;
    wait for 1 ns;
    assert s = A;
    s <= B;
    wait for 1 ns;
    assert s = B;
    wait for 1 ns;
    assert s = A;
    report "s=" & u'image(s);
    wait;
  end process;
  process
  begin
    assert s = B;
    s <= B;
    wait for 1 ns;
    assert s = A;
    wait for 1 ns;
    assert s = B;
    s <= A;
    wait for 1 ns;
    assert s = A;
    wait;
  end process;
end architecture;
"#,
        &["s=a"],
    );
}

/// Formal type conversion onto a single-driver resolved character signal: the
/// resolver (a function of string) must actually run, not return null or the
/// unresolved default.
#[test]
fn port_conversion_into_single_driver_resolved_character() {
    check(
        "top",
        r#"
entity mdl is
  port (f1 : out integer := 3; f2 : inout integer := 3; f3 : in integer);
end entity;
architecture mdl of mdl is
begin
  process
  begin
    wait for 1 ns;
    assert f3 = 3 and f2 = 3 report "converted port init wrong" severity error;
    wait;
  end process;
end architecture;

entity top is end entity;
architecture a of top is
  function res(i : in string) return character is
  begin
    return 's';
  end function;
  subtype cs is res character;
  constant c : cs := 's';
  function to_int(s : cs) return integer is
  begin
    return 3;
  end function;
  function to_cs(s : integer) return cs is
  begin
    return c;
  end function;
  component mdl1
    port (f1 : out integer; f2 : inout integer; f3 : in integer);
  end component;
  for u1 : mdl1 use entity work.mdl(mdl);
  signal s1 : cs;
  signal s2 : cs;
  signal s3 : cs := c;
begin
  u1: mdl1 port map (to_cs(f1) => s1, to_cs(f2) => to_int(s2), f3 => to_int(s3));
  process
  begin
    wait for 1 ns;
    assert s1 = c and s2 = c report "resolved port conversion left a null or default" severity error;
    report "s1=" & character'image(s1) & " s2=" & character'image(s2) & " s3=" & character'image(s3);
    wait;
  end process;
end architecture;
"#,
        &["s1='s' s2='s' s3='s'"],
    );
}

/// A resolver whose formal is `string` must actually run for a single character
/// driver (not leave the signal at NUL / the unresolved default).
#[test]
fn single_driver_resolved_character_string_resolver() {
    check(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  function res(i : in string) return character is
  begin
    return 's';
  end function;
  subtype cs is res character;
  signal s1 : cs;
begin
  process
  begin
    s1 <= 'a';
    wait for 1 ns;
    assert s1 = 's' report "string-formal resolver left a null or default" severity error;
    report "s1=" & character'image(s1);
    wait;
  end process;
end architecture;
"#,
        &["s1='s'"],
    );
}

/// NVC driver5: a user resolver that returns `x'length` sees both drivers, so
/// the resolved value is 2 even after a later assignment from one of them.
#[test]
fn resolved_integer_length_is_driver_count() {
    check(
        "t",
        r#"
entity t is end entity;
architecture a of t is
  type int_vec is array (integer range <>) of integer;
  function resolved(x : int_vec) return integer is
  begin
    return x'length;
  end function;
  subtype rint is resolved integer;
  signal s : rint;
begin
  s <= 5;
  process is
  begin
    assert s = 2;
    wait for 0 ns;
    assert s = 2;
    s <= 4;
    wait for 1 ns;
    assert s = 2;
    report "s=" & integer'image(s);
    wait;
  end process;
end architecture;
"#,
        &["s=2"],
    );
}
