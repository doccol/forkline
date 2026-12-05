//! NVC test/regress conformance fixes: each case runs on the VM and eval-only and the two must agree.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, top: &str, eval_only: bool, fs: u64) -> (usize, Vec<String>) {
    run_with_depth(src, top, eval_only, fs, 0)
}

/// Analyze several files in one work library (package + entity), like the CLI.
fn run_files(files: &[(&str, &str)], top: &str, eval_only: bool, fs: u64) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let mut ws = SemaWorkspace::new();
    for (name, src) in files {
        let fid = db.add_file((*name).to_owned(), (*src).to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(
            !parsed.diags.has_errors(),
            "parse errors in {name}: {:?}",
            parsed.diags.items()
        );
        ws.add_parsed_file("work", &parsed.tree, src);
    }
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = if eval_only { Simulator::new_eval_only(&design) } else { Simulator::new(&design) };
    sim.set_quiet(true);
    sim.run_until(fs);
    (sim.state.errors, sim.state.output_lines.clone())
}

/// `run` with an explicit call-depth guard for this thread (`0` keeps the current one).
fn run_with_depth(src: &str, top: &str, eval_only: bool, fs: u64, depth: u16) -> (usize, Vec<String>) {
    if depth > 0 {
        forkline_sim::state::set_thread_max_call_depth(depth);
    }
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

fn run_with_opts(src: &str, top: &str, eval_only: bool, fs: u64, opts: &ElabOptions) -> Result<(usize, Vec<String>), String> {
    let mut db = SourceDb::new();
    let fid = db.add_file("nvc_conf.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = match elaborate(&mut ws, &db, top, opts) {
        Ok(d) => d,
        Err(d) => {
            return Err(d.items().iter().map(|it| format!("{it:?}")).collect::<Vec<_>>().join("\n"));
        }
    };
    let mut sim = if eval_only { Simulator::new_eval_only(&design) } else { Simulator::new(&design) };
    sim.set_quiet(true);
    sim.run_until(fs);
    Ok((sim.state.errors, sim.state.output_lines.clone()))
}

const SIGNAL_GENERIC_SRC: &str = r#"
entity foo is
  generic (a : natural);
end entity;
architecture rtl of foo is
begin
  process is
  begin
    assert a = 5;
    wait;
  end process;
end architecture;
entity issue983t is end entity;
architecture tb of issue983t is
  signal a_actual : natural := 5;
begin
  foo_inst: entity work.foo generic map (a => a_actual);
end architecture;
"#;

/// NVC `for1`: two sequential `for` loops with the same variable name; the first loop's
/// `integer'image(i)` read an unset slot ("null") because the name map kept only the last slot.
#[test]
fn for_loops_same_var_name_report_image() {
    let src = r#"
entity for1t is end entity;
architecture t of for1t is begin
  process is
    variable x : integer;
  begin
    for i in 1 to 3 loop report integer'image(i); end loop;
    for i in 100 downto 98 loop report integer'image(i); end loop;
    x := -1;
    for i in 1 to x loop null; end loop;
    wait;
  end process;
end architecture;
"#;
    let out = both(src, "for1t", 1_000_000_000).join("\n");
    for want in ["1", "2", "3", "100", "99", "98"] {
        assert!(out.contains(&format!("Note: {want}")) || out.contains(want), "{out}");
    }
    assert!(!out.contains("null"), "{out}");
}

/// NVC `real1`: an uninitialised `real` signal, variable and array element starts at `real'left`.
#[test]
fn real_default_is_real_left() {
    let src = r#"
entity realdef is end entity;
architecture t of realdef is
  signal s : real;
begin
  process is
    variable v : real;
  begin
    assert s = real'left report "sig default";
    assert v = real'left report "var default";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "realdef", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "realdef", 1_000_000_000);
}

/// NVC implicit1/implicit4: `'stable` and `'quiet` (with and without a time argument).
#[test]
fn stable_quiet_attributes() {
    let src = r#"
entity stq is end entity;
architecture t of stq is
  signal x : integer := 0;
begin
  process is begin
    assert x'stable report "stable t0";
    assert x'quiet report "quiet t0";
    assert x'stable(1 hr) report "stable(1 hr) t0";
    assert x'quiet(1 hr) report "quiet(1 hr) t0";
    x <= 1;
    wait for 0 ns;
    assert not x'stable report "not stable after event";
    assert not x'quiet report "not quiet after activity";
    wait for 5 ns;
    assert x'stable report "stable later";
    assert x'stable(5 ns) report "stable(5 ns)";
    assert not x'stable(6 ns) report "not stable(6 ns)";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "stq", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "stq", 1_000_000_000);
}

/// NVC implicit1: `S'delayed` (no arg) is one delta; `S'delayed(1 ns)` is 1 ns.
#[test]
fn delayed_attribute_is_real_signal() {
    let src = r#"
entity del1 is end entity;
architecture t of del1 is
  signal x : natural;
begin
  x <= 1 after 1 ns, 2 after 2 ns;
  process is
  begin
    assert x = 0;
    assert x'delayed = 0;
    wait for 1 ns;
    assert x = 1;
    assert x'delayed = 0;
    wait for 0 ns;
    assert x'delayed = 1;
    assert x'delayed(1 ns) = 0;
    wait for 1 ns;
    assert x'delayed = 1;
    assert x'delayed(1 ns) = 1;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "del1", false, 5_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "del1", 5_000_000_000);
}

/// NVC implicit3: a concurrent assign of `x'delayed(T) > x` must re-evaluate when the delayed signal updates.
#[test]
fn delayed_wakes_concurrent_assign() {
    let src = r#"
entity dsub is
  port (x : in integer; y : out boolean);
end entity;
architecture a of dsub is
begin
  y <= x'delayed(5 ns) > x;
end architecture;
entity del3 is end entity;
architecture t of del3 is
  signal x : integer := 0;
  signal y : boolean;
begin
  u: entity work.dsub port map (x, y);
  process is
  begin
    x <= 1;
    wait for 1 ns;
    assert not y report "y early";
    wait for 5 ns;
    assert not y report "y mid";
    x <= -1;
    wait for 5 ns;
    assert y report "y late";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "del3", false, 20_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "del3", 20_000_000_000);
}

/// NVC implicit2: `S'transaction` starts at '1' during initialization and toggles on each transaction.
#[test]
fn transaction_toggles_on_each_assignment() {
    let src = r#"
entity trn is end entity;
architecture t of trn is
  signal x : integer;
begin
  x <= 1, 2 after 2 ns, 3 after 4 ns;
  process is
    variable t0, t1 : bit;
  begin
    t0 := x'transaction;
    assert t0 = '1' report "t0 init";
    wait for 1 ns;
    t1 := x'transaction;
    assert t0 = not t1 report "toggle after first assign";
    wait for 2 ns;
    t0 := x'transaction;
    assert t0 = not t1 report "toggle at 2 ns";
    wait for 2 ns;
    t1 := x'transaction;
    assert t0 = not t1 report "toggle at 4 ns";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "trn", false, 10_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "trn", 10_000_000_000);
}

/// NVC implicit9/10: an implicit signal has its own `'active`.
#[test]
fn stable_has_own_active() {
    let src = r#"
entity sta is end entity;
architecture t of sta is
  signal x : integer := 0;
begin
  process is
  begin
    assert x'stable report "stable t0";
    assert not x'stable'active report "stable not active t0";
    x <= 1;
    wait for 0 ns;
    assert not x'stable report "stable false after event";
    assert x'stable'active report "stable active after event";
    wait for 0 ns;
    assert x'stable report "stable true next delta";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "sta", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "sta", 2_000_000_000);
}

/// NVC ieee14: NUMERIC_STD equality/relational operators warn on null and metavalue arguments.
#[test]
fn numeric_std_null_metavalue_warnings() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity nstdw is end entity;
architecture t of nstdw is
  constant ANULL : unsigned(0 downto 1) := (others => '0');
begin
  process
    variable snat : natural := 2;
  begin
    assert not (ANULL = snat);
    assert not (unsigned'("XXXXXX") = snat);
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "nstdw", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    let joined = out.join("
");
    assert!(joined.contains(r#"NUMERIC_STD."=": null argument detected, returning FALSE"#), "{joined}");
    assert!(joined.contains(r#"NUMERIC_STD."=": metavalue detected, returning FALSE"#), "{joined}");
    both(src, "nstdw", 1_000_000_000);
}

/// GHDL gna bug0145 (masked by the old 0.0 real default): positional record constants declared in
/// a package or architecture, and arrays of them, must give their fields on selection.
#[test]
fn positional_record_constants_select_fields() {
    let src = r#"
package rcp is
  type rec is record r : real; v : integer; end record;
  constant pc : rec := (1.5, 7);
end package;
use work.rcp.all;
entity rcc is end entity;
architecture t of rcc is
  type arr is array (natural range <>) of rec;
  constant ac : rec := (2.5, 8);
  constant tab : arr := ((0.0, 0), (4.0, 4));
begin
  process
    variable q : real;
  begin
    report integer'image(pc.v) & " " & integer'image(ac.v);
    q := pc.r; report integer'image(integer(q * 10.0));
    for i in tab'range loop
      q := tab(i).r;
      report integer'image(integer(q));
      assert integer(q) = tab(i).v report "tab mismatch";
    end loop;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "rcc", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    let joined = out.join("\n");
    assert!(joined.contains("7 8") && joined.contains("15"), "{joined}");
    both(src, "rcc", 1_000_000_000);
}

/// Dependent generic default `DIM := 2**POW` must see the mapped `POW` (NVC issue843 / recursive FFT).
#[test]
fn dependent_generic_default_uses_mapped_generic() {
    let src = r#"
entity dg is
  generic ( POW : natural; DIM : positive := 2**POW );
  port ( y : out integer );
end entity;
architecture a of dg is
begin
  y <= DIM;
end architecture;
entity dg_tb is end entity;
architecture t of dg_tb is
  signal y : integer := 0;
begin
  u: entity work.dg generic map (POW => 1) port map (y => y);
  process
  begin
    wait for 1 ns;
    assert y = 2 report "DIM default did not see mapped POW";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "dg_tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "dg_tb", 2_000_000_000);
}

/// Recursive instantiation with a function actual (`even_elem(x)`), as in NVC issue843.
#[test]
fn recursive_inst_function_port_actual() {
    let src = r#"
package rp is
  type ivec is array (natural range <>) of integer;
  function even_elem(x : ivec) return ivec;
end package;
package body rp is
  function even_elem(x : ivec) return ivec is
    variable res : ivec(0 to x'length/2-1);
  begin
    for i in res'range loop res(i) := x(2*i); end loop;
    return res;
  end function;
end package body;
use work.rp.all;
entity rrec is
  generic ( POW : natural; DIM : positive := 2**POW );
  port ( x : in ivec(0 to DIM-1); y : out integer );
end entity;
architecture a of rrec is
begin
  g0: if POW = 0 generate
    y <= x(0);
  end generate;
  gn: if POW > 0 generate
    u: entity work.rrec
      generic map (POW => POW-1)
      port map (x => even_elem(x), y => y);
  end generate;
end architecture;
use work.rp.all;
entity rrec_tb is end entity;
architecture t of rrec_tb is
  signal x : ivec(0 to 1) := (0, 0);
  signal y : integer := 0;
begin
  u: entity work.rrec generic map (POW => 1) port map (x => x, y => y);
  process
  begin
    x <= (10, 20);
    wait for 1 ns;
    assert y = 10 report "recursive even_elem actual failed";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "rrec_tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "rrec_tb", 2_000_000_000);
}

/// `for i in subtype'range` must iterate a constrained array subtype (NVC issue843 butterfly).
#[test]
fn subtype_range_for_loop_runs() {
    let src = r#"
entity sr_tb is end entity;
architecture t of sr_tb is
  type ivec is array (natural range <>) of integer;
  subtype half is ivec (0 to 0);
  signal y : integer := 0;
begin
  process
  begin
    for i in half'range loop
      y <= i + 1;
    end loop;
    wait for 1 ns;
    assert y = 1 report "subtype 'range loop did not run";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "sr_tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "sr_tb", 2_000_000_000);
}

/// Constrained subtype whose bounds depend on a generic (`0 to DIM/2-1`).
#[test]
fn generic_subtype_range_for_loop_runs() {
    let src = r#"
entity gsr is
  generic ( DIM : positive := 2 );
  port ( y : out integer );
end entity;
architecture a of gsr is
  type ivec is array (natural range <>) of integer;
  subtype half is ivec (0 to DIM/2-1);
begin
  process
  begin
    y <= 0;
    for i in half'range loop
      y <= i + 7;
    end loop;
    wait;
  end process;
end architecture;
entity gsr_tb is end entity;
architecture t of gsr_tb is
  signal y : integer := 0;
begin
  u: entity work.gsr generic map (DIM => 2) port map (y => y);
  process
  begin
    wait for 1 ns;
    assert y = 7 report "generic subtype 'range loop did not run";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "gsr_tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "gsr_tb", 2_000_000_000);
}

/// Generic array default `w := weight(DIM)` after `generic map (POW => 1)` (NVC issue843).
#[test]
fn function_generic_default_uses_mapped_dim() {
    let src = r#"
package wp is
  type ivec is array (natural range <>) of integer;
  function weight(n : positive) return ivec;
end package;
package body wp is
  function weight(n : positive) return ivec is
    variable w : ivec(0 to n-1);
  begin
    for k in w'range loop
      w(k) := k * 10 + n;
    end loop;
    return w;
  end function;
end package body;
use work.wp.all;
entity wg is
  generic (
    POW : natural;
    DIM : positive := 2**POW;
    w : ivec(0 to DIM-1) := weight(DIM)
  );
  port ( y : out integer );
end entity;
architecture a of wg is
begin
  y <= w(0) + w(DIM-1);
end architecture;
use work.wp.all;
entity wg_tb is end entity;
architecture t of wg_tb is
  signal y : integer := 0;
begin
  u: entity work.wg generic map (POW => 1) port map (y => y);
  process
  begin
    wait for 1 ns;
    assert y = 14 report "weight(DIM) generic default was not evaluated";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "wg_tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "wg_tb", 2_000_000_000);
}

/// IEEE math_real constants and sin/cos in generic defaults (NVC issue843 weight()).
#[test]
fn math_2_pi_and_cos_sin_generic_defaults() {
    let src = r#"
library ieee;
use ieee.math_real.all;
entity mg is
  generic (
    p : real := math_2_pi;
    c0 : real := cos(0.0);
    cpi : real := cos(math_pi);
    s0 : real := sin(0.0)
  );
  port ( ok : out boolean );
end entity;
architecture a of mg is
begin
  ok <= abs(p - 2.0 * math_pi) < 1.0e-12
    and abs(c0 - 1.0) < 1.0e-12
    and abs(cpi + 1.0) < 1.0e-12
    and abs(s0) < 1.0e-12;
end architecture;
entity mg_tb is end entity;
architecture t of mg_tb is
  signal ok : boolean := false;
begin
  u: entity work.mg port map (ok => ok);
  process
  begin
    wait for 1 ns;
    assert ok report "math_2_pi/cos/sin generic defaults failed";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "mg_tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "mg_tb", 2_000_000_000);
}

/// Official-style `w := weight(DIM)` with float32 record elements (NVC issue843).
#[test]
fn float_weight_generic_default() {
    let src = r#"
library ieee;
use ieee.math_real.all;
use ieee.float_pkg.all;
package wp is
  subtype num_type is float32;
  type data_type is record
    re, im : num_type;
  end record;
  type data_vector is array (natural range <>) of data_type;
  function weight(n : positive) return data_vector;
end package;
package body wp is
  function weight(n : positive) return data_vector is
    variable w : data_vector (0 to n-1);
    variable omega : real;
  begin
    omega := math_2_pi/real(n);
    for k in w'range loop
      w(k) := data_type'(to_float(cos(omega*real(k))), to_float(-sin(omega*real(k))));
    end loop;
    return w;
  end function;
end package body;
library ieee;
use ieee.float_pkg.all;
use work.wp.all;
entity wg is
  generic (
    POW : natural;
    DIM : positive := 2**POW;
    w : data_vector (0 to DIM-1) := weight(DIM)
  );
  port ( y0, y1 : out real );
end entity;
architecture a of wg is
begin
  y0 <= to_real(w(0).re);
  y1 <= to_real(w(1).re);
end architecture;
library ieee;
use work.wp.all;
entity wg_tb is end entity;
architecture t of wg_tb is
  signal y0, y1 : real := 0.0;
begin
  u: entity work.wg generic map (POW => 1) port map (y0 => y0, y1 => y1);
  process
  begin
    wait for 1 ns;
    -- weight(2): w(0)=(1,0), w(1)=(-1,0)
    assert abs(y0 - 1.0) < 1.0e-5 and abs(y1 + 1.0) < 1.0e-5
      report "float weight(DIM) generic default failed";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "wg_tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "wg_tb", 2_000_000_000);
}

/// Named/positional aggregates for `array (enum) of bit` must index by enum position (NVC conv2 tmap).
#[test]
fn enum_indexed_bit_array_constants() {
    let src = r#"
entity ei_tb is end entity;
architecture t of ei_tb is
  type t is (zero, one);
  type tmap_t is array (t) of bit;
  constant tpos : tmap_t := ('0', '1');
  constant tnamed : tmap_t := (zero => '0', one => '1');
begin
  process
  begin
    assert tpos(zero) = '0' and tpos(one) = '1' report "positional enum array";
    assert tnamed(zero) = '0' and tnamed(one) = '1' report "named enum array";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "ei_tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "ei_tb", 2_000_000_000);
}

/// Port-map actual conversion `i1 => table_to_bit(r)` (NVC conv2 uut2).
#[test]
fn port_map_table_to_bit_actual() {
    let src = r#"
entity sub is
  port ( i1 : in bit );
end entity;
architecture a of sub is
begin
  process
  begin
    wait for 1 ns;
    assert i1 = '1' report "table_to_bit actual did not drive i1";
    wait;
  end process;
end architecture;
entity tb is end entity;
architecture t of tb is
  type t is (zero, one);
  signal r : t := zero;
  type tmap_t is array (t) of bit;
  constant tmap : tmap_t := (zero => '0', one => '1');
  function table_to_bit(x : t) return bit is
  begin
    return tmap(x);
  end function;
begin
  u: entity work.sub port map ( i1 => table_to_bit(r) );
  process
  begin
    wait for 0 ns;
    r <= one;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

/// NVC ename1: process-local `alias y is <<signal uut.y : T>>` must drive the
/// target signal, not a snapshot of its value at alias elaboration.
#[test]
fn process_alias_of_external_signal_drives() {
    let src = r#"
entity bot is end entity;
architecture a of bot is
  signal y : natural := 0;
begin
end architecture;
entity tb is end entity;
architecture t of tb is
begin
  uut: entity work.bot;
  process
    alias y is <<signal uut.y : natural>>;
  begin
    y <= 1;
    wait for 1 ns;
    assert <<signal uut.y : natural>> = 1 report "first alias drive lost";
    y <= 20;
    wait for 1 ns;
    assert <<signal uut.y : natural>> = 20 report "second alias drive lost";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 3_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 3_000_000_000);
}

/// NVC ename3: `<<constant g(1).uut.k : integer>>` follows a for-generate index path.
#[test]
fn external_constant_in_generate() {
    let src = r#"
entity bot is
  generic ( N : integer );
end entity;
architecture a of bot is
  constant k : integer := N;
  signal x : natural;
begin
end architecture;
entity tb is end entity;
architecture t of tb is
begin
  g: for i in 1 to 3 generate
    uut: entity work.bot generic map (N => i);
  end generate;
  process is
  begin
    assert <<constant g(1).uut.k : integer>> = 1;
    assert <<constant g(2).uut.k : integer>> = 2;
    assert <<constant g(3).uut.k : integer>> = 3;
    <<signal g(1).uut.x : integer>> <= force 1;
    wait for 1 ns;
    assert <<signal g(1).uut.x : integer>> = 1;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

/// NVC ename4: `^.^.g(N).uut.k` from inside the generated instance, with N a generic.
#[test]
fn caret_relative_external_path_with_generic_index() {
    let src = r#"
entity bot is
  generic ( N : integer );
end entity;
architecture a of bot is
  constant k : integer := N;
  signal x : natural;
begin
  process is
  begin
    assert <<constant ^.^.g(N).uut.k : integer>> = N;
    <<signal ^.^.g(N).uut.x : integer>> <= force 1;
    wait for 1 ns;
    assert <<signal ^.^.g(N).uut.x : integer>> = 1;
    wait;
  end process;
end architecture;
entity tb is end entity;
architecture t of tb is
begin
  g: for i in 1 to 3 generate
    uut: entity work.bot generic map (N => i);
  end generate;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

/// NVC issue1062: concurrent `s <= <<signal .top.u.s>>` follows the source after a delta.
#[test]
fn concurrent_assign_from_external_name() {
    let src = r#"
entity child is
end entity;
architecture a of child is
  signal s : natural;
begin
  s <= 1 after 1 ns, 2 after 2 ns;
end architecture;
entity tb is end entity;
architecture t of tb is
  signal s : natural;
begin
  s <= <<signal .tb.u.s : natural>>;
  u: entity work.child;
  process is
  begin
    wait for 1 ns;
    assert s = 0;
    wait for 0 ns;
    assert s = 1;
    wait for 5 ns;
    assert s = 2;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 8_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 8_000_000_000);
}

/// NVC issue921 / ename15: external names into a block generic and port.
#[test]
fn block_port_and_generic_external_names() {
    let src = r#"
entity tb is end entity;
architecture t of tb is
  signal s : bit_vector(1 to 3);
begin
  b: block is
    generic ( g : integer );
    generic map ( g => 42 );
    port ( p : in bit_vector );
    port map ( s );
  begin
  end block;
  process is
  begin
    assert <<constant b.g : integer>> = 42;
    assert <<signal b.p : bit_vector>> = "000";
    s <= "101";
    wait for 1 ns;
    assert <<signal b.p : bit_vector>> = "101";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

/// NVC ename5 / gna issue2525: a constrained external-name subtype must
/// match the named object's length. `string(1 to 5)` is ok for `"hello"`;
/// `string(1 to 6)` is an error.
#[test]
fn external_name_subtype_length_mismatch() {
    let src = r#"
entity tb is end entity;
architecture t of tb is
begin
  b1: block is
    constant c1 : string := "hello";
  begin
  end block;
  process is
  begin
    assert <<constant b1.c1 : string(1 to 5)>> = "hello";
    assert <<constant b1.c1 : string(1 to 6)>> = "hello";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 1_000_000_000);
    assert!(errs > 0, "expected length mismatch, got {out:?}");
    let joined = out.join("\n");
    assert!(
        joined.contains(
            "object C1 length 5 does not match external name subtype indication length 6"
        ),
        "{joined}"
    );
    both(src, "tb", 1_000_000_000);
}

/// NVC ename6: a package-body `alias s1 is <<signal .top.b1.s1>>` then `s1 <= force`
/// must drive the named signal even when the caller is not the block that
/// declares `s1` (the alias name coincidentally matching the object only
/// works for a call from inside that block).
#[test]
fn package_proc_extname_alias_force() {
    let src = r#"
package pack is
  procedure p;
end package;
package body pack is
  procedure p is
    alias s1 is <<signal .tb.b1.s1 : bit>>;
  begin
    s1 <= force '1';
  end procedure;
end package body;
entity tb is end entity;
use work.pack.all;
architecture t of tb is
begin
  b1: block is
    signal s1 : bit;
  begin
  end block;
  process is
  begin
    p;
    wait for 0 ns;
    assert <<signal b1.s1 : bit>> = '1';
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 1_000_000_000);
}

#[test]
fn record_element_constraint_signal() {
    // NVC record29: VHDL-2008 element constraint on an unconstrained record field.
    let src = r#"
entity tb is end entity;
architecture t of tb is
  type rec is record
    x : bit_vector;
  end record;
  signal s : rec(x(1 to 3));
begin
  process is
  begin
    assert s.x = "000";
    assert s = (x => "000");
    s.x <= "101";
    wait for 1 ns;
    assert s.x = "101";
    assert s = (x => "101");
    s <= (x => "111");
    wait for 1 ns;
    assert s.x = "111";
    assert s = (x => "111");
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

#[test]
fn record_element_constraint_variable() {
    // NVC record30 (minus access field): constrained record variable.
    let src = r#"
entity tb is end entity;
architecture t of tb is
  type pair is record
    x, y : natural;
  end record;
  type rec is record
    x : bit_vector;
    z : pair;
  end record;
begin
  process is
    variable s : rec(x(1 to 3));
  begin
    assert s.x = "000";
    assert s = (x => "000", z => (0, 0));
    s.x := "101";
    assert s.x = "101";
    s := (x => "111", z => (0, 0));
    assert s.x = "111";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 1_000_000_000);
}

#[test]
fn array_of_records_element_constraint() {
    // NVC record34: array of records with a further element constraint.
    let src = r#"
entity tb is end entity;
architecture t of tb is
  type rec is record
    x : bit_vector;
    y : natural;
  end record;
  type rec_array is array (natural range <>) of rec;
  type wrapper is record
    f : rec_array(1 to 3)(x(1 to 2));
  end record;
  signal s : wrapper;
begin
  process is
  begin
    s.f(1) <= (x => "10", y => 1);
    wait for 1 ns;
    assert s.f = (1 => ("10", 1), 2 to 3 => ("00", 0));
    s.f(2).x(1) <= '1';
    wait for 1 ns;
    assert s.f = (1 => ("10", 1), 2 => ("10", 0), 3 => ("00", 0));
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

#[test]
fn constrained_record_field_attr_in_slice() {
    // NVC signal25: `r.f'right` on a constrained record-field signal used in a slice.
    let src = r#"
entity tb is end entity;
architecture t of tb is
  type rec is record
    f : bit_vector;
  end record;
  signal v : bit_vector(1 to 3);
  signal r : rec(f(1 to 2));
begin
  v(1 to r.f'right) <= (others => '1');
  v(r.f'right + 1 to 3) <= (others => '0');
  process is
  begin
    wait for 1 ns;
    assert v = "110";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

#[test]
fn constrained_record_access_field_defaults_null() {
    // NVC record30: access fields of a constrained record default to null.
    let src = r#"
entity tb is end entity;
architecture t of tb is
  type int_ptr is access integer;
  type rec is record
    x : bit_vector;
    y : int_ptr;
  end record;
begin
  process is
    variable s : rec(x(1 to 3));
  begin
    assert s.x = "000";
    assert s.y = null;
    s.x := "101";
    assert s = (x => "101", y => null);
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 1_000_000_000);
}

#[test]
fn nested_integer_vector_element_constraint_defaults() {
    // NVC record38: nested record/array element constraints; integer_vector elems default to integer'left.
    let src = r#"
entity tb is end entity;
architecture t of tb is
  type rec1_t is record
    x : integer_vector;
  end record;
  type rec1_array is array (natural range <>) of rec1_t;
  type rec2_t is record
    a : rec1_array;
  end record;
begin
  process is
    variable v : rec2_t(a(1 to 2)(x(1 to 3)));
    constant k : rec2_t(a(1 to 2)(x(1 to 3))) := (a => (others => (x => (100, 200, 300))));
  begin
    assert v.a(1).x(1) = integer'left;
    v.a(1).x := (1, 2, 3);
    wait for 1 ns;
    assert v.a(1).x(2) = 2;
    v := (a => k.a);
    v.a(1).x(1) := 999;
    wait for 1 ns;
    assert k.a(1).x(1) = 100;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

#[test]
fn block_unconstrained_array_port_drives_actual() {
    // NVC record39: a block port is visible in the block body and an unconstrained
    // array port inherits bounds from the actual.
    let src = r#"
entity tb is end entity;
architecture t of tb is
  type t_rec is record
    x, y : integer;
  end record;
  type t_rec_array is array (natural range <>) of t_rec;
  signal s : t_rec_array(1 to 2);
begin
  b: block is
    port ( p : out t_rec_array );
    port map ( s );
  begin
    p <= ((1, 2), (3, 4));
  end block;
  process is
  begin
    wait for 1 ns;
    assert s = ((1, 2), (3, 4));
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

#[test]
fn formal_subtype_attr_variable() {
    // NVC record36: `variable rr : r'subtype` takes the actual's constrained subtype.
    let src = r#"
entity tb is end entity;
architecture t of tb is
  type rec is record
    s : string;
  end record;
  procedure test (r : inout rec) is
    variable rr : r'subtype;
  begin
    rr := r;
    for i in rr.s'range loop
      rr.s(i) := 'X';
    end loop;
    r := rr;
  end procedure;
begin
  process is
    variable r : rec(s(1 to 3));
  begin
    r := (s => "abc");
    test(r);
    assert r.s = "XXX";
    r.s := "foo";
    test(r);
    assert r.s = "XXX";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 1_000_000_000);
}

#[test]
fn object_subtype_attr_prefix_left() {
    // gna issue273: `av'subtype'left` is a value-attribute prefix, not only a
    // type mark. `'subtype` must intern as itself (not the `<attr>` placeholder)
    // and unwrap like `'base` so range attrs see the object.
    let src = r#"
entity tb is end entity;
architecture t of tb is
begin
  process is
    variable a  : integer range 7 downto 0;
    variable b  : a'subtype;
    variable av : bit_vector(7 downto 0);
    variable bv : av'subtype;
  begin
    b := 7;
    assert av'subtype'left = 7;
    assert av'subtype'right = 0;
    assert bv'left = 7;
    assert bv'right = 0;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 1_000_000_000);
}

#[test]
fn entity_and_subprogram_path_instance_name() {
    // NVC const9 / issue38: real `'path_name` / `'instance_name`, not the Int(0) stub.
    let src = r#"
package p is
  function f (i : bit) return integer;
end package p;
package body p is
  function f (i : bit) return integer is
  begin
    assert f'instance_name = ":work:p:f:";
    assert f'path_name = ":work:p:f:";
    return 0;
  end function f;
end package body p;

entity const9t is
  constant str : string := const9t'path_name;
end entity;
use work.p.all;
architecture test of const9t is
  function g (i : bit) return integer is
  begin
    assert g'instance_name = ":const9t(test):g:";
    assert g'path_name = ":const9t:g:";
    assert f'instance_name = ":work:p:f:";
    return 0;
  end function g;
begin
  process is
  begin
    report str;
    assert str = ":const9t:";
    assert f('1') = 0;
    assert g('1') = 0;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "const9t", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    let joined = out.join("\n");
    assert!(joined.contains(":const9t:") || out.iter().any(|l| l.contains(":const9t:")), "{out:?}");
    both(src, "const9t", 1_000_000_000);
}

#[test]
fn hier_path_name_entity_and_architecture_prefix() {
    let src = r#"
entity sub is end entity;
architecture s of sub is
begin
  process is
  begin
    assert sub'path_name = ":top:u:";
    assert s'path_name = ":top:u:";
    assert sub'instance_name = ":top(a):u@sub(s):";
    wait;
  end process;
end architecture;

entity top is end entity;
architecture a of top is
begin
  u: entity work.sub;
  process is
  begin
    assert top'path_name = ":top:";
    assert a'path_name = ":top:";
    assert top'instance_name = ":top(a):";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "top", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "top", 1_000_000_000);
}

#[test]
fn hier_path_name_block_and_child_objects() {
    let src = r#"
entity sub is end entity;
architecture s of sub is
  signal p : integer := 0;
begin
  process is
  begin
    assert p'path_name = ":top:s:p";
    assert p'instance_name = ":top(a):s@sub(s):p";
    wait;
  end process;
end architecture;

entity top is end entity;
architecture a of top is
  signal x : integer := 0;
begin
  b: block
    signal y : integer := 0;
  begin
    process is
    begin
      assert y'path_name = ":top:b:y";
      assert y'instance_name = ":top(a):b:y";
      assert b'instance_name = ":top(a):b:";
      wait;
    end process;
  end block;
  s: entity work.sub;
  process is
  begin
    assert x'path_name = ":top:x";
    assert x'instance_name = ":top(a):x";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "top", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "top", 1_000_000_000);
}

#[test]
fn hier_path_name_generate_labels() {
    let src = r#"
entity top is end entity;
architecture a of top is
begin
  g_if: if true generate
    process is
    begin
      assert g_if'path_name = ":top:g_if:";
      assert g_if'simple_name = "g_if";
      wait;
    end process;
  end generate;
  g_for: for i in 0 to 1 generate
    process is
    begin
      assert g_for'path_name = ":top:g_for(" & integer'image(i) & "):";
      assert g_for'simple_name = "g_for";
      wait;
    end process;
  end generate;
end architecture;
"#;
    let (errs, out) = run(src, "top", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "top", 1_000_000_000);
}

#[test]
fn hier_path_name_package_name_and_signal() {
    let src = r#"
package pack is
  signal x : integer := 0;
end package;

entity top is end entity;
use work.pack.all;
architecture a of top is
begin
  process is
  begin
    assert pack'instance_name = ":work:pack:";
    assert x'path_name = ":work:pack:x";
    assert x'instance_name = ":work:pack:x";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "top", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "top", 1_000_000_000);
}

#[test]
fn hier_path_name_recursive_instance() {
    let src = r#"
entity recur is
  generic (depth : natural);
end entity;
architecture a of recur is
begin
  base_g: if depth = 0 generate
    process is
    begin
      report recur'path_name;
      wait;
    end process;
  end generate;
  rec_g: if depth > 0 generate
    r1: entity work.recur generic map (depth => depth - 1);
    r2: entity work.recur generic map (depth => depth - 1);
  end generate;
end architecture;

entity top is end entity;
architecture a of top is
begin
  top_i: entity work.recur generic map (depth => 1);
end architecture;
"#;
    let (errs, out) = run(src, "top", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    let joined = out.join("\n");
    assert!(joined.contains(":top:top_i:rec_g:r1:"), "{out:?}");
    assert!(joined.contains(":top:top_i:rec_g:r2:"), "{out:?}");
    both(src, "top", 1_000_000_000);
}

#[test]
fn hier_path_name_process_var_and_package_formal() {
    // NVC issue1281: unlabeled process variable (`::`) and a package procedure formal.
    let src = r#"
use std.textio.all;
package test_pkg is
  procedure report_line(variable reported_line : inout line);
end package;
package body test_pkg is
  procedure report_line(variable reported_line : inout line) is
  begin
    assert reported_line'instance_name = ":work:test_pkg:report_line[line]:reported_line";
    report reported_line'instance_name;
  end procedure;
end package body;
use std.textio.all;
use work.test_pkg.all;
entity issue1281t is end entity;
architecture beh of issue1281t is
begin
  process
    variable v_line : line;
  begin
    assert v_line'instance_name = ":issue1281t(beh)::v_line";
    report v_line'instance_name;
    report_line(v_line);
    wait;
  end process;
end architecture beh;
"#;
    let (errs, out) = run(src, "issue1281t", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    let joined = out.join("\n");
    assert!(joined.contains(":issue1281t(beh)::v_line"), "{out:?}");
    assert!(
        joined.contains(":work:test_pkg:report_line[line]:reported_line"),
        "{out:?}"
    );
    both(src, "issue1281t", 1_000_000_000);
}

#[test]
fn hier_path_name_formal_and_arch_sub_local() {
    // NVC attr17: package-function formal wins over a same-named process variable;
    // architecture-procedure local constant carries the subprogram signature.
    let src = r#"
package pack is
  impure function func (x : integer) return integer;
end package;
package body pack is
  impure function func (x : integer) return integer is
  begin
    assert x'instance_name = ":work:pack:func[integer return integer]:x";
    report "A ~ " & x'instance_name;
    return x + 1;
  end function;
end package body;
entity attr17t is end entity;
use work.pack.all;
architecture arch of attr17t is
  procedure report_instance_name(x : in string) is
    constant val : integer := 0;
  begin
    assert val'instance_name = ":attr17t(arch):report_instance_name[string]:val";
    report "C ~ " & val'instance_name;
  end procedure;
begin
  tb : process
    variable x : integer := 0;
  begin
    x := func(x);
    report_instance_name("something");
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "attr17t", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    let joined = out.join("\n");
    assert!(
        joined.contains(":work:pack:func[integer return integer]:x"),
        "{out:?}"
    );
    assert!(
        joined.contains(":attr17t(arch):report_instance_name[string]:val"),
        "{out:?}"
    );
    both(src, "attr17t", 1_000_000_000);
}

#[test]
fn postponed_process_runs_after_last_delta() {
    // NVC wait30: a postponed process resumes only after the last delta of the time point.
    let src = r#"
entity wait30t is end entity;
architecture test of wait30t is
  signal x : natural;
begin
  process is
  begin
    x <= 1;
    x <= 5 after 1 ns;
    wait for 1 ns;
    x <= 6;
    wait for 0 ns;
    x <= 7;
    wait;
  end process;
  postponed process is
  begin
    assert x = 0;
    wait for 1 ns;
    assert x = 7;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "wait30t", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "wait30t", 2_000_000_000);
}

#[test]
fn hier_name_prefix_kinds() {
    // Signature-qualified subprogram (attr21), signal alias keeps its own name
    // (issue1427), process label (issue730), package-body constant (issue321),
    // component declaration (issue2875), and instance-label `'path_name` in a
    // generic map (issue730 G_PATH).
    let src = r#"
package pkg is
  function f return string;
end package;
package body pkg is
  constant c : natural := 5;
  function f return string is
  begin
    return c'path_name;
  end function;
end package body;

entity sub is
  generic (g : string);
end entity;
architecture a of sub is
begin
  process is
  begin
    assert g = ":tb:u1:";
    wait;
  end process;
end architecture;

entity tb is end entity;
use work.pkg.all;
architecture t of tb is
  signal clock : bit;
  alias aclock is clock;
  component comp is
  end component;
  function foo (x : integer) return boolean is
  begin
    return true;
  end function;
begin
  u1: entity work.sub generic map (g => u1'path_name);
  p1: process is
  begin
    assert foo [integer return boolean]'path_name = ":tb:foo:";
    assert foo [integer return boolean]'instance_name = ":tb(t):foo:";
    assert clock'path_name = ":tb:clock";
    assert aclock'path_name = ":tb:aclock";
    assert aclock'instance_name = ":tb(t):aclock";
    assert p1'path_name = ":tb:p1:";
    assert p1'instance_name = ":tb(t):p1:";
    assert f = ":work:pkg:c";
    assert comp'path_name = ":tb:comp:";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 1_000_000_000);
}

#[test]
fn user_attr_specs_follow_aliases() {
    // NVC issue1427: user attributes are keyed by (target, attr) and follow aliases
    // to the base object. 'simple_name / 'path_name / 'instance_name keep the alias name.
    let src = r#"
entity issue1427t is
end entity;
architecture arch of issue1427t is
  signal clock : bit;
  signal data  : bit_vector(7 downto 0);
  attribute hw_name : string;
  attribute hw_name of clock : signal is "pclk100";
  attribute hw_name of data  : signal is "data_bus";
  alias aclock is clock;
  alias adata  is data;
  alias aclock2 is aclock;
  alias adata2  is adata;
begin
  tb: process
  begin
    assert clock'hw_name  = "pclk100";
    assert aclock'hw_name = "pclk100";
    assert data'hw_name  = "data_bus";
    assert adata'hw_name = "data_bus";
    assert aclock2'hw_name = "pclk100";
    assert adata2'hw_name  = "data_bus";
    assert clock'simple_name   = "clock";
    assert aclock'simple_name  = "aclock";
    assert aclock2'simple_name = "aclock2";
    assert clock'instance_name   = ":issue1427t(arch):clock";
    assert aclock'instance_name  = ":issue1427t(arch):aclock";
    assert aclock2'instance_name = ":issue1427t(arch):aclock2";
    assert clock'path_name   = ":issue1427t:clock";
    assert aclock'path_name  = ":issue1427t:aclock";
    assert aclock2'path_name = ":issue1427t:aclock2";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "issue1427t", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "issue1427t", 1_000_000_000);
}

#[test]
fn user_attr_char_literal_target() {
    // NVC issue369: attribute spec of a character literal, selected through the process.
    let src = r#"
entity issue369t is end entity;
architecture foo of issue369t is
begin
  this_process: process
    type twovalue is ('0', '1');
    subtype string4 is string(1 to 4);
    attribute attr_a: string4;
    attribute attr_a of '1' : literal is "TRUE";
  begin
    assert this_process.'1''attr_a = "TRUE";
    assert this_process.'1''attr_a'right = 4;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "issue369t", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "issue369t", 1_000_000_000);
}

#[test]
fn user_attr_char_literal_prefix() {
    // NVC attr21: character-literal prefix with a signature.
    let src = r#"
entity attr21t is end entity;
architecture test of attr21t is
  type my_enum is ('1', '2');
  attribute test : string;
  attribute test of '1' [return my_enum] : literal is "hello";
begin
  p: process is
  begin
    assert '1' [return my_enum]'test = "hello";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "attr21t", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "attr21t", 1_000_000_000);
}

#[test]
fn user_attr_all_and_others_fallback() {
    // VESTS tc3101: `all` applies to every function; a specific name wins over `others`.
    let src = r#"
entity tc3101t is end entity;
architecture a of tc3101t is
  function one (par1 : integer) return integer is begin return par1; end;
  function two (par1 : integer) return integer is begin return par1; end;
  function three (par1 : integer) return integer is begin return par1; end;
  attribute attr1 : integer;
  attribute attr1 of all : function is 99;
  attribute attr2 : integer;
  attribute attr2 of three : function is 7;
  attribute attr2 of others : function is 2;
begin
  p: process is
  begin
    assert one'attr1 = 99;
    assert two'attr1 = 99;
    assert three'attr1 = 99;
    assert three'attr2 = 7;
    assert one'attr2 = 2;
    assert two'attr2 = 2;
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tc3101t", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tc3101t", 1_000_000_000);
}

#[test]
fn entity_user_attr_value_is_visible_from_selected_name() {
    // NVC issue197: `work.entity_attr'DELAY` is the constant declared on that entity.
    // The second design unit is named `tb` so `expect_legal_pass` elaborates it.
    let src = r#"
entity entity_attr is
  constant MIN_DELAY : NATURAL := 42;
  attribute DELAY : NATURAL;
  attribute DELAY of entity_attr : entity is MIN_DELAY;
end entity;
architecture foo of entity_attr is
begin
end architecture;

entity tb is
end entity;
architecture foe of tb is
  constant fumble : natural := work.entity_attr'DELAY;
begin
  alu_div_0: entity work.entity_attr;
  process
  begin
    assert fumble = 42;
    assert work.entity_attr'DELAY = 42;
    report "PASSED TEST: entity_user_attr_value_is_visible_from_selected_name";
    wait;
  end process;
end architecture;
"#;
    expect_legal_pass(src, "entity_user_attr_value_is_visible_from_selected_name");
}

#[test]
fn signal_as_generic_actual_relaxed() {
    // NVC issue983 (`relaxed`): a signal actual is bound to its static initial value.
    let mut opts = ElabOptions::new();
    opts.relaxed = true;
    let (errs, out) = run_with_opts(SIGNAL_GENERIC_SRC, "issue983t", false, 1_000_000_000, &opts)
        .unwrap_or_else(|e| panic!("elab errors in relaxed mode: {e}"));
    assert_eq!(errs, 0, "{out:?}");
    let (e2, o2) = run_with_opts(SIGNAL_GENERIC_SRC, "issue983t", true, 1_000_000_000, &opts)
        .unwrap_or_else(|e| panic!("elab errors in relaxed eval-only: {e}"));
    assert_eq!(e2, 0, "{o2:?}");
    assert_eq!(out, o2);
}

#[test]
fn signal_as_generic_actual_strict_is_error() {
    // Without --relaxed, a signal generic actual is illegal (globally static rule).
    let err = run_with_opts(
        SIGNAL_GENERIC_SRC,
        "issue983t",
        false,
        1_000_000_000,
        &ElabOptions::new(),
    )
    .expect_err("strict mode must reject a signal generic actual");
    assert!(
        err.contains("globally static") || err.contains("--relaxed") || err.contains("signal"),
        "unexpected strict error: {err}"
    );
}

#[test]
fn generic_subprogram_box_uses_user_to_string() {
    // NVC gensub5: `function to_string(...) is <>` must bind the user
    // `to_string` that returns `'image` ("idle"), not the builtin ("IDLE").
    let src = r#"
entity gensub5t is end entity;
architecture test of gensub5t is
    function f
        generic(type t; function to_string(x : t) return string is <>)
        parameter(value : t ; sfmt : string := "s")
        return string
    is
    begin
        return to_string(value) & sfmt;
    end function;

    type state_t is (IDLE, CHECKING, FOO, BAR);

    function to_string(x : state_t) return string is
    begin
        return state_t'image(x);
    end function;

    function f is new f generic map (t => state_t);
begin
    p1: process is
    begin
        assert to_string(idle) = "idle";
        assert f(idle) = "idles";
        assert f(foo) = "foos";
        wait;
    end process;
end architecture;
"#;
    let (errs, out) = run(src, "gensub5t", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "gensub5t", 1_000_000_000);
}

#[test]
fn user_to_string_hides_implicit_only_when_visible_homograph() {
    // IEEE 1076: a user `to_string` hides the implicit one only as a visible
    // homograph. A different-signature overload must not hide integer
    // `to_string`, and a declaration in an unused package is not visible.
    let src = r#"
package hidden is
  function to_string(x : integer) return string;
end package;
package body hidden is
  function to_string(x : integer) return string is
  begin
    return "HIDDEN";
  end function;
end package body;

package vis is
  function to_string(x : real) return string;
end package;
package body vis is
  function to_string(x : real) return string is
  begin
    return "REAL";
  end function;
end package body;

entity tshom is end entity;
use work.vis.all;
architecture test of tshom is
  type state_t is (IDLE, FOO);
  function to_string(x : state_t) return string is
  begin
    return "user-" & state_t'image(x);
  end function;
begin
  p1: process is
  begin
    assert to_string(5) = "5";
    assert to_string(idle) = "user-idle";
    assert to_string(1.0) = "REAL";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tshom", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tshom", 1_000_000_000);
}

#[test]
fn used_package_to_string_hides_matching_implicit() {
    // A visible user `to_string(integer)` is a homograph of the implicit one
    // and must hide it.
    let src = r#"
package visint is
  function to_string(x : integer) return string;
end package;
package body visint is
  function to_string(x : integer) return string is
  begin
    return "VISIBLE";
  end function;
end package body;

entity tsvis is end entity;
use work.visint.all;
architecture test of tsvis is
begin
  p1: process is
  begin
    assert to_string(5) = "VISIBLE";
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tsvis", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tsvis", 1_000_000_000);
}


#[test]
fn package_inst_in_package_body_binds_generic() {
    // NVC genpack9: `package inst is new pack1 generic map (n => 5)` lives in
    // pack2's body; `add` must see the instance generic, not 0.
    let src = r#"
package pack1 is
    generic (n : integer);
    function add (x : integer) return integer;
end package;
package body pack1 is
    function add (x : integer) return integer is
    begin
        return x + n;
    end function;
end package body;

package pack2 is
    procedure test;
end package;
package body pack2 is
    package inst is new work.pack1 generic map (n => 5);
    use inst.all;
    procedure test is
        variable v : integer := 5;
    begin
        assert add(2) = 7;
        assert add(v) = 10;
    end procedure;
end package body;

entity genpack9t is end entity;
use work.pack2.all;
architecture aa of genpack9t is
begin
    test;
end architecture;
"#;
    let (errs, out) = run(src, "genpack9t", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "genpack9t", 1_000_000_000);
}

#[test]
fn generic_procedure_actuals_resolve_overloads() {
    // NVC gensub6: overloaded `get_one`/`get_two` passed as generic procedure
    // actuals; wait-free calls must still see generic `n` and the mapped
    // interface procedures (`preal` / `pint`).
    let src = r#"
entity gensub6t is end entity;
architecture test of gensub6t is
    procedure proc
        generic (procedure preal(value : out real);
                 procedure pint(value : out integer))
        (x : out integer; y : out real) is
    begin
        preal(y);
        pint(x);
    end procedure;

    procedure get generic (type t; n : t) (x : out t) is
    begin
        x := n;
    end procedure;

    procedure get_one is new get generic map (t => integer, n => 1);
    procedure get_one is new get generic map (t => real, n => 1.0);

    procedure get_two is new get generic map (t => integer, n => 2);
    procedure get_two is new get generic map (t => real, n => 2.0);

    procedure proc_one is new proc generic map (get_one, get_one);
    procedure proc_two is new proc generic map (get_two, get_two);
begin
    p1: process is
        variable i : integer;
        variable r : real;
    begin
        proc_one(i, r);
        assert i = 1;
        assert r = 1.0;
        proc_two(i, r);
        assert i = 2;
        assert r = 2.0;
        wait;
    end process;
end architecture;
"#;
    let (errs, out) = run(src, "gensub6t", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "gensub6t", 1_000_000_000);
}



#[test]
fn record_generic_fields_used_in_ports_and_generates() {
    // NVC record18: a record generic is visible as fields at elab (`i(1 to r.y)`, `if r.z`).
    let src = r#"
package pack is
  type rec is record
    x : integer;
    y : integer;
    z : boolean;
  end record;
end package;
use work.pack.all;
entity sub is
  generic ( r : rec );
  port (
    i : in bit_vector(1 to r.y);
    o : out bit );
end entity;
architecture test of sub is
begin
  g1: if r.z generate
    o <= i(r.x);
  end generate;
  g2: if not r.z generate
    o <= '1';
  end generate;
end architecture;
entity tb is end entity;
use work.pack.all;
architecture test of tb is
  constant r1 : rec := (1, 2, true);
  constant r2 : rec := (0, 0, false);
  signal o1, o2 : bit;
begin
  sub1_i: entity work.sub generic map (r1) port map ( "10", o1 );
  sub2_i: entity work.sub generic map (r2) port map ( (others => '0'), o2 );
  process is
  begin
    wait for 1 ns;
    assert o1 = '1';
    assert o2 = '1';
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
}

#[test]
fn named_to_aggregate_equals_ascending_bit_vector() {
    // NVC record14: `(1 => '1', 2 to 4 => '0')` compared with `bit_vector(1 to 4)`
    // must use the left operand's ascending bounds, not a default downto packing.
    let src = r#"
entity tb is end entity;
architecture t of tb is
  signal s : bit_vector(1 to 4) := (others => '0');
begin
  process is
    variable y : bit_vector(1 to 4) := (others => '0');
  begin
    y(1) := '1';
    assert y = (1 => '1', 2 to 4 => '0');
    s(1) <= '1';
    wait for 1 ns;
    assert s = (1 => '1', 2 to 4 => '0');
    wait;
  end process;
end architecture;
"#;
    let (errs, out) = run(src, "tb", false, 2_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "tb", 2_000_000_000);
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

/// NVC record13: a resolution function on the record type is applied to each
/// driver's complete contribution; `sig.x <= 5` updates that field in p1's last
/// whole-record driving value, then resolve runs again.
#[test]
fn resolved_record_field_drive_resolves_whole_contribution() {
    let src = r#"
entity rec13t is end entity;
architecture test of rec13t is
    type rec is record
        t : character;
        x, y : integer;
    end record;
    type rec_array is array (positive range <>) of rec;
    function resolve(x : rec_array) return rec is
        variable r : rec := ('0', 0, 0);
    begin
        assert x'left = 1;
        assert x'right = x'length;
        for i in x'range loop
            r.x := r.x + x(i).x;
            r.y := r.y + x(i).y;
        end loop;
        return r;
    end function;
    subtype resolved_rec is resolve rec;
    signal sig : resolved_rec := ('0', 0, 0);
begin
    p1: process is
    begin
        sig <= ('a', 1, 2);
        wait for 1 ns;
        sig.x <= 5;
        wait;
    end process;
    p2: process is
    begin
        sig <= ('b', 4, 5);
        wait for 1 ns;
        assert sig = ('0', 5, 7);
        wait for 1 ns;
        assert sig = ('0', 9, 7);
        wait;
    end process;
end architecture;
"#;
    let (errs, out) = run(src, "rec13t", false, 3_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "rec13t", 3_000_000_000);
}

/// NVC issue1334: a resolution function on a record field (not the record type)
/// resolves that field's drivers independently.
#[test]
fn resolved_record_field_uses_element_resolution() {
    let src = r#"
entity iss1334t is end entity;
architecture test of iss1334t is
    function resolved_max (x : integer_vector) return integer is
        variable r : integer;
    begin
        for i in x'range loop
            r := maximum(r, x(i));
        end loop;
        return r;
    end function;
    type t_rec is record
        f : resolved_max integer;
    end record;
    signal s : t_rec;
begin
    s <= (f => 7);
    process is
    begin
        s.f <= 1;
        wait for 0 ns;
        assert s.f = 7;
        s.f <= 100;
        wait for 0 ns;
        assert s.f = 100;
        wait;
    end process;
end architecture;
"#;
    let (errs, out) = run(src, "iss1334t", false, 1_000_000_000);
    assert_eq!(errs, 0, "{out:?}");
    both(src, "iss1334t", 1_000_000_000);
}

/// NVC driver13: resolution of a record with a constrained `string` field.
/// The resolution function reads `input(i).vvc_name(1 to 5)`.
#[test]
fn resolved_record_string_field_contributions() {
    let src = r#"
entity drv13t is end entity;
architecture test of drv13t is
    type t_rec is record
        trigger : bit;
        vvc_name : string(1 to 20);
        idx : integer;
    end record;
    type t_rec_vec is array (natural range <>) of t_rec;
    function resolved(input : t_rec_vec) return t_rec is
        variable v_result : t_rec := input(input'low);
    begin
        for i in input'range loop
            assert input(i).vvc_name(1 to 5) = "hello"
                or input(i).vvc_name(1 to 5) = "world"
                or input(i).vvc_name(1 to 5) = (1 to 5 => NUL);
        end loop;
        return v_result;
    end function;
    subtype t_r is resolved t_rec;
    signal s : t_r;
begin
    p1: s <= ('0', ("hello", others => NUL), 1);
    p2: s <= ('1', ("world", others => NUL), 2);
end architecture;
"#;
    let (ee, eo) = run(src, "drv13t", true, 1_000_000_000);
    assert_eq!(ee, 0, "eval-only: {eo:?}");
    let (ve, vo) = run(src, "drv13t", false, 1_000_000_000);
    assert_eq!(ve, 0, "vm: {vo:?}");
    both(src, "drv13t", 1_000_000_000);
}

/// NVC `access9` pattern: overwrite access variables without `deallocate`.
/// Unreachable cells must be collected so live count stays bounded.
#[test]
fn access_heap_collects_unreachable_after_overwrite() {
    let src = r#"
entity access9t is end entity;
architecture test of access9t is
  type int_ptr is access integer;
  type rec;
  type rec_ptr is access rec;
  type rec is record
    p : int_ptr;
  end record;
begin
  process is
    variable p : rec_ptr;
    procedure do_test (variable p : inout rec_ptr) is
    begin
      p := new rec;
      p.p := new integer'(1);
    end procedure;
  begin
    for i in 1 to 80 loop
      for j in 1 to 40 loop
        do_test(p);
      end loop;
    end loop;
    wait;
  end process;
end architecture;
"#;
    let run_live = |eval_only: bool| -> (usize, usize, Vec<String>) {
        let mut db = SourceDb::new();
        let fid = db.add_file("nvc_conf.vhd", src.to_string());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "access9t", &ElabOptions::new())
            .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
        let mut sim = if eval_only {
            Simulator::new_eval_only(&design)
        } else {
            Simulator::new(&design)
        };
        sim.set_quiet(true);
        sim.run_until(1_000_000_000);
        (
            sim.state.errors,
            sim.state.heap.live_len(),
            sim.state.output_lines.clone(),
        )
    };
    // 80*40 iterations allocate two cells each (3200 recs + 3200 ints). Without GC
    // that is 6400 live cells; with GC the live set stays around the current record.
    const THRESHOLD: usize = forkline_sim::heap::ACCESS_GC_THRESHOLD;
    for eval_only in [false, true] {
        let (errs, live, lines) = run_live(eval_only);
        assert_eq!(errs, 0, "eval_only={eval_only} errors: {lines:?}");
        assert!(
            live <= THRESHOLD + 16,
            "eval_only={eval_only}: live access cells {live} exceeded GC bound {}",
            THRESHOLD + 16
        );
        assert!(
            live < 6400,
            "eval_only={eval_only}: live {live} looks like an uncollected leak"
        );
    }
}

/// NVC `genpack13`: a generic package declared inside another package is visible
/// after `use work.outer.all` and can be instantiated (`inner4.n`).
#[test]
fn nested_generic_package_in_package() {
    let src = r#"
package outer is
    package inner is
        generic ( n : integer );
    end package;
end package;

entity genpack13t is end entity;
use work.outer.all;
architecture test of genpack13t is
    package inner4 is new inner generic map ( 4 );
    package inner5 is new inner generic map ( 5 );
begin
    process is
    begin
        assert inner4.n = 4;
        assert inner5.n = 5;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "genpack13t", 1_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Assertion")), "{lines:?}");
}


/// NVC `genpack11` / `genpack16`: a package instantiation includes the package body,
/// so deferred constants defined there are visible on the instance.
#[test]
fn package_inst_includes_body_deferred_const() {
    let src = r#"
package pack is
    generic ( x : string := "foo" );
    constant s : string := x;
    constant k : integer;
    constant msg : string;
end package;
package body pack is
    constant k : integer := 42;
    constant msg : string := "hello";
end package body;

package pack2 is
    function get_str return string;
    constant kk : integer;
end package;
package body pack2 is
    package pack3 is new work.pack generic map (x => "bar");
    function get_str return string is
    begin
        return pack3.s;
    end function;
    constant kk : integer := pack3.k + 1;
end package body;

entity genpack11t is end entity;
use work.pack2.all;
architecture test of genpack11t is
    package i is new work.pack generic map ( 5 );
begin
    process is
    begin
        assert get_str = "bar";
        assert kk = 43;
        assert i.msg = "hello";
        assert i.k = 42;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "genpack11t", 1_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Assertion")), "{lines:?}");
}

/// Two package instances with the SAME name in different scopes must keep their own generics
/// (`pkg_inst_consts` used to be keyed globally by package name, so the last one won).
#[test]
fn same_named_package_instances_in_different_scopes() {
    let src = r#"
package g is
    generic ( n : integer );
    constant k : integer := n * 10;
    function get return integer;
end package;
package body g is
    function get return integer is begin return n; end function;
end package body;

entity leaf1 is end entity;
architecture a of leaf1 is
    package p is new work.g generic map ( 1 );
begin
    process is begin
        assert p.n = 1 report "leaf1 p.n=" & integer'image(p.n) severity failure;
        assert p.k = 10 report "leaf1 p.k=" & integer'image(p.k) severity failure;
        assert p.get = 1 report "leaf1 p.get" severity failure;
        wait;
    end process;
end architecture;

entity leaf2 is end entity;
architecture a of leaf2 is
    package p is new work.g generic map ( 2 );
begin
    process is begin
        assert p.n = 2 report "leaf2 p.n=" & integer'image(p.n) severity failure;
        assert p.k = 20 report "leaf2 p.k=" & integer'image(p.k) severity failure;
        assert p.get = 2 report "leaf2 p.get" severity failure;
        wait;
    end process;
end architecture;

entity same_pkg_t is end entity;
architecture t of same_pkg_t is
begin
    u1 : entity work.leaf1;
    u2 : entity work.leaf2;
end architecture;
"#;
    let lines = both(src, "same_pkg_t", 1_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// NVC `genpack16`: an entity's package generic formal (`generic (package p is new work.pack
/// generic map (<>))`) is aliased per instance to the actual package instance, including its
/// body constant; two instances of the entity with different actuals stay separate.
#[test]
fn package_generic_formal_aliases_actual_per_instance() {
    let src = r#"
package pack is
    generic ( g : integer );
    constant msg : string;
    constant gg : integer := g;
end package;
package body pack is
    constant msg : string := "hello";
end package body;

entity sub is
    generic ( package p is new work.pack generic map (<>) );
    port ( o : out integer );
end entity;
architecture test of sub is
begin
    process is
    begin
        assert p.msg = "hello" report "msg=" & p.msg severity failure;
        o <= p.gg;
        wait;
    end process;
end architecture;

entity genpack16t is end entity;
architecture test of genpack16t is
    package i5 is new work.pack generic map ( 5 );
    package i7 is new work.pack generic map ( 7 );
    signal s5, s7 : integer := 0;
begin
    u5: entity work.sub generic map ( i5 ) port map ( s5 );
    u7: entity work.sub generic map ( i7 ) port map ( s7 );
    check: process is
    begin
        wait for 1 ns;
        assert s5 = 5 report "s5=" & integer'image(s5) severity failure;
        assert s7 = 7 report "s7=" & integer'image(s7) severity failure;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "genpack16t", 1_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// An entity with an unconstrained array port takes its bounds from the parent's signal actual.
#[test]
fn unconstrained_entity_port_takes_actual_bounds() {
    let src = r#"
entity sub is port ( o : out string ); end entity;
architecture test of sub is begin
    process is begin o <= "hello"; wait; end process;
end architecture;
entity ucp is end entity;
architecture test of ucp is
    signal s : string(1 to 5);
begin
    u: entity work.sub port map ( s );
    process is begin
        wait for 1 ns;
        assert s = "hello" report "s=" & s severity failure;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "ucp", 1_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// The actual of a package generic formal must replace the uninstantiated
/// package scope before entity ports like `p.t` are elaborated. Otherwise a
/// `real` actual is stored as integer bits (NVC genpack17/18).
#[test]
fn package_generic_type_reaches_entity_ports() {
    let src = r#"
package adder is
    generic (type t;
             function "+" (a, b : t) return t is <>;
             function to_string (x : t) return string is <>);
    function add (x, y : t) return t;
end package;
package body adder is
    function add (x, y : t) return t is
    begin
        return x + y;
    end function;
end package body;

entity sub is
    generic ( package p is new work.adder generic map (<>) );
    port ( x, y : in p.t; z : out p.t );
end entity;
architecture test of sub is
begin
    z <= p.add(x, y);
end architecture;

entity top is end entity;
architecture test of top is
    signal xr, zr : real := 0.0;
    signal xi, zi : integer := 0;
    package real_adder is new work.adder generic map ( real );
    package int_adder is new work.adder generic map ( integer );
begin
    u1: entity work.sub generic map ( real_adder ) port map ( xr, xr, zr );
    u2: entity work.sub generic map ( int_adder ) port map ( xi, xi, zi );
    check: process is
    begin
        xr <= 1.0;
        wait for 1 ns;
        assert zr = 2.0 report "zr after 1.0" severity failure;
        xr <= 5.0;
        wait for 1 ns;
        assert zr = 10.0 report "zr after 5.0" severity failure;
        xi <= 8;
        wait for 1 ns;
        assert zi = 16 report "zi after 8" severity failure;
        xi <= 100;
        wait for 1 ns;
        assert zi = 200 report "zi after 100" severity failure;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "top", 5_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// NVC genpack17/18: a component declaration's package generic formal must be
/// in scope for port subtypes such as `p.t`.
#[test]
fn component_package_generic_type_reaches_ports() {
    let src = r#"
package adder is
    generic (type t;
             function "+" (a, b : t) return t is <>);
    function add (x, y : t) return t;
end package;
package body adder is
    function add (x, y : t) return t is
    begin
        return x + y;
    end function;
end package body;

package components is
    component sub_c is
        generic ( package p is new work.adder generic map (<>) );
        port ( x : in p.t; z : out p.t );
    end component;
end package;

entity sub is
    generic ( package p is new work.adder generic map (<>) );
    port ( x, y : in p.t; z : out p.t );
end entity;
architecture test of sub is
begin
    z <= p.add(x, y);
end architecture;

use work.components.all;
entity top is end entity;
architecture test of top is
    signal xr, zr : real := 0.0;
    package real_adder is new work.adder generic map ( real );
begin
    u1: sub_c generic map ( real_adder ) port map ( xr, zr );
    check: process is
    begin
        xr <= 1.0;
        wait for 1 ns;
        assert zr = 2.0 report "zr after 1.0" severity failure;
        wait;
    end process;
end architecture;

configuration cfg of top is
    for test
        for all : sub_c use entity work.sub
            port map ( x => x, y => x, z => z );
        end for;
    end for;
end configuration;
"#;
    let lines = both(src, "cfg", 5_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// NVC gentype9: a component type generic formal must be visible in the
/// component port list.
#[test]
fn component_type_generic_reaches_ports() {
    let src = r#"
entity sub is
    generic (
        type t;
        function "+" (a, b : t) return t is <> );
    port (
        x, y : in t;
        z : out t );
end entity;
architecture test of sub is
begin
    z <= x + y;
end architecture;

entity top is end entity;
architecture test of top is
    component sub is
        generic (
            type t;
            function "+" (a, b : t) return t is <> );
        port (
            cx : in t;
            cz : out t );
    end component;
    signal xr, zr : real := 0.0;
begin
    u1: sub generic map ( real ) port map ( xr, zr );
    check: process is
    begin
        xr <= 1.0;
        wait for 1 ns;
        assert zr = 2.0 report "zr after 1.0" severity failure;
        wait;
    end process;
end architecture;

configuration gentype9 of top is
    for test
        for all : sub use entity work.sub
            port map ( x => cx, y => cx, z => cz );
        end for;
    end for;
end configuration;
"#;
    let lines = both(src, "gentype9", 5_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// A configuration binding's port map associates entity formals with component
/// formals (`y => x`), so an instance that only maps `(x, z)` still wires `y`.
#[test]
fn config_port_map_wires_entity_formal_to_component_formal() {
    let src = r#"
entity sub is
    port ( x, y : in integer; z : out integer );
end entity;
architecture test of sub is
begin
    z <= x + y;
end architecture;

entity top is end entity;
architecture test of top is
    component sub is
        port ( x : in integer; z : out integer );
    end component;
    signal xs, zs : integer := 0;
begin
    u: sub port map ( xs, zs );
    check: process is
    begin
        xs <= 3;
        wait for 1 ns;
        assert zs = 6 report "zs=" & integer'image(zs) severity failure;
        wait;
    end process;
end architecture;

configuration cfg of top is
    for test
        for all : sub use entity work.sub
            port map ( x => x, y => x, z => z );
        end for;
    end for;
end configuration;
"#;
    let lines = both(src, "cfg", 2_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// NVC genpack12: signals in package instances are per-instance, including
/// library-level `use work.p1.all` and architecture-local `p2`/`p3` with
/// different generic widths.
#[test]
fn package_instance_signals_are_per_instance() {
    let src = r#"
package sigpack is
    generic (width : positive);
    signal s : bit_vector(1 to width);
    signal t : integer;
end package;

entity genpack12t is end entity;

package p1 is new work.sigpack generic map (3);
use work.p1.all;

architecture test of genpack12t is
    package p2 is new work.sigpack generic map (4);
    package p3 is new work.sigpack generic map (5);
begin
    s <= "110";
    t <= 5;
    p2.s <= "1010";
    p2.t <= 7;
    p3.s <= "11001";
    p3.t <= 3;
    check: process is
    begin
        wait for 1 ns;
        assert s = "110" report "p1.s" severity failure;
        assert p2.s = "1010" report "p2.s" severity failure;
        assert p3.s = "11001" report "p3.s" severity failure;
        assert t = 5 report "p1.t" severity failure;
        assert p2.t = 7 report "p2.t" severity failure;
        assert p3.t = 3 report "p3.t" severity failure;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "genpack12t", 1_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// NVC genpack19: `work.inst1.get_string` must call pack2's body (which
/// delegates to pack1, "hello"), not a later same-named `get_string` from
/// another package instance (`inst2` / pack4 → "world").
#[test]
fn package_qualified_function_uses_that_package_body() {
    let src = r#"
package pack1 is
    function get_string return string;
end package;
package body pack1 is
    constant s : string := "hello";
    function get_string return string is
    begin
        return s;
    end function;
end package body;

package pack2 is
    generic ( x : integer );
    function get_string return string;
end package;
package body pack2 is
    function get_string return string is
    begin
        return work.pack1.get_string;
    end function;
end package body;

package pack3 is
    function get_string return string;
end package;
package body pack3 is
    constant s : string := "world";
    function get_string return string is
    begin
        return s;
    end function;
end package body;

package pack4 is
    generic ( x : integer );
    function get_string return string;
end package;
package body pack4 is
    function get_string return string is
    begin
        return work.pack3.get_string;
    end function;
end package body;

package inst1 is new work.pack2 generic map ( 4 );

entity genpack19t is end entity;
architecture test of genpack19t is
    package inst2 is new work.pack4 generic map ( 6 );
begin
    check: process is
    begin
        assert work.inst1.get_string = "hello" report "i1=" & work.inst1.get_string severity failure;
        assert inst2.get_string = "world" report "i2=" & inst2.get_string severity failure;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "genpack19t", 1_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// NVC genpack8: each instance of a generic package with a protected shared
/// variable keeps its own object and generics (`integer` vs `real` counters).
#[test]
fn package_instance_protected_shared_vars_are_per_instance() {
    let src = r#"
package gen_counter_pt is
    generic ( type t; one, zero : t;
              function "+"(x, y : t) return t is <>;
              function "-"(x, y : t) return t is <> );
    type counter is protected
        procedure increment;
        procedure decrement;
        impure function value return t;
    end protected;
end package;
package body gen_counter_pt is
    type counter is protected body
        variable val : t := zero;
        procedure increment is begin val := val + one; end procedure;
        procedure decrement is begin val := val - one; end procedure;
        impure function value return t is begin return val; end function;
    end protected body;
end package body;

package gen_counter is
    generic ( type t; one, zero : t;
              function "+"(x, y : t) return t is <>;
              function "-"(x, y : t) return t is <> );
    package pt is new work.gen_counter_pt
        generic map ( t => t, one => one, zero => zero );
    shared variable var : pt.counter;
end package;

package int_counter is new work.gen_counter
    generic map ( t => integer, one => 1, zero => 0 );

use work.int_counter;
entity genpack8t is end entity;
architecture test of genpack8t is
    package real_counter is new work.gen_counter
        generic map (t => real, one => 1.0, zero => 0.0 );
begin
    main: process is
    begin
        assert int_counter.var.value = 0 report "i0" severity failure;
        int_counter.var.increment;
        int_counter.var.increment;
        int_counter.var.decrement;
        assert int_counter.var.value = 1 report "i1" severity failure;
        assert real_counter.var.value = 0.0 report "r0" severity failure;
        real_counter.var.increment;
        real_counter.var.increment;
        real_counter.var.decrement;
        assert real_counter.var.value = 1.0 report "r1" severity failure;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "genpack8t", 1_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// NVC genpack15: a package body may instantiate another generic package, and
/// a protected type in the outer body may declare a field of a protected type
/// from that nested instance (`data : array_pkg.t_array`). The nested object's
/// array must be sized from the outer instance's generics.
#[test]
fn nested_package_inst_protected_array_in_generic_package_body() {
    let src = r#"
package generic_array_pkg is
    generic ( type t; size : natural );
    type t_array is protected
        procedure set (i : integer; v : t);
        impure function get (i : integer) return t;
    end protected;
end package;

package body generic_array_pkg is
    type t_array is protected body
        type t_backing is array (1 to size) of t;
        variable data : t_backing;
        procedure set (i : integer; v : t) is
        begin
            data(i) := v;
        end procedure;
        impure function get (i : integer) return t is
        begin
            return data(i);
        end function;
    end protected body;
end package body;

package generic_stack_pkg is
    generic ( type t; size : natural );
    type t_stack is protected
        procedure push (v : t);
        impure function pop return t;
    end protected;
end package;

package body generic_stack_pkg is
    package array_pkg is new work.generic_array_pkg
        generic map ( t => t, size => size );
    type t_stack is protected body
        variable count : natural;
        variable data : array_pkg.t_array;
        procedure push (v : t) is
        begin
            count := count + 1;
            data.set(count, v);
        end procedure;
        impure function pop return t is
            variable r : t;
        begin
            r := data.get(count);
            count := count - 1;
            return r;
        end function;
    end protected body;
end package body;

entity e is end entity;
architecture a of e is
    package stack_pkg is new work.generic_stack_pkg
        generic map ( t => integer, size => 8 );
    shared variable stack : stack_pkg.t_stack;
begin
    process is
        variable x : integer;
    begin
        stack.push(1);
        stack.push(2);
        x := stack.pop;
        assert x = 2 report "pop1=" & integer'image(x) severity failure;
        x := stack.pop;
        assert x = 1 report "pop2=" & integer'image(x) severity failure;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "e", 1_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// NVC gensub7: several instantiations of a generic function with the same
/// name are resolved from the assignment target type, including same-named
/// types in different packages (`work.pa.ut` vs `work.pb.ut`).
#[test]
fn instantiated_generic_function_resolved_from_target_type() {
    let src = r#"
package pa is
    type ut is range 0 to 100;
end package;
package pb is
    type ut is range 0 to 100;
end package;

entity gensub7t is end entity;
architecture test of gensub7t is
    function generic_id
        generic ( type t; init : t )
        return t
    is
    begin
        return init;
    end function;

    function sum is new generic_id generic map ( t => work.pa.ut, init => 3 );
    function sum is new generic_id generic map ( t => work.pb.ut, init => 7 );
    function sum is new generic_id generic map ( t => integer, init => 11 );
    function sum is new generic_id generic map ( t => real, init => 13.0 );
begin
    process is
        variable xa : work.pa.ut;
        variable xb : work.pb.ut;
        variable iv : integer;
        variable rv : real;
    begin
        xa := sum;
        xb := sum;
        iv := sum;
        rv := sum;
        assert xa = 3 report "pa" severity failure;
        assert xb = 7 report "pb" severity failure;
        assert iv = 11 report "int" severity failure;
        assert rv = 13.0 report "real" severity failure;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "gensub7t", 1_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

/// Return-type-from-context may only break a tie. A uniquely better profile
/// (zero formals vs one defaulted formal) must still win when the assignment
/// target matches only the worse profile's return type.
#[test]
fn unique_profile_not_overridden_by_target_return_type() {
    let src = r#"
entity uniqovt is end entity;
architecture test of uniqovt is
    function f return integer is
    begin
        report "uniq-zero-arg";
        return 1;
    end function;
    function f (y : integer := 0) return bit is
    begin
        report "defaulted-bit";
        return '1';
    end function;
begin
    process is
        variable b : bit;
    begin
        b := f;
        wait;
    end process;
end architecture;
"#;
    match run_with_opts(src, "uniqovt", false, 1_000_000_000, &ElabOptions::new()) {
        Err(msg) => {
            // Unique integer `f` is selected, then the assignment is a type error.
            // That is the correct outcome; the defaulted bit overload must not be chosen.
            assert!(
                !msg.to_lowercase().contains("defaulted-bit"),
                "elab used the defaulted overload: {msg}"
            );
        }
        Ok((errs, lines)) => {
            let text = lines.join("\n");
            assert!(
                !text.contains("defaulted-bit"),
                "target type stole the unique overload: {lines:?} errs={errs}"
            );
            assert!(
                text.contains("uniq-zero-arg") || errs > 0,
                "expected unique zero-arg call or a type error, got {lines:?} errs={errs}"
            );
        }
    }
}

/// NVC access3/4/7: `new T` without a qualified initial value must default
/// the allocated object (`integer'left`, `null` for an access type, and
/// default elements of a constrained array), and slices of an access-to-array
/// must be writable.
#[test]
fn allocator_defaults_and_access_slices() {
    let src = r#"
entity access347t is end entity;
architecture test of access347t is
    type int_ptr is access integer;
    type int_ptr_ptr is access int_ptr;
    type int_vec is array (integer range <>) of integer;
    type int_vec_ptr is access int_vec;
    type int_ptr_array is array (integer range <>) of int_ptr;
    type int_ptr_array_ptr is access int_ptr_array;
begin
    process is
        variable i : int_ptr;
        variable p : int_vec_ptr;
        variable pp : int_ptr_ptr;
        variable pa : int_ptr_array_ptr;
    begin
        i := new integer;
        assert i.all = integer'left report "int default" severity failure;
        deallocate(i);
        i := new integer'(3);
        assert i.all = 3 report "int qual" severity failure;
        deallocate(i);

        p := new int_vec(1 to 10);
        assert p'length = 10 report "len" severity failure;
        assert p.all'low = 1 report "low" severity failure;
        assert p(1) = integer'left report "elem default" severity failure;
        p(1 to 3) := (1, 2, 3);
        assert p(1 to 3) = (1, 2, 3) report "slice wr" severity failure;
        assert p(2) = 2 report "index" severity failure;
        p.all(4 to 6) := (4, 5, 6);
        assert p.all(4) = 4 report "all slice" severity failure;
        deallocate(p);

        pp := new int_ptr;
        assert pp.all = null report "acc default" severity failure;
        pp.all := new integer'(4);
        assert pp.all.all = 4 report "acc acc" severity failure;
        deallocate(pp.all);
        deallocate(pp);

        pa := new int_ptr_array(1 to 3);
        assert pa.all = (null, null, null) report "acc arr default" severity failure;
        pa(1) := new integer'(6);
        assert pa(1).all = 6 report "acc arr elem" severity failure;
        deallocate(pa(1));
        deallocate(pa);
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "access347t", 1_000_000_000);
    assert!(lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")), "{lines:?}");
}

#[test]
fn length_mismatch_messages_use_nvc_wording() {
    let var_src = r#"
entity tb is end entity;
architecture a of tb is
begin
  process is
    variable a : bit_vector(1 to 4);
  begin
    a := "10101010";
    wait;
  end process;
end architecture;
"#;
    let sig_src = r#"
entity tb is end entity;
architecture a of tb is
  signal s : bit_vector(1 to 4);
begin
  process is
  begin
    s <= "10101010";
    wait;
  end process;
end architecture;
"#;
    for (src, want) in [
        (var_src, "value length 8 does not match variable A length 4"),
        (sig_src, "value length 8 does not match signal S length 4"),
    ] {
        for eval_only in [false, true] {
            let (errs, out) = run(src, "tb", eval_only, 10_000_000);
            assert!(errs > 0, "{out:?}");
            assert!(out.join("\n").contains(want), "eval_only={eval_only} {out:?}");
        }
    }
}

/// Runs `src` on the VM and eval-only paths; each must fail with `want` in its output.
fn expect_error_both(src: &str, want: &str) {
    for eval_only in [false, true] {
        let (errs, out) = run(src, "tb", eval_only, 10_000_000);
        assert!(errs > 0, "eval_only={eval_only}: expected error `{want}`, got {out:?}");
        assert!(out.join("\n").contains(want), "eval_only={eval_only}: want `{want}` in {out:?}");
        assert!(!out.iter().any(|l| l.contains("unreached")), "eval_only={eval_only}: {out:?}");
    }
}

#[test]
fn record_aggregate_field_length_must_match_constrained_field() {
    // bounds31: the field constraint uses a deferred constant, so the check is at run time.
    let prelude = r#"
package config is
    constant width : integer;
end package;
use work.config.all;
package types is
    type rec is record
        x : bit_vector(1 to width);
        y : integer;
    end record;
    type urec is record
        u : bit_vector;
    end record;
end package;
package body config is
    constant width : integer := 6;
end package body;
use work.types.all;
entity tb is end entity;
"#;
    let err_rhs = format!("{prelude}{}", r#"
architecture a of tb is
    signal r : rec;
begin
    process begin
        assert r.x'length = 6 report "len";
        assert r = (x => "000", y => 0) severity warning;
        report "unreached";
        wait;
    end process;
end architecture;
"#);
    expect_error_both(&err_rhs, "value length 3 does not match field X length 6");
    let err_lhs = format!("{prelude}{}", r#"
architecture a of tb is
begin
    process
        variable v : rec;
    begin
        if (x => "1111111", y => 0) /= v then report "ne"; end if;
        report "unreached";
        wait;
    end process;
end architecture;
"#);
    expect_error_both(&err_lhs, "value length 7 does not match field X length 6");
    // Matching length, and an unconstrained element of another length, are legal.
    let ok = format!("{prelude}{}", r#"
architecture a of tb is
    signal r : rec;
begin
    process
        constant c : urec := (u => "101");
    begin
        assert r = (x => "000000", y => integer'left) report "eq failed";
        assert c /= (u => "10") report "urec failed";
        report "done";
        wait;
    end process;
end architecture;
"#);
    for eval_only in [false, true] {
        let (errs, out) = run(&ok, "tb", eval_only, 10_000_000);
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        let all = out.join("\n");
        assert!(all.contains("done") && !all.contains("failed"), "eval_only={eval_only}: {out:?}");
    }
}

#[test]
fn record_subtype_field_length_is_checked_at_init() {
    // issue616: a record subtype's element constraints constrain each field.
    let src = r#"
library ieee; use ieee.numeric_std.all;
entity tb is end;
architecture a of tb is
  type cx_t is record re, im : signed; end record;
  subtype c16_t is cx_t( re(15 downto 0), im(15 downto 0) );
  constant c : c16_t := ( re => to_signed(1111, 17), im => to_signed(2222, 16) );
begin
  process begin report "unreached"; wait; end process;
end;
"#;
    expect_error_both(src, "value length 17 does not match target length 16");
}

#[test]
fn two_entities_can_each_declare_a_record_named_rec() {
    // Official record9: `sub` and the top entity both declare `type rec`.
    // Initializing `sub`'s integer field must not pick up the top entity's
    // bit_vector field subtypes (name-keyed map collision).
    let src = r#"
entity sub is
end entity;
architecture test of sub is
    type rec is record
        x : integer;
    end record;
    constant c : rec := (x => 2);
    signal ss : rec := c;
    function add1(x : integer) return integer is
    begin
        return x + 1;
    end function;
begin
    process is
        variable r : rec := c;
    begin
        r.x := add1(ss.x);
        assert r.x = 3;
        report "PASSED TEST: record9_two_recs";
        wait;
    end process;
end architecture;

entity tb is
end entity;
architecture test of tb is
    type rec is record
        x : bit_vector(1 to 3);
    end record;
    constant c : rec := (x => "101");
    signal s : rec := c;
begin
    uut: entity work.sub;
    s.x <= "111";
    process is
    begin
        assert s = c;
        wait for 1 ns;
        assert s = (x => "111");
        wait;
    end process;
end architecture;
"#;
    expect_legal_pass(src, "record9_two_recs");
}

#[test]
fn qualified_range_choice_slice_association_and_choice_length() {
    // bounds42: `(x'range => array)` is a slice association; a named unconstrained inner
    // aggregate is ascending (NATURAL), and its length must match the choice range.
    let body = |call: &str| {
        format!(
            r#"
library ieee; use ieee.std_logic_1164.all;
entity tb is end entity;
architecture a of tb is
    constant c1 : bit_vector(1 to 3) := "111";
    constant c2 : bit_vector(1 to 8) := X"00";
begin
    process
        procedure test (x : bit_vector) is
        begin
            report "t:" & to_string(bit_vector'(x'range => (3 downto 0 => '0', 7 downto 4 => '1')));
        end procedure;
        variable s : std_logic_vector(3 downto 0) := "1010";
    begin
        report "s:" & to_string(std_logic_vector'(s'range => s));
        report "f:" & to_string(bit_vector'(1 to 4 => '1'));
        report "d:" & to_string(bit_vector'(c2'range => (0 => '1', 1 to 7 => '0')));
        {call}
        report "end";
        wait;
    end process;
end architecture;
"#
        )
    };
    let ok = body("test(c2);");
    for eval_only in [false, true] {
        let (errs, out) = run(&ok, "tb", eval_only, 10_000_000);
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        let all = out.join("\n");
        for want in ["s:1010", "f:1111", "d:10000000", "t:00001111", "end"] {
            assert!(all.contains(want), "eval_only={eval_only}: want {want} in {out:?}");
        }
    }
    let bad = body("test(c1); report \"unreached\";");
    expect_error_both(&bad, "choice length 8 does not match expected length 3");
}

#[test]
fn variable_aggregate_target_splits_value_and_checks_length() {
    // bounds35/36: `(a, b) := v` assigns element by element; an array element target takes
    // its own length. A length mismatch is an error (with a source span for the snippet).
    let body = |stmt: &str| {
        format!(
            r#"
entity tb is end entity;
architecture a of tb is
begin
    process
        variable x : integer_vector(4 downto 0) := (1, 2, 3, 4, 5);
        variable y : integer_vector(1 downto 0);
        variable i0, i1 : integer;
        variable b : bit_vector(2 downto 0) := "110";
        variable p : bit_vector(1 downto 0);
        variable q : bit;
    begin
        (i1, i0) := x(1 downto 0);
        report "a:" & integer'image(i1) & integer'image(i0);
        (i1, y) := x(2 downto 0);
        report "b:" & integer'image(i1) & integer'image(y(1)) & integer'image(y(0));
        (q, p) := b;
        report "c:" & bit'image(q) & to_string(p);
        {stmt}
        report "end";
        wait;
    end process;
end architecture;
"#
        )
    };
    let ok = body("");
    for eval_only in [false, true] {
        let (errs, out) = run(&ok, "tb", eval_only, 10_000_000);
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        let all = out.join("\n");
        for want in ["a:45", "b:345", "c:'1'10", "end"] {
            assert!(all.contains(want), "eval_only={eval_only}: want {want} in {out:?}");
        }
    }
    expect_error_both(
        &body("i1 := 1; (i1, i0) := x(4 downto i1); report \"unreached\";"),
        "value length 4 does not match target length 2",
    );
    expect_error_both(
        &body("i1 := 1; (i1, y) := x(4 downto i1); report \"unreached\";"),
        "value length 4 does not match target length 3",
    );
}

#[test]
fn aggregate_target_with_array_of_arrays_value_takes_one_element_each() {
    // VESTS tc2460/tc2462 (NVC vests36): the value is an array whose elements are arrays,
    // so each target takes one element even though the targets are themselves arrays.
    let src = r#"
entity tb is end entity;
architecture a of tb is
    type ua is array (integer range <>) of character;
    subtype ca is ua(1 to 3);
    type aa is array (1 to 2) of ca;
    signal v, w : ca;
begin
    process
        variable x, y : ca;
    begin
        (v, w) <= aa'(('d', 'x', others => 'a'), ('p', 'q', 'r'));
        (x, y) := aa'((others => '$'), ('d', 'x', others => 'a'));
        wait for 1 ns;
        assert v = "dxa" and w = "pqr" report "signal failed";
        assert x = "$$$" and y = "dxa" report "variable failed";
        (w, v) <= (aa'((others => '$'), (others => '%')));
        wait for 1 ns;
        assert w = "$$$" and v = "%%%" report "others failed";
        report "done";
        wait;
    end process;
end architecture;
"#;
    for eval_only in [false, true] {
        let (errs, out) = run(src, "tb", eval_only, 10_000_000);
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        let all = out.join("\n");
        assert!(all.contains("done") && !all.contains("failed"), "eval_only={eval_only}: {out:?}");
    }
}

#[test]
fn signal_aggregate_target_splits_value_and_checks_length() {
    // bounds37: `(i1, y) <= x(...)` with `y` an array signal takes two elements for `y`.
    let body = |stmt: &str| {
        format!(
            r#"
entity tb is end entity;
architecture a of tb is
    signal x : integer_vector(4 downto 0) := (1, 2, 3, 4, 5);
    signal y : integer_vector(1 downto 0);
    signal i1 : integer;
begin
    process begin
        (i1, y) <= x(2 downto 0);
        wait for 1 ns;
        report "b:" & integer'image(i1) & integer'image(y(1)) & integer'image(y(0));
        {stmt}
        wait for 1 ns;
        report "end";
        wait;
    end process;
end architecture;
"#
        )
    };
    for eval_only in [false, true] {
        let (errs, out) = run(&body(""), "tb", eval_only, 10_000_000);
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        let all = out.join("\n");
        assert!(all.contains("b:345") && all.contains("end"), "eval_only={eval_only}: {out:?}");
    }
    expect_error_both(
        &body("(i1, y) <= x(4 downto 1); report \"unreached\";"),
        "value length 4 does not match target length 3",
    );
}

#[test]
fn delay_length_variable_rejects_negative_time() {
    // bounds28: `t := n * fs` with n = -5; NVC prints TIME bounds in the largest exact unit.
    let src = r#"
entity tb is end entity;
architecture a of tb is
    signal n : integer;
begin
    process
        variable t : delay_length;
        variable u : time;
    begin
        n <= 1;
        wait for 1 ns;
        t := n * ms;
        u := -n * ns;
        report "ok " & time'image(t) & " " & time'image(u);
        n <= -5;
        wait for 1 ns;
        t := n * fs;
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(
        src,
        "value -5 FS outside of DELAY_LENGTH range 0 HR to 9223372036854775807 FS for variable T",
    );
    for eval_only in [false, true] {
        let (_, out) = run(src, "tb", eval_only, 10_000_000);
        assert!(out.join("\n").contains("ok 1000000000000 fs -1000000 fs"), "eval_only={eval_only}: {out:?}");
    }
}

#[test]
fn constrained_time_subtype_variable_range_check() {
    let src = r#"
entity tb is end entity;
architecture a of tb is
    subtype short_t is time range 0 ns to 10 ns;
    signal n : integer := 20;
begin
    process
        variable s : short_t;
        variable u : time;
    begin
        s := 10 ns;
        u := n * ns;
        report "ok " & time'image(u);
        s := u;
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "value 20 NS outside of SHORT_T range 0 HR to 10 NS for variable S");
    for eval_only in [false, true] {
        let (_, out) = run(src, "tb", eval_only, 10_000_000);
        assert!(out.join("\n").contains("ok 20000000 fs"), "eval_only={eval_only}: {out:?}");
    }
}

#[test]
fn deep_legal_recursion_is_not_cut_off() {
    // A guard against runaway recursion must not reject legal recursion when the host has the
    // stack for it: the CLI raises the limit to CLI_MAX_CALL_DEPTH on its 512 MiB thread. This
    // test does the same on a 256 MiB thread.
    if cfg!(debug_assertions) {
        return;
    }
    let src = r#"
entity tb is end entity;
architecture a of tb is
    function sum(n : natural) return natural is
    begin
        if n = 0 then return 0; end if;
        return (n mod 7) + sum(n - 1);
    end function;
    procedure down(n : natural; r : inout natural) is
    begin
        if n > 0 then r := r + 1; down(n - 1, r); end if;
    end procedure;
begin
    process
        variable r : natural := 0;
    begin
        report "sum=" & integer'image(sum(3000));
        down(3000, r);
        report "down=" & integer'image(r);
        wait;
    end process;
end architecture;
"#;
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || {
            for eval_only in [false, true] {
                let (errs, out) = run_with_depth(src, "tb", eval_only, 10_000_000, 20000);
                assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
                let all = out.join("\n");
                assert!(all.contains("sum=8998") && all.contains("down=3000"), "eval_only={eval_only}: {out:?}");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn character_val_out_of_range_uses_nvc_wording() {
    // bounds6
    let src = r#"
entity tb is end entity;
architecture a of tb is
begin
    process
        variable i : integer;
        variable c : character;
    begin
        i := 32;
        wait for 1 ns;
        c := character'val(i);
        assert c = ' ' report "space failed";
        i := 1517262;
        wait for 1 ns;
        c := character'val(i);
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "value 1517262 outside of CHARACTER range NUL to '\u{ff}' for attribute 'VAL");
    for eval_only in [false, true] {
        let (_, out) = run(src, "tb", eval_only, 10_000_000);
        assert!(!out.join("\n").contains("space failed"), "eval_only={eval_only}: {out:?}");
    }
}

#[test]
fn process_variable_range_error_uses_nvc_wording() {
    let src = r#"
entity tb is end entity;
architecture a of tb is
    signal s : integer := 9;
begin
    process
        variable k : integer range 0 to 7 := 0;
    begin
        wait for 1 ns;
        k := s;
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "value 9 outside of INTEGER range 0 to 7 for variable K");
}

#[test]
fn subprogram_local_range_checks() {
    // Initializer and assignment of a function-local `natural`, from VM and interpreter callers.
    expect_error_both(
        r#"
entity tb is end entity;
architecture a of tb is
  function f(x : integer) return integer is
    variable r : natural := x;
  begin return r + 1; end function;
begin
  process is
    variable y : integer;
  begin
    y := f(2);
    report integer'image(f(-1));
    report "unreached";
    wait;
  end process;
end architecture;
"#,
        "value -1 outside of NATURAL range 0 to 2147483647 for variable R",
    );
    expect_error_both(
        r#"
entity tb is end entity;
architecture a of tb is
  subtype small is integer range 0 to 5;
  function h(x : integer) return integer is
    variable r : small;
  begin r := x; return r; end function;
begin
  process is
    variable y : integer;
  begin
    y := h(3);
    y := h(6);
    report "unreached";
    wait;
  end process;
end architecture;
"#,
        "value 6 outside of SMALL range 0 to 5 for variable R",
    );
}

#[test]
fn provably_in_range_store_skips_stay_sound() {
    // Loop variable wider than the target: still checked.
    expect_error_both(
        r#"
entity tb is end entity;
architecture a of tb is
  function f(n : integer) return integer is
    variable r : natural := 0;
  begin
    for i in -2 to 3 loop r := i; end loop;
    return r;
  end function;
begin
  process is
  begin
    report integer'image(f(1));
    report "unreached";
    wait;
  end process;
end architecture;
"#,
        "value -2 outside of NATURAL range 0 to 2147483647 for variable R",
    );
    // Copy from a local of a wider subtype: still checked.
    expect_error_both(
        r#"
entity tb is end entity;
architecture a of tb is
  function g(x : integer) return integer is
    variable w : integer range -5 to 5 := 0;
    variable r : natural := 0;
  begin
    w := x; r := w; return r;
  end function;
begin
  process is
    variable y : integer;
  begin
    y := g(2);
    y := g(-1);
    report "unreached";
    wait;
  end process;
end architecture;
"#,
        "value -1 outside of NATURAL range 0 to 2147483647 for variable R",
    );
    // A store reached from two paths (jump target): the in-range literal on one path
    // must not hide the out-of-range value on the other.
    expect_error_both(
        r#"
entity tb is end entity;
architecture a of tb is
  function h(x : integer; b : boolean) return integer is
    variable r : natural := 0;
  begin
    if b then r := x; else r := 1; end if;
    return r;
  end function;
begin
  process is
    variable y : integer;
  begin
    y := h(-3, false);
    y := h(-3, true);
    report "unreached";
    wait;
  end process;
end architecture;
"#,
        "value -3 outside of NATURAL range 0 to 2147483647 for variable R",
    );
}

#[test]
fn provably_in_range_stores_run_clean() {
    // Same-subtype copies, narrower loop variables, in-range literals and 'LENGTH.
    let src = r#"
entity tb is end entity;
architecture a of tb is
  type iv is array (natural range <>) of integer;
  function f(v : iv) return integer is
    variable n, m : natural := 0;
    variable p : positive := 1;
  begin
    n := v'length; m := n; p := 7;
    for i in 1 to 4 loop m := i; p := i; end loop;
    return n + m + p;
  end function;
begin
  process is
  begin
    report "sum=" & integer'image(f((1, 2, 3)));
    wait;
  end process;
end architecture;
"#;
    for eval_only in [false, true] {
        let (errs, out) = run(src, "tb", eval_only, 10_000_000);
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        assert!(out.join("\n").contains("sum=11"), "eval_only={eval_only}: {out:?}");
    }
}

#[test]
fn character_indexed_arrays_bounds_images_and_choice_errors() {
    // 'LENGTH / 'LEFT image of a character-indexed array, control literals, VM and interpreter.
    let src = r#"
entity tb is end entity;
architecture a of tb is
  type char_map is array (character range <>) of integer;
  subtype a_to_c is char_map('a' to 'c');
  function f(right : character) return integer is
    variable r : a_to_c := ('a' to right => 1);
  begin
    report "len=" & integer'image(r'length) & " l=" & character'image(r'left) & " r=" & character'image(r'right);
    return r('a') + r('b') + r('c');
  end function;
begin
  process is
    variable c : character := DEL;
  begin
    report "sum=" & integer'image(f('c')) & " c=" & character'image(c) & " p=" & integer'image(character'pos(c));
    wait;
  end process;
end architecture;
"#;
    for eval_only in [false, true] {
        let (errs, out) = run(src, "tb", eval_only, 10_000_000);
        let all = out.join("\n");
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        assert!(all.contains("len=3 l='a' r='c'"), "eval_only={eval_only}: {out:?}");
        assert!(all.contains("sum=3 c=del p=127"), "eval_only={eval_only}: {out:?}");
    }
    // A choice range beyond the subtype is an index error naming the character images.
    expect_error_both(
        r#"
entity tb is end entity;
architecture a of tb is
  type char_map is array (character range <>) of integer;
  function f(right : character) return integer is
    subtype a_to_c is char_map('a' to 'c');
    variable r : a_to_c := ('a' to right => 1);
  begin return r('a'); end function;
  signal n : character := 'c';
begin
  process is
    variable y : integer;
  begin
    y := f(n);
    n <= DEL;
    wait for 1 ns;
    y := f(n);
    report "unreached";
    wait;
  end process;
end architecture;
"#,
        "index DEL outside of CHARACTER range 'a' to 'c'",
    );
}

#[test]
fn process_and_subprogram_local_enum_literals_and_enum_index_images() {
    let src = r#"
entity tb is end entity;
architecture a of tb is
  function f return integer is
    type fenum is (f_one, f_two, f_three);
    type fua is array (fenum range <>) of integer;
    subtype fia is fua(f_one to f_two);
    variable m : fia := (1, 2);
    variable x : fenum := f_two;
  begin
    report "f:" & fenum'image(x) & " " & fenum'image(m'right);
    return m(f_two);
  end function;
begin
  process
    type em is (e0, e1, e2, e3);
    type emap is array (em range <>) of integer;
    variable s : emap(e1 to e3) := (others => 1);
    variable x : em := e2;
  begin
    report "p:" & em'image(x) & " " & em'image(s'left) & " " & integer'image(s'length) & " " & integer'image(em'pos(e3));
    report "r=" & integer'image(f);
    wait;
  end process;
end architecture;
"#;
    for eval_only in [false, true] {
        let (errs, out) = run(src, "tb", eval_only, 10_000_000);
        let all = out.join("\n");
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        for want in ["p:e2 e1 3 3", "f:f_two f_two", "r=2"] {
            assert!(all.contains(want), "eval_only={eval_only}: want {want} in {out:?}");
        }
    }
}

#[test]
fn local_enum_literals_in_process_and_package_body_subprograms() {
    let src = r#"
package p3 is
  function pf return integer;
end package;
package body p3 is
  function pf return integer is
    type penum is (p_one, p_two, p_three);
    variable x : penum := p_three;
  begin
    report "pf:" & penum'image(x);
    return penum'pos(x);
  end function;
end package body;
use work.p3.all;
entity tb is end entity;
architecture a of tb is
begin
  process
    function qf return integer is
      type qenum is (q_one, q_two);
      type qa is array (qenum range <>) of integer;
      variable m : qa(q_one to q_two) := (5, 7);
      variable x : qenum := q_two;
    begin
      report "qf:" & qenum'image(x) & " " & qenum'image(m'right);
      return m(q_two);
    end function;
  begin
    report "r=" & integer'image(qf) & " " & integer'image(pf);
    wait;
  end process;
end architecture;
"#;
    for eval_only in [false, true] {
        let (errs, out) = run(src, "tb", eval_only, 10_000_000);
        let all = out.join("\n");
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        for want in ["qf:q_two q_two", "pf:p_three", "r=7 2"] {
            assert!(all.contains(want), "eval_only={eval_only}: want {want} in {out:?}");
        }
    }
}

#[test]
fn enum_type_conversion_to_itself_keeps_the_value() {
    // vests tc2524 (process-local type) and an architecture-level type.
    let src = r#"
entity tb is end entity;
architecture a of tb is
  type archg is (a1, a2);
begin
  process
    type grapes is (sweet, sour);
    variable green : grapes;
    variable ag : archg;
  begin
    green := grapes(sour);
    ag := archg(a2);
    assert green = sour and ag = a2 report "bad" severity error;
    report grapes'image(green) & " " & archg'image(ag) & " " & grapes'image(grapes(sweet));
    wait;
  end process;
end architecture;
"#;
    for eval_only in [false, true] {
        let (errs, out) = run(src, "tb", eval_only, 10_000_000);
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        assert!(out.join("\n").contains("sour a2 sweet"), "eval_only={eval_only}: {out:?}");
    }
}

#[test]
fn positional_init_of_process_local_enum_indexed_array_is_not_an_index_error() {
    // vests tc2000: bounds named by literals of a process-local enumeration type.
    let src = r#"
entity tb is end entity;
architecture a of tb is
begin
  process
    type enum is (one, two, three);
    type ua is array (enum range <>) of integer;
    subtype ia is ua(one to two);
    variable m : ia := (1, 2);
  begin
    assert m = ia'(1, 2) report "bad" severity error;
    report "done";
    wait;
  end process;
end architecture;
"#;
    for eval_only in [false, true] {
        let (errs, out) = run(src, "tb", eval_only, 10_000_000);
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        assert!(out.join("\n").contains("done"), "eval_only={eval_only}: {out:?}");
    }
}

#[test]
fn nested_procedure_keeps_process_variable_range_and_shadowing() {
    let src = r#"
entity tb is end entity;
architecture a of tb is
begin
  process is
    variable v : natural := 3;
    variable k : integer range 0 to 7 := 0;
    procedure setv(x : integer) is
    begin v := x; end procedure;
    procedure shadow(x : integer) is
      variable k : integer := 0;
    begin k := x; end procedure;
  begin
    shadow(-100);
    report "shadow ok";
    setv(5);
    setv(-1);
    report "unreached";
    wait;
  end process;
end architecture;
"#;
    for eval_only in [false, true] {
        let (errs, out) = run(src, "tb", eval_only, 10_000_000);
        let j = out.join("\n");
        assert!(errs > 0 && j.contains("shadow ok"), "{out:?}");
        assert!(j.contains("value -1 outside of NATURAL range 0 to 2147483647 for variable V"), "{out:?}");
        assert!(!j.contains("unreached"), "{out:?}");
    }
}

#[test]
fn real_subtype_range_and_negative_exponent() {
    expect_error_both(
        r#"
entity tb is end entity;
architecture a of tb is
  subtype my_real is real range 0.0 to 10.0;
begin
  process is
    variable r : my_real := 5.0;
  begin
    r := r * 2.0;
    r := r + 0.00001;
    report "unreached";
    wait;
  end process;
end architecture;
"#,
        "value 10.00001 outside of MY_REAL range 0 to 10 for variable R",
    );
    expect_error_both(
        r#"
entity tb is end entity;
architecture a of tb is
  signal s : integer := -1;
begin
  process is
  begin
    wait for 1 ns;
    assert 2 ** s = 0;
    report "unreached";
    wait;
  end process;
end architecture;
"#,
        "negative exponent -1 only allowed for floating-point types",
    );
}

#[test]
fn null_range_element_access_is_an_index_error() {
    for (decl, acc) in [
        ("bit_vector(0 to -1)", "b := v(0);"),
        ("bit_vector(0 to -1)", "v(0) := b;"),
        ("bit_vector(1 to 0)", "b := v(1);"),
        ("bit_vector(1 to 0)", "v(1) := b;"),
    ] {
        let src = format!(
            r#"
entity tb is end entity;
architecture a of tb is
begin
  process is
    variable v : {decl};
    variable b : bit;
  begin
    {acc}
    report "unreached";
    wait;
  end process;
end architecture;
"#
        );
        let r = if decl.contains("0 to -1") { "0 to -1" } else { "1 to 0" };
        let i = if decl.contains("0 to -1") { "0" } else { "1" };
        expect_error_both(&src, &format!("index {i} outside of NATURAL range {r}"));
    }
    // Null-range array signal: read and write, both engines.
    for acc in ["report integer'image(s(k));", "s(k) <= 5;"] {
        let src = format!(
            r#"
entity tb is end entity;
architecture a of tb is
  type int_vec is array (natural range <>) of integer;
  signal s : int_vec(1 to 0);
  signal k : integer := 1;
begin
  process is
  begin
    wait for 1 ns;
    {acc}
    report "unreached";
    wait;
  end process;
end architecture;
"#
        );
        expect_error_both(&src, "index 1 outside of INTEGER range 1 to 0");
    }
}

#[test]
fn null_range_bit_vector_signal_index_is_an_error() {
    // NVC issue734: a null-range bit_vector signal is padded to one byte, so an
    // element access must still be an index error (logical length, not pad).
    let downto_src = r#"
entity tb is end entity;
architecture a of tb is
  signal val : bit_vector(0 downto 1);
begin
  process is
    variable n : integer := 0;
    variable b : bit;
  begin
    wait for 1 ns;
    val(n) <= '0';
    b := val(n);
    report "unreached";
    wait;
  end process;
end architecture;
"#;
    expect_error_both(downto_src, "index 0 outside of INTEGER range 0 downto 1");

    let read_src = r#"
entity tb is end entity;
architecture a of tb is
  signal val : bit_vector(0 downto 1);
begin
  process is
    variable n : integer := 0;
    variable b : bit;
  begin
    wait for 1 ns;
    b := val(n);
    report "unreached";
    wait;
  end process;
end architecture;
"#;
    expect_error_both(read_src, "index 0 outside of INTEGER range 0 downto 1");

    let to_src = r#"
entity tb is end entity;
architecture a of tb is
  signal val : bit_vector(1 to 0);
begin
  process is
    variable n : integer := 1;
  begin
    wait for 1 ns;
    val(n) <= '0';
    report "unreached";
    wait;
  end process;
end architecture;
"#;
    expect_error_both(to_src, "index 1 outside of INTEGER range 1 to 0");
}

#[test]
fn index_error_names_declared_index_types() {
    // Integer-typed index name -> INTEGER; literal index -> the array's index subtype.
    let mk = |idx_decl: &str, acc: &str| {
        format!(
            r#"
entity tb is end entity;
architecture a of tb is
  type int_vec is array (natural range <>) of integer;
begin
  process is
    variable v : int_vec(1 to 10) := (others => 0);
    {idx_decl}
  begin
    {acc}
    report "unreached";
    wait;
  end process;
end architecture;
"#
        )
    };
    expect_error_both(
        &mk("variable k : integer := 602;", "v(k) := 1;"),
        "index 602 outside of INTEGER range 1 to 10",
    );
    expect_error_both(&mk("", "v(11) := 1;"), "index 11 outside of NATURAL range 1 to 10");
    // Loop index (no declared type): NVC names the base type of the index subtype.
    expect_error_both(
        &mk("", "for i in 9 to 11 loop v(i) := 1; end loop;"),
        "index 11 outside of INTEGER range 1 to 10",
    );
}

#[test]
fn two_dimensional_index_error_names_base_index_type() {
    // bounds38: `x(i, j)` with loop indices over a swapped-dimension result: the first index
    // is out of x's first dimension; NVC says INTEGER (base of `natural range <>`).
    let src = r#"
entity tb is end entity;
architecture a of tb is
    type int_vec_2d is array (natural range <>, natural range <>) of integer;
    function double (x : in int_vec_2d) return int_vec_2d is
        variable result : int_vec_2d(x'range(2), x'range(1));
    begin
        for i in result'range(1) loop
            for j in result'range(2) loop
                result(i, j) := x(i, j) * 2;
            end loop;
        end loop;
        return result;
    end function;
    signal s3, s4 : int_vec_2d(1 to 2, 5 to 7) := (others => (others => 0));
begin
    p2: s4 <= double(s3);
end architecture;
"#;
    expect_error_both(src, "index 5 outside of INTEGER range 1 to 2");
    // The snippet points at the failing index (`i` in `x(i, j)`), not an `(init)` error.
    for eval_only in [false, true] {
        let (out, spans) = run_spans(src, "tb", eval_only, 10_000_000);
        assert_eq!(spans, vec!["i".to_owned()], "eval_only={eval_only}: {out:?}");
        assert!(!out.join("\n").contains("(init)"), "eval_only={eval_only}: {out:?}");
    }
}

/// Like `run`, but also returns the source text each runtime error points at.
fn run_spans(src: &str, top: &str, eval_only: bool, fs: u64) -> (Vec<String>, Vec<String>) {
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
    let spans = sim
        .state
        .error_spans
        .iter()
        .map(|(_, sp)| src[sp.start as usize..sp.end as usize].to_owned())
        .collect();
    (sim.state.output_lines.clone(), spans)
}

#[test]
fn record_element_signal_length_error_points_at_element_value() {
    // bounds32: `s <= (x => v(1 to n))` with `s.x` constrained to 3 elements. NVC reports
    // `value length 4 does not match target length 3` and points the snippet at `v(1 to n)`,
    // both for a process statement and for a concurrent assignment.
    let seq = "s.x <= \"101\";\n        wait for 1 ns;\n        assert s = (x => \"101\");\n        s <= (x => v(1 to n));";
    for (stmt, conc) in [(seq, ""), ("", "s <= (x => v(1 to n));")] {
        let src = format!(
            r#"
entity tb is end entity;
architecture a of tb is
    type rec is record
        x : bit_vector;
    end record;
    signal s : rec(x(1 to 3));
    signal n : integer := 4;
    signal v : bit_vector(1 to 10) := (others => '1');
begin
    {conc}
    process
    begin
        {stmt}
        wait for 1 ns;
        wait;
    end process;
end architecture;
"#
        );
        let mut seen = Vec::new();
        for eval_only in [false, true] {
            let (out, spans) = run_spans(&src, "tb", eval_only, 10_000_000);
            let all = out.join("\n");
            assert!(
                all.contains("value length 4 does not match target length 3"),
                "conc={conc:?} eval_only={eval_only}: {out:?}"
            );
            assert_eq!(spans, vec!["v(1 to n)".to_owned()], "conc={conc:?} eval_only={eval_only}: {out:?}");
            seen.push(out);
        }
        assert_eq!(seen[0], seen[1], "vm output differs from eval-only");
    }
}

#[test]
fn in_port_actual_length_error_names_actual_and_formal() {
    // bounds44: `p => inertial get_bits('1', 5)` into a 2-element `in` port. NVC reports
    // `actual length 5 does not match formal length 2` and points the snippet at the formal.
    let src = r#"
entity tb is end entity;
architecture a of tb is
    function get_bits(b : bit; n : natural) return bit_vector is
    begin
        return (1 to n => b);
    end function;
begin
    b: block is
        port ( p : in bit_vector(1 to 2) );
        port map ( p => inertial get_bits('1', 5) );
    begin
    end block;
end architecture;
"#;
    let mut seen = Vec::new();
    for eval_only in [false, true] {
        let (out, spans) = run_spans(src, "tb", eval_only, 10_000_000);
        assert!(
            out.join("\n").contains("actual length 5 does not match formal length 2"),
            "eval_only={eval_only}: {out:?}"
        );
        assert_eq!(spans, vec!["p".to_owned()], "eval_only={eval_only}: {out:?}");
        seen.push(out);
    }
    assert_eq!(seen[0], seen[1], "vm output differs from eval-only");
}

#[test]
fn range_attribute_with_dimension_in_index_constraint() {
    // bounds38: `variable r : t2d(x'range(2), x'range(1))` swaps the dimensions; 'range(N)
    // and 'reverse_range(N) must take dimension N, not dimension 1.
    let src = r#"
entity tb is end entity;
architecture a of tb is
    type int_vec_2d is array (natural range <>, natural range <>) of integer;
    function f (x : in int_vec_2d) return integer is
        variable r : int_vec_2d(x'range(2), x'reverse_range(1));
    begin
        report "r1=" & integer'image(r'left(1)) & ".." & integer'image(r'right(1))
             & " r2=" & integer'image(r'left(2)) & ".." & integer'image(r'right(2));
        for j in x'range(2) loop
            report "j=" & integer'image(j);
        end loop;
        return 0;
    end function;
    signal s : int_vec_2d(1 to 2, 5 to 7) := (others => (others => 0));
begin
    process
        variable v : integer;
    begin
        v := f(s);
        wait;
    end process;
end architecture;
"#;
    let out = both(src, "tb", 10_000_000).join("\n");
    for want in ["r1=5..7 r2=2..1", "j=5", "j=7"] {
        assert!(out.contains(want), "want {want} in {out}");
    }
}

/// Like `run`, but returns the NVC call trace of the runtime error.
fn run_trace(src: &str, top: &str, eval_only: bool) -> (Vec<String>, Vec<String>) {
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
    sim.run_until(10_000_000);
    let trace = sim.state.error_trace.clone().map(|(_, f)| f).unwrap_or_default();
    (sim.state.output_lines.clone(), trace)
}

#[test]
fn runtime_error_call_trace_names_the_right_overload_and_instance() {
    // Expected traces are NVC 1.x output for the same design. Two overloads of `f` share a
    // name, and `g5` is an instance of generic `g` (NVC prints instances without signature).
    let mk = |stmt: &str| {
        format!(
            r#"
entity tb is end entity;
architecture a of tb is
    function f (x : integer) return integer is
        variable r : natural;
    begin
        r := x;
        return r;
    end function;
    function f (x : bit_vector) return integer is
        variable r : natural;
    begin
        r := -x'length;
        return r;
    end function;
    function g generic (n : integer) (x : integer) return integer is
        variable r : natural;
    begin
        r := x - n;
        return r;
    end function;
    function g5 is new g generic map (n => 5);
    procedure p (v : integer; b : bit_vector) is
        variable t : integer;
    begin
        t := f(v);
        t := f(b);
        t := g5(v);
    end procedure;
begin
    main: process
        variable t : integer;
    begin
        {stmt}
        wait;
    end process;
end architecture;
"#
        )
    };
    let cases: [(&str, &[&str]); 3] = [
        ("t := f(1); t := f(\"1\");", &["Function F [BIT_VECTOR return INTEGER]", "Process :tb:main"]),
        ("t := f(1); t := g5(1);", &["Function G5", "Process :tb:main"]),
        (
            "p(1, \"1\");",
            &["Function F [BIT_VECTOR return INTEGER]", "Procedure P [INTEGER, BIT_VECTOR]", "Process :tb:main"],
        ),
    ];
    for (stmt, want) in cases {
        let src = mk(stmt);
        let (vm_out, vm_tr) = run_trace(&src, "tb", false);
        let (ev_out, ev_tr) = run_trace(&src, "tb", true);
        assert_eq!(vm_tr, want, "vm trace for `{stmt}`: {vm_out:?}");
        assert_eq!(ev_tr, want, "eval trace for `{stmt}`: {ev_out:?}");
        assert_eq!(vm_out, ev_out, "vm output differs from eval-only for `{stmt}`");
    }
}

#[test]
fn vm_call_does_not_bind_to_the_only_compiled_overload() {
    // `f(integer)` compiles for the VM and `f(bit_vector)` does not (`-x'length`). The VM
    // used to bind `f("101")` to the compiled `f(integer)` because it was the only compiled
    // candidate, returning a wrong value instead of the bit_vector overload's.
    let src = r#"
entity tb is end entity;
architecture a of tb is
    function f (x : integer) return integer is
        variable r : natural;
    begin
        r := x;
        return r + 1000;
    end function;
    function f (x : bit_vector) return integer is
        variable r : integer;
    begin
        r := -x'length;
        return r;
    end function;
begin
    main: process
        variable t : integer;
    begin
        t := f("101");
        report "bv=" & integer'image(t);
        t := f(7);
        report "int=" & integer'image(t);
        wait;
    end process;
end architecture;
"#;
    let out = both(src, "tb", 10_000_000).join("\n");
    assert!(out.contains("bv=-3"), "{out}");
    assert!(out.contains("int=1007"), "{out}");
}

#[test]
fn positional_aggregate_initial_value_too_long_uses_nvc_init_wording() {
    // bounds40/41: a 6-element positional aggregate for `real_vector(1 to 5)` during
    // elaboration. All-literal aggregates are an aggregate length mismatch; with a
    // non-literal element NVC checks indices (1 to 6 against 1 to 5, base type INTEGER).
    // Both carry NVC's `(init): ` prefix.
    let mk = |e5: &str| {
        format!(
            r#"
entity tb is end entity;
architecture a of tb is
    type real_vector is array (natural range <>) of real;
    function get_reals return real_vector is
    begin
        return (1.0, 0.0, 1.0, 0.0, 1.0);
    end function;
begin
    p1: process is
        constant c1 : real_vector := get_reals;
        constant c2 : real_vector(1 to c1'length) := (0.0, 1.0, 0.0, 1.0, {e5}, 0.0);
    begin
        wait for 5 ns;
        report "unreached";
        wait;
    end process;
end architecture;
"#
        )
    };
    expect_error_both(&mk("1.0"), "(init): aggregate length 6 does not match subtype REAL_VECTOR length 5");
    expect_error_both(&mk("c1(2)"), "(init): index 6 outside of INTEGER range 1 to 5");
}

#[test]
fn natural_and_positive_parameters_are_range_checked_at_the_call() {
    // bounds15: `fact(-1)` with `n : natural` must fail at the call, not recurse until the
    // depth guard. NVC: `value -1 outside of NATURAL range 0 to 2147483647 for parameter N`.
    let mk = |ty: &str, arg: &str| {
        format!(
            r#"
entity tb is end entity;
architecture a of tb is
    function fact(n : {ty}) return positive is
    begin
        if n <= 1 then
            return 1;
        else
            return n * fact(n - 1);
        end if;
    end function;
begin
    p1: process is
        variable x : integer;
    begin
        x := 5;
        report integer'image(fact(x));
        x := {arg};
        report integer'image(fact(x));
        wait;
    end process;
end architecture;
"#
        )
    };
    expect_error_both(&mk("natural", "-1"), "value -1 outside of NATURAL range 0 to 2147483647 for parameter N");
    expect_error_both(&mk("positive", "0"), "value 0 outside of POSITIVE range 1 to 2147483647 for parameter N");
    let ok = both(&mk("natural", "0"), "tb", 10_000_000).join("\n");
    assert!(ok.contains("120") && !ok.contains("Error"), "{ok}");
}

#[test]
fn integer_overflow_uses_nvc_wording_and_points_at_the_expression() {
    // fact.vhd: 12! fits in INTEGER, 13! does not. NVC reports
    // `result of 479001600 * 13 cannot be represented as INTEGER` and points the
    // snippet at the overflowing expression, both for a process assignment and
    // for a function return.
    let process_src = r#"
entity tb is end entity;
architecture a of tb is
begin
    process
        variable tmp : integer := 1;
    begin
        for i in 1 to 13 loop
            tmp := tmp * i;
        end loop;
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    let function_src = r#"
entity tb is end entity;
architecture a of tb is
    function mul(a, b : integer) return integer is
    begin
        return a * b;
    end function;
begin
    process
        variable tmp : integer;
    begin
        tmp := mul(479001600, 13);
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    for (src, snippet) in [(process_src, "tmp * i"), (function_src, "a * b")] {
        let mut seen = Vec::new();
        for eval_only in [false, true] {
            let (out, spans) = run_spans(src, "tb", eval_only, 10_000_000);
            let all = out.join("\n");
            assert!(
                all.contains("result of 479001600 * 13 cannot be represented as INTEGER"),
                "eval_only={eval_only}: {out:?}"
            );
            assert!(!all.contains("unreached"), "eval_only={eval_only}: {out:?}");
            assert_eq!(spans, vec![snippet.to_owned()], "eval_only={eval_only}: {out:?}");
            seen.push(out);
        }
        assert_eq!(seen[0], seen[1], "vm output differs from eval-only for snippet {snippet}");
    }
}

#[test]
fn integer_overflow_does_not_replay_report_or_file_write() {
    // A process that reports and writes a file, then overflows, must do each side
    // effect once. Re-running the activation in the interpreter after a VM overflow
    // would write the file a second time (file I/O is not rolled back).
    for eval_only in [false, true] {
        let path = std::env::temp_dir().join(format!(
            "forkline_ovf_once_{}_{}.txt",
            std::process::id(),
            eval_only as u8
        ));
        let _ = std::fs::remove_file(&path);
        let path_lit = path.to_str().expect("utf-8 temp path").replace('\\', "\\\\");
        let src = format!(
            r#"
use std.textio.all;
entity tb is end entity;
architecture a of tb is
    file f : text open write_mode is "{path_lit}";
begin
    process
        variable l : line;
        variable n : integer := 479001600;
    begin
        report "before overflow";
        write(l, string'("written"));
        writeline(f, l);
        n := n * 13;
        report "unreached";
        wait;
    end process;
end architecture;
"#
        );
        let mut db = SourceDb::new();
        let fid = db.add_file("nvc_conf.vhd", src.clone());
        let parsed = forkline_syntax::parse(fid, &src);
        assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, &src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb", &ElabOptions::new())
            .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
        let mut sim = if eval_only {
            Simulator::new_eval_only(&design)
        } else {
            Simulator::new(&design)
        };
        if !eval_only {
            assert!(
                sim.plan.bytecode.compiled_count >= 1,
                "process must run in the VM so a fallback re-run would be observable"
            );
        }
        sim.set_quiet(true);
        sim.run_until(10_000_000);
        let out = sim.state.output_lines.clone();
        let all = out.join("\n");
        let contents = std::fs::read_to_string(&path).unwrap_or_default();
        let _ = std::fs::remove_file(&path);
        assert_eq!(
            out.iter().filter(|l| l.contains("before overflow")).count(),
            1,
            "eval_only={eval_only}: report replayed: {out:?}"
        );
        assert_eq!(
            contents.matches("written").count(),
            1,
            "eval_only={eval_only}: file write replayed: {contents:?}; out={out:?}"
        );
        assert!(
            all.contains("result of 479001600 * 13 cannot be represented as INTEGER"),
            "eval_only={eval_only}: {out:?}"
        );
        assert!(!all.contains("unreached"), "eval_only={eval_only}: {out:?}");
        let spans: Vec<String> = sim
            .state
            .error_spans
            .iter()
            .map(|(_, sp)| src[sp.start as usize..sp.end as usize].to_owned())
            .collect();
        assert_eq!(spans, vec!["n * 13".to_owned()], "eval_only={eval_only}: {out:?}");
    }
}


#[test]
fn port_map_conversion_length_error_uses_value_and_target() {
    // bounds22: `i2 => spread_ints(q)` is a conversion function (one argument). NVC reports
    // `(init): value length 6 does not match target length 5` and points at `spread_ints(q)`,
    // not `actual`/`formal` (that wording is for a general expression actual, bounds44).
    let src = r#"
package pack is
    type int_vector is array (natural range <>) of natural;
    function spread_ints (x : integer) return int_vector;
end package;
package body pack is
    function spread_ints (x : integer) return int_vector is
        variable r : int_vector(1 to 6);
    begin
        r := (others => x);
        return r;
    end function;
end package body;
use work.pack.all;
entity sub is
    port ( i2 : in int_vector(1 to 5) );
end entity;
architecture test of sub is
begin
end architecture;
entity tb is
end entity;
use work.pack.all;
architecture test of tb is
    signal q : natural := 0;
begin
    uut: entity work.sub
        port map ( i2 => spread_ints(q) );
end architecture;
"#;
    let mut seen = Vec::new();
    for eval_only in [false, true] {
        let (out, spans) = run_spans(src, "tb", eval_only, 10_000_000);
        let all = out.join("\n");
        assert!(
            all.contains("(init): value length 6 does not match target length 5"),
            "eval_only={eval_only}: {out:?}"
        );
        assert!(
            !all.contains("actual length"),
            "eval_only={eval_only}: {out:?}"
        );
        assert_eq!(spans, vec!["spread_ints(q)".to_owned()], "eval_only={eval_only}: {out:?}");
        seen.push(out);
    }
    assert_eq!(seen[0], seen[1], "vm output differs from eval-only");
}

#[test]
fn out_port_conversion_length_error_uses_value_and_target() {
    // bounds23: `spread_ints(o) => x` converts a scalar out port into a 5-element vector
    // driving a 3-element signal. NVC: `(init): value length 5 does not match target length 3`,
    // snippet at `spread_ints(o)`.
    let src = r#"
package pack is
    type int_vector is array (natural range <>) of natural;
    function spread_ints (x : integer) return int_vector;
end package;
package body pack is
    function spread_ints (x : integer) return int_vector is
        variable r : int_vector(1 to 5);
    begin
        r := (others => x);
        return r;
    end function;
end package body;
use work.pack.all;
entity sub is
    port ( o : out integer := 0 );
end entity;
architecture test of sub is
begin
    o <= 1;
end architecture;
entity tb is
end entity;
use work.pack.all;
architecture test of tb is
    signal x : int_vector(1 to 3);
begin
    uut: entity work.sub
        port map ( spread_ints(o) => x );
end architecture;
"#;
    let mut seen = Vec::new();
    for eval_only in [false, true] {
        let (out, spans) = run_spans(src, "tb", eval_only, 10_000_000);
        let all = out.join("\n");
        assert!(
            all.contains("(init): value length 5 does not match target length 3"),
            "eval_only={eval_only}: {out:?}"
        );
        assert!(
            !all.contains("signal X"),
            "eval_only={eval_only}: {out:?}"
        );
        assert_eq!(spans, vec!["spread_ints(o)".to_owned()], "eval_only={eval_only}: {out:?}");
        seen.push(out);
    }
    assert_eq!(seen[0], seen[1], "vm output differs from eval-only");
}


#[test]
fn out_formal_length_error_names_the_formal() {
    // bounds25: `proc(v, '1')` with `x : out bit_vector` unconstrained, actual `v` length 2,
    // and `x :=` a 19-element aggregate. NVC reports the error on the assignment to the
    // formal (`variable X`, snippet at `x`), not at copy-back to the actual `V`.
    let src = r#"
entity tb is end entity;
architecture test of tb is
    procedure proc (x : out bit_vector; b : bit) is
    begin
        x := (b, b, b, b, b, b, b, b, b, b, b, b, b, b, b, b, b, b, b);
    end procedure;
begin
    main: process is
        variable v : bit_vector(1 to 2);
    begin
        wait for 1 ns;
        proc(v, '1');
        wait;
    end process;
end architecture;
"#;
    let mut seen = Vec::new();
    for eval_only in [false, true] {
        let (out, spans) = run_spans(src, "tb", eval_only, 10_000_000);
        let all = out.join("\n");
        assert!(
            all.contains("value length 19 does not match variable X length 2"),
            "eval_only={eval_only}: {out:?}"
        );
        assert!(
            !all.contains("variable V"),
            "eval_only={eval_only}: {out:?}"
        );
        assert_eq!(spans, vec!["x".to_owned()], "eval_only={eval_only}: {out:?}");
        seen.push(out);
    }
    assert_eq!(seen[0], seen[1], "vm output differs from eval-only");
}

#[test]
fn type_conversion_length_error_names_the_subtype() {
    // bounds39: `b := bv10(a(1 to n))` with n=9. NVC: `value length 9 does not match subtype BV10
    // length 10`, snippet at the type conversion, not `variable B`.
    let src = r#"
entity tb is end entity;
architecture test of tb is
    type bv10 is array (1 to 10) of bit;
begin
    p1: process is
        variable a : bit_vector(1 to 10);
        variable b : bv10;
        variable n : integer;
    begin
        n := 9;
        wait for 1 ns;
        b := bv10(a);
        b := bv10(a(1 to n));
        wait;
    end process;
end architecture;
"#;
    let mut seen = Vec::new();
    for eval_only in [false, true] {
        let (out, spans) = run_spans(src, "tb", eval_only, 10_000_000);
        let all = out.join("\n");
        assert!(
            all.contains("value length 9 does not match subtype BV10 length 10"),
            "eval_only={eval_only}: {out:?}"
        );
        assert!(
            !all.contains("variable B"),
            "eval_only={eval_only}: {out:?}"
        );
        assert_eq!(spans, vec!["bv10(a(1 to n))".to_owned()], "eval_only={eval_only}: {out:?}");
        seen.push(out);
    }
    assert_eq!(seen[0], seen[1], "vm output differs from eval-only");
}

/// NVC signal17: a nested aggregate signal target such as `((a, b, c), d) <= r2`
/// must assign field-wise, not flatten the target as a 5-element vector.
#[test]
fn nested_record_aggregate_signal_target() {
    let src = r#"
entity signal17 is
end entity;
architecture test of signal17 is
    type rec1 is record
        x : bit;
        y : bit_vector(1 to 3);
        z : integer;
    end record;
    type rec2 is record
        x : rec1;
        y : character;
    end record;
    type bv2d is array (natural range <>) of bit_vector(1 to 2);
    signal a : bit;
    signal b : bit_vector(1 to 3);
    signal c : integer;
    signal d : character;
    signal p, q, r : bit;
begin
    p1: process is
        variable r1 : rec1;
        variable r2 : rec2;
    begin
        r1 := ('1', "010", 42);
        (a, b, c) <= r1;
        wait for 1 ns;
        assert a = '1' and b = "010" and c = 42
            report "flat record aggregate target failed" severity failure;

        r2 := (('0', "100", 72), 'Z');
        ((a, b, c), d) <= r2;
        wait for 1 ns;
        assert a = '0' and b = "100" and c = 72 and d = 'Z'
            report "nested record aggregate target failed" severity failure;

        (a, (p, q, r), c) <= r1;
        wait for 1 ns;
        assert a = '1' and p = '0' and q = '1' and r = '0' and c = 42
            report "nested vector aggregate target failed" severity failure;

        (b(1 to 2), (q, r)) <= bv2d'("10", "01");
        wait for 1 ns;
        assert b = "100" and q = '0' and r = '1'
            report "mixed slice/aggregate target failed" severity failure;

        assert not (b = "100")
            report "PASSED TEST: signal17" severity note;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "signal17", 10_000_000_000);
    assert!(
        lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure") && !l.contains("failed")),
        "{lines:?}"
    );
    assert!(
        lines.iter().any(|l| l.contains("PASSED TEST: signal17")),
        "{lines:?}"
    );
}

/// NVC conv13: inout type conversions apply in the same update phase as the
/// source (IEEE 1076 §14.7.3). After `p <= 1.5; wait for 0 ns` the formal's
/// effective value is already `real(integer(1.5)) = 2.0`, and the actual `s`
/// is 2, even though the formal also has an internal process driver.
#[test]
fn conv13_inout_conversion_same_delta() {
    let src = r#"
entity conv13 is
end entity;

architecture test of conv13 is
    signal s : integer := 0;
begin
    b1: block is
        port ( p : inout real := 0.0 );
        port map ( integer(p) => real(s) );
    begin
        inner: process is
        begin
            p <= 1.0;
            wait for 0 ns;
            assert p = 1.0 report "p not 1.0 after first conversion" severity failure;
            p <= 1.5;
            wait for 0 ns;
            assert p = 2.0 report "p not 2.0 after integer/real feedback" severity failure;
            wait;
        end process;
    end block;

    outer: process is
    begin
        wait for 0 ns;
        assert s = 1 report "s not 1 after first wait" severity failure;
        wait for 0 ns;
        assert s = 2 report "s not 2 after second wait" severity failure;
        report "PASSED TEST: conv13" severity note;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "conv13", 10_000_000_000);
    assert!(
        lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure") && !l.contains("failed")),
        "{lines:?}"
    );
    assert!(
        lines.iter().any(|l| l.contains("PASSED TEST: conv13")),
        "{lines:?}"
    );
}

/// NVC conv17: two port-map conversion functions driving a resolved
/// `std_logic` must be applied and resolved in the source's update phase,
/// not one delta later via `push_delta_drv`.
#[test]
fn conv17_resolved_conversion_same_delta() {
    let src = r#"
entity conv17 is
end entity;

library ieee;
use ieee.std_logic_1164.all;

architecture test of conv17 is
    function to_logic (x : real) return std_logic is
    begin
        if x <= -1.0 then
            return '0';
        elsif x >= 1.0 then
            return '1';
        else
            return 'Z';
        end if;
    end function;

    signal s : std_logic := 'Z';
begin
    b1: block is
        port (p : out real := 0.0);
        port map (to_logic(p) => s);
    begin
        p <= 5.0 after 1 ns, 0.0 after 4 ns;
    end block;

    b2: block is
        port (p : out real := 0.0);
        port map (to_logic(p) => s);
    begin
        p <= 7.0 after 2 ns, -4.0 after 3 ns, -12.5 after 4 ns;
    end block;

    check: process is
    begin
        assert s = 'Z' report "s not Z at 0 ns" severity failure;
        wait for 1 ns;
        assert s = '1' report "s not 1 at 1 ns" severity failure;
        wait for 1 ns;
        assert s = '1' report "s not 1 at 2 ns" severity failure;
        wait for 1 ns;
        assert s = 'X' report "s not X at 3 ns" severity failure;
        wait for 1 ns;
        assert s = '0' report "s not 0 at 4 ns" severity failure;
        report "PASSED TEST: conv17" severity note;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "conv17", 10_000_000_000);
    assert!(
        lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure") && !l.contains("failed")),
        "{lines:?}"
    );
    assert!(
        lines.iter().any(|l| l.contains("PASSED TEST: conv17")),
        "{lines:?}"
    );
}

/// NVC conv19: a port-map conversion (`popcount(s)`) updates in the same
/// delta as the source, but an explicit `inertial` association is a 0-delay
/// signal assignment and becomes visible one delta later.
#[test]
fn conv19_conversion_zero_delta_inertial_one_delta() {
    let src = r#"
entity conv19 is
end entity;

architecture test of conv19 is
    type t_rec is record
        x : integer;
        y : bit;
    end record;

    function popcount (v : bit_vector) return natural is
        variable result : natural;
    begin
        for i in v'range loop
            if v(i) = '1' then
                result := result + 1;
            end if;
        end loop;
        return result;
    end function;

    signal s : bit_vector(1 to 3);
    signal t : bit;
begin
    b: block is
        port ( r : t_rec );
        port map (
            r.x => popcount(s),
            r.y => inertial t );
    begin
        check: process is
        begin
            assert r = (0, '0') report "r not (0,0) at start" severity failure;
            wait for 0 ns;
            assert r = (2, '0') report "r not (2,0) after conversion" severity failure;
            wait for 0 ns;
            assert r = (2, '1') report "r not (2,1) after inertial" severity failure;
            wait for 1 ns;
            assert r = (1, '1') report "r not (1,1) after transport" severity failure;
            report "PASSED TEST: conv19" severity note;
            wait;
        end process;
    end block;

    stim: process is
    begin
        s <= "101";
        t <= '1';
        s <= transport "001" after 1 ns;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "conv19", 10_000_000_000);
    assert!(
        lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure") && !l.contains("failed")),
        "{lines:?}"
    );
    assert!(
        lines.iter().any(|l| l.contains("PASSED TEST: conv19")),
        "{lines:?}"
    );
}

#[test]
fn element_attr_length_left_right() {
    // NVC issue508 / issue862 / issue539: A'element'length (and 'left/'right)
    // is the element subtype of an array, including a 2-D array of vectors and
    // an unconstrained formal whose actual carries the element bounds.
    let src = r#"
entity element_attr is
end entity;

architecture test of element_attr is
    type slv_1_t is array (natural range <>) of bit_vector;
    type bv_2d is array (integer range <>, integer range <>) of bit_vector;

    signal sig1 : slv_1_t(1 downto 0)(2 downto 0);
    signal a : bv_2d(0 to 10, 0 to 10)(9 downto 0);

    function el_len(sig : slv_1_t) return natural is
    begin
        return sig'element'length;
    end function;

    function el_left(sig : slv_1_t) return integer is
    begin
        return sig'element'left;
    end function;

    -- Official issue862 has a same-named formal `x` on another overload
    -- (`print(x : in string)`). The type-mark walk must not stop at that one.
    procedure print(x : in string) is
    begin
        report x;
    end procedure;

    procedure print(name : in string; x : in bv_2d) is
    begin
        print(
            name & " elen=" & integer'image(x'element'length)
            & " left=" & integer'image(x'element'left)
        );
        assert x'element'length = 10;
        assert x'element'left = 9;
        assert x'element'right = 0;
    end procedure;
begin
    process is
        variable v1 : slv_1_t(0 to 3)(5 to 6);
        variable v2 : slv_1_t(0 to 3)(6 to 5);
    begin
        report "sig1 elen=" & integer'image(sig1'element'length)
          & " left=" & integer'image(sig1'element'left)
          & " right=" & integer'image(sig1'element'right);
        report "el_len=" & integer'image(el_len(sig1));
        report "v1 elen=" & integer'image(v1'element'length)
          & " left=" & integer'image(v1'element'left)
          & " right=" & integer'image(v1'element'right);
        report "a elen=" & integer'image(a'element'length)
          & " left=" & integer'image(a'element'left)
          & " right=" & integer'image(a'element'right);
        assert sig1'element'length = 3;
        assert sig1'element'left = 2;
        assert sig1'element'right = 0;
        assert el_len(sig1) = 3;
        assert v1'element'length = 2;
        assert v1'element'left = 5;
        assert v1'element'right = 6;
        assert el_left(v1) = 5;
        assert a'element'length = 10;
        assert a'element'left = 9;
        assert a'element'right = 0;
        print("a", a);
        -- issue539: 'left of an indexed prefix uses the element subtype
        -- even when the index is out of range.
        assert v2(5)'left = 6;
        assert v1(1)'left = 5;
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "element_attr", 1_000_000);
    assert!(
        lines.iter().all(|l| !l.contains("Assertion violation")),
        "{lines:?}"
    );
}

/// NVC predef2 / predef4: implicit `minimum`/`maximum` on a user array type
/// (2-arg lexicographic and 1-arg reduction, including a null array).
#[test]
fn predef_min_max_user_array() {
    let src = r#"
entity predef_mm is
end entity;

architecture test of predef_mm is
    type int_vector is array (natural range <>) of integer;
    type freq is range 0 to integer'high
        units
            hz;
            khz = 1000 hz;
            mhz = 1000 khz;
        end units;
    type freqvec is array (natural range <>) of freq;
begin
    main: process is
        variable p, q : int_vector(1 to 3);
        variable bv1  : bit_vector(3 downto 0);
        variable iv1  : int_vector(3 downto 0);
        variable b1   : bit;
        variable int1 : integer;
        variable v : freqvec(1 to 3);
        variable n : freqvec(3 to 1);
        variable m : integer;
    begin
        assert minimum(1, 2) = 1;
        m := 5;
        assert minimum(4, m) = 4;
        assert maximum(2, 1) = 2;
        assert maximum(1, m) = 5;
        assert minimum(int_vector'(5, -1, 2)) = -1;
        p := (1, 2, 3);
        q := (4, 5, 6);
        assert p < q;
        assert minimum(p, q) = (1, 2, 3);
        assert maximum(p, q) = (4, 5, 6);
        bv1 := "0100";
        b1  := maximum(bv1);
        assert b1 = '1';
        iv1 := (5, 4, 30, 2);
        int1 := minimum(iv1);
        assert int1 = 2;
        v := (1 hz, 10 khz, 3 mhz);
        assert minimum(v) = 1 hz;
        assert maximum(v) = 3 mhz;
        assert minimum(n) = integer'high * hz;
        assert maximum(n) = 0 hz;
        report "PASSED TEST: predef_mm";
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "predef_mm", 1_000_000);
    assert!(
        lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure") && !l.contains("failed")),
        "{lines:?}"
    );
    assert!(
        lines.iter().any(|l| l.contains("PASSED TEST: predef_mm")),
        "{lines:?}"
    );
}

/// NVC predef1: `to_string` / `to_hstring` aliases and 2-arg time/real forms.
#[test]
fn predef_to_string_time_real_and_aliases() {
    let src = r#"
entity predef_ts is
end entity;

architecture test of predef_ts is
    type my_enum is (X, Y, FOO, BAR);
    type my_phs is range 0 to 1000
        units
            u_foo;
            u_bar = 10 u_foo;
        end units;
begin
    main: process is
        variable r : real := 1.23456;
        variable e : my_enum;
    begin
        wait for 2 ns;
        assert to_string(now) = "2000000 fs";
        assert to_string(now, ns) = "2 ns";
        assert to_string(50 ns, unit => us) = "0.05 us";
        assert to_string(value => 1 min, unit => hr) = "0.0166666666666667 hr";
        assert to_string(1310408750 ps, unit => ns) = "1310408.75 ns";
        assert to_string(r)(1 to 7) = "1.23456";
        assert to_string(r, 2) = "1.23";
        assert to_string(r, 0)(1 to 7) = "1.23456";
        assert to_string(r, "%1.1f") = "1.2";
        assert to_hstring(bit_vector'("10101111")) = "AF";
        assert to_hex_string(bit_vector'("111")) = "7";
        assert to_ostring(bit_vector'("10101111")) = "257";
        assert to_octal_string(bit_vector'("0")) = "0";
        assert to_bstring(bit_vector'("101")) = "101";
        assert to_string(foo) = "foo";
        assert to_string(e) = my_enum'image(e);
        assert to_string(1 u_bar) = "10 u_foo";
        report "PASSED TEST: predef_ts";
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "predef_ts", 10_000_000);
    assert!(
        lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure") && !l.contains("failed")),
        "{lines:?}"
    );
    assert!(
        lines.iter().any(|l| l.contains("PASSED TEST: predef_ts")),
        "{lines:?}"
    );
}


#[test]
fn predef_matching_eq_vs_typeless_lit() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
entity predef_meq is
end entity;
architecture test of predef_meq is
    signal sa : bit := '1';
    signal sl : std_logic := '1';
    signal sv : bit_vector(1 to 3) := "111";
begin
    main: process is
    begin
        assert (sa ?= '1') = '1';
        assert (sa ?/= '0') = '1';
        assert (sa ?< '1') = '0';
        assert (sl ?= '1') = '1';
        assert (sl ?= 'Z') = 'X';
        assert (sv ?= "111") = '1';
        assert (sv ?= "011") = '0';
        assert (sv ?/= "000") = '1';
        sv <= "101";
        wait for 0 ns;
        assert (sa and sv) = "101";
        assert (sa or sv) = "111";
        assert (sv xor sa) = "010";
        assert (sv nor sa) = "000";
        assert (sv nand sa) = "010";
        assert (sa xnor sv) = "101";
        report "PASSED TEST: predef_meq";
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "predef_meq", 1_000_000);
    assert!(
        lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure") && !l.contains("failed") && !l.contains("ambiguous")),
        "{lines:?}"
    );
    assert!(
        lines.iter().any(|l| l.contains("PASSED TEST: predef_meq")),
        "{lines:?}"
    );
}

#[test]
fn formal_actual_length_mismatch_names_parameter() {
    let src = r#"
entity tb is end entity;
architecture test of tb is
    function func(x : bit_vector(1 to 5)) return bit is
    begin
        return x(1) and x(5);
    end function;
    procedure proc(n : positive) is
        variable v : bit_vector(1 to n);
    begin
        assert func(v) = '0';
    end procedure;
begin
    process is
    begin
        proc(5);
        proc(3);
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "actual length 3 does not match parameter X length 5");
}

#[test]
fn formal_2d_actual_length_names_dimension() {
    let src = r#"
entity tb is end entity;
architecture test of tb is
    type bv2d is array (positive range <>, positive range <>) of bit;
    function func(x : bv2d(1 to 5, 1 to 3)) return bit is
    begin
        return x(1, 2) and x(5, 1);
    end function;
    procedure proc(x, y : positive) is
        variable v : bv2d(1 to x, 1 to y);
    begin
        assert func(v) = '0';
    end procedure;
begin
    process is
    begin
        proc(5, 3);
        proc(5, 2);
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "actual length 2 for dimension 2 does not match parameter X length 3");
}

#[test]
fn slice_of_formal_reports_prefix_index() {
    let src = r#"
entity tb is end entity;
architecture test of tb is
    type int_vec is array (natural range <>) of integer;
    procedure check(x : in int_vec) is
    begin
        assert x(5 to 15) = (5 to 15 => 0);
        report "unreached";
    end procedure;
begin
    process is
        variable v : int_vec(1 to 10) := (others => 0);
    begin
        check(v);
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "index 15 outside of NATURAL range 1 to 10");
}

#[test]
fn slice_direction_must_match_prefix() {
    // An explicit TO prefix sliced DOWNTO (issue1231 is the same idea, but
    // a bit-string actual is still stored DOWNTO in forkline, so that official
    // test remains a follow-up).
    let src = r#"
entity tb is end entity;
architecture test of tb is
begin
    process is
        variable v : bit_vector(1 to 8) := "01010101";
        variable t : bit_vector(6 downto 0);
    begin
        t := v(6 downto 0);
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "range direction of slice DOWNTO does not match prefix TO");
}

#[test]
fn value_attr_out_of_declared_range() {
    let src = r#"
entity tb is end entity;
architecture test of tb is
begin
    process is
        type myint is range 1 to 3;
    begin
        assert myint'value("  3  ") = 3;
        assert myint'value("4") = 1;
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "value 4 outside of MYINT range 1 to 3");
}

#[test]
fn integer_value_invalid_literal_wording() {
    let src = r#"
entity tb is end entity;
architecture test of tb is
begin
    process is
    begin
        assert integer'value("hello") = 5;
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "invalid integer value \"hello\"");
}

#[test]
fn type_conversion_in_case_checks_subtype_range() {
    let src = r#"
entity tb is end entity;
architecture test of tb is
begin
    process
        type modcount is range 0 to 7;
        variable a: modcount := 5;
        constant b: natural := 4;
        variable c: natural;
    begin
        case modcount(integer(a) + b) is
            when 0 | 1 | 2 | 3 | 4 => c := c + 1;
            when 5 | 6 | 7 => c := c + 42;
        end case;
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "value 9 outside of MODCOUNT range 0 to 7");
}

#[test]
fn case_expression_length_must_match_choices() {
    let src = r#"
entity tb is end entity;
architecture test of tb is
    function get_bits(n : natural; b : bit) return bit_vector is
        variable v : bit_vector(1 to n);
    begin
        v := (others => b);
        return v;
    end function;
    signal n : natural := 3;
    signal b : bit;
begin
    p1: process (n, b) is
    begin
        case get_bits(n, b) is
            when "111" => report "ones";
            when "000" => report "zeros";
            when others => assert false;
        end case;
    end process;
    stim: process is
    begin
        b <= '1';
        wait for 0 ns;
        n <= 5;
        wait for 1 ns;
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "expression length 5 does not match case choice length 3");
}

#[test]
fn string_constraint_rejects_zero_index() {
    let src = r#"
entity tb is end entity;
architecture test of tb is
    procedure foo(x : bit_vector) is
        variable s : string(x'range);
    begin
        report "unreached";
    end procedure;
begin
    process is
        variable v : bit_vector(0 to 3);
    begin
        foo(v);
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "index 0 outside of NATURAL range 1 to 2147483647");
}

#[test]
fn positive_range_constraint_bounds_must_be_in_base() {
    // NVC issue1394: constraint bounds must belong to the base subtype.
    let src = r#"
entity tb is end;
architecture a of tb is
  function ToMax(a, b : integer) return integer is
  begin
    if a >= b then return a; end if; return b;
  end;
  constant SectionCount_c : positive := ToMax(7, 8);
begin
  p: process is
    variable Section_v : positive range 0 to SectionCount_c-1;
  begin
    Section_v := 2;
    report "unreached";
    wait;
  end process;
end;
"#;
    expect_error_both(
        src,
        "(init): value 0 outside of POSITIVE range 1 to 2147483647 for variable SECTION_V",
    );
    let legal = r#"
entity tb is end;
architecture a of tb is
begin
  p: process is
    variable v : positive range 1 to 8 := 2;
  begin
    assert v = 2;
    report "PASSED TEST: positive_range_in_base";
    wait;
  end process;
end;
"#;
    expect_legal_pass(legal, "positive_range_in_base");
}

#[test]
fn constrained_formal_and_in_range_slice_still_pass() {
    let src = r#"
entity tb is end entity;
architecture test of tb is
    function func(x : bit_vector(1 to 5)) return bit is
    begin
        return x(1) and x(5);
    end function;
    type int_vec is array (natural range <>) of integer;
    procedure check(x : in int_vec) is
    begin
        assert x(2 to 4) = (2 to 4 => 0);
    end procedure;
begin
    process is
        variable v : bit_vector(1 to 5) := "10101";
        variable iv : int_vec(1 to 10) := (others => 0);
    begin
        assert func(v) = '1';
        check(iv);
        report "PASSED TEST: legal_bounds";
        wait;
    end process;
end architecture;
"#;
    let lines = both(src, "tb", 1_000_000);
    assert!(
        lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")),
        "{lines:?}"
    );
    assert!(
        lines.iter().any(|l| l.contains("PASSED TEST: legal_bounds")),
        "{lines:?}"
    );
}

fn expect_legal_pass(src: &str, tag: &str) {
    let lines = both(src, "tb", 1_000_000);
    assert!(
        lines.iter().all(|l| !l.contains("Error") && !l.contains("Failure")),
        "{tag}: {lines:?}"
    );
    assert!(
        lines.iter().any(|l| l.contains(&format!("PASSED TEST: {tag}"))),
        "{tag}: {lines:?}"
    );
}

#[test]
fn case_hex_bit_string_choice_uses_expanded_width() {
    // Official case4 / case8: X"ab" is 8 bits, not the raw text length 5.
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
entity tb is end entity;
architecture test of tb is
begin
    process is
        variable s: std_logic_vector(7 downto 0) := X"50";
        variable hit: boolean := false;
    begin
        case s is
            when X"00" => report "zero";
            when X"50" => hit := true;
            when X"ab" => report "ab";
            when others => report "other";
        end case;
        assert hit report "missed hex choice" severity failure;
        report "PASSED TEST: case_hex_width";
        wait;
    end process;
end architecture;
"#;
    expect_legal_pass(src, "case_hex_width");
}

#[test]
fn matching_case_width_prefixed_bit_string() {
    // Official gna issue2620: `4B"---1"` is 4 bits, not the raw text length 8.
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
entity tb is end entity;
architecture test of tb is
    signal dec_vld: std_logic_vector(3 downto 0) := "0001";
begin
    process is
        variable hit: boolean := false;
    begin
        wait for 0 ns;
        case? dec_vld is
            when 4B"---1" => hit := true;
            when 4B"--1-" => report "x2";
            when others => report "other";
        end case?;
        assert hit report "missed matching choice" severity failure;
        report "PASSED TEST: case_question_width";
        wait;
    end process;
end architecture;
"#;
    expect_legal_pass(src, "case_question_width");
}

#[test]
fn null_string_constraint_is_legal() {
    // Official issue1587 / issue1711: `string(1 to 0)` is a legal null range.
    let src = r#"
entity tb is end entity;
architecture test of tb is
    procedure p(i : integer) is
        variable st: string(1 to i);
    begin
        assert st'length = 0;
    end procedure;
    signal s0 : string(1 to 0);
    constant w : integer := 0;
    signal bv : bit_vector(w - 1 downto 0);
begin
    process is
    begin
        p(0);
        assert s0'length = 0;
        assert bv'length = 0;
        report "PASSED TEST: null_string";
        wait;
    end process;
end architecture;
"#;
    expect_legal_pass(src, "null_string");
}

#[test]
fn null_slice_may_use_opposite_direction() {
    // Direction mismatch is only an error for a non-null slice.
    let src = r#"
entity tb is end entity;
architecture test of tb is
begin
    process is
        variable v : bit_vector(1 to 8) := "01010101";
        variable t : bit_vector(1 to 0);
    begin
        t := v(0 downto 1);
        assert t'length = 0;
        report "PASSED TEST: null_opp_dir";
        wait;
    end process;
end architecture;
"#;
    expect_legal_pass(src, "null_opp_dir");
}

#[test]
fn generic_downto_vector_string_actual_slice_is_legal() {
    // Official issue72: typeless `"1111"` mapped onto `bit_vector(3 downto 0)`,
    // then sliced DOWNTO. The formal (not the stored string) is DOWNTO.
    let src = r#"
package pack1 is
    type ma_t is array(1 downto 0) of bit_vector(1 downto 0);
end pack1;

use work.pack1.all;
entity arraysub is
    generic(par1: bit_vector(3 downto 0));
end entity;

architecture test of arraysub is
    signal s1, s2: ma_t;
begin
    s1(1)<=par1(1 downto 0);
    s1(0)<=par1(3 downto 2);

    s2(1 downto 1) <= ( 1 => par1(3 downto 2) );
    s2(0 downto 0) <= ( 0 => par1(1 downto 0) );

    process is
    begin
        wait for 1 ns;
        assert s1 = ( "11", "11" );
        assert s2 = ( "11", "11" );
        report "PASSED TEST: generic_downto_slice";
        wait;
    end process;
end architecture;

entity tb is
end entity;

architecture topi of tb is
begin
    subi: entity work.arraysub
        generic map(par1=>"1111");
end architecture;
"#;
    expect_legal_pass(src, "generic_downto_slice");
}

#[test]
fn std_logic_vector_and_length_mismatch() {
    // Official ieee15: same-length `and` is legal; a shorter bit-string is an error.
    let err = r#"
library ieee;
use ieee.std_logic_1164.all;
entity tb is end entity;
architecture test of tb is
    signal s : std_logic_vector(15 downto 0) := X"f0f0";
begin
    process is
    begin
        s <= s and "1101";
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(
        err,
        "STD_LOGIC_1164.\"and\": arguments of overloaded 'and' operator are not of the same length",
    );
    let legal = r#"
library ieee;
use ieee.std_logic_1164.all;
entity tb is end entity;
architecture test of tb is
    signal s : std_logic_vector(15 downto 0) := X"f0f0";
begin
    process is
    begin
        assert (s and X"1234") = X"1030";
        report "PASSED TEST: slv_and_same_length";
        wait;
    end process;
end architecture;
"#;
    expect_legal_pass(legal, "slv_and_same_length");
}

#[test]
fn use_of_enum_subtype_imports_literals_and_operators() {
    // Official predef5 / IEEE 1076-2008 §12.4: `use work.pack.t_sub` makes the
    // enumeration literals of the base type and operators declared in that
    // package for the type potentially visible. Overloaded "=" returns true.
    let src = r#"
package pack is
    type t_abc is (a, b, c);
    subtype t_sub is t_abc range a to c;
    function "=" (x, y : t_abc) return boolean;
end package;

package body pack is
    function "=" (x, y : t_abc) return boolean is
    begin
        report "=";
        return true;
    end function;
end package body;

use work.pack.t_sub;
entity tb is end entity;
architecture test of tb is
begin
    process is
        variable x : t_sub := a;
    begin
        assert x = c;
        report "PASSED TEST: use_of_enum_subtype_imports_literals_and_operators";
        wait;
    end process;
end architecture;
"#;
    expect_legal_pass(src, "use_of_enum_subtype_imports_literals_and_operators");
}


fn run_with_std(src: &str, top: &str, std: u16, eval_only: bool, fs: u64) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("nvc_conf.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.vhdl_std = std;
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    assert_eq!(design.vhdl_std, std, "elaborated design must carry the requested standard");
    let mut sim = if eval_only { Simulator::new_eval_only(&design) } else { Simulator::new(&design) };
    sim.set_quiet(true);
    sim.run_until(fs);
    (sim.state.errors, sim.state.output_lines.clone())
}

/// IEEE 1076-1993 §14.3: TEXTIO WRITE of BOOLEAN is "TRUE"/"FALSE".
/// IEEE 1076-2008 §16.4: lowercase "true"/"false". BOOLEAN'IMAGE is lowercase
/// in both (gna issue2115 tst93).
#[test]
fn textio_write_boolean_case_follows_vhdl_std() {
    let src = r#"
use std.textio.all;
entity t_bool_io is
end entity;
architecture behav of t_bool_io is
begin
  process
    variable l : line;
  begin
    write(l, false);
    assert l.all = "FALSE" or l.all = "false"
      report "write(false)=" & l.all severity failure;
    report "WFALSE=" & l.all;
    writeline(output, l);
    write(l, true);
    assert l.all = "TRUE" or l.all = "true"
      report "write(true)=" & l.all severity failure;
    report "WTRUE=" & l.all;
    assert boolean'image(false) = "false" report "image false" severity failure;
    assert boolean'image(true) = "true" report "image true" severity failure;
    wait;
  end process;
end architecture;
"#;
    for eval_only in [false, true] {
        let (e93, o93) = run_with_std(src, "t_bool_io", 1993, eval_only, 1_000_000_000);
        assert_eq!(e93, 0, "93 errors eval_only={eval_only}: {o93:?}");
        let j93 = o93.join("
");
        assert!(j93.contains("WFALSE=FALSE"), "93 write(false) should be FALSE: {j93}");
        assert!(j93.contains("WTRUE=TRUE"), "93 write(true) should be TRUE: {j93}");
        let (e08, o08) = run_with_std(src, "t_bool_io", 2008, eval_only, 1_000_000_000);
        assert_eq!(e08, 0, "08 errors eval_only={eval_only}: {o08:?}");
        let j08 = o08.join("
");
        assert!(j08.contains("WFALSE=false"), "08 write(false) should be false: {j08}");
        assert!(j08.contains("WTRUE=true"), "08 write(true) should be true: {j08}");
    }
}


/// IEEE 1076 association of a composite formal by element names
/// (`check(v.a => a, v.w => w)`). gna bug077 `repro3`.
#[test]
fn procedure_named_record_field_association() {
    let src = r#"
entity rec_assoc is
end entity;
architecture behav of rec_assoc is
  type my_rec is record
    a : bit;
    w : bit_vector(1 to 2);
  end record;
  procedure check (v : my_rec) is
  begin
    assert v.a = '0' and v.w = "01" report "rec assoc" severity failure;
  end procedure;
  procedure pack (a : bit; w : bit_vector) is
  begin
    check(v.a => a, v.w => w);
  end procedure;
begin
  process
  begin
    pack('0', "01");
    wait;
  end process;
end architecture;
"#;
    let (ve, vm) = run(src, "rec_assoc", false, 1_000_000_000);
    let (ee, ev) = run(src, "rec_assoc", true, 1_000_000_000);
    assert_eq!(ve, 0, "vm errors: {vm:?}");
    assert_eq!(ee, 0, "eval errors: {ev:?}");
}


/// NVC array15: a named aggregate of an array of unconstrained vectors must
/// use the same element length for every choice.
#[test]
fn named_array_of_vectors_choices_must_share_element_length() {
    let src = r#"
entity tb is
end entity;
architecture test of tb is
    function get_bits (n : natural) return bit_vector is
    begin
        return (1 to n => '0');
    end function;
    type bvv is array (natural range <>) of bit_vector;
    procedure do_test (a, b : in natural) is
        constant k : bvv := ( 1 => get_bits(a),
                              2 => get_bits(b) );
    begin
        assert a = b report "should have failed" severity failure;
    end procedure;
begin
    p1: process is
    begin
        do_test(2, 2);
        do_test(3, 5);
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "choice length 5 does not match expected length 3");
}

/// NVC bounds34: flattening a positional aggregate of sub-arrays into a shorter
/// target reports the flattened length as an out-of-range index.
#[test]
fn flattened_positional_aggregate_length_uses_index_wording() {
    let src = r#"
entity tb is
end entity;
architecture test of tb is
    type integer_vector is array (integer range <>) of integer;
begin
    main: process is
        variable x : integer_vector(1 to 4);
        variable y : integer_vector(1 to 2);
    begin
        x := ( integer_vector'(1, 2), integer_vector'(3, 4) );
        assert x = (1, 2, 3, 4);
        y := (5, 6);
        x := ( y, 0, integer_vector'(1, 2, 3) );
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "index 6 outside of INTEGER range 1 to 4");
}

/// NVC bounds33: an unconstrained record out-formal inherits the actual's
/// field constraints, so a longer field assignment is a length error.
#[test]
fn unconstrained_record_out_formal_inherits_actual_field_length() {
    let src = r#"
entity tb is
end entity;
architecture test of tb is
    type rec is record
        x : bit_vector;
    end record;
    procedure assign (p : out rec) is
    begin
        p := (x => "1111111111111111");
    end procedure;
begin
    main: process is
        variable s : rec(x(1 to 3));
    begin
        assign(s);
        report "unreached";
        wait;
    end process;
end architecture;
"#;
    expect_error_both(src, "value length 16 does not match target length 3");
}

/// NVC issue617: converting a value with a negative index bound to bit_vector
/// (NATURAL index) is an error, except for a null range.
#[test]
fn bit_vector_conversion_rejects_negative_index_but_allows_null_range() {
    let src = r#"
entity tb is
end entity;
architecture rtl of tb is
    type sfixed is array (integer range <>) of bit;
    procedure func (y: in bit_vector) is
    begin
        null;
    end procedure;
    procedure test (constant l, r : in integer) is
        variable example : sfixed(l downto r);
    begin
        func(bit_vector(example));
    end procedure;
begin
    process
    begin
        test(-33, -32);
        test(31, -32);
        report "unreached";
        wait;
    end process;
end rtl;
"#;
    expect_error_both(src, "index -32 outside of INTEGER range 0 to 2147483647");
}

/// gna bug077 repro7: named association of a signal-record formal by field
/// (`check(v.a => a, v.w => w)`). Values are snapped at the call (live later
/// updates of the actuals into `v` are not required by this test).
#[test]
fn signal_record_formal_named_field_association() {
    let src = r#"
entity rec_sig_assoc is
end entity;
architecture behav of rec_sig_assoc is
  type my_rec is record
    a : bit;
    w : bit_vector;
  end record;
  procedure check (signal v : my_rec) is
  begin
    assert v.a = '0' and v.w = "01" report "sig rec assoc" severity failure;
  end procedure;
  procedure pack (signal a : bit; signal w : bit_vector) is
  begin
    check(v.a => a, v.w => w);
  end procedure;
  signal sa : bit;
  signal sw : bit_vector (1 to 2);
begin
  process
  begin
    sa <= '0';
    sw <= "01";
    wait for 0 ns;
    pack(sa, sw);
    wait;
  end process;
end architecture;
"#;
    let (ve, vm) = run(src, "rec_sig_assoc", false, 1_000_000_000);
    let (ee, ev) = run(src, "rec_sig_assoc", true, 1_000_000_000);
    assert_eq!(ve, 0, "vm errors: {vm:?}");
    assert_eq!(ee, 0, "eval errors: {ev:?}");
}


/// gna issue807: a package-declared record with an unconstrained vector field,
/// constrained on a variable in another file (`record_t(data(7 downto 0))`),
/// may be written from an out-procedure with a matching-length function result.
/// That assignment is legal (not a field-length error).
#[test]
fn package_record_element_constraint_out_formal_may_be_assigned() {
    let pkg = r#"
library ieee;
use ieee.std_logic_1164.all;

package test_pkg is
  type record_t is record
    data : std_ulogic_vector;
  end record;
  procedure test_procedure(variable rec : out record_t);
  function test_function return record_t;
  function get_data return std_ulogic_vector;
end package;

package body test_pkg is
  procedure test_procedure(variable rec : out record_t) is
  begin
    rec := test_function;
  end procedure;
  function test_function return record_t is
  begin
    return (data => get_data);
  end function;
  function get_data return std_ulogic_vector is
  begin
    return x"0F";
  end function;
end package body;
"#;
    let ent = r#"
library ieee;
use ieee.std_logic_1164.all;
use work.test_pkg.all;

entity rec_elem is
end entity;

architecture a of rec_elem is
begin
  process
    variable rec : record_t(data(7 downto 0));
  begin
    test_procedure(rec);
    assert rec.data = x"0F" report "issue807 data" severity failure;
    wait;
  end process;
end architecture;
"#;
    for eval_only in [false, true] {
        let (errs, out) = run_files(
            &[("test_pkg.vhdl", pkg), ("rec_elem.vhdl", ent)],
            "rec_elem",
            eval_only,
            1_000_000_000,
        );
        assert_eq!(errs, 0, "eval_only={eval_only}: {out:?}");
        assert!(
            !out.iter().any(|l| l.contains("does not match target length")),
            "eval_only={eval_only}: {out:?}"
        );
    }
}
