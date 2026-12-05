//! Wave 4: wait-driven processes with composite locals stay on the bytecode VM.
//! Scalar locals stay in VM slots; composite locals stay in the interpreter map.
//! Non-compilable non-waiting statements run via `InterpStmt`.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::{ProcCompileOutcome, Simulator};

fn run_vhdl(
    src: &str,
    top: &str,
    max_time_fs: u64,
) -> (usize, Vec<String>, Vec<(String, ProcCompileOutcome)>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave4_test.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = Simulator::new(&design);
    sim.set_quiet(true);
    let rows: Vec<(String, ProcCompileOutcome)> = design
        .processes
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.clone(), sim.plan.bytecode.outcomes[i]))
        .collect();
    sim.run_until(max_time_fs);
    (sim.state.errors, sim.state.output_lines.clone(), rows)
}

fn run_vhdl_eval_only(src: &str, top: &str, max_time_fs: u64) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave4_test.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = Simulator::new_eval_only(&design);
    sim.set_quiet(true);
    sim.run_until(max_time_fs);
    (sim.state.errors, sim.state.output_lines.clone())
}

fn outcome_named(rows: &[(String, ProcCompileOutcome)], needle: &str) -> ProcCompileOutcome {
    rows.iter()
        .find(|(n, _)| n.contains(needle))
        .map(|(_, o)| *o)
        .unwrap_or_else(|| panic!("no process matching {needle} in {rows:?}"))
}

fn assert_vm_matches_eval(src: &str, top: &str) -> (usize, Vec<String>, Vec<(String, ProcCompileOutcome)>) {
    let (errors, outputs, rows) = run_vhdl(src, top, 1_000_000_000);
    let (e_err, e_out) = run_vhdl_eval_only(src, top, 1_000_000_000);
    assert_eq!(
        (errors, &outputs),
        (e_err, &e_out),
        "VM vs eval-only mismatch"
    );
    (errors, outputs, rows)
}

#[test]
fn int_vector_real_string_locals_run_hybrid() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_w4_iv is
end entity tb_w4_iv;

architecture sim of tb_w4_iv is
begin
  p_h : process
    variable a : integer_vector(0 to 7) := (others => 0);
    variable r : real := 0.0;
    variable s : string(1 to 4) := "abcd";
    variable n : integer := 0;
  begin
    for i in 0 to 7 loop
      a(i) := i * 3;
      n := n + a(i);
      r := r + real(i);
    end loop;
    s(2) := 'z';
    report "n=" & integer'image(n) & " a5=" & integer'image(a(5)) & " r=" & real'image(r) & " s=" & s;
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_iv");
    assert_eq!(
        outcome_named(&rows, "p_h"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("n=84")),
        "outputs={outputs:?}"
    );
}

#[test]
fn record_and_line_locals_run_hybrid() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use std.textio.all;

entity tb_w4_rec is
end entity tb_w4_rec;

architecture sim of tb_w4_rec is
  type t_rec is record
    x : integer;
    y : integer;
  end record;
begin
  p_h : process
    variable q : t_rec := (x => 1, y => 2);
    variable l : line;
    variable k : integer := 0;
  begin
    for i in 1 to 5 loop
      q.x := q.x + q.y;
      k := k + 1;
    end loop;
    write(l, string'("qx="));
    write(l, q.x);
    writeline(output, l);
    report "k=" & integer'image(k);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_rec");
    assert_eq!(
        outcome_named(&rows, "p_h"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?} outputs={outputs:?} errors={errors}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
}

#[test]
fn protected_object_local_runs_hybrid() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package w4_prot is
  type t_ctr is protected
    procedure inc(d : integer);
    impure function get return integer;
  end protected t_ctr;
end package w4_prot;

package body w4_prot is
  type t_ctr is protected body
    variable n : integer := 0;
    procedure inc(d : integer) is
    begin
      n := n + d;
    end procedure;
    impure function get return integer is
    begin
      return n;
    end function;
  end protected body t_ctr;
end package body w4_prot;

library ieee;
use ieee.std_logic_1164.all;
use work.w4_prot.all;

entity tb_w4_prot is
end entity tb_w4_prot;

architecture sim of tb_w4_prot is
begin
  p_h : process
    variable c : t_ctr;
    variable v : integer := 0;
  begin
    for i in 1 to 10 loop
      c.inc(i);
      v := c.get;
    end loop;
    report "v=" & integer'image(v);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_prot");
    assert_eq!(
        outcome_named(&rows, "p_h"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("v=55")),
        "outputs={outputs:?}"
    );
}

#[test]
fn exit_next_with_interp_body() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_w4_nx is
end entity tb_w4_nx;

architecture sim of tb_w4_nx is
begin
  p_h : process
    variable a : integer_vector(0 to 9) := (others => 0);
    variable t : integer := 0;
  begin
    for i in 0 to 9 loop
      next when i = 2;
      a(i) := i;
      exit when i = 6;
    end loop;
    for i in 0 to 9 loop
      t := t + a(i);
    end loop;
    report "t=" & integer'image(t);
    for j in 0 to 3 loop
      for k in 0 to 9 loop
        a(k) := a(k) + 1;
        exit when k = j;
      end loop;
    end loop;
    t := 0;
    for i in 0 to 9 loop
      t := t + a(i);
    end loop;
    report "t2=" & integer'image(t);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_nx");
    assert_eq!(
        outcome_named(&rows, "p_h"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("t=19")),
        "outputs={outputs:?}"
    );
}

#[test]
fn composite_local_shadowing_signal_falls_back() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_w4_sh is
end entity tb_w4_sh;

architecture sim of tb_w4_sh is
  signal buf : integer := 5;
begin
  p_h : process
    variable buf : integer_vector(0 to 1) := (7, 8);
  begin
    report "b=" & integer'image(buf(1));
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_sh");
    assert!(
        matches!(
            outcome_named(&rows, "p_h"),
            ProcCompileOutcome::FallbackEvalCtx(_)
        ),
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("8")),
        "outputs={outputs:?}"
    );
}

#[test]
fn sensitivity_process_with_composite_unchanged() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_w4_sens is
end entity tb_w4_sens;

architecture sim of tb_w4_sens is
  signal clk : std_logic := '0';
  signal cnt : integer := 0;
begin
  clk <= not clk after 5 ns;

  p_s : process(clk)
    variable a : integer_vector(0 to 1) := (others => 0);
  begin
    if rising_edge(clk) then
      a(0) := a(0) + 1;
      cnt <= a(0);
    end if;
  end process;

  p_chk : process
  begin
    wait for 53 ns;
    report "cnt=" & integer'image(cnt);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_sens");
    assert_eq!(
        outcome_named(&rows, "p_s"),
        ProcCompileOutcome::FallbackEvalCtx("composite_local_decl"),
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
}

#[test]
fn wait_inside_loop_with_composite_body() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_w4_wait is
end entity tb_w4_wait;

architecture sim of tb_w4_wait is
begin
  p_h : process
    variable a : integer_vector(0 to 3) := (others => 0);
  begin
    for i in 0 to 3 loop
      a(i) := i + 10;
      wait for 1 ns;
    end loop;
    report "a3=" & integer'image(a(3)) & " t=" & time'image(now);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_wait");
    assert_eq!(
        outcome_named(&rows, "p_h"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("a3=13")),
        "outputs={outputs:?}"
    );
}

#[test]
fn nested_procedure_inside_package_proc_is_non_waiting() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package w4n_pkg is
  procedure outer_p(variable x : inout integer);
end package w4n_pkg;

package body w4n_pkg is
  procedure outer_p(variable x : inout integer) is
    procedure inner_p is
    begin
      report "inner";
    end procedure;
  begin
    inner_p;
    x := x + 1;
  end procedure;
end package body w4n_pkg;

library ieee;
use ieee.std_logic_1164.all;
use work.w4n_pkg.all;

entity tb_w4_nest is
end entity tb_w4_nest;

architecture sim of tb_w4_nest is
begin
  p_n : process
    variable a : integer_vector(0 to 1) := (others => 0);
    variable v : integer := 0;
  begin
    for i in 1 to 3 loop
      outer_p(v);
      a(0) := v;
    end loop;
    report "v=" & integer'image(v) & " a0=" & integer'image(a(0));
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_nest");
    assert_eq!(
        outcome_named(&rows, "p_n"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("v=3")),
        "outputs={outputs:?}"
    );
}

#[test]
fn nested_waiting_procedure_stays_compiled() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package w4n_pkg is
  procedure outer_p(signal c : std_logic; variable x : inout integer);
end package w4n_pkg;

package body w4n_pkg is
  procedure outer_p(signal c : std_logic; variable x : inout integer) is
    procedure inner_p(signal c : std_logic) is
    begin
      wait until rising_edge(c);
    end procedure;
  begin
    inner_p(c);
    x := x + 1;
  end procedure;
end package body w4n_pkg;

library ieee;
use ieee.std_logic_1164.all;
use work.w4n_pkg.all;

entity tb_w4_nestw is
end entity tb_w4_nestw;

architecture sim of tb_w4_nestw is
  signal clk : std_logic := '0';
begin
  clk <= not clk after 5 ns;

  p_n : process
    variable a : integer_vector(0 to 1) := (others => 0);
    variable v : integer := 0;
  begin
    for i in 1 to 3 loop
      outer_p(clk, v);
      a(0) := v;
    end loop;
    report "v=" & integer'image(v) & " a0=" & integer'image(a(0));
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_nestw");
    // Wave 5: `InterpCallWait` keeps the (hybrid) process compiled across the suspension.
    assert_eq!(
        outcome_named(&rows, "p_n"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(outputs.iter().any(|l| l.contains("v=3")), "outputs={outputs:?}");
}

#[test]
fn waiting_procedure_with_vector_actual_stays_compiled_exact() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package w4v_pkg is
  procedure grab_v(signal c : std_logic; signal d : std_logic_vector; variable x : out std_logic_vector);
end package w4v_pkg;

package body w4v_pkg is
  procedure grab_v(signal c : std_logic; signal d : std_logic_vector; variable x : out std_logic_vector) is
  begin
    wait until rising_edge(c);
    x := d;
  end procedure;
end package body w4v_pkg;

library ieee;
use ieee.std_logic_1164.all;
use work.w4v_pkg.all;

entity tb_w4_vecw is
end entity tb_w4_vecw;

architecture sim of tb_w4_vecw is
  signal clk : std_logic := '0';
  signal d : std_logic_vector(3 downto 0) := "Z1U0";
begin
  clk <= not clk after 5 ns;

  p_v : process
    variable v : std_logic_vector(3 downto 0) := "0000";
  begin
    grab_v(clk, d, v);
    report "v=" & to_string(v);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_vecw");
    // W6-4b: the 'Z'/'U' result round-trips exactly through the 9-state lift, so the
    // process stays compiled (VM == eval-only is checked above).
    assert_eq!(
        outcome_named(&rows, "p_v"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(outputs.iter().any(|l| l.contains("v=Z1U0")), "outputs={outputs:?}");
}

#[test]
fn finish_inside_interpreted_statement() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use std.env.all;

entity tb_w4_fin is
end entity tb_w4_fin;

architecture sim of tb_w4_fin is
begin
  p_n : process
    variable a : integer_vector(0 to 1) := (others => 0);
  begin
    a(0) := 1;
    if a(0) = 1 then
      report "bye";
      std.env.finish;
    end if;
    report "unreachable";
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_fin");
    assert_eq!(
        outcome_named(&rows, "p_n"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("bye")),
        "outputs={outputs:?}"
    );
    assert!(
        !outputs.iter().any(|l| l.contains("unreachable")),
        "outputs={outputs:?}"
    );
}

#[test]
fn mutually_recursive_overloads_are_non_waiting() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package w4c_pkg is
  procedure chk(a : integer; b : integer);
  procedure chk(a : string; b : string);
  procedure chk(a : boolean; b : boolean);
end package w4c_pkg;

package body w4c_pkg is
  procedure chk(a : integer; b : integer) is
  begin
    if a /= b then
      report "int mismatch";
    end if;
  end procedure;

  procedure chk(a : string; b : string) is
  begin
    chk(a'length, b'length);
  end procedure;

  procedure chk(a : boolean; b : boolean) is
  begin
    if a then
      chk(1, 1);
    end if;
  end procedure;
end package body w4c_pkg;

library ieee;
use ieee.std_logic_1164.all;
use work.w4c_pkg.all;

entity tb_w4_cyc is
end entity tb_w4_cyc;

architecture sim of tb_w4_cyc is
begin
  p_c : process
    variable v : integer_vector(0 to 1) := (others => 0);
  begin
    for i in 1 to 3 loop
      chk(i, i);
      chk("ab", "cd");
      v(0) := v(0) + i;
    end loop;
    report "v0=" & integer'image(v(0));
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_cyc");
    assert_eq!(
        outcome_named(&rows, "p_c"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("v0=6")),
        "outputs={outputs:?}"
    );
}

#[test]
fn interp_stmt_syncs_only_referenced_slots_but_stays_correct() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_w4_slots is
end entity tb_w4_slots;

architecture sim of tb_w4_slots is
begin
  p_h : process
    variable s1 : std_logic_vector(31 downto 0) := x"0000_0001";
    variable n : integer := 0;
    variable m : integer := 0;
    variable a : integer_vector(0 to 3) := (others => 0);
  begin
    for i in 0 to 3 loop
      a(i) := n + i;
      n := n + 1;
      m := a(i) * 2;
      s1 := s1(30 downto 0) & '0';
    end loop;
    report "m=" & integer'image(m) & " n=" & integer'image(n) & " s1=" & to_hstring(s1);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_slots");
    assert_eq!(
        outcome_named(&rows, "p_h"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?} outputs={outputs:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("n=4")),
        "outputs={outputs:?}"
    );
}

#[test]
fn hybrid_keeps_z_in_vector_locals() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use std.textio.all;

entity tb_w4_zvec is
end entity tb_w4_zvec;

architecture sim of tb_w4_zvec is
begin
  p_h : process
    variable a : integer_vector(0 to 1) := (others => 0);
    variable v : std_logic_vector(3 downto 0) := "0000";
    variable l : line;
  begin
    a(0) := 1;
    v := "01ZX";
    v(3) := 'Z';
    write(l, string'("v="));
    write(l, to_string(v));
    writeline(output, l);
    report "r=" & to_string(v);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w4_zvec");
    assert_eq!(
        outcome_named(&rows, "p_h"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?} outputs={outputs:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("r=Z1ZX")),
        "outputs={outputs:?}"
    );
}
