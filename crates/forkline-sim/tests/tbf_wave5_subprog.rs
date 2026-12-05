//! Wave 5: package and architecture subprograms compiled once to bytecode frames.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::{ProcCompileOutcome, Simulator};

fn elaborate_design(src: &str, top: &str) -> forkline_elab::ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_test.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()))
}

fn run_vhdl(
    src: &str,
    top: &str,
    max_time_fs: u64,
) -> (usize, Vec<String>, Vec<(String, ProcCompileOutcome)>) {
    let design = elaborate_design(src, top);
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
    let design = elaborate_design(src, top);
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

fn compiled_subprograms(src: &str, top: &str) -> usize {
    let design = elaborate_design(src, top);
    let sim = Simulator::new(&design);
    sim.plan.bytecode.compiled_subprograms
}

#[test]
fn package_function_compiled_and_called() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package w5_pkg is
  function sq_plus(a : integer; b : integer) return integer;
end package w5_pkg;

package body w5_pkg is
  function sq_plus(a : integer; b : integer) return integer is
    variable t : integer := 0;
  begin
    t := a * a;
    return t + b;
  end function;
end package body w5_pkg;

library ieee;
use ieee.std_logic_1164.all;
use work.w5_pkg.all;

entity tb_w5_sq is
end entity tb_w5_sq;

architecture sim of tb_w5_sq is
begin
  p_acc : process
    variable acc : integer := 0;
  begin
    for i in 1 to 10 loop
      acc := acc + sq_plus(i, 1);
    end loop;
    report integer'image(acc);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w5_sq");
    assert_eq!(
        outcome_named(&rows, "p_acc"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("395")),
        "outputs={outputs:?}"
    );
    assert!(
        compiled_subprograms(src, "tb_w5_sq") >= 1,
        "expected a compiled package function"
    );
}

#[test]
fn package_procedure_out_inout_params() {
    let src = r#"
package w5_step_pkg is
  procedure step(variable x : inout integer; variable y : out integer; k : integer := 3);
end package w5_step_pkg;

package body w5_step_pkg is
  procedure step(variable x : inout integer; variable y : out integer; k : integer := 3) is
  begin
    x := x + k;
    y := x * 2;
    if x > 100 then
      return;
    end if;
  end procedure step;
end package body w5_step_pkg;

use work.w5_step_pkg.all;

entity tb_w5_step is
end entity tb_w5_step;

architecture sim of tb_w5_step is
begin
  p_step : process
    variable a : integer := 0;
    variable b : integer := 0;
  begin
    for i in 1 to 20 loop
      step(a, b);
      step(a, b, 5);
    end loop;
    report integer'image(a);
    report integer'image(b);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w5_step");
    assert_eq!(
        outcome_named(&rows, "p_step"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("160")),
        "outputs={outputs:?}"
    );
    assert!(
        outputs.iter().any(|l| l.contains("320")),
        "outputs={outputs:?}"
    );
}

#[test]
fn overloads_resolved_at_compile_time() {
    let src = r#"
package w5_pick_pkg is
  function pick(a : integer) return integer;
  function pick(a : boolean) return integer;
end package w5_pick_pkg;

package body w5_pick_pkg is
  function pick(a : integer) return integer is
  begin
    return a + 1;
  end function;

  function pick(a : boolean) return integer is
  begin
    if a then
      return 7;
    else
      return 9;
    end if;
  end function;
end package body w5_pick_pkg;

use work.w5_pick_pkg.all;

entity tb_w5_pick is
end entity tb_w5_pick;

architecture sim of tb_w5_pick is
begin
  p_pick : process
    variable n : integer := 4;
    variable r1 : integer := 0;
    variable r2 : integer := 0;
  begin
    r1 := pick(n);
    r2 := pick(true);
    report integer'image(r1);
    report integer'image(r2);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w5_pick");
    assert_eq!(
        outcome_named(&rows, "p_pick"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains('5')),
        "outputs={outputs:?}"
    );
    assert!(
        outputs.iter().any(|l| l.contains('7')),
        "outputs={outputs:?}"
    );
}

#[test]
fn nested_package_calls() {
    let src = r#"
package w5_nest_pkg is
  function add2(a : integer) return integer;
  function tri(a : integer) return integer;
  procedure bump(variable x : inout integer);
end package w5_nest_pkg;

package body w5_nest_pkg is
  function add2(a : integer) return integer is
  begin
    return a + 2;
  end function;

  function tri(a : integer) return integer is
  begin
    return add2(a) * 3;
  end function;

  procedure bump(variable x : inout integer) is
  begin
    x := tri(x) + 1;
  end procedure bump;
end package body w5_nest_pkg;

use work.w5_nest_pkg.all;

entity tb_w5_nest is
end entity tb_w5_nest;

architecture sim of tb_w5_nest is
begin
  p_nest : process
    variable x : integer := 4;
  begin
    bump(x);
    report integer'image(x);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w5_nest");
    assert_eq!(
        outcome_named(&rows, "p_nest"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("19")),
        "outputs={outputs:?}"
    );
}

#[test]
fn std_logic_param_procedure() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package w5_sl_pkg is
  procedure setb(variable s : out std_logic; v : boolean);
end package w5_sl_pkg;

package body w5_sl_pkg is
  procedure setb(variable s : out std_logic; v : boolean) is
  begin
    if v then
      s := '1';
    else
      s := 'Z';
    end if;
  end procedure setb;
end package body w5_sl_pkg;

library ieee;
use ieee.std_logic_1164.all;
use work.w5_sl_pkg.all;

entity tb_w5_sl is
end entity tb_w5_sl;

architecture sim of tb_w5_sl is
begin
  p_sl : process
    variable s : std_logic := 'U';
  begin
    setb(s, true);
    report std_logic'image(s);
    setb(s, false);
    report std_logic'image(s);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w5_sl");
    assert_eq!(
        outcome_named(&rows, "p_sl"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("'1'") || l.contains("1")),
        "outputs={outputs:?}"
    );
    assert!(
        outputs.iter().any(|l| l.contains("'Z'") || l.contains('Z')),
        "outputs={outputs:?}"
    );
}

#[test]
fn ineligible_subprogram_still_correct() {
    let src = r#"
package w5_str_pkg is
  procedure note(s : string);
end package w5_str_pkg;

package body w5_str_pkg is
  procedure note(s : string) is
  begin
    report s;
  end procedure note;
end package body w5_str_pkg;

use work.w5_str_pkg.all;

entity tb_w5_str is
end entity tb_w5_str;

architecture sim of tb_w5_str is
begin
  p_str : process
    variable n : integer := 0;
  begin
    note("hi");
    n := n + 1;
    report integer'image(n);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, _rows) = assert_vm_matches_eval(src, "tb_w5_str");
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("hi")),
        "outputs={outputs:?}"
    );
    assert!(
        outputs.iter().any(|l| l.contains('1')),
        "outputs={outputs:?}"
    );
}
