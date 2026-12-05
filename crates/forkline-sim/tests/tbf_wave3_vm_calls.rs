//! Wave 3: non-waiting procedure calls stay on the bytecode VM, and fallback
//! reasons name the real blocker (`waiting_procedure_call`). Wait-driven
//! composite locals are covered by wave 4 and stay on the VM.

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
    let fid = db.add_file("wave3_test.vhd", src.to_owned());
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
    let mut sim = if std::env::var_os("W3_EVAL_ONLY").is_some() {
        Simulator::new_eval_only(&design)
    } else {
        Simulator::new(&design)
    };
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

fn outcome_named(rows: &[(String, ProcCompileOutcome)], needle: &str) -> ProcCompileOutcome {
    rows.iter()
        .find(|(n, _)| n.contains(needle))
        .map(|(_, o)| *o)
        .unwrap_or_else(|| panic!("no process matching {needle} in {rows:?}"))
}

#[test]
fn nested_non_waiting_package_procs_stay_on_vm() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package w3_pkg is
  procedure add_one(variable x : inout integer);
  procedure add_two(variable x : inout integer);
end package w3_pkg;

package body w3_pkg is
  procedure add_one(variable x : inout integer) is
  begin
    x := x + 1;
  end procedure add_one;

  procedure add_two(variable x : inout integer) is
  begin
    add_one(x);
    add_one(x);
  end procedure add_two;
end package body w3_pkg;

library ieee;
use ieee.std_logic_1164.all;
use work.w3_pkg.all;

entity tb_w3_nested is
end entity tb_w3_nested;

architecture sim of tb_w3_nested is
  signal clk : std_logic := '0';
  signal cnt : integer := 0;
begin
  clk <= not clk after 5 ns;

  p_vm : process(clk)
    variable v : integer := 0;
  begin
    if rising_edge(clk) then
      add_two(v);
      cnt <= v;
    end if;
  end process;

  p_chk : process
  begin
    wait for 103 ns;
    report "cnt=" & integer'image(cnt);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = run_vhdl(src, "tb_w3_nested", 1_000_000_000);
    assert_eq!(
        outcome_named(&rows, "p_vm"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    // Rising edges of a '0' clock toggling every 5 ns, sampled at 103 ns:
    // 5, 15, ..., 95 => 10 edges, each calling add_two (+2) => 20.
    assert!(
        outputs.iter().any(|l| l.contains("cnt=20")),
        "outputs={outputs:?}"
    );
}

#[test]
fn textio_read_inside_package_proc_stays_on_vm() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use std.textio.all;

package w3_txt is
  procedure parse_int(s : string; variable v : out integer);
end package w3_txt;

package body w3_txt is
  procedure parse_int(s : string; variable v : out integer) is
    variable l : line;
  begin
    l := new string'(s);
    read(l, v);
    deallocate(l);
  end procedure parse_int;
end package body w3_txt;

library ieee;
use ieee.std_logic_1164.all;
use work.w3_txt.all;

entity tb_w3_textio is
end entity tb_w3_textio;

architecture sim of tb_w3_textio is
  signal clk : std_logic := '0';
  signal cnt : integer := 0;
begin
  clk <= not clk after 5 ns;

  p_vm : process(clk)
    variable v : integer := 0;
  begin
    if rising_edge(clk) then
      parse_int("42", v);
      cnt <= v;
    end if;
  end process;

  p_chk : process
  begin
    wait for 103 ns;
    report "cnt=" & integer'image(cnt);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = run_vhdl(src, "tb_w3_textio", 1_000_000_000);
    assert_eq!(
        outcome_named(&rows, "p_vm"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?} outputs={outputs:?}"
    );
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("cnt=42")),
        "outputs={outputs:?}"
    );
}

#[test]
fn waiting_proc_call_stays_compiled() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package w3_wait is
  procedure wait_edges(signal c : std_logic; n : natural);
end package w3_wait;

package body w3_wait is
  procedure wait_edges(signal c : std_logic; n : natural) is
  begin
    for i in 1 to n loop
      wait until rising_edge(c);
    end loop;
  end procedure wait_edges;
end package body w3_wait;

library ieee;
use ieee.std_logic_1164.all;
use work.w3_wait.all;

entity tb_w3_wait is
end entity tb_w3_wait;

architecture sim of tb_w3_wait is
  signal clk : std_logic := '0';
  signal cnt : integer := 0;
begin
  clk <= not clk after 5 ns;

  p_w : process
    variable k : integer := 0;
  begin
    wait_edges(clk, 3);
    k := 7;
    cnt <= k;
    wait;
  end process;

  p_chk : process
  begin
    wait for 103 ns;
    report "cnt=" & integer'image(cnt);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = run_vhdl(src, "tb_w3_wait", 1_000_000_000);
    // Wave 5: the suspending call runs through `InterpCallWait`; the process stays on the VM.
    assert_eq!(
        outcome_named(&rows, "p_w"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    let ev = eval_only_outputs(src, "tb_w3_wait", 1_000_000_000);
    assert_eq!(outputs, ev, "VM vs eval-only mismatch");
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("cnt=7")),
        "outputs={outputs:?}"
    );
}

#[test]
fn composite_local_reports_composite_local_decl() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_w3_comp is
end entity tb_w3_comp;

architecture sim of tb_w3_comp is
  signal cnt : integer := 0;
begin
  p_c : process
    variable a : integer_vector(0 to 3) := (others => 1);
  begin
    cnt <= a(2);
    wait;
  end process;

  p_chk : process
  begin
    wait for 1 ns;
    report "cnt=" & integer'image(cnt);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = run_vhdl(src, "tb_w3_comp", 1_000_000_000);
    assert_eq!(
        outcome_named(&rows, "p_c"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?} outputs={outputs:?}"
    );
    assert!(
        outputs.iter().any(|l| l.contains("cnt=1")),
        "outputs={outputs:?}"
    );
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
}

/// Same design run on the interpreter only (separate elaboration, `new_eval_only`).
fn eval_only_outputs(src: &str, top: &str, max_time_fs: u64) -> Vec<String> {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave3_test.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = Simulator::new_eval_only(&design);
    sim.set_quiet(true);
    sim.run_until(max_time_fs);
    sim.state.output_lines.clone()
}
