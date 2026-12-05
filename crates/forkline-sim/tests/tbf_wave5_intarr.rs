//! Wave 5: integer-array locals in hybrid processes are indexed in place by the VM.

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
    let fid = db.add_file("wave5_intarr.vhd", src.to_owned());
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
    let fid = db.add_file("wave5_intarr.vhd", src.to_owned());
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

fn assert_vm_matches_eval(
    src: &str,
    top: &str,
) -> (usize, Vec<String>, Vec<(String, ProcCompileOutcome)>) {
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
fn int_array_histogram_in_place() {
    let src = r#"
package w5_iv is
  type t_iv is array (natural range <>) of integer;
end package w5_iv;

use work.w5_iv.all;

entity tb_w5_hist is
end entity tb_w5_hist;

architecture sim of tb_w5_hist is
begin
  p_h : process
    variable cnt : t_iv(0 to 9) := (others => 0);
    variable v : integer := 0;
  begin
    for i in 1 to 1000 loop
      v := (i * 7) mod 10;
      cnt(v) := cnt(v) + 1;
    end loop;
    for i in cnt'range loop
      report integer'image(i) & ":" & integer'image(cnt(i));
    end loop;
    cnt := (others => 5);
    report integer'image(cnt(9) + cnt'length + cnt'high);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w5_hist");
    assert_eq!(
        outcome_named(&rows, "p_h"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    for d in 0..10 {
        let needle = format!("{d}:100");
        assert!(
            outputs.iter().any(|l| l.contains(&needle)),
            "missing {needle} in {outputs:?}"
        );
    }
    assert!(
        outputs.iter().any(|l| l.contains("24")),
        "outputs={outputs:?}"
    );
}

#[test]
fn integer_vector_downto_and_bulk() {
    let src = r#"
entity tb_w5_dn is
end entity tb_w5_dn;

architecture sim of tb_w5_dn is
begin
  p_h : process
    variable b : integer_vector(15 downto 0);
    variable s : integer := 0;
  begin
    for i in b'range loop
      b(i) := -1000 + i * 3;
    end loop;
    for i in b'range loop
      s := s + b(i);
    end loop;
    report integer'image(s);
    report integer'image(b'left) & integer'image(b'low);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w5_dn");
    assert_eq!(
        outcome_named(&rows, "p_h"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("-15640")),
        "outputs={outputs:?}"
    );
    assert!(
        outputs.iter().any(|l| l.contains("150")),
        "outputs={outputs:?}"
    );
}

#[test]
fn int_array_out_of_range_error_matches_eval() {
    let src = r#"
entity tb_w5_oob is
end entity tb_w5_oob;

architecture sim of tb_w5_oob is
begin
  p_h : process
    variable a : integer_vector(0 to 3) := (others => 0);
    variable k : integer := 10;
  begin
    a(k) := 1;
    report "after";
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w5_oob");
    assert_eq!(
        outcome_named(&rows, "p_h"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert!(errors >= 1, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("outside of")),
        "outputs={outputs:?}"
    );
}

#[test]
fn int_array_passed_to_interpreted_call() {
    let src = r#"
package w5_sum is
  procedure show(v : integer_vector);
end package w5_sum;

package body w5_sum is
  procedure show(v : integer_vector) is
    variable s : integer := 0;
  begin
    for i in v'range loop
      s := s + v(i);
    end loop;
    report integer'image(s);
  end procedure;
end package body w5_sum;

use work.w5_sum.all;

entity tb_w5_call is
end entity tb_w5_call;

architecture sim of tb_w5_call is
begin
  p_h : process
    variable a : integer_vector(0 to 3) := (others => 0);
  begin
    for i in a'range loop
      a(i) := i + 1;
    end loop;
    show(a);
    wait;
  end process;
end architecture sim;
"#;
    let (errors, outputs, rows) = assert_vm_matches_eval(src, "tb_w5_call");
    assert_eq!(
        outcome_named(&rows, "p_h"),
        ProcCompileOutcome::CompiledVm,
        "rows={rows:?}"
    );
    assert_eq!(errors, 0, "outputs={outputs:?}");
    assert!(
        outputs.iter().any(|l| l.contains("10")),
        "outputs={outputs:?}"
    );
}
