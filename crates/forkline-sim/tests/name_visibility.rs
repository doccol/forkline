//! IEEE 1076 §11.2 / §11.7: a labeled concurrent `name;` is a component
//! instantiation when `name` denotes a visible component, and a concurrent
//! procedure call otherwise. A name that is neither must stay undeclared.

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn parse_analyze(src: &str, file: &str) -> SemaWorkspace {
    let mut db = SourceDb::new();
    let fid = db.add_file(file, src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    ws
}

fn run_sim(src: &str, top: &str, stop_ns: u64) -> (i32, usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("vis.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(
        !ws.diags.has_errors(),
        "sema errors: {:?}",
        ws.diags.items()
    );
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab");
    let mut sim = Simulator::new(&design);
    sim.set_verify_vm(true);
    sim.run_until(stop_ns * 1_000_000);
    (
        sim.state.exit_code,
        sim.state.errors,
        sim.state.output_lines.clone(),
    )
}

#[test]
fn labeled_component_inst_without_port_map() {
    // VESTS tc99 / tc837: `cmp : comp;` with no port/generic map.
    let src = r#"
entity child is
end entity;
architecture a of child is
begin
  process
  begin
    report "CHILD_RAN";
    wait;
  end process;
end architecture;

entity tb is
end entity;
architecture a of tb is
  component child
  end component;
begin
  cmp : child;
end architecture;
"#;
    let (code, errs, out) = run_sim(src, "tb", 10);
    assert_eq!(errs, 0, "errors: {out:?}");
    assert_eq!(code, 0);
    assert!(
        out.iter().any(|l| l.contains("CHILD_RAN")),
        "child was not elaborated: {out:?}"
    );
}

#[test]
fn labeled_concurrent_procedure_without_args_still_runs() {
    let src = r#"
entity tb is
end entity;
architecture a of tb is
  procedure stim is
  begin
    report "STIM_RAN";
  end procedure;
begin
  p : stim;
end architecture;
"#;
    let (code, errs, out) = run_sim(src, "tb", 10);
    assert_eq!(errs, 0, "errors: {out:?}");
    assert_eq!(code, 0);
    assert!(
        out.iter().any(|l| l.contains("STIM_RAN")),
        "procedure was not called: {out:?}"
    );
}

#[test]
fn undeclared_bare_concurrent_name_still_errors() {
    let src = r#"
entity tb is
end entity;
architecture a of tb is
begin
  bad : nope;
end architecture;
"#;
    let ws = parse_analyze(src, "bad.vhd");
    assert!(
        ws.diags.has_errors(),
        "expected undeclared name, got no diagnostics"
    );
    let msgs: Vec<String> = ws
        .diags
        .items()
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(
        msgs.iter()
            .any(|m| m.contains("E_UNDECLARED_NAME") && m.contains("nope")),
        "expected undeclared `nope`, got {msgs:?}"
    );
}

#[test]
fn unassociated_type_generic_still_errors() {
    // gna issue3021: a bare `label : comp;` is an instantiation, but a type
    // generic still must be associated.
    let src = r#"
entity child is
  generic (type t);
end entity;
architecture a of child is
begin
end architecture;

entity tb is
end entity;
architecture a of tb is
  component child
    generic (type t);
  end component;
begin
  inst : child;
end architecture;
"#;
    let ws = parse_analyze(src, "typeg.vhd");
    assert!(
        ws.diags.has_errors(),
        "expected unassociated type generic to be rejected"
    );
    let msgs: Vec<String> = ws
        .diags
        .items()
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(
        msgs.iter()
            .any(|m| m.contains("E_UNMAPPED_TYPE_GENERIC") && m.contains("t")),
        "expected unmapped type generic `t`, got {msgs:?}"
    );
}

#[test]
fn config_block_spec_must_be_architecture_name() {
    // VESTS tc839 / tc845: a configuration's top-level `for` must name an
    // architecture, not a block label or an undeclared identifier.
    let src = r#"
entity child is
end entity;
architecture a of child is
begin
end architecture;

entity tb is
end entity;
architecture a of tb is
  component child
  end component;
begin
  blk : block
  begin
    inst : child;
  end block;
end architecture;

configuration cfg of tb is
  for blk
    for inst : child
      use entity work.child(a);
    end for;
  end for;
end configuration;
"#;
    let ws = parse_analyze(src, "cfgblk.vhd");
    assert!(
        ws.diags.has_errors(),
        "expected invalid block specification to be rejected"
    );
    let msgs: Vec<String> = ws
        .diags
        .items()
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(
        msgs.iter()
            .any(|m| m.contains("E_CONFIG_BLOCK_SPEC") && m.contains("blk")),
        "expected E_CONFIG_BLOCK_SPEC for `blk`, got {msgs:?}"
    );
}

#[test]
fn instance_label_is_not_a_block_specification() {
    // VESTS tc848: `for inst` in a block configuration is not a block or
    // generate label in the architecture region.
    let src = r#"
entity child is
end entity;
architecture a of child is
begin
end architecture;

entity tb is
end entity;
architecture a of tb is
  component child
  end component;
begin
  inst : child;
end architecture;

configuration cfg of tb is
  for a
    for inst
    end for;
  end for;
end configuration;
"#;
    let ws = parse_analyze(src, "cfglbl.vhd");
    assert!(
        ws.diags.has_errors(),
        "expected instance label used as block spec to be rejected"
    );
    let msgs: Vec<String> = ws
        .diags
        .items()
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(
        msgs.iter()
            .any(|m| m.contains("E_CONFIG_BLOCK_SPEC") && m.contains("inst")),
        "expected E_CONFIG_BLOCK_SPEC for `inst`, got {msgs:?}"
    );
}

#[test]
fn undeclared_configuration_binding_still_errors() {
    // gna ticket88: `use configuration cfg` requires a visible configuration.
    let src = r#"
entity tb is
end entity;
architecture a of tb is
  component comp
  end component;
  for inst : comp use configuration cfg;
begin
  inst : comp;
end architecture;
"#;
    let ws = parse_analyze(src, "cfgbind.vhd");
    assert!(
        ws.diags.has_errors(),
        "expected undeclared configuration binding to be rejected"
    );
    let msgs: Vec<String> = ws
        .diags
        .items()
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(
        msgs.iter()
            .any(|m| m.contains("E_UNDECLARED_CONFIGURATION") && m.contains("cfg")),
        "expected undeclared configuration `cfg`, got {msgs:?}"
    );
}

#[test]
fn legal_configuration_of_bare_component_inst_is_clean() {
    let src = r#"
entity child is
end entity;
architecture ca of child is
begin
end architecture;

entity tb is
end entity;
architecture a of tb is
  component child
  end component;
begin
  blk : block
  begin
    inst : child;
  end block;
end architecture;

configuration cfg of tb is
  for a
    for blk
      for inst : child
        use entity work.child(ca);
      end for;
    end for;
  end for;
end configuration;
"#;
    let ws = parse_analyze(src, "cfglaw.vhd");
    let msgs: Vec<String> = ws
        .diags
        .items()
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(
        !ws.diags.has_errors(),
        "legal configuration was rejected: {msgs:?}"
    );
}

#[test]
fn config_of_entity_not_in_this_file_is_not_an_error() {
    // Ashenden book excerpts are configuration-only fragments; the entity
    // lives in another file. Missing units must not be reported as errors
    // when they are simply not part of this compilation.
    let src = r#"
configuration controller_with_timing of controller is
  for structural
    for state_reg : reg
      use entity work.reg(gate_level);
    end for;
  end for;
end configuration;
"#;
    let ws = parse_analyze(src, "fragment.vhd");
    let msgs: Vec<String> = ws
        .diags
        .items()
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(
        !ws.diags.has_errors(),
        "partial configuration unit was rejected: {msgs:?}"
    );
}

#[test]
fn implicit_guard_signal_is_visible_in_guarded_block() {
    // IEEE 1076 §11.2 / VESTS tc1747, tc3083, tc3084: a `block (expr)`
    // declares an implicit BOOLEAN signal GUARD, kept equal to the expression.
    let src = r#"
entity tb is
end entity;
architecture a of tb is
  signal s1 : bit := '0';
  signal seen : boolean := false;
begin
  s1 <= '1' after 5 ns;
  b : block (s1 = '1')
  begin
    process (GUARD)
    begin
      if GUARD then
        seen <= true;
      end if;
    end process;
  end block;
  process
  begin
    wait for 10 ns;
    assert seen report "GUARD did not become true" severity failure;
    report "GUARD_OK";
    wait;
  end process;
end architecture;
"#;
    let (code, errs, out) = run_sim(src, "tb", 20);
    assert_eq!(errs, 0, "errors: {out:?}");
    assert_eq!(code, 0);
    assert!(
        out.iter().any(|l| l.contains("GUARD_OK")),
        "GUARD was not visible or did not update: {out:?}"
    );
}

#[test]
fn guard_name_outside_guarded_block_still_errors() {
    let src = r#"
entity tb is
end entity;
architecture a of tb is
begin
  process
  begin
    if GUARD then
      null;
    end if;
    wait;
  end process;
end architecture;
"#;
    let ws = parse_analyze(src, "guard_outside.vhd");
    assert!(
        ws.diags.has_errors(),
        "expected undeclared GUARD, got no diagnostics"
    );
    let msgs: Vec<String> = ws
        .diags
        .items()
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(
        msgs.iter()
            .any(|m| m.contains("E_UNDECLARED_NAME") && m.to_ascii_lowercase().contains("guard")),
        "expected undeclared GUARD, got {msgs:?}"
    );
}

#[test]
fn unguarded_block_does_not_declare_implicit_guard() {
    let src = r#"
entity tb is
end entity;
architecture a of tb is
begin
  b : block
  begin
    process (GUARD)
    begin
      null;
    end process;
  end block;
end architecture;
"#;
    let ws = parse_analyze(src, "unguarded.vhd");
    assert!(
        ws.diags.has_errors(),
        "expected undeclared GUARD in unguarded block, got no diagnostics"
    );
    let msgs: Vec<String> = ws
        .diags
        .items()
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(
        msgs.iter()
            .any(|m| m.contains("E_UNDECLARED_NAME") && m.to_ascii_lowercase().contains("guard")),
        "expected undeclared GUARD, got {msgs:?}"
    );
}


#[test]
fn implicit_guard_is_not_assignable() {
    // IEEE 1076 §11.2: the implicit GUARD signal is not a legal assignment target.
    let src = r#"
entity tb is
end entity;
architecture a of tb is
  signal s1 : bit := '0';
begin
  b : block (s1 = '1')
  begin
    GUARD <= true;
  end block;
end architecture;
"#;
    let ws = parse_analyze(src, "write_guard.vhd");
    assert!(
        ws.diags.has_errors(),
        "expected assignment to GUARD to be rejected"
    );
    let msgs: Vec<String> = ws
        .diags
        .items()
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(
        msgs.iter().any(|m| m.contains("E_WRITE_GUARD")),
        "expected E_WRITE_GUARD, got {msgs:?}"
    );
}

#[test]
fn concurrent_procedure_retriggers_on_guard() {
    // VESTS tc1733: a concurrent procedure call that names GUARD as an in
    // actual is equivalent to a process that waits on GUARD.
    let src = r#"
entity tb is
end entity;
architecture a of tb is
  signal s1 : bit := '0';
  signal s2 : integer := 0;
  procedure set_if (signal g : in boolean; signal here : out integer) is
  begin
    if g then
      here <= 5;
    else
      here <= 6;
    end if;
  end procedure;
begin
  s1 <= '1' after 5 ns;
  b : block (s1 = '1')
  begin
    set_if(GUARD, s2);
  end block;
  process
  begin
    wait for 10 ns;
    assert s2 = 5 report "procedure did not retrigger on GUARD" severity failure;
    report "PROC_GUARD_OK";
    wait;
  end process;
end architecture;
"#;
    let (code, errs, out) = run_sim(src, "tb", 20);
    assert_eq!(errs, 0, "errors: {out:?}");
    assert_eq!(code, 0);
    assert!(
        out.iter().any(|l| l.contains("PROC_GUARD_OK")),
        "concurrent procedure did not retrigger: {out:?}"
    );
}

#[test]
fn concurrent_call_with_only_constant_actuals_stays_vm_compilable() {
    // Perf pin: `p(1 ms);` has no signal actuals, so its equivalent process
    // is `call; wait;` and must stay on the bytecode VM fast path.
    let src = r#"
entity tb is
end entity;
architecture a of tb is
  procedure p (d : time) is
  begin
    report "P_RAN";
  end procedure;
begin
  p(1 ms);
end architecture;
"#;
    let mut db = SourceDb::new();
    let fid = db.add_file("vm.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, "tb", &ElabOptions::new()).expect("elab");
    let sim = Simulator::new(&design);
    let st = sim.plan.vm_stats();
    assert!(st.total_procs >= 1, "no processes");
    assert_eq!(
        st.fallback_eval, 0,
        "fast_path={:.1}% reasons={:?}",
        st.fast_path_pct(),
        st.fallback_reasons
    );
}

#[test]
fn concurrent_call_with_signal_actual_stays_vm_compilable() {
    // Perf pin: `p(s);` is `call; wait on s;` and `wait on <signals>` compiles to the VM.
    let src = r#"
entity tb is
end entity;
architecture a of tb is
  signal s : integer := 0;
  procedure p (signal x : in integer) is
  begin
    null;
  end procedure;
begin
  p(s);
  s <= 1 after 5 ns;
end architecture;
"#;
    let mut db = SourceDb::new();
    let fid = db.add_file("vm2.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, "tb", &ElabOptions::new()).expect("elab");
    let sim = Simulator::new(&design);
    let st = sim.plan.vm_stats();
    assert_eq!(
        st.fallback_eval, 0,
        "fast_path={:.1}% reasons={:?}",
        st.fast_path_pct(),
        st.fallback_reasons
    );
}
