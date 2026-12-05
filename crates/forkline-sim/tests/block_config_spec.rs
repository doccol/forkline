//! IEEE 1076 §7.3: a configuration specification in a block declarative part binds
//! the component instances of that block (tc3148).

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

#[test]
fn block_configuration_spec_binds_instance() {
    assert_ok(r#"
entity ea is generic (g : integer := 1); end entity;
architecture good of ea is
begin
  process begin report "BOUND_GOOD"; wait; end process;
end architecture;
architecture bad of ea is
begin
  process begin report "BOUND_BAD"; wait; end process;
end architecture;
entity t is end entity;
architecture a of t is
begin
  blk : block
    component sock end component;
    for u : sock use entity work.ea(good);
  begin
    u : sock;
  end block;
  process begin wait for 1 ns; report "DONE_OK"; wait; end process;
end architecture;
"#);
    let (_, out) = run(r#"
entity ea is end entity;
architecture good of ea is begin process begin report "BOUND_GOOD"; wait; end process; end architecture;
entity t is end entity;
architecture a of t is
begin
  blk : block
    component sock end component;
    for u : sock use entity work.ea(good);
  begin
    u : sock;
  end block;
end architecture;
"#, "t", 10);
    assert!(out.iter().any(|l| l.contains("BOUND_GOOD")), "{out:?}");
}

/// tc3128 shape: the binding indication's generic map applies and its actual may read
/// the component's own generic (default 2 here, so g1 = 4).
#[test]
fn block_binding_generic_map_reads_component_generic() {
    assert_ok(r#"
entity ea is generic (g1 : integer := 3); end entity;
architecture a of ea is
begin
  process begin
    assert g1 = 4 report "g1 = " & integer'image(g1) severity error;
    report "DONE_OK";
    wait;
  end process;
end architecture;
entity t is end entity;
architecture a of t is
begin
  blk : block
    component sock generic (g1 : integer := 2); end component;
    for u : sock use entity work.ea(a) generic map (g1 => g1 + g1);
  begin
    u : sock;
  end block;
end architecture;
"#);
}
