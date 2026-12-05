//! Block ports and port maps (IEEE 1076 §11.2). Elab/sema only; no per-cycle cost.
//! Covers VESTS billowitch tc1677–tc1679, tc3032–tc3034, tc3046–tc3048, tc3050–tc3053.

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(top: &str, src: &str) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("c.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab");
    let mut sim = Simulator::new(&design);
    sim.run_until(20_000_000_000);
    (sim.state.errors, sim.state.output_lines.clone())
}

fn check(top: &str, src: &str, want: &str) {
    let (errs, lines) = run(top, src);
    assert_eq!(errs, 0, "errors={errs} lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains(want)),
        "missing `{want}` in {lines:?}"
    );
}

const UNASSOC: &str = r#"
entity e is
end e;
architecture a of e is
begin
  bl: block
    port (i: integer := 4; b: bit := '1');
  begin
    assert i = 4 and b = '1'
      report "unassociated block port default failed"
      severity failure;
    assert not (i = 4 and b = '1')
      report "PASSED TEST: unassociated"
      severity note;
  end block;
end a;
"#;

const MAPPED_OUT: &str = r#"
entity e is
end e;
architecture a of e is
  subtype bv4 is bit_vector(0 to 3);
  signal s: bit_vector(0 to 7) := "10101100";
begin
  bl: block
    port (v: out bv4 := "1010");
    port map (s(0 to 3));
  begin
    v <= "0101" after 10 ns;
  end block;
  process
  begin
    wait for 1 ns;
    assert s = "10101100"
      report "initial slice failed"
      severity failure;
    wait for 10 ns;
    assert s = "01011100"
      report "mapped out port did not update the actual"
      severity failure;
    assert not (s = "01011100")
      report "PASSED TEST: mapped_out"
      severity note;
    wait;
  end process;
end a;
"#;

const GENERIC_AND_PORT: &str = r#"
entity e is
end e;
architecture a of e is
  type ca is array (integer range <>) of integer;
  signal s: ca(1 to 3) := (0, 0, 0);
begin
  bl: block
    generic (gi: ca(1 to 3));
    generic map (gi => (1, 2, 3));
    port (s11: out ca(1 to 3));
    port map (s11 => s);
  begin
    assert gi(1) = 1 and gi(2) = 2 and gi(3) = 3
      report "block generic failed"
      severity failure;
    s11 <= gi;
  end block;
  process
  begin
    wait for 1 ns;
    assert s(1) = 1 and s(2) = 2 and s(3) = 3
      report "mapped array port failed"
      severity failure;
    assert not (s(1) = 1)
      report "PASSED TEST: generic_and_port"
      severity note;
    wait;
  end process;
end a;
"#;

#[test]
fn unassociated_block_ports_use_defaults() {
    check("e", UNASSOC, "PASSED TEST: unassociated");
}

#[test]
fn mapped_out_block_port_updates_actual() {
    check("e", MAPPED_OUT, "PASSED TEST: mapped_out");
}

#[test]
fn block_generic_and_port_map() {
    check("e", GENERIC_AND_PORT, "PASSED TEST: generic_and_port");
}

const PORT_SUBTYPE: &str = r#"
entity e is
end e;
architecture a of e is
  signal s : bit_vector(1 to 3) := "101";
begin
  b: block is
    port ( p : in bit_vector );
    port map ( s );
    signal t : p'subtype;
  begin
    t <= p;
    process is
    begin
      wait for 1 ns;
      assert t = "101"
        report "block port 'subtype signal failed"
        severity failure;
      assert not (t = "101")
        report "PASSED TEST: port_subtype"
        severity note;
      wait;
    end process;
  end block;
end a;
"#;

const GENERIC_PORT_THEN_SUBTYPE: &str = r#"
entity e is
end e;
architecture a of e is
  signal s : bit_vector(1 to 3) := "010";
begin
  b: block is
    generic ( n : natural := 3 );
    port ( p : in bit_vector(1 to n) );
    port map ( s );
    signal t : p'subtype;
  begin
    t <= p;
    process is
    begin
      wait for 1 ns;
      assert t = "010" and t'length = n
        report "generic-sized port 'subtype failed"
        severity failure;
      assert not (t = "010")
        report "PASSED TEST: generic_port_subtype"
        severity note;
      wait;
    end process;
  end block;
end a;
"#;

#[test]
fn block_port_subtype_used_in_decl() {
    check("e", PORT_SUBTYPE, "PASSED TEST: port_subtype");
}

#[test]
fn block_generic_sizes_port_and_decl_uses_port_subtype() {
    check("e", GENERIC_PORT_THEN_SUBTYPE, "PASSED TEST: generic_port_subtype");
}


const PORT_SUBTYPE_RECORD_FIELD: &str = r#"
entity e is
end e;
architecture a of e is
  signal s : bit_vector(1 to 3) := "000";
begin
  b: block is
    port ( p1 : in bit_vector );
    port map ( s );
    type t_rec is record
      f2 : p1'subtype;
    end record;
    signal r : t_rec;
  begin
    r.f2(1) <= '1';
    process is
    begin
      wait for 1 ns;
      assert r.f2 = "100"
        report "record field of port 'subtype failed"
        severity failure;
      assert not (r.f2 = "100")
        report "PASSED TEST: port_subtype_record"
        severity note;
      wait;
    end process;
  end block;
end a;
"#;

const ENTITY_PORT_SUBTYPE_OTHERS: &str = r#"
entity subtype_test is
  port (
    i_data : in bit_vector;
    o_data : out bit_vector
  );
end entity;

architecture rtl of subtype_test is
  signal data : i_data'subtype := (others => '0');
begin
  data <= i_data;
  o_data <= data;
end architecture;

entity e is
end entity;

architecture a of e is
  signal data1 : bit_vector(3 downto 0) := "1010";
  signal data2 : bit_vector(3 downto 0);
begin
  c: entity work.subtype_test
    port map (i_data => data1, o_data => data2);
  process is
  begin
    wait for 1 ns;
    assert data2 = "1010"
      report "entity port 'subtype others-init failed"
      severity failure;
    assert not (data2 = "1010")
      report "PASSED TEST: entity_port_subtype"
      severity note;
    wait;
  end process;
end a;
"#;

#[test]
fn block_port_subtype_used_in_record_field() {
    check("e", PORT_SUBTYPE_RECORD_FIELD, "PASSED TEST: port_subtype_record");
}

#[test]
fn entity_unconstrained_port_subtype_allows_others_init() {
    check("e", ENTITY_PORT_SUBTYPE_OTHERS, "PASSED TEST: entity_port_subtype");
}
