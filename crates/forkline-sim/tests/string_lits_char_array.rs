//! String literals as values of a 1-D array of CHARACTER (IEEE 1076 §9.3.2).
//! Sema-only typing; no per-cycle cost. Covers VESTS billowitch tc113/114/117/118,
//! tc1075, tc1493, tc2370.

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn analyze(src: &str) -> SemaWorkspace {
    let mut db = SourceDb::new();
    let fid = db.add_file("c.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    ws
}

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
    sim.run_until(10_000_000_000);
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

const CUSTOM_STRING: &str = r#"
entity e is
end e;
architecture a of e is
begin
  process
    type kring is array (natural range <>) of character;
    variable k : kring(1 to 10) := "it is cold";
  begin
    assert k = "it is cold"
      report "custom string compare failed"
      severity failure;
    assert not (k = "it is cold")
      report "PASSED TEST: custom_string"
      severity note;
    wait;
  end process;
end a;
"#;

const PORT_DEFAULT: &str = r#"
package p is
  type apollo_string is array (integer range 1 to 8) of character;
end p;
use work.p.all;
entity e is
  port (s : inout apollo_string := "abcdefgh");
end e;
architecture a of e is
begin
  process
  begin
    assert s = "abcdefgh"
      report "port default failed"
      severity failure;
    assert not (s = "abcdefgh")
      report "PASSED TEST: port_default"
      severity note;
    wait;
  end process;
end a;
"#;

const CASE_CHOICE: &str = r#"
entity e is
end e;
architecture a of e is
begin
  process
    type scal is array (0 to 1) of character;
    variable kk : scal := "TH";
    variable k : integer := 0;
  begin
    case kk is
      when "TH" => k := 5;
      when others => null;
    end case;
    assert k = 5
      report "case choice failed"
      severity failure;
    assert not (k = 5)
      report "PASSED TEST: case_choice"
      severity note;
    wait;
  end process;
end a;
"#;

const CHAR_INDEXED: &str = r#"
entity e is
end e;
architecture a of e is
begin
  process
    type cstring is array (character range <>) of character;
    constant c1 : cstring('A' to 'H') := "BCDEFGHA";
    variable v : character;
  begin
    v := c1('A');
    assert v = 'B'
      report "char-indexed failed"
      severity failure;
    assert not (v = 'B')
      report "PASSED TEST: char_indexed"
      severity note;
    wait;
  end process;
end a;
"#;

const BAD_SLV: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
entity e is
end e;
architecture a of e is
  signal s : std_logic_vector(1 to 5) := "hello";
begin
end a;
"#;

#[test]
fn string_lit_initializes_custom_character_array() {
    check("e", CUSTOM_STRING, "PASSED TEST: custom_string");
}

#[test]
fn string_lit_port_default_on_custom_character_array() {
    check("e", PORT_DEFAULT, "PASSED TEST: port_default");
}

#[test]
fn string_lit_case_choice_on_custom_character_array() {
    check("e", CASE_CHOICE, "PASSED TEST: case_choice");
}

#[test]
fn string_lit_character_indexed_array_types() {
    // Indexing a character-indexed array is a separate issue; this family
    // only makes the string literal a legal value of the array type.
    let ws = analyze(CHAR_INDEXED);
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
}

#[test]
fn string_lit_hello_is_not_std_logic_vector() {
    let ws = analyze(BAD_SLV);
    assert!(
        ws.diags.has_errors(),
        "expected a type error for \"hello\" as std_logic_vector"
    );
}
