//! Leftover association-list / port-map / aggregate-choice analyzer rules.

use forkline_base::SourceDb;
use forkline_sema::SemaWorkspace;

fn error_codes(src: &str) -> Vec<String> {
    let mut db = SourceDb::new();
    let fid = db.add_file("t.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "parse errors: {:?}", parsed.diags);
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    ws.diags
        .items()
        .iter()
        .map(|d| d.code.to_string())
        .collect()
}

fn has(src: &str, code: &str) -> bool {
    error_codes(src).iter().any(|c| c == code)
}

#[test]
fn component_port_map_actual_type_must_match_formal() {
    let src = r#"
entity child is
  port (input_1 : in bit; input_2 : in bit; output : out bit);
end;
architecture a of child is
begin
end;

entity t is
  port (x : in bit; z : out bit);
end;
architecture a of t is
  component input2
    port (input_1 : in bit; input_2 : in bit; output : out bit);
  end component;
  type byte is array (1 to 8) of bit;
  signal a1 : byte;
begin
  g1: input2 port map (x, a1, z);
end;
"#;
    assert!(has(src, "E_TYPE_MISMATCH"), "{:?}", error_codes(src));
}

#[test]
fn component_port_map_matching_types_stay_legal() {
    let src = r#"
entity t is
  port (x : in bit; z : out bit);
end;
architecture a of t is
  component input2
    port (input_1 : in bit; input_2 : in bit; output : out bit);
  end component;
  signal s : bit;
begin
  g1: input2 port map (x, s, z);
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn aggregate_others_with_nonstatic_choice_stays_legal() {
    // NVC issue1637 / 2008: a non-static choice with `others` is legal.
    let src = r#"
entity e is end;
architecture a of e is
begin
  pr : process
    variable n : integer := 3;
    variable v : bit_vector(1 to 4);
  begin
    v := (n => '1', others => '0');
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn aggregate_others_with_static_choice_stays_legal() {
    let src = r#"
entity e is end;
architecture a of e is
  type t is array (1 to 4) of integer;
  constant c : integer := 2;
  signal s : t;
begin
  s <= t'(c => 12, others => 0);
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn conversion_formal_result_must_match_actual() {
    let src = r#"
package pkg is
  procedure p1 (a : in integer; b : out integer);
  function f1 (i : in integer) return real;
end;
package body pkg is
  procedure p1 (a : in integer; b : out integer) is
  begin
    b := a;
  end;
  function f1 (i : in integer) return real is
  begin
    return 1.0;
  end;
end;

use work.pkg.all;
entity e is end;
architecture a of e is
begin
  pr : process
    variable x : integer := 1;
  begin
    p1 (10, f1(b) => x);
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_TYPE_MISMATCH"), "{:?}", error_codes(src));
}

#[test]
fn type_conversion_formal_with_matching_actual_stays_legal() {
    let src = r#"
entity e is end;
architecture a of e is
  procedure p (a : in integer) is
  begin
  end;
begin
  pr : process
    variable x : integer := 1;
  begin
    p (integer(a) => x);
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn conversion_formal_pair_stays_legal() {
    // VESTS tc154: F1(b) => F2(x) is a pair of conversion functions.
    let src = r#"
package pkg is
  procedure p1 (a : in integer; b : inout integer);
  function f1 (i1 : in integer) return real;
  function f2 (i2 : in real) return integer;
end;
package body pkg is
  procedure p1 (a : in integer; b : inout integer) is
  begin
    b := a;
  end;
  function f1 (i1 : in integer) return real is
  begin
    return 10.0;
  end;
  function f2 (i2 : in real) return integer is
  begin
    return 10;
  end;
end;

use work.pkg.all;
entity e is end;
architecture a of e is
begin
  pr : process
    variable x : real := 1.0;
  begin
    p1 (10, f1(b) => f2(x));
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn component_subelement_and_conversion_formals_stay_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  component reg
    port (clk : in bit; d : in bit_vector(0 to 2); q : out bit_vector(0 to 2));
  end component;
  function to_int (s : bit) return integer is
  begin
    return 0;
  end;
  component model1
    port (f1 : out integer);
  end component;
  signal clock, z, n, o, zf, nf, ofl : bit;
  signal s1 : integer;
begin
  flag_reg : reg
    port map (
      clk => clock,
      d(0) => z, d(1) => n, d(2) => o,
      q(0) => zf, q(1) => nf, q(2) => ofl
    );
  t1 : model1
    port map (to_int(f1) => s1);
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn string_and_bit_string_actuals_on_array_ports_stay_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  component sub
    port (p0 : bit_vector; p1 : bit_vector(7 downto 0));
  end component;
begin
  i0 : sub port map (p0 => "101", p1 => x"ff");
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}
