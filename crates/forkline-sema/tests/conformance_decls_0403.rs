//! Leftover VESTS 04.03 / 04.04 / deferred 03.02 analyzer rules.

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
fn positional_after_named_in_function_call_rejected() {
    let src = r#"
entity t is
  port (a : in bit; b : in integer; c : in boolean; d : in time; e : in real; o : inout integer);
end;
architecture a of t is
  function f (p1 : bit := '1'; p2 : integer := 1; p3 : boolean := true; p4 : time := 1 ns; p5 : real := 1.0) return integer is
  begin
    return 1;
  end;
begin
  p : process
  begin
    o <= f(p3 => c, p2 => b, p1 => a, d, e);
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_ASSOC"), "{:?}", error_codes(src));
}

#[test]
fn named_then_defaults_in_function_call_stay_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  function f (p1 : integer := 1; p2 : integer := 2) return integer is
  begin
    return p1 + p2;
  end;
  signal s : integer;
begin
  p : process
  begin
    s <= f(p2 => 5);
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn object_alias_of_a_type_mark_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
  type x is range 1 to 10;
  signal addr : bit;
  alias sign1 : x is x;
  alias sign2 : bit is addr;
begin
end;
"#;
    assert!(has(src, "E_ALIAS_TARGET"), "{:?}", error_codes(src));
}

#[test]
fn attribute_type_cannot_be_access_or_file() {
    let acc = r#"
entity t is end;
architecture a of t is
  type rec is record x : integer; end record;
  type acc is access rec;
  attribute ill1 : acc;
begin
end;
"#;
    let fil = r#"
entity t is end;
architecture a of t is
  type ft is file of integer;
  attribute ill2 : ft;
begin
end;
"#;
    assert!(has(acc, "E_ATTR_TYPE"), "{:?}", error_codes(acc));
    assert!(has(fil, "E_ATTR_TYPE"), "{:?}", error_codes(fil));
}

#[test]
fn attribute_spec_of_undeclared_signal_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
  attribute posi : natural;
  attribute posi of s : signal is 10;
  signal s : integer;
begin
end;
"#;
    assert!(has(src, "E_ATTR_SPEC"), "{:?}", error_codes(src));
}

#[test]
fn attribute_spec_after_signal_decl_stays_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  attribute posi : natural;
  signal s : integer;
  attribute posi of s : signal is 10;
begin
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn for_loop_range_bounds_must_share_a_type() {
    let src = r#"
entity t is end;
architecture a of t is
  type mvl1 is ('0', '1');
  type mvl2 is ('x', 'z');
begin
  p : process
  begin
    for i in mvl1'low to mvl2'high loop
    end loop;
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_RANGE_BOUND"), "{:?}", error_codes(src));
}

#[test]
fn for_loop_range_of_same_base_or_literals_stays_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  type mvl1 is ('0', '1');
  subtype nat is integer range 0 to 10;
begin
  p : process
  begin
    for i in 1 to 10 loop
    end loop;
    for i in integer'low to nat'high loop
    end loop;
    for i in mvl1'low to mvl1'high loop
    end loop;
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn attribute_spec_others_and_all_stay_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  signal a, b : bit;
  attribute dly : time;
  attribute dly of a, b : signal is 1 ns;
  attribute dly of others : signal is 2 ns;
  function one (p : integer) return integer is begin return p; end;
  attribute dly of all : function is 3 ns;
begin
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn for_loop_overloaded_enum_lits_with_a_common_type_stay_legal() {
    // VESTS tc1551: only type t2 contains both `b` and `c`.
    let src = r#"
entity t is end;
architecture a of t is
  type t1 is (a, b);
  type t2 is (b, c);
  type t3 is (c, d);
begin
  p : process
    variable k : integer := 0;
  begin
    for i in c downto b loop
      k := 5;
    end loop;
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn null_bit_vector_range_stays_legal() {
    // NVC issue200 / gna issue372: `-1 downto 0` is a null range of natural.
    let src = r#"
entity t is end;
architecture a of t is
begin
  p : process
    variable bv : bit_vector(-1 downto 0) := (others => '0');
  begin
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn bit_vector_downto_zero_stays_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  signal s : bit_vector(7 downto 0);
begin
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn twod_inner_aggregates_must_match_row_length() {
    let src = r#"
entity t is end;
architecture a of t is
  type m1 is array (0 to 1, 0 to 2) of bit;
begin
  p : process
    variable m2 : m1 := (('1', '0'), ('1', '0', '1'));
  begin
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_AGGREGATE"), "{:?}", error_codes(src));
}

#[test]
fn legal_twod_string_rows_stay_quiet() {
    let src = r#"
entity t is end;
architecture a of t is
  type t_array2d is array (natural range <>, natural range <>) of bit;
  signal s : t_array2d(1 to 3, 1 to 3);
begin
  p : process
  begin
    s <= ("101", "110", "111");
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn multidimensional_object_alias_stays_legal() {
    // VHDL-2008 allows this; do not reject on a 93-only leftover.
    let src = r#"
entity t is end;
architecture a of t is
  type array1 is array (positive range <>, natural range <>) of integer;
  signal c1 : array1(1 to 8, 0 to 7);
  alias one_bit : array1 is c1;
begin
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}
