//! Conformance: leftover VESTS 07.03 rules (aggregates, type conversions,
//! allocators, named integer/real arithmetic, function associations).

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
fn mixed_positional_and_named_array_associations_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
  type arr is array (1 to 6) of integer;
begin
  p : process
    variable x : arr := (1, 3, 5, 5 => 10, 6 => 12, 4 => 8);
  begin
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_AGGREGATE"), "{:?}", error_codes(src));
}

#[test]
fn positional_then_others_and_all_named_stay_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  type arr is array (0 to 3) of integer;
begin
  p : process
    variable a, b : arr;
  begin
    a := (0, 1, others => 2);
    b := (0 => 1, 1 => 2, others => 3);
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn record_others_must_cover_a_field() {
    let src = r#"
entity t is end;
architecture a of t is
  type rec is record e1 : integer; e2 : real; e3 : boolean; end record;
begin
  p : process
    variable p : rec := (3, 1.0, true, others => 3);
  begin
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_AGGREGATE"), "{:?}", error_codes(src));
}

#[test]
fn mixed_positional_and_named_record_stays_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  type rec is record e1 : integer; e2 : real; e3 : boolean; end record;
begin
  p : process
    variable v : rec := (3, e2 => 1.0, e3 => true);
  begin
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn named_choice_outside_index_range_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
  type a_index is range 0 to 15;
  type a_bus is array (a_index range <>) of bit;
  signal a_sig : a_bus(a_index range 0 to 3) := (4 => '1', others => '0');
begin
end;
"#;
    assert!(has(src, "E_AGGREGATE"), "{:?}", error_codes(src));
}

#[test]
fn named_choice_inside_index_range_stays_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  type a_index is range 0 to 15;
  type a_bus is array (a_index range <>) of bit;
  signal a_sig : a_bus(a_index range 0 to 3) := (3 => '1', others => '0');
begin
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn unconstrained_array_allocator_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
begin
  p : process
    type t1 is access bit_vector;
    variable v2 : t1 := new bit_vector;
  begin
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_ALLOCATOR"), "{:?}", error_codes(src));
}

#[test]
fn constrained_array_allocator_stays_legal() {
    let src = r#"
entity t is end;
architecture a of t is
begin
  p : process
    type t1 is access bit_vector;
    variable v2 : t1 := new bit_vector(7 downto 0);
  begin
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn type_conversion_of_string_literal_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
  subtype grapes is string;
  constant green : grapes := grapes ("CLSI");
begin
end;
"#;
    assert!(has(src, "E_TYPE_CONV"), "{:?}", error_codes(src));
}

#[test]
fn qualified_string_literal_stays_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  subtype grapes is string;
  constant green : grapes := grapes'("CLSI");
begin
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn type_conversion_operand_must_be_independently_typed() {
    let src = r#"
entity t is end;
architecture a of t is
begin
  p : process
    type grapes is (sweet, sour);
    type oranges is (sweet, bitter);
    variable green : grapes;
  begin
    green := grapes (sweet);
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_TYPE_CONV"), "{:?}", error_codes(src));
}

#[test]
fn qualified_enum_literal_stays_legal() {
    let src = r#"
entity t is end;
architecture a of t is
begin
  p : process
    type grapes is (sweet, sour);
    type oranges is (sweet, bitter);
    variable green : grapes;
  begin
    green := grapes'(sweet);
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn qualified_char_literal_must_belong_to_the_type() {
    let src = r#"
entity t is end;
architecture a of t is
begin
  p : process
    type bit_vctor is array (bit'('0') to bit'('C')) of integer;
  begin
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_TYPE_MISMATCH"), "{:?}", error_codes(src));
}

#[test]
fn qualified_bit_char_literal_stays_legal() {
    let src = r#"
entity t is end;
architecture a of t is
begin
  p : process
    type bit_vctor is array (bit'('0') to bit'('1')) of integer;
    variable v : bit_vctor;
  begin
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn formal_associated_twice_in_function_call_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
begin
  p : process
    function f_real (a, b, c : real; d : real := 4.0) return real is
    begin
      return a + b + c + d;
    end;
    subtype r is real range real'left to f_real(1.0, 2.0, 3.0, b => 4.0);
  begin
    wait;
  end process;
end;
"#;
    let c = error_codes(src);
    assert!(!c.is_empty(), "{c:?}");
}

#[test]
fn same_type_integer_sum_assigned_to_distinct_type_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
  type i1 is range 1 to 1000000;
  type i2 is range 1 to 10000000;
begin
  p : process
    variable n1 : i1;
    variable n2 : i2;
  begin
    n1 := n2 + n2;
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_TYPE_MISMATCH"), "{:?}", error_codes(src));
}

#[test]
fn same_type_integer_and_literal_arithmetic_stays_legal() {
    let src = r#"
entity t is end;
architecture a of t is
  type i2 is range 1 to 10000000;
begin
  p : process
    variable n2 : i2;
  begin
    n2 := n2 + n2;
    n2 := n2 + 1;
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn same_type_real_sum_assigned_to_distinct_type_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
  type x1 is range 1.0 to 100.0;
  type x2 is range 1.0 to 100.0;
begin
  p : process
    variable r1 : x1;
    variable r2 : x2;
  begin
    r1 := r2 + r2;
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_TYPE_MISMATCH"), "{:?}", error_codes(src));
}

#[test]
fn others_in_unconstrained_qualified_multidim_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
begin
  p : process
    type enum is (one);
    type c_array is array (enum range <>, enum range <>) of bit;
    subtype c_con is c_array (one to one, one to one);
    function f_c (par : c_con) return c_con is
    begin
      return (one => (one => '0'));
    end;
    variable v_c : c_con;
  begin
    v_c := f_c(c_array'(one => ('1', others => '0')));
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_AGGREGATE"), "{:?}", error_codes(src));
}

#[test]
fn scalar_association_for_twod_array_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
begin
  p : process
    type a_array is array (boolean range <>, integer range <>) of integer;
    subtype a_con is a_array (false to true, 1 to 2);
    function f return a_con is
    begin
      return (others => 3);
    end;
  begin
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_AGGREGATE"), "{:?}", error_codes(src));
}

#[test]
fn twod_aggregate_too_many_rows_rejected() {
    let src = r#"
entity t is end;
architecture a of t is
  type bit_vector2 is array (natural range <>, natural range <>) of bit;
begin
  p : process
    variable num1 : bit_vector2(0 to 1, 0 to 7) := (
      ('0', '0'), ('1', '1'),
      ('0', '1'), ('1', '1'),
      ('0', '1'), ('0', '1'),
      ('0', '1'), ('1', '1'),
      ('1', '0'), ('1', '0')
    );
  begin
    wait;
  end process;
end;
"#;
    assert!(has(src, "E_AGGREGATE"), "{:?}", error_codes(src));
}

#[test]
fn legal_twod_aggregate_stays_quiet() {
    let src = r#"
entity t is end;
architecture a of t is
  type a_array is array (boolean range <>, integer range <>) of integer;
  subtype a_con is a_array (false to true, 1 to 2);
begin
  p : process
    variable v : a_con := ((1, 2), (3, 4));
  begin
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn unconstrained_array_of_constrained_elems_others_legal() {
    // VESTS ashenden ch_04_fg_04_03: `others` in a constrained element aggregate
    // of an unconstrained 1-D array is legal.
    let src = r#"
entity t is end;
architecture a of t is
begin
  p : process
    type symbol is ('a', 't', 'd', 'h', digit, cr, other);
    type symbol_string is array (1 to 20) of symbol;
    type sample_array is array (positive range <>) of symbol_string;
    constant sample_command : sample_array :=
      (1 => ('a', 't', 'd', digit, digit, cr, others => other),
       2 => ('a', 't', 'h', cr, others => other));
  begin
    wait;
  end process;
end;
"#;
    assert!(error_codes(src).is_empty(), "{:?}", error_codes(src));
}

#[test]
fn string_literal_rows_in_twod_bit_array_are_legal() {
    // NVC issue840
    let src = r#"
entity t is end;
architecture a of t is
  type t_array2d is array (natural range <>, natural range <>) of bit;
  subtype t_sub is t_array2d(1 to 3, 1 to 3);
  signal s : t_sub;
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
