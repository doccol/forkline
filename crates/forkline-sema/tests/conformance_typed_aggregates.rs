//! Conformance: type-aware aggregate checks and user physical types (VESTS 07.03, 03.01).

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
    ws.diags.items().iter().map(|d| d.code.to_string()).collect()
}

fn body(decls: &str, stmt: &str) -> String {
    format!(
        "entity t is end;\narchitecture a of t is\nbegin\n p : process\n{decls}\n begin\n {stmt}\n wait;\n end process;\nend;\n"
    )
}

const REC: &str = "type rec is record e1 : integer; e2 : real; e3 : boolean; end record;\n variable v : rec;\n type arr is array (1 to 4) of integer;\n variable va : arr;";

#[test]
fn record_aggregate_unknown_field_rejected() {
    let c = error_codes(&body(REC, "v := (e1 => 1, nope => 2.0, e3 => true);"));
    assert!(c.iter().any(|c| c == "E_AGGREGATE"), "{c:?}");
}

#[test]
fn record_field_name_in_array_aggregate_rejected() {
    let c = error_codes(&body(REC, "va := (e1 => 22, others => 0);"));
    assert!(!c.is_empty(), "{c:?}");
}

#[test]
fn record_aggregate_element_type_mismatch_rejected() {
    let c = error_codes(&body(REC, "v := (e1 => 1, e2 => 23, e3 => true);"));
    assert!(c.iter().any(|c| c == "E_TYPE_MISMATCH"), "{c:?}");
}

#[test]
fn record_others_over_mixed_types_rejected() {
    let c = error_codes(&body(REC, "v := (e1 => 4, others => true);"));
    assert!(c.iter().any(|c| c == "E_AGGREGATE"), "{c:?}");
}

#[test]
fn record_aggregate_legal_forms_accepted() {
    for s in [
        "v := (1, 2.0, true);",
        "v := (e1 => 1, e2 => 2.0, e3 => true);",
        "v := (e3 | e1 => 1, others => 2.0);",
    ] {
        let src = body(REC, s);
        let c = error_codes(&src);
        // the `e3 | e1` form mixes types and is illegal; the other two are legal
        if s.contains('|') {
            assert!(!c.is_empty());
        } else {
            assert!(c.is_empty(), "{s}: {c:?}");
        }
    }
}

const ARR: &str = "type a_arr is array (integer range <>) of integer;\n subtype a_con is a_arr (1 to 4);\n function f (par : a_arr) return a_con is begin return (1,2,3,4); end;\n variable va : a_con;\n type ar2 is array (0 to 7) of bit;\n subtype ar3 is ar2;\n constant c : ar3 := (others => '0');\n subtype sr is a_arr (1 to 3);\n constant c2 : sr := (others => 1);";

#[test]
fn others_with_unconstrained_formal_rejected() {
    let c = error_codes(&body(ARR, "va := f((1, 2, others => 3));"));
    assert!(c.iter().any(|c| c == "E_AGGREGATE"), "{c:?}");
}

#[test]
fn others_with_unconstrained_qualified_rejected() {
    let c = error_codes(&body(ARR, "va := f(a_arr'(1, 2, others => 3));"));
    assert!(c.iter().any(|c| c == "E_AGGREGATE"), "{c:?}");
}

#[test]
fn others_with_constrained_targets_accepted() {
    let c = error_codes(&body(ARR, "va := (others => 3);"));
    assert!(c.is_empty(), "{c:?}");
}

#[test]
fn user_physical_literal_has_its_own_type() {
    let src = "entity t is end;\narchitecture a of t is\n type ph is range 0 to 1000 units u; x = 3 u; end units;\n type ar is array (positive range <>) of ph;\n constant c : ar(1 to 2) := (5 u, x);\n constant d : ph := 2 * x;\n constant e : ph := x * 2;\n constant f : integer := x / u;\nbegin end;\n";
    let c = error_codes(src);
    assert!(c.is_empty(), "{c:?}");
}

#[test]
fn one_d_aggregate_may_mix_elements_and_slices() {
    // NVC agg10 / issue827 / driver13 / agg13: a 1-D association can be an element or a slice.
    let src = r#"
entity t is end;
architecture a of t is
  signal s : bit_vector(15 downto 0);
  signal t : bit_vector(11 downto 0);
begin
  s <= (15 downto 12 => '0', 11 downto 0 => t);
  p : process
    variable slv : bit_vector(7 downto 0);
    variable str : string(1 to 8);
  begin
    slv := (3 downto 0 => "1100", others => '0');
    str := ("hello", others => ' ');
    wait;
  end process;
end;
"#;
    let c = error_codes(src);
    assert!(c.is_empty(), "{c:?}");
}

#[test]
fn one_d_array_of_arrays_slice_then_element() {
    // NVC agg11
    let src = r#"
entity t is end;
architecture a of t is
  type mem_type is array (2 downto 0) of bit_vector(7 downto 0);
begin
  p : process
    variable m : mem_type := (X"03", X"02", X"01");
    variable b : bit_vector(7 downto 0);
  begin
    b := X"ff";
    m := (m(1 downto 0), b);
    wait;
  end process;
end;
"#;
    let c = error_codes(src);
    assert!(c.is_empty(), "{c:?}");
}

#[test]
fn subtype_name_is_a_legal_array_choice() {
    // gna issue707: `(my_low_rng => true, my_high_rng => false)`
    let src = r#"
entity t is end;
architecture a of t is
  subtype my_low_rng is integer range 0 to 1;
  subtype my_high_rng is integer range 2 to 3;
  constant v : boolean_vector(0 to 3) := (my_low_rng => true, my_high_rng => false);
begin
end;
"#;
    let c = error_codes(src);
    assert!(c.is_empty(), "{c:?}");
}

#[test]
fn others_on_constrained_record_field_is_legal() {
    // NVC vhpi21: field declared unconstrained, object constrained (VHDL-2008).
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
entity t is end;
architecture a of t is
  type rec is record
    data : std_logic_vector;
    tag  : std_logic_vector(1 downto 0);
  end record;
  signal s : rec(data(7 downto 0)) := (data => (others => '0'), tag => (others => '0'));
begin
  s.data <= (others => '1');
end;
"#;
    let c = error_codes(src);
    assert!(c.is_empty(), "{c:?}");
}

#[test]
fn others_on_unconstrained_entity_port_is_legal() {
    // gna issue1191: unconstrained out port gets its constraint from the actual.
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
entity t is
  port (dataout : out std_logic_vector);
end;
architecture a of t is
begin
  dataout <= (others => '0');
end;
"#;
    let c = error_codes(src);
    assert!(c.is_empty(), "{c:?}");
}
