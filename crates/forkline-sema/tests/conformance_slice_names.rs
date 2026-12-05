//! Conformance: slice name rules (VESTS 06.05).

use forkline_base::SourceDb;
use forkline_sema::SemaWorkspace;

fn all_codes(src: &str) -> Vec<String> {
    let mut db = SourceDb::new();
    let fid = db.add_file("t.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    let mut codes: Vec<String> = parsed.diags.items().iter().map(|d| d.code.to_string()).collect();
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    codes.extend(ws.diags.items().iter().map(|d| d.code.to_string()));
    codes
}
fn has(src: &str, code: &str) -> bool {
    all_codes(src).iter().any(|c| c == code)
}

#[test]
fn slice_prefix_must_be_a_one_dimensional_array() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    variable n : integer;\n  begin\n    n(0 to 1) := 0;\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_SLICE_PREFIX"), "{:?}", all_codes(src));
}

#[test]
fn slice_prefix_cannot_be_an_aggregate() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type a0 is array (integer range <>) of boolean;\n    subtype a5 is a0(1 to 5);\n    variable v : a0(1 to 1);\n  begin\n    v := (1=>true, 2=>true, 3=>true, 4=>true, 5=>true)(3 to 3);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_SLICE_PREFIX"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type a0 is array (integer range <>) of boolean;\n    subtype a5 is a0(1 to 5);\n    variable v : a0(1 to 1);\n  begin\n    v := a5'(1=>true, 2=>true, 3=>true, 4=>true, 5=>true)(3 to 3);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_SLICE_PREFIX"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type a0 is array (integer range <>) of boolean;\n    subtype a5 is a0(1 to 5);\n    variable v : a0(1 to 1);\n  begin\n    v := a5'(others => true)(3 to 3);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_SLICE_PREFIX"), "{:?}", all_codes(src));
}

#[test]
fn slice_of_a_scalar_array_element_is_rejected() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type five is range 1 to 5;\n    type a1b is array (five range <>) of boolean;\n    subtype a1 is a1b(five);\n    variable v1 : a1;\n  begin\n    v1(5) := v1(3)(3 to 3);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_SLICE_PREFIX"), "{:?}", all_codes(src));
}

#[test]
fn subtype_slice_of_an_aggregate_is_rejected() {
    let src = "entity t is end;\narchitecture a of t is\n  type idx is range 1 to 10;\n  type aray1 is array (idx) of bit;\nbegin\n  process\n    variable v1 : aray1;\n  begin\n    v1 := aray1'(others => '0')(idx);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_SLICE_PREFIX"), "{:?}", all_codes(src));
}

#[test]
fn index_constraint_bounds_must_match_array_index_type() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type bit_vector is array (bit range <>) of bit;\n    variable num1 : bit_vector (0 to 1) := \"00\";\n  begin\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_INDEX_BOUND"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type bit_vector is array (bit range <>) of bit;\n    variable num1 : bit_vector ('0' to '1') := \"00\";\n  begin\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_INDEX_BOUND"), "{:?}", all_codes(ok));
}

#[test]
fn slice_bounds_must_be_of_the_index_type() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type enum1 is (m1, m2, m3, m4, m5);\n    type enum2 is (n1, n2, n3, n4, n5);\n    type a1b is array (enum1 range <>) of boolean;\n    subtype a1 is a1b(enum1);\n    variable v1 : a1;\n  begin\n    v1(m2 to m4) := v1(n1 to n5);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_SLICE_BOUND"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type five1 is range 1 to 5;\n    type five2 is range 1 to 5;\n    type a3b is array (five1 range <>) of boolean;\n    subtype a3 is a3b(five1);\n    variable v3 : a3;\n    constant five2_2 : five2 := 2;\n    constant five2_4 : five2 := 4;\n  begin\n    v3(2 to 4) := v3(five2_2 to five2_4);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_SLICE_BOUND"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type five1 is range 1 to 5;\n    type a3b is array (five1 range <>) of boolean;\n    subtype a3 is a3b(five1);\n    variable v3 : a3;\n  begin\n    v3(2 to 4) := v3(2 to 4);\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_SLICE_BOUND") && !has(ok, "E_SLICE_PREFIX"), "{:?}", all_codes(ok));
}

#[test]
fn mixed_type_slice_bounds_are_rejected() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type five1 is range 1 to 5;\n    type five2 is range 1 to 5;\n    variable vf1 : five1 := 2;\n    variable vf2 : five2 := 4;\n    type af5 is array (five1) of boolean;\n    variable vaf5 : af5;\n  begin\n    vaf5(2 to 4) := vaf5(vf1 to vf2);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_SLICE_BOUND"), "{:?}", all_codes(src));
}

#[test]
fn opposite_direction_enum_slice_is_rejected() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type enum1 is (m1, m2, m3, m4, m5, m6);\n    type a is array (enum1 range <>) of boolean;\n    subtype a1 is a(m1 to m6);\n    variable v1 : a1;\n  begin\n    v1(m2 to m4) := v1(m4 downto m2);\n    wait;\n  end process;\nend;\n";
    let codes = all_codes(src);
    assert!(
        codes.iter().any(|c| c == "E_SLICE_DIR" || c == "E_WIDTH_MISMATCH"),
        "{codes:?}"
    );
}

#[test]
fn opposite_direction_slice_assignment_is_a_width_mismatch() {
    let src = "entity t is end;\narchitecture a of t is\n  type idx is range 1 to 10;\n  type aray1 is array (idx range <>) of bit;\nbegin\n  process\n    variable v1, v2 : aray1(idx);\n  begin\n    v2 := v1(10 downto 1);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_WIDTH_MISMATCH"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type b is array (integer range <>) of boolean;\n    subtype b1 is b(1 to 6);\n    variable v3 : b1;\n  begin\n    v3(2 to 4) := v3(4 downto 2);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_WIDTH_MISMATCH"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\n  type idx is range 1 to 10;\n  type aray1 is array (idx range <>) of bit;\nbegin\n  process\n    variable v1, v2 : aray1(idx);\n  begin\n    v2 := v1(1 to 10);\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_WIDTH_MISMATCH") && !has(ok, "E_SLICE_PREFIX"), "{:?}", all_codes(ok));
}

#[test]
fn legal_slice_of_an_array_of_arrays() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type five is range 1 to 5;\n    type a1b is array (five range <>) of boolean;\n    subtype a1 is a1b(five);\n    type a2b is array (five range <>) of a1;\n    subtype a2 is a2b(five);\n    variable v2 : a2;\n  begin\n    v2(3)(2 to 4) := v2(3)(2 to 4);\n    wait;\n  end process;\nend;\n";
    assert!(
        !has(src, "E_SLICE_PREFIX") && !has(src, "E_SLICE_BOUND") && !has(src, "E_WIDTH_MISMATCH"),
        "{:?}",
        all_codes(src)
    );
}

#[test]
fn legal_bit_vector_slice_and_constraint() {
    let src = "entity t is end;\narchitecture a of t is\n  signal s : bit_vector(7 downto 0);\nbegin\n  s(3 downto 0) <= s(7 downto 4);\nend;\n";
    assert!(
        !has(src, "E_SLICE_PREFIX") && !has(src, "E_SLICE_BOUND") && !has(src, "E_INDEX_BOUND") && !has(src, "E_WIDTH_MISMATCH"),
        "{:?}",
        all_codes(src)
    );
}

#[test]
fn legal_open_element_constraint_on_constrained_array_of_unconstrained() {
    let src = "entity t is end;\narchitecture a of t is\n  type my_rec is array (7 downto 0) of bit_vector;\n  signal sig_a : my_rec(open)(0 downto 0);\nbegin\n  sig_a(0)(0) <= \'0\';\nend;\n";
    assert!(
        !has(src, "E_INDEX_CONSTRAINED") && !has(src, "E_INDEX_BOUND"),
        "{:?}",
        all_codes(src)
    );
}

#[test]
fn legal_multi_dim_index_constraint_with_mixed_index_types() {
    let src = "entity t is end;\narchitecture a of t is\n  type ch is (na, rx, tx);\n  subtype sub is ch range rx to tx;\n  type arr is array (sub range <>, natural range <>) of integer;\n  shared variable sv : arr(sub\'left to sub\'right, 0 to 7);\nbegin\nend;\n";
    assert!(!has(src, "E_INDEX_BOUND"), "{:?}", all_codes(src));
}
