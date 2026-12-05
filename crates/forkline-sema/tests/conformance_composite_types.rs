//! Conformance: composite type definition rules (VESTS 03.02).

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

fn arch(decls: &str) -> String {
    format!("entity t is end;\narchitecture a of t is\n{decls}\nbegin\nend;\n")
}

fn has(src: &str, code: &str) -> bool {
    all_codes(src).iter().any(|c| c == code)
}

#[test]
fn file_type_cannot_be_a_composite_element() {
    let arr = arch("type ft is file of integer;\n type a is array (1 to 10) of ft;");
    assert!(has(&arr, "E_FILE_ELEMENT"), "{:?}", all_codes(&arr));
    let rec = arch("type ft is file of integer;\n type r is record x : bit; z : ft; end record;");
    assert!(has(&rec, "E_FILE_ELEMENT"), "{:?}", all_codes(&rec));
}

#[test]
fn mixed_constrained_and_unconstrained_indexes_rejected() {
    assert!(has(
        &arch("type t is array (1 to 8, positive range <>) of integer;"),
        "E_INDEX_MIXED"
    ));
    assert!(has(
        &arch("type t is array (character, positive range <>) of bit;"),
        "E_INDEX_MIXED"
    ));
    assert!(has(
        &arch("type t is array (boolean range <>, 1 to 2) of bit;"),
        "E_INDEX_MIXED"
    ));
    let ok = arch("type t is array (natural range <>, positive range <>) of bit;");
    assert!(!has(&ok, "E_INDEX_MIXED"), "{:?}", all_codes(&ok));
    let ok = arch("type t is array (0 to 1, 0 to 2) of bit;");
    assert!(!has(&ok, "E_INDEX_MIXED") && !has(&ok, "E_INDEX_BOUND"), "{:?}", all_codes(&ok));
}

#[test]
fn array_index_bounds_must_be_the_same_discrete_type() {
    assert!(has(&arch("type t is array (0 to 'B') of integer;"), "E_INDEX_BOUND"));
    assert!(has(&arch("type t is array (0.0 to 7) of real;"), "E_INDEX_BOUND"));
    assert!(has(&arch("constant pi : real := 3.14;\n type t is array (0 to pi) of bit;"), "E_INDEX_BOUND"));
    assert!(has(&arch("type t is array (0 to X\"FFF\") of bit;"), "E_INDEX_BOUND"));
    assert!(has(&arch("type t is array (positive to 7) of integer;"), "E_INDEX_BOUND"));
    let src = arch(
        "type days is (mon, tue, wed, thu, fri, sat, sun);\n \
         type weekdays is (mon, tue, wed, thu, fri);\n \
         type t is array (mon to wed) of integer;",
    );
    assert!(has(&src, "E_INDEX_BOUND"), "{:?}", all_codes(&src));
    let src = arch(
        "type mvl1 is ('0', '1');\n type mvl2 is ('x', 'z');\n \
         type t is array (mvl1'low to mvl2'high) of integer;",
    );
    assert!(has(&src, "E_INDEX_BOUND"), "{:?}", all_codes(&src));
    let ok = arch("type days is (mon, tue, wed, thu, fri, sat, sun);\n type t is array (mon to wed) of integer;");
    assert!(!has(&ok, "E_INDEX_BOUND"), "{:?}", all_codes(&ok));
}

#[test]
fn bare_index_expressions_are_not_discrete_ranges() {
    assert!(has(&arch("type t is array (5, 2) of integer;"), "E_INDEX_BOUND"));
}

#[test]
fn non_discrete_index_type_mark_rejected() {
    assert!(has(
        &arch("type t is array (bit_vector range bit_vector'range) of bit;"),
        "E_INDEX_BOUND"
    ));
    let ok = arch("type t is array (character) of bit;");
    assert!(!has(&ok, "E_INDEX_BOUND") && !has(&ok, "E_INDEX_MIXED"), "{:?}", all_codes(&ok));
}

#[test]
fn index_constraint_dimension_and_already_constrained() {
    let src = arch(
        "type a is array (natural range <>) of integer;\n \
         type z is array (natural range <>, natural range <>, natural range <>) of integer;\n \
         subtype a8 is a (1 to 8, 1 to 8, 1 to 8);\n \
         subtype z3 is z (1 to 3, 1 to 3);",
    );
    assert!(has(&src, "E_INDEX_DIMS"), "{:?}", all_codes(&src));
    let src = arch(
        "type week is array (positive range <>) of integer;\n \
         type week2 is array (1 to 10) of integer;\n \
         subtype weekend1 is week (10 to 20);\n \
         subtype weekend3 is week2 (1 to 2);",
    );
    assert!(has(&src, "E_INDEX_CONSTRAINED"), "{:?}", all_codes(&src));
    assert!(!has(&arch("type week is array (positive range <>) of integer;\n subtype w is week (10 to 20);"), "E_INDEX_CONSTRAINED"));
}

#[test]
fn unconstrained_array_signal_and_variable_rejected() {
    let src = arch("type a1 is array (integer range <>) of bit;\n signal v3 : a1;");
    assert!(has(&src, "E_UNCONSTRAINED_OBJECT"), "{:?}", all_codes(&src));
    let src = "entity t is end;\narchitecture a of t is\n type a1 is array (integer range <>) of bit;\nbegin\n p: process\n variable v2 : a1 := B\"00\";\n begin wait; end process;\nend;\n";
    assert!(has(src, "E_UNCONSTRAINED_OBJECT"), "{:?}", all_codes(src));
    let ok = "entity t is port (d : in bit_vector); end;\narchitecture a of t is\n signal s : bit_vector(7 downto 0);\nbegin\nend;\n";
    assert!(!has(ok, "E_UNCONSTRAINED_OBJECT"), "{:?}", all_codes(ok));
}

#[test]
fn empty_or_duplicate_record_fields_rejected() {
    assert!(has(&arch("type r1 is record end record;"), "E_EMPTY_RECORD"), "{:?}", all_codes(&arch("type r1 is record end record;")));
    assert!(has(
        &arch("type r is record x : bit; y : integer; x : boolean; end record;"),
        "E_DUPLICATE_FIELD"
    ));
}

#[test]
fn array_index_may_use_length_attribute() {
    let src = "entity t is port (address : in bit_vector); end;\narchitecture a of t is\n type storage is array (natural range 0 to 2**address'length - 1) of bit;\nbegin\nend;\n";
    assert!(!has(src, "E_INDEX_BOUND"), "{:?}", all_codes(src));
}
