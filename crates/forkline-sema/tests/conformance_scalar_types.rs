//! Conformance: scalar type definition rules (VESTS 03.01).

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
fn integer_type_bounds_must_be_universal_integer() {
    assert!(has(&arch("type t3 is range integer to natural;"), "E_RANGE_BOUND"));
    assert!(has(&arch("type t1 is range (1 = 1) to (1 = 1);"), "E_RANGE_BOUND"));
    assert!(has(&arch("type a is range (1+1) to (10.0 + 20.0);"), "E_RANGE_BOUND"));
    assert!(has(&arch("type i1 is range 1 to 9.0;"), "E_RANGE_BOUND"));
    assert!(has(&arch("type i2 is range false to true;"), "E_RANGE_BOUND"));
    assert!(has(&arch("type i3 is range \"0\" to \"9\";"), "E_RANGE_BOUND"));
    assert!(has(&arch("type i5 is range B\"000\" to B\"111\";"), "E_RANGE_BOUND"));
    let src = arch("type e is (two, three);\n type i6 is range two to three;");
    assert!(has(&src, "E_RANGE_BOUND"), "{:?}", all_codes(&src));
    let src = arch("type clsi is (a, b, c);\n type t is range clsi'(a) to clsi'(c);");
    assert!(has(&src, "E_RANGE_BOUND"), "{:?}", all_codes(&src));
}

#[test]
fn integer_type_range_must_not_be_a_type_mark() {
    let src = arch("type twos is range -32768 to 32767;\n type j is range twos units a; b = 10 a; end units;");
    assert!(has(&src, "E_RANGE_BOUND"), "{:?}", all_codes(&src));
}

#[test]
fn integer_type_bounds_must_be_locally_static() {
    let src = "entity t is port (p1, p2 : inout integer); end;\narchitecture a of t is\n type t3 is range p1 to p2;\nbegin\nend;\n";
    assert!(has(src, "E_NOT_STATIC"), "{:?}", all_codes(src));
    let src = "entity t is generic (constant g : integer); type ty is range g to 1000; end;\n";
    assert!(has(src, "E_NOT_STATIC"), "{:?}", all_codes(src));
}

#[test]
fn legal_integer_and_real_types_accepted() {
    let src = arch(
        "constant c : integer := 7;\n \
         type t1 is range 0 to 255;\n \
         type t2 is range 0 to c;\n \
         type t3 is range -2**7 to 2**7-1;\n \
         type r1 is range 0.0 to 1.0;\n \
         type r2 is range -1.0e3 to 1.0e3;\n \
         subtype s is integer range 0 to c;",
    );
    assert!(
        !has(&src, "E_RANGE_BOUND") && !has(&src, "E_NOT_STATIC"),
        "{:?}",
        all_codes(&src)
    );
}

#[test]
fn subtype_range_must_match_type_mark_class() {
    let src = arch("type week is (mon, tue, wed, thu, fri, sat, sun);\n subtype weekend is integer range sat to sun;");
    assert!(has(&src, "E_RANGE_BOUND"), "{:?}", all_codes(&src));
    let src = arch("type hex is range 0 to 15;\n subtype byte is hex range 0.0 to 7;");
    assert!(has(&src, "E_RANGE_BOUND"), "{:?}", all_codes(&src));
}

#[test]
fn subtype_may_use_a_function_bound() {
    let src = arch(
        "function width return natural is begin return 8; end;
          subtype r is natural range width-1 downto 0;",
    );
    assert!(!has(&src, "E_RANGE_BOUND") && !has(&src, "E_NOT_STATIC"), "{:?}", all_codes(&src));
}

#[test]
fn subtype_may_use_a_generic_bound() {
    // Globally static, not locally static — legal for a subtype, illegal for a type definition.
    let src = "entity t is generic (g : integer := 7); end;\narchitecture a of t is\n subtype s is integer range 0 to g;\nbegin\nend;\n";
    assert!(!has(src, "E_RANGE_BOUND") && !has(src, "E_NOT_STATIC"), "{:?}", all_codes(src));
}

#[test]
fn empty_or_duplicate_enumeration_literals_rejected() {
    assert!(has(&arch("type enum1 is ();"), "E_EMPTY_ENUM"), "{:?}", all_codes(&arch("type enum1 is ();")));
    assert!(has(&arch("type t37 is ('a', 'b', 'a');"), "E_DUPLICATE_ENUM"));
}

#[test]
fn floating_type_bounds_must_be_universal_real() {
    assert!(has(&arch("type r1 is range 1.0 to 9;"), "E_RANGE_BOUND"));
    assert!(has(&arch("type r2 is range 0.0 to true;"), "E_RANGE_BOUND"));
    assert!(has(&arch("type r3 is range \"0\" to 9.0;"), "E_RANGE_BOUND"));
    let src = arch("type e is (one, two, three);\n type r6 is range two to 3.0;");
    assert!(has(&src, "E_RANGE_BOUND"), "{:?}", all_codes(&src));
}

#[test]
fn physical_type_range_and_units() {
    assert!(
        has(
            &arch("type t is range 0 to 1.0e-8 units fs; end units;"),
            "E_RANGE_BOUND"
        ),
        "{:?}",
        all_codes(&arch("type t is range 0 to 1.0e-8 units fs; end units;"))
    );
    assert!(has(
        &arch("type t is range 1.0 to 9.0 units a; end units;"),
        "E_RANGE_BOUND"
    ));
    let unknown = arch("type t is range 1 to 100 units i; j = 2 i; k = 2 p; end units;");
    assert!(has(&unknown, "E_PHYSICAL_UNIT"), "{:?}", all_codes(&unknown));
    let real_mult = arch("type t is range 0 to 1000 units a; b = 10.1 a; end units;");
    assert!(has(&real_mult, "E_PHYSICAL_UNIT"), "{:?}", all_codes(&real_mult));
    let ok = arch("type t is range 0 to 1000 units a; b = 10 a; c = 10 b; end units;");
    assert!(!has(&ok, "E_PHYSICAL_UNIT") && !has(&ok, "E_RANGE_BOUND"), "{:?}", all_codes(&ok));
}
