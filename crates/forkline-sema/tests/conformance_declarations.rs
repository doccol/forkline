//! Conformance: declaration-level legality rules (VESTS 04.03).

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
fn constant_without_value_outside_package_rejected() {
    assert!(has(&arch("constant x : integer;"), "E_CONSTANT_NO_VALUE"));
}

#[test]
fn deferred_constant_in_package_accepted() {
    let src = "package p is\n constant x : integer;\nend;\npackage body p is\n constant x : integer := 3;\nend;\n";
    assert!(all_codes(src).is_empty(), "{:?}", all_codes(src));
}

#[test]
fn file_and_access_constants_and_signals_rejected() {
    let d = "type ft is file of integer;\n type rec is record a : integer; end record;\n type at is access rec;\n";
    assert!(has(&arch(&format!("{d} constant x : ft;")), "E_BAD_OBJECT_TYPE"));
    assert!(has(&arch(&format!("{d} signal s : at;")), "E_BAD_OBJECT_TYPE"));
    // legal: a variable of access type
    let ok = format!("entity t is end;\narchitecture a of t is\nbegin\n p : process\n {d} variable v : at;\n begin wait; end process;\nend;\n");
    assert!(!has(&ok, "E_BAD_OBJECT_TYPE"), "{:?}", all_codes(&ok));
}

#[test]
fn generic_of_file_or_access_type_rejected() {
    let src = "package pk is type ft is file of integer; end;\nuse work.pk.all;\nentity t is generic (g : ft); end;\n";
    assert!(has(src, "E_BAD_OBJECT_TYPE"));
}

#[test]
fn interface_constant_mode_out_rejected() {
    let src = arch("function f (constant x : out integer := 3) return integer is begin return x; end;");
    assert!(has(&src, "E_BAD_INTERFACE_MODE"));
}

#[test]
fn empty_port_list_rejected() {
    assert!(has("entity t is port ( ); end;\n", "E_PARSE_EMPTY_LIST"));
}

#[test]
fn component_port_class_must_be_signal() {
    let src = arch("component c port (constant p : integer); end component;");
    assert!(has(&src, "E_BAD_INTERFACE_CLASS"));
    let src = arch("component c port (variable p : integer); end component;");
    assert!(has(&src, "E_BAD_INTERFACE_CLASS"));
}

#[test]
fn alias_subtype_must_match_object_base_type() {
    let bad = arch("signal data : integer;\n alias sign : bit is data;");
    assert!(has(&bad, "E_ALIAS_TYPE"));
    let good = arch("signal data : integer;\n alias sign : integer is data;");
    assert!(!has(&good, "E_ALIAS_TYPE"));
}
