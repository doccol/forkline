//! VESTS missing static checks: names (LRM 6) and subprograms (LRM 2).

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

fn all_codes_files_in_lib(lib: &str, files: &[(&str, &str)]) -> Vec<String> {
    let mut db = SourceDb::new();
    let mut ws = SemaWorkspace::new();
    let mut codes: Vec<String> = Vec::new();
    for &(name, src) in files {
        let fid = db.add_file(name, src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        codes.extend(parsed.diags.items().iter().map(|d| d.code.to_string()));
        ws.add_parsed_file(lib, &parsed.tree, src);
    }
    ws.analyze_all();
    codes.extend(ws.diags.items().iter().map(|d| d.code.to_string()));
    codes
}

fn all_codes_files(files: &[(&str, &str)]) -> Vec<String> {
    all_codes_files_in_lib("work", files)
}

fn has_files(files: &[(&str, &str)], code: &str) -> bool {
    all_codes_files(files).iter().any(|c| c == code)
}

fn has_files_in_lib(lib: &str, files: &[(&str, &str)], code: &str) -> bool {
    all_codes_files_in_lib(lib, files).iter().any(|c| c == code)
}

#[test]
fn indexed_prefix_cannot_be_an_aggregate() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type three is range 1 to 3;\n    type a1 is array (three) of boolean;\n    variable v1: boolean;\n  begin\n    v1 := (1=>true, 2=>true, 3=>true)(2);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_INDEXED_PREFIX"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type three is range 1 to 3;\n    type a1 is array (three) of boolean;\n    variable v1: boolean;\n  begin\n    v1 := a1'(1=>true, 2=>true, 3=>true)(2);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_INDEXED_PREFIX"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type three is range 1 to 3;\n    type a1 is array (three) of boolean;\n    variable v1: boolean;\n    variable v11: a1;\n  begin\n    v1 := v11(2);\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_INDEXED_PREFIX"), "{:?}", all_codes(ok));
}

#[test]
fn indexed_prefix_must_denote_an_array() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    variable k : integer := 0;\n  begin\n    if k(1) = 1 then\n      null;\n    end if;\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_INDEXED_PREFIX"), "{:?}", all_codes(src));
}

#[test]
fn indexed_name_index_count_must_match_array_dims() {
    // 1-D indexed with two indices
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type three is range 1 to 3;\n    type a11 is array (three) of boolean;\n    variable v1: boolean;\n    variable v11: a11;\n  begin\n    v1 := v11(1, 2);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_INDEX_DIMS"), "{:?}", all_codes(src));
    // 2-D indexed with one index
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type three is range 1 to 3;\n    type a21 is array (three, three) of boolean;\n    variable v1: boolean;\n    variable v21: a21;\n  begin\n    v1 := v21(2);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_INDEX_DIMS"), "{:?}", all_codes(src));
    // 2-D written as two 1-D indexings
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type three is range 1 to 3;\n    type a21 is array (three, three) of boolean;\n    variable v1: boolean;\n    variable v21: a21;\n  begin\n    v1 := v21(2)(2);\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_INDEX_DIMS"), "{:?}", all_codes(src));
    // legal 2-D
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type three is range 1 to 3;\n    type a21 is array (three, three) of boolean;\n    variable v1: boolean;\n    variable v21: a21;\n  begin\n    v1 := v21(2, 3);\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_INDEX_DIMS") && !has(ok, "E_INDEXED_PREFIX"), "{:?}", all_codes(ok));
    // legal array-of-arrays: one index then two
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type three is range 1 to 3;\n    type enum1 is (en1, en2, en3);\n    type a22 is array (enum1, enum1) of boolean;\n    type a31 is array (three) of a22;\n    variable v1: boolean;\n    variable v31: a31;\n  begin\n    v1 := v31(2)(en2, en3);\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_INDEX_DIMS") && !has(ok, "E_INDEXED_PREFIX"), "{:?}", all_codes(ok));
}

#[test]
fn selected_prefix_cannot_be_an_aggregate() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type r1 is record re1: boolean; end record;\n    variable v1: boolean;\n  begin\n    v1 := (re1=>true).re1;\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_SELECTED_PREFIX"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type r1 is record re1: boolean; end record;\n    variable v1: boolean;\n  begin\n    v1 := r1'(re1=>true).re1;\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_SELECTED_PREFIX"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type r1 is record re1: boolean; end record;\n    variable v1: boolean;\n    variable r: r1;\n  begin\n    v1 := r.re1;\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_SELECTED_PREFIX"), "{:?}", all_codes(ok));
}

#[test]
fn attribute_prefix_cannot_be_an_aggregate() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type i1 is range 1 to 3;\n    type a1 is array (i1) of boolean;\n  begin\n    if (1|2|3=>true)'low = 1 then\n      null;\n    end if;\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_ATTR_PREFIX"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type i1 is range 1 to 3;\n    type a1 is array (i1) of boolean;\n  begin\n    if (a1'(1|2|3=>true))'right = 3 then\n      null;\n    end if;\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_ATTR_PREFIX"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type i1 is range 1 to 3;\n    type a1 is array (i1) of boolean;\n    variable v: a1;\n  begin\n    if v'low = 1 then\n      null;\n    end if;\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_ATTR_PREFIX"), "{:?}", all_codes(ok));
}

#[test]
fn function_formal_must_have_mode_in() {
    let src = "entity t is end;\narchitecture a of t is\n  function f1 (a : out integer) return boolean is\n  begin\n    return false;\n  end f1;\nbegin\nend;\n";
    assert!(has(src, "E_BAD_INTERFACE_MODE"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\n  function f1 (a : inout integer) return boolean is\n  begin\n    return false;\n  end f1;\nbegin\nend;\n";
    assert!(has(src, "E_BAD_INTERFACE_MODE"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\n  function f1 (a : linkage integer) return boolean is\n  begin\n    return false;\n  end f1;\nbegin\nend;\n";
    assert!(has(src, "E_BAD_INTERFACE_MODE"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\n  function f1 (a : in integer) return boolean is\n  begin\n    return a = 0;\n  end f1;\n  function f2 (a : integer) return boolean is\n  begin\n    return a = 0;\n  end f2;\nbegin\nend;\n";
    assert!(!has(ok, "E_BAD_INTERFACE_MODE"), "{:?}", all_codes(ok));
}

#[test]
fn subprogram_declaration_must_have_a_body() {
    let src = "entity t is end;\narchitecture a of t is\n  function func1 (i, l: integer) return boolean;\nbegin\nend;\n";
    assert!(has(src, "E_MISSING_SUBPROGRAM_BODY"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\n  procedure proc;\nbegin\nend;\n";
    assert!(has(src, "E_MISSING_SUBPROGRAM_BODY"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\n  function func1 (i, l: integer) return boolean;\n  function func1 (i, l: integer) return boolean is\n  begin\n    return i = l;\n  end func1;\nbegin\nend;\n";
    assert!(!has(ok, "E_MISSING_SUBPROGRAM_BODY"), "{:?}", all_codes(ok));
}

#[test]
fn package_subprogram_declaration_must_have_a_body() {
    let src = "package p is\n  procedure proc1 (i, l: integer; res: boolean);\nend;\npackage body p is\nend;\nentity t is end;\narchitecture a of t is\nbegin\nend;\n";
    assert!(has(src, "E_MISSING_SUBPROGRAM_BODY"), "{:?}", all_codes(src));
    let ok = "package p is\n  procedure proc1 (i, l: integer; res: boolean);\nend;\npackage body p is\n  procedure proc1 (i, l: integer; res: boolean) is\n  begin\n    null;\n  end proc1;\nend;\nentity t is end;\narchitecture a of t is\nbegin\nend;\n";
    assert!(!has(ok, "E_MISSING_SUBPROGRAM_BODY"), "{:?}", all_codes(ok));
}

#[test]
fn package_spec_alone_does_not_report_missing_body() {
    let src = "package p is\n  function f return integer;\nend;\n";
    assert!(!has(src, "E_MISSING_SUBPROGRAM_BODY"), "{:?}", all_codes(src));
}

#[test]
fn package_spec_and_body_in_separate_files() {
    let spec = "package p is\n  function f (x : integer) return integer;\nend;\n";
    let body = "package body p is\n  function f (x : integer) return integer is\n  begin\n    return x;\n  end function;\nend package body;\n";
    let files = [("spec.vhd", spec), ("body.vhd", body)];
    assert!(
        !has_files(&files, "E_MISSING_SUBPROGRAM_BODY"),
        "{:?}",
        all_codes_files(&files)
    );
}

#[test]
fn grouped_and_separate_formals_match_for_body() {
    let src = "package p is\n  function butterfly (x1, x2, w : integer) return integer;\nend;\npackage body p is\n  function butterfly (x1 : integer; x2 : integer; w : integer) return integer is\n  begin\n    return x1;\n  end butterfly;\nend;\n";
    assert!(!has(src, "E_MISSING_SUBPROGRAM_BODY"), "{:?}", all_codes(src));
}

#[test]
fn selected_and_simple_type_marks_match_for_body() {
    let src = "package p is\n  type complex is array (0 to 1) of integer;\n  function butterfly (x1 : complex) return complex;\nend;\npackage body p is\n  function butterfly (x1 : work.p.complex) return work.p.complex is\n  begin\n    return x1;\n  end butterfly;\nend;\n";
    assert!(!has(src, "E_MISSING_SUBPROGRAM_BODY"), "{:?}", all_codes(src));
}

#[test]
fn default_and_explicit_constant_class_match_for_body() {
    let src = "package p is\n  function f (x : integer) return integer;\nend;\npackage body p is\n  function f (constant x : integer) return integer is\n  begin\n    return x;\n  end;\nend;\n";
    assert!(!has(src, "E_MISSING_SUBPROGRAM_BODY"), "{:?}", all_codes(src));
}

#[test]
fn unresolved_formal_type_does_not_report_missing_body() {
    // Empty / undeclared type marks must not produce a missing-body false positive
    // when a same-name body is present (even if the profiles look different after
    // a failed type resolution).
    let src = "package p is\n  function butterfly (x1 : missing_t) return missing_t;\nend;\npackage body p is\n  function butterfly (x1 : missing_t) return missing_t is\n  begin\n    return x1;\n  end;\nend;\n";
    assert!(!has(src, "E_MISSING_SUBPROGRAM_BODY"), "{:?}", all_codes(src));
}

#[test]
fn same_name_packages_in_separate_files_keep_their_own_bodies() {
    // gna bug029: several files each declare `fft_package` with a different
    // `butterfly` profile. Analyzed together, the body-presence check must
    // pair each body with the specification in the same file.
    let fft = concat!(
        "package fft_package is\n",
        "  type complex is array (0 to 1) of integer;\n",
        "  function butterfly (x1, x2, w : complex) return complex;\n",
        "end fft_package;\n",
        "package body fft_package is\n",
        "  function butterfly (x1, x2, w : complex) return complex is\n",
        "  begin\n",
        "    return x1;\n",
        "  end butterfly;\n",
        "end fft_package;\n",
    );
    let fft1 = concat!(
        "package fft_package is\n",
        "  type complex is array (0 to 1) of integer;\n",
        "  function butterfly (x1 : complex) return complex;\n",
        "end fft_package;\n",
        "package body fft_package is\n",
        "  function butterfly (x1 : complex) return complex is\n",
        "  begin\n",
        "    return x1;\n",
        "  end butterfly;\n",
        "end fft_package;\n",
    );
    let fft2 = concat!(
        "package fft_package is\n",
        "  type complex is array (0 to 1) of integer;\n",
        "  function butterfly (x1, x2, w : complex) return complex;\n",
        "end fft_package;\n",
        "package body fft_package is\n",
        "  function butterfly (x1, x2, w : complex) return complex is\n",
        "  begin\n",
        "    return x1;\n",
        "  end butterfly;\n",
        "end fft_package;\n",
    );
    let files = [("fft.vhdl", fft), ("fft1.vhdl", fft1), ("fft2.vhdl", fft2)];
    assert!(
        !has_files(&files, "E_MISSING_SUBPROGRAM_BODY"),
        "{:?}",
        all_codes_files(&files)
    );
}

#[test]
fn formal_signal_delayed_stable_quiet_cannot_be_read() {
    let src = "entity t is end;\narchitecture a of t is\n  procedure proc1 (signal s1: in bit) is\n    variable v2 : boolean;\n  begin\n    v2 := s1'quiet;\n  end proc1;\nbegin\nend;\n";
    assert!(has(src, "E_FORMAL_SIGNAL_ATTR"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\n  function func1 (signal s1: in bit) return boolean is\n  begin\n    return s1'stable;\n  end func1;\nbegin\nend;\n";
    assert!(has(src, "E_FORMAL_SIGNAL_ATTR"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\n  procedure proc1 (signal s1: out bit) is\n    variable v1 : bit;\n  begin\n    v1 := s1'delayed;\n  end proc1;\nbegin\nend;\n";
    assert!(has(src, "E_FORMAL_SIGNAL_ATTR"), "{:?}", all_codes(src));
    // Entity port 'stable is legal.
    let ok = "entity t is\n  port (s1 : in bit);\nend;\narchitecture a of t is\nbegin\n  process\n    variable v : boolean;\n  begin\n    v := s1'stable;\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_FORMAL_SIGNAL_ATTR"), "{:?}", all_codes(ok));
}

#[test]
fn subprogram_alias_call_is_not_an_indexed_name() {
    let src = "package p is\n  function bv_to_natural (x : bit_vector) return natural;\nend;\npackage body p is\n  function bv_to_natural (x : bit_vector) return natural is\n  begin\n    return 0;\n  end;\nend;\npackage cpu is\n  alias convert_to_natural is work.p.bv_to_natural [bit_vector return natural];\nend;\nuse work.cpu.all;\nentity t is end;\narchitecture a of t is\nbegin\n  process\n    variable opcode : bit_vector(0 to 3);\n    variable n : natural;\n  begin\n    n := convert_to_natural(opcode);\n    wait;\n  end process;\nend;\n";
    assert!(!has(src, "E_INDEXED_PREFIX"), "{:?}", all_codes(src));
    assert!(!has(src, "E_UNDECLARED_NAME"), "{:?}", all_codes(src));
}

#[test]
fn unresolved_expanded_subprogram_alias_is_not_an_indexed_name() {
    let src = "library missing_lib;\npackage cpu is\n  alias convert_to_natural is missing_lib.p.bv_to_natural [bit_vector return natural];\nend;\nuse work.cpu.all;\nentity t is end;\narchitecture a of t is\nbegin\n  process\n    variable opcode : bit_vector(0 to 3);\n    variable n : natural;\n  begin\n    n := convert_to_natural(opcode);\n    wait;\n  end process;\nend;\n";
    assert!(!has(src, "E_INDEXED_PREFIX"), "{:?}", all_codes(src));
    assert!(!has(src, "E_UNDECLARED_NAME"), "{:?}", all_codes(src));
}

#[test]
fn array_object_alias_index_is_legal() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type three is range 1 to 3;\n    type a1 is array (three) of boolean;\n    variable v11: a1;\n    alias av is v11;\n    variable v1: boolean;\n  begin\n    v1 := av(2);\n    wait;\n  end process;\nend;\n";
    assert!(!has(src, "E_INDEXED_PREFIX"), "{:?}", all_codes(src));
    assert!(!has(src, "E_INDEX_DIMS"), "{:?}", all_codes(src));
}

#[test]
fn record_field_alias_index_is_legal() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type three is range 1 to 3;\n    type a1 is array (three) of boolean;\n    type r1 is record arr: a1; end record;\n    variable r: r1;\n    alias av is r.arr;\n    variable v1: boolean;\n  begin\n    v1 := av(2);\n    wait;\n  end process;\nend;\n";
    assert!(!has(src, "E_INDEXED_PREFIX"), "{:?}", all_codes(src));
    assert!(!has(src, "E_INDEX_DIMS"), "{:?}", all_codes(src));
}

#[test]
fn formal_signal_alias_stable_is_rejected() {
    let src = "entity t is end;\narchitecture a of t is\n  procedure proc1 (signal s1: in bit) is\n    alias a is s1;\n    variable v2 : boolean;\n  begin\n    v2 := a'stable;\n  end proc1;\nbegin\nend;\n";
    assert!(has(src, "E_FORMAL_SIGNAL_ATTR"), "{:?}", all_codes(src));
}

#[test]
fn empty_process_sensitivity_list_is_rejected() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process ()\n  begin\n    null;\n  end process;\nend;\n";
    assert!(has(src, "E_EMPTY_SENSITIVITY"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\n  signal clk : bit;\nbegin\n  process (clk)\n  begin\n    null;\n  end process;\n  process\n  begin\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_EMPTY_SENSITIVITY"), "{:?}", all_codes(ok));
    assert!(!has(ok, "E_INVALID_SENSITIVITY"), "{:?}", all_codes(ok));
}

#[test]
fn wait_on_must_name_a_signal() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    variable v : bit;\n  begin\n    wait on v;\n  end process;\nend;\n";
    assert!(has(src, "E_INVALID_SENSITIVITY"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\n  signal s : bit;\nbegin\n  process\n  begin\n    wait on s;\n  end process;\nend;\n";
    assert!(!has(ok, "E_INVALID_SENSITIVITY"), "{:?}", all_codes(ok));
}

#[test]
fn wait_on_out_port_is_legal_in_2008() {
    // VHDL-2008 allows reading out ports, so they may appear in a wait-on list.
    let src = "entity t is\n  port (o : out bit);\nend;\narchitecture a of t is\nbegin\n  process\n  begin\n    wait on o;\n  end process;\nend;\n";
    assert!(!has(src, "E_INVALID_SENSITIVITY"), "{:?}", all_codes(src));
    let ok = "entity t is\n  port (i : in bit);\nend;\narchitecture a of t is\nbegin\n  process\n  begin\n    wait on i;\n  end process;\nend;\n";
    assert!(!has(ok, "E_INVALID_SENSITIVITY"), "{:?}", all_codes(ok));
}

#[test]
fn wait_on_indexed_name_needs_static_index() {
    let src = "entity t is end;\narchitecture a of t is\n  signal s : bit_vector(0 to 3);\nbegin\n  process\n    variable k : integer;\n  begin\n    wait on s(k);\n  end process;\nend;\n";
    assert!(has(src, "E_INVALID_SENSITIVITY"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\n  signal s : bit_vector(0 to 3);\nbegin\n  process\n  begin\n    wait on s(0);\n  end process;\nend;\n";
    assert!(!has(ok, "E_INVALID_SENSITIVITY"), "{:?}", all_codes(ok));
    assert!(!has(ok, "E_INDEXED_PREFIX"), "{:?}", all_codes(ok));
}

#[test]
fn wait_is_illegal_in_a_function() {
    let src = "entity t is end;\narchitecture a of t is\n  function f return boolean is\n  begin\n    wait;\n    return true;\n  end f;\nbegin\nend;\n";
    assert!(has(src, "E_WAIT_IN_FUNCTION"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\n  procedure p is\n  begin\n    wait;\n  end p;\nbegin\nend;\n";
    assert!(!has(ok, "E_WAIT_IN_FUNCTION"), "{:?}", all_codes(ok));
    assert!(!has(ok, "E_WAIT_IN_SENSITIVE_PROCESS"), "{:?}", all_codes(ok));
}

#[test]
fn wait_is_illegal_in_a_sensitive_process() {
    let src = "entity t is end;\narchitecture a of t is\n  signal clk : bit;\nbegin\n  process (clk)\n  begin\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_WAIT_IN_SENSITIVE_PROCESS"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process\n  begin\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_WAIT_IN_SENSITIVE_PROCESS"), "{:?}", all_codes(ok));
}

#[test]
fn exit_and_next_need_an_enclosing_loop() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n  begin\n    exit;\n    next;\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_EXIT_NEXT"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process\n  begin\n    loop\n      exit;\n      next;\n    end loop;\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_EXIT_NEXT"), "{:?}", all_codes(ok));
}

#[test]
fn exit_label_must_name_an_enclosing_loop() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n  begin\n    lab: loop\n      exit other;\n    end loop;\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_EXIT_NEXT"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process\n  begin\n    lab: loop\n      exit lab;\n    end loop;\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_EXIT_NEXT"), "{:?}", all_codes(ok));
    assert!(!has(ok, "E_LOOP_END_LABEL"), "{:?}", all_codes(ok));
}

#[test]
fn return_is_only_legal_in_a_subprogram() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n  begin\n    return;\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_RETURN"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\n  function f return integer is\n  begin\n    return 1;\n  end f;\n  procedure p is\n  begin\n    return;\n  end p;\nbegin\nend;\n";
    assert!(!has(ok, "E_RETURN"), "{:?}", all_codes(ok));
}

#[test]
fn return_expression_must_match_subprogram_kind() {
    let src = "entity t is end;\narchitecture a of t is\n  procedure p is\n  begin\n    return 1;\n  end p;\nbegin\nend;\n";
    assert!(has(src, "E_RETURN"), "{:?}", all_codes(src));
    let src = "entity t is end;\narchitecture a of t is\n  function f return integer is\n  begin\n    return;\n  end f;\nbegin\nend;\n";
    assert!(has(src, "E_RETURN"), "{:?}", all_codes(src));
}

#[test]
fn expanded_type_mark_must_name_the_package() {
    let src = "package pkg is\n  type two is range 1 to 2;\nend;\nuse work.pkg.all;\nentity ent is end;\narchitecture a of ent is\n  signal s : q.two;\nbegin\nend;\n";
    assert!(has(src, "E_EXPANDED_NAME"), "{:?}", all_codes(src));
    let ok = "package pkg is\n  type two is range 1 to 2;\nend;\nuse work.pkg;\nentity ent is end;\narchitecture a of ent is\n  signal s1 : work.pkg.two;\n  signal s2 : pkg.two;\nbegin\nend;\n";
    assert!(!has(ok, "E_EXPANDED_NAME"), "{:?}", all_codes(ok));
    assert!(!has(ok, "E_UNDECLARED_NAME"), "{:?}", all_codes(ok));
}

#[test]
fn entity_prefix_is_not_a_type_mark() {
    let src = "package pkg is\n  type two is range 1 to 2;\nend;\nuse work.pkg.all;\nentity ent is end;\narchitecture a of ent is\n  signal s : ent.two;\nbegin\nend;\n";
    assert!(has(src, "E_EXPANDED_NAME"), "{:?}", all_codes(src));
}

#[test]
fn entity_type_is_visible_as_an_expanded_name() {
    let ok = "entity ent is\n  type primary is (red, green, blue);\nend;\narchitecture a of ent is\n  constant x : ent.primary := red;\nbegin\nend;\n";
    assert!(!has(ok, "E_EXPANDED_NAME"), "{:?}", all_codes(ok));
    assert!(!has(ok, "E_UNDECLARED_TYPE"), "{:?}", all_codes(ok));
    assert!(!has(ok, "E_TYPE_MISMATCH"), "{:?}", all_codes(ok));
}

#[test]
fn entity_expanded_type_enum_literal_uses_expected_type() {
    let ok = "entity ent is\n  type primary is (red, green, blue);\nend;\narchitecture a of ent is\n  constant x : ent.primary := red;\nbegin\nend;\n";
    let codes = all_codes(ok);
    assert!(!codes.iter().any(|c| c == "E_TYPE_MISMATCH"), "{codes:?}");
    assert!(!codes.iter().any(|c| c == "E_EXPANDED_NAME"), "{codes:?}");
    assert!(!codes.iter().any(|c| c == "E_UNDECLARED_TYPE"), "{codes:?}");
    assert!(!codes.iter().any(|c| c == "E_NO_OVERLOAD"), "{codes:?}");

    let ok = "entity ent is\n  type primary is (red, green, blue);\nend;\narchitecture a of ent is\n  procedure p is\n    type primary is (red, green, blue);\n    constant x : ent.primary := red;\n  begin\n    assert x = red;\n  end p;\nbegin\n  p;\nend;\n";
    let codes = all_codes(ok);
    assert!(!codes.iter().any(|c| c == "E_TYPE_MISMATCH"), "{codes:?}");
    assert!(!codes.iter().any(|c| c == "E_EXPANDED_NAME"), "{codes:?}");
    assert!(!codes.iter().any(|c| c == "E_UNDECLARED_TYPE"), "{codes:?}");
    assert!(!codes.iter().any(|c| c == "E_NO_OVERLOAD"), "{codes:?}");
}

#[test]
fn process_end_label_must_match() {
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  TESTIN: process begin wait; end process TESTING;\nend;\n";
    assert!(has(src, "E_PROCESS_END_LABEL"), "{:?}", all_codes(src));
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  TESTIN: process begin wait; end process TESTIN;\nend;\n";
    assert!(!has(ok, "E_PROCESS_END_LABEL"), "{:?}", all_codes(ok));
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process begin wait; end process;\nend;\n";
    assert!(!has(ok, "E_PROCESS_END_LABEL"), "{:?}", all_codes(ok));
}


#[test]
fn function_prefix_is_not_a_selected_name() {
    // Illegal expanded name: parameterless function does not return a record.
    let src = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    function f return boolean is\n    begin\n      return true;\n    end f;\n    variable b1 : boolean;\n    variable v1 : boolean;\n  begin\n    v1 := f.b1;\n    wait;\n  end process;\nend;\n";
    assert!(has(src, "E_EXPANDED_NAME"), "{:?}", all_codes(src));
    // Legal selected name: function returns a record.
    let ok = "entity t is end;\narchitecture a of t is\nbegin\n  process\n    type r is record b1 : integer; end record;\n    function f return r is\n    begin\n      return (b1 => 1);\n    end f;\n    variable v1 : integer;\n  begin\n    v1 := f.b1;\n    wait;\n  end process;\nend;\n";
    assert!(!has(ok, "E_EXPANDED_NAME"), "{:?}", all_codes(ok));
    assert!(!has(ok, "E_UNDECLARED_NAME"), "{:?}", all_codes(ok));
}

#[test]
fn use_of_an_architecture_name_is_rejected() {
    let src = "entity t is end;\narchitecture arch_name of t is\nbegin\nend;\nuse work.arch_name;\nentity u is end;\narchitecture a of u is\nbegin\nend;\n";
    assert!(has(src, "E_EXPANDED_NAME"), "{:?}", all_codes(src));
    let ok = "package pkg is\n  constant c : integer := 1;\nend;\nuse work.pkg.all;\nentity t is end;\narchitecture a of t is\nbegin\nend;\n";
    assert!(!has(ok, "E_EXPANDED_NAME"), "{:?}", all_codes(ok));
}

#[test]
fn package_body_start_name_must_match() {
    let src = "package p is\nend;\npackage body q is\nend;\n";
    assert!(has(src, "E_PKG_BODY_NAME"), "{:?}", all_codes(src));
    let ok = "package p is\nend;\npackage body p is\nend;\n";
    assert!(!has(ok, "E_PKG_BODY_NAME"), "{:?}", all_codes(ok));
}

#[test]
fn package_body_end_name_must_match() {
    let src = "package p is\nend;\npackage body p is\nend package body q;\n";
    assert!(has(src, "E_PKG_BODY_NAME"), "{:?}", all_codes(src));
    let ok = "package p is\nend;\npackage body p is\nend package body p;\n";
    assert!(!has(ok, "E_PKG_BODY_NAME"), "{:?}", all_codes(ok));
}

#[test]
fn deferred_constant_must_be_completed() {
    let src = "package p is\n  constant x : integer;\nend;\npackage body p is\nend;\n";
    assert!(has(src, "E_DEFERRED_CONSTANT"), "{:?}", all_codes(src));
    let ok = "package p is\n  constant x : integer;\nend;\npackage body p is\n  constant x : integer := 1;\nend;\n";
    assert!(!has(ok, "E_DEFERRED_CONSTANT"), "{:?}", all_codes(ok));
}

#[test]
fn deferred_constant_completion_must_use_the_same_type_mark() {
    let src = "package p is\n  constant x : integer;\nend;\npackage body p is\n  constant x : real := 1.0;\nend;\n";
    assert!(has(src, "E_DEFERRED_CONSTANT"), "{:?}", all_codes(src));
    let src = "package p is\n  subtype s1 is integer;\n  subtype s2 is integer;\n  constant x : s1;\nend;\npackage body p is\n  constant x : s2 := 1;\nend;\n";
    assert!(has(src, "E_DEFERRED_CONSTANT"), "{:?}", all_codes(src));
}

#[test]
fn deferred_constant_cannot_initialize_itself() {
    let src = "package p is\n  constant x1 : integer;\nend;\npackage body p is\n  constant x1 : integer := x1;\nend;\n";
    assert!(has(src, "E_DEFERRED_CONSTANT"), "{:?}", all_codes(src));
}

#[test]
fn work_prefix_resolves_in_a_non_work_library() {
    let pkg = "\
package ctrl is
  subtype t_ps is integer;
  constant c : integer := 1;
  function f return integer;
  procedure p;
  component comp is
    port (s : bit);
  end component;
end;
package body ctrl is
  function f return integer is
  begin
    return 1;
  end;
  procedure p is
  begin
    null;
  end;
end;
";
    let user = "\
entity e is
end;
architecture a of e is
  signal b : bit;
  signal s : work.ctrl.t_ps;
  constant k : integer := work.ctrl.c;
  constant n : integer := work.ctrl.f;
begin
  process
    variable v : work.ctrl.t_ps := work.ctrl.c;
    variable m : integer;
  begin
    m := work.ctrl.f;
    work.ctrl.p;
    wait;
  end process;
  inst : component work.ctrl.comp port map (s => b);
end;
";
    let files = [("ctrl.vhd", pkg), ("e.vhd", user)];
    let codes = all_codes_files_in_lib("tbf", &files);
    for bad in [
        "E_EXPANDED_NAME",
        "E_UNDECLARED_TYPE",
        "E_UNDECLARED_NAME",
        "E_TYPE_MISMATCH",
        "E_NO_OVERLOAD",
    ] {
        assert!(!codes.iter().any(|c| c == bad), "{codes:?}");
    }

    let broken = "\
entity e is
end;
architecture a of e is
  signal s : work.missing.t_ps;
begin
end;
";
    let bad_files = [("ctrl.vhd", pkg), ("e.vhd", broken)];
    assert!(
        has_files_in_lib("tbf", &bad_files, "E_EXPANDED_NAME")
            || has_files_in_lib("tbf", &bad_files, "E_UNDECLARED_TYPE"),
        "{:?}",
        all_codes_files_in_lib("tbf", &bad_files)
    );
}

#[test]
fn work_prefix_package_generic_actual_and_entity_attr() {
    // NVC issue881 / issue1685: `work.pkg_inst` is a legal package generic actual.
    // NVC issue197: `work.entity'user_attr` is a legal entity attribute name.
    // `work` is a library prefix, not an undeclared identifier.
    let src = r#"
package pack is
    generic (VALUE : integer);
end package;

entity sub is
    generic (package PARAMS is new work.pack generic map (<>));
end entity;

architecture test of sub is
begin
end architecture;

package inst is new work.pack generic map (VALUE => 123);

entity entity_attr is
    constant MIN_DELAY : natural := 42;
    attribute DELAY : natural;
    attribute DELAY of entity_attr : entity is MIN_DELAY;
end entity;

architecture foo of entity_attr is
begin
end architecture;

entity top is
end entity;

architecture a of top is
    constant fumble : natural := work.entity_attr'DELAY;
begin
    u: entity work.sub
        generic map (PARAMS => work.inst);
    process
    begin
        assert fumble = 42;
        assert work.entity_attr'DELAY = 42;
        wait;
    end process;
end architecture;
"#;
    let codes = all_codes(src);
    assert!(
        !codes.iter().any(|c| c == "E_UNDECLARED_NAME"),
        "{codes:?}"
    );
}
