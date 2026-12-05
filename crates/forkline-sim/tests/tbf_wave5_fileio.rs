//! Wave 5: compiled subprograms with file formals and character locals.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::{ProcCompileOutcome, Simulator};

fn run_vhdl(
    src: &str,
    top: &str,
    max_time_fs: u64,
) -> (
    usize,
    Vec<String>,
    Vec<(String, ProcCompileOutcome)>,
    usize,
) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_intarr.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = Simulator::new(&design);
    sim.set_quiet(true);
    let rows: Vec<(String, ProcCompileOutcome)> = design
        .processes
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.clone(), sim.plan.bytecode.outcomes[i]))
        .collect();
    let compiled_subprograms = sim.plan.bytecode.compiled_subprograms;
    sim.run_until(max_time_fs);
    (
        sim.state.errors,
        sim.state.output_lines.clone(),
        rows,
        compiled_subprograms,
    )
}

fn run_vhdl_eval_only(src: &str, top: &str, max_time_fs: u64) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_intarr.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = Simulator::new_eval_only(&design);
    sim.set_quiet(true);
    sim.run_until(max_time_fs);
    (sim.state.errors, sim.state.output_lines.clone())
}

fn procs() -> &'static str {
    r#"
  type t_bin_file is file of character;
  procedure p_write_byte (file f : t_bin_file; b : natural) is
  begin
    write(f, character'val(b));
  end procedure;
  procedure p_read_byte (file f : t_bin_file; b : out integer; ok : out boolean) is
    variable c : character;
  begin
    if endfile(f) then
      b := 0;
      ok := false;
      return;
    end if;
    read(f, c);
    b := character'pos(c);
    ok := true;
  end procedure;
  procedure p_write_two (file f : t_bin_file; a, b : natural) is
  begin
    p_write_byte(f, a);
    p_write_byte(f, b);
  end procedure;
"#
}

fn wrap(decls: &str, body: &str) -> String {
    format!(
        r#"
entity tb_w5_file is
end entity tb_w5_file;

architecture sim of tb_w5_file is
{decls}
begin
  p_io : process
{body}
  end process;
end architecture sim;
"#
    )
}

#[test]
fn file_subprograms_compile_and_match_eval() {
    let pid = std::process::id();
    let path = format!(
        "{}",
        std::env::temp_dir()
            .join(format!("fl_w5c1_file_subprograms_compile_and_match_eval_{pid}.bin"))
            .display()
    );
    let path_ev = format!(
        "{}",
        std::env::temp_dir()
            .join(format!("fl_w5c1_file_subprograms_compile_and_match_eval_{pid}_ev.bin"))
            .display()
    );
    let body = r#"
    file f : t_bin_file;
    variable st : file_open_status;
    variable b : integer;
    variable ok : boolean;
    variable sum : integer := 0;
    variable cnt : integer := 0;
  begin
    file_open(st, f, "{path}", write_mode);
    for k in 0 to 127 loop
      p_write_two(f, k * 2, k * 2 + 1);
    end loop;
    file_close(f);
    file_open(st, f, "{path}", read_mode);
    loop
      p_read_byte(f, b, ok);
      exit when not ok;
      sum := sum + b;
      cnt := cnt + 1;
    end loop;
    report integer'image(sum);
    report integer'image(cnt);
    std.env.stop;
    wait;
"#;
    let src = wrap(procs(), &body.replace("{path}", &path));
    let src_ev = wrap(procs(), &body.replace("{path}", &path_ev));
    let (errors, lines, _rows, nsub) = run_vhdl(&src, "tb_w5_file", 1_000_000_000);
    let (e_err, e_lines) = run_vhdl_eval_only(&src_ev, "tb_w5_file", 1_000_000_000);
    assert_eq!((errors, &lines), (e_err, &e_lines), "VM vs eval-only mismatch");
    assert!(
        lines.iter().any(|l| l.contains("32640")),
        "expected sum 32640 in {lines:?}"
    );
    let dummy = procs().replace(
        "procedure p_write_byte (file f : t_bin_file; b : natural) is\n  begin",
        "procedure p_write_byte (file f : t_bin_file; b : natural) is\n    variable z : string(1 to 2);\n  begin",
    );
    let dummy = dummy.replace(
        "procedure p_read_byte (file f : t_bin_file; b : out integer; ok : out boolean) is\n    variable c : character;",
        "procedure p_read_byte (file f : t_bin_file; b : out integer; ok : out boolean) is\n    variable z : string(1 to 2);\n    variable c : character;",
    );
    let dummy = dummy.replace(
        "procedure p_write_two (file f : t_bin_file; a, b : natural) is\n  begin",
        "procedure p_write_two (file f : t_bin_file; a, b : natural) is\n    variable z : string(1 to 2);\n  begin",
    );
    let path_d = format!(
        "{}",
        std::env::temp_dir()
            .join(format!("fl_w5c1_file_subprograms_compile_and_match_eval_{pid}_d.bin"))
            .display()
    );
    let src_d = wrap(&dummy, &body.replace("{path}", &path_d));
    let (_e, _l, _r, nsub_d) = run_vhdl(&src_d, "tb_w5_file", 1_000);
    assert!(
        nsub >= nsub_d + 3,
        "compiled_subprograms {nsub} vs dummy {nsub_d}"
    );
}

#[test]
fn endfile_on_empty_file() {
    let pid = std::process::id();
    let path = format!(
        "{}",
        std::env::temp_dir()
            .join(format!("fl_w5c1_endfile_on_empty_file_{pid}.bin"))
            .display()
    );
    let path_ev = format!(
        "{}",
        std::env::temp_dir()
            .join(format!("fl_w5c1_endfile_on_empty_file_{pid}_ev.bin"))
            .display()
    );
    let body = r#"
    file f : t_bin_file;
    variable st : file_open_status;
    variable b : integer;
    variable ok : boolean;
  begin
    file_open(st, f, "{path}", write_mode);
    file_close(f);
    file_open(st, f, "{path}", read_mode);
    p_read_byte(f, b, ok);
    report integer'image(b);
    report boolean'image(ok);
    file_close(f);
    std.env.stop;
    wait;
"#;
    let src = wrap(procs(), &body.replace("{path}", &path));
    let src_ev = wrap(procs(), &body.replace("{path}", &path_ev));
    let (errors, lines, _, _) = run_vhdl(&src, "tb_w5_file", 1_000_000_000);
    let (e_err, e_lines) = run_vhdl_eval_only(&src_ev, "tb_w5_file", 1_000_000_000);
    assert_eq!((errors, &lines), (e_err, &e_lines), "VM vs eval-only mismatch");
}

#[test]
fn char_val_out_of_range_matches_eval() {
    let pid = std::process::id();
    let path = format!(
        "{}",
        std::env::temp_dir()
            .join(format!("fl_w5c1_char_val_out_of_range_matches_eval_{pid}.bin"))
            .display()
    );
    let path_ev = format!(
        "{}",
        std::env::temp_dir()
            .join(format!("fl_w5c1_char_val_out_of_range_matches_eval_{pid}_ev.bin"))
            .display()
    );
    let decls = format!(
        "{}  procedure p_write_bad (file f : t_bin_file) is\n  begin\n    p_write_byte(f, 300);\n  end procedure;\n",
        procs()
    );
    let body = r#"
    file f : t_bin_file;
    variable st : file_open_status;
  begin
    file_open(st, f, "{path}", write_mode);
    p_write_bad(f);
    file_close(f);
    std.env.stop;
    wait;
"#;
    let src = wrap(&decls, &body.replace("{path}", &path));
    let src_ev = wrap(&decls, &body.replace("{path}", &path_ev));
    let (errors, lines, _, _) = run_vhdl(&src, "tb_w5_file", 1_000_000_000);
    let (e_err, e_lines) = run_vhdl_eval_only(&src_ev, "tb_w5_file", 1_000_000_000);
    assert_eq!(
        errors > 0,
        e_err > 0,
        "error presence mismatch vm={errors} eval={e_err} lines={lines:?} eval_lines={e_lines:?}"
    );
    assert_eq!(lines, e_lines, "VM vs eval-only lines mismatch");
}

// ---- c2: interpreter -> VM bridge for compiled package subprogram bodies ----

fn elab_and_run(
    src: &str,
    top: &str,
    max_time_fs: u64,
    eval_only: bool,
) -> (usize, Vec<String>, u64) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_bridge.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = if eval_only {
        Simulator::new_eval_only(&design)
    } else {
        Simulator::new(&design)
    };
    sim.set_quiet(true);
    sim.run_until(max_time_fs);
    (
        sim.state.errors,
        sim.state.output_lines.clone(),
        sim.state.vm_bridge_calls,
    )
}

fn bridge_pkg(extra_decl: &str, extra_body: &str) -> String {
    format!(
        r#"
package w5_bridge_pkg is
  type t_bin_file is file of character;
  procedure p_write_byte (file f : t_bin_file; b : natural);
  procedure p_read_byte (file f : t_bin_file; b : out integer; ok : out boolean);
{extra_decl}
end package w5_bridge_pkg;

package body w5_bridge_pkg is
  procedure p_write_byte (file f : t_bin_file; b : natural) is
  begin
    write(f, character'val(b));
  end procedure;
  procedure p_read_byte (file f : t_bin_file; b : out integer; ok : out boolean) is
    variable c : character;
  begin
    if endfile(f) then
      b := 0;
      ok := false;
      return;
    end if;
    read(f, c);
    b := character'pos(c);
    ok := true;
  end procedure;
{extra_body}
end package body w5_bridge_pkg;
"#
    )
}

fn bridge_tb(pkg: &str, body: &str) -> String {
    format!(
        r#"
{pkg}
use work.w5_bridge_pkg.all;
entity tb_w5_bridge is
end entity tb_w5_bridge;

architecture sim of tb_w5_bridge is
begin
  p_main : process
  begin
{body}
    std.env.stop;
    wait;
  end process;
end architecture sim;
"#
    )
}

fn tmp_path(tag: &str) -> String {
    format!(
        "{}",
        std::env::temp_dir()
            .join(format!("fl_w5c2_{tag}_{}.bin", std::process::id()))
            .display()
    )
}

#[test]
fn bridge_runs_compiled_byte_io_from_interpreter() {
    let decl = r#"
  procedure w_all (path : string);
  impure function r_sum (path : string) return integer;
"#;
    let body = r#"
  procedure w_all (path : string) is
    file f : t_bin_file;
    variable st : file_open_status;
    variable s : string(1 to 2);
  begin
    s := "ab";
    file_open(st, f, path, write_mode);
    for k in 0 to 255 loop
      p_write_byte(f, k);
    end loop;
    file_close(f);
  end procedure;
  impure function r_sum (path : string) return integer is
    file f : t_bin_file;
    variable st : file_open_status;
    variable s : string(1 to 2);
    variable b : integer;
    variable ok : boolean;
    variable acc : integer := 0;
  begin
    s := "cd";
    file_open(st, f, path, read_mode);
    loop
      p_read_byte(f, b, ok);
      exit when not ok;
      acc := acc + b;
    end loop;
    file_close(f);
    return acc;
  end function;
"#;
    let pkg = bridge_pkg(decl, body);
    let tb_body = r#"
    w_all("{path}");
    report "sum=" & integer'image(r_sum("{path}"));
"#;
    let p_vm = tmp_path("byteio_vm");
    let p_ev = tmp_path("byteio_ev");
    let src_vm = bridge_tb(&pkg, &tb_body.replace("{path}", &p_vm));
    let src_ev = bridge_tb(&pkg, &tb_body.replace("{path}", &p_ev));
    let (e_vm, l_vm, n_vm) = elab_and_run(&src_vm, "tb_w5_bridge", 1_000_000_000, false);
    let (e_ev, l_ev, n_ev) = elab_and_run(&src_ev, "tb_w5_bridge", 1_000_000_000, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(
        l_vm.iter().any(|l| l.contains("32640")),
        "expected 32640 in {l_vm:?}"
    );
    assert!(n_vm >= 512, "bridge calls {n_vm} (expected >= 512)");
    assert_eq!(n_ev, 0, "eval-only must not bridge");
}

#[test]
fn bridge_falls_back_on_file_name_mismatch() {
    let decl = r#"
  impure function rw_g (path : string) return integer;
"#;
    let body = r#"
  impure function rw_g (path : string) return integer is
    file g : t_bin_file;
    variable st : file_open_status;
    variable s : string(1 to 2);
    variable b : integer;
    variable ok : boolean;
    variable acc : integer := 0;
  begin
    s := "ef";
    file_open(st, g, path, write_mode);
    p_write_byte(g, 65);
    p_write_byte(g, 65);
    p_write_byte(g, 65);
    file_close(g);
    file_open(st, g, path, read_mode);
    loop
      p_read_byte(g, b, ok);
      exit when not ok;
      acc := acc + b;
    end loop;
    file_close(g);
    return acc;
  end function;
"#;
    let pkg = bridge_pkg(decl, body);
    let tb_body = r#"
    report "acc=" & integer'image(rw_g("{path}"));
"#;
    let p_vm = tmp_path("mismatch_vm");
    let p_ev = tmp_path("mismatch_ev");
    let src_vm = bridge_tb(&pkg, &tb_body.replace("{path}", &p_vm));
    let src_ev = bridge_tb(&pkg, &tb_body.replace("{path}", &p_ev));
    let (e_vm, l_vm, n_vm) = elab_and_run(&src_vm, "tb_w5_bridge", 1_000_000_000, false);
    let (e_ev, l_ev, _) = elab_and_run(&src_ev, "tb_w5_bridge", 1_000_000_000, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert_eq!(n_vm, 0, "file actual g != formal f must not bridge");
}

#[test]
fn bridge_out_params_and_function() {
    let decl = r#"
  function f_add (a, b : integer) return integer;
  procedure p_div (a, b : integer; q : out integer; r : out integer);
  procedure show (x, y : integer);
"#;
    let body = r#"
  function f_add (a, b : integer) return integer is
  begin
    return a + b;
  end function;
  procedure p_div (a, b : integer; q : out integer; r : out integer) is
  begin
    q := a / b;
    r := a mod b;
  end procedure;
  procedure show (x, y : integer) is
    variable s : string(1 to 2);
    variable q, r : integer;
  begin
    s := "gh";
    p_div(x, y, q, r);
    report "add=" & integer'image(f_add(x, y)) & " q=" & integer'image(q) & " r=" & integer'image(r);
  end procedure;
"#;
    let pkg = bridge_pkg(decl, body);
    let tb_body = r#"
    show(17, 5);
    show(-17, 5);
    show(100, 7);
"#;
    let src = bridge_tb(&pkg, tb_body);
    let (e_vm, l_vm, n_vm) = elab_and_run(&src, "tb_w5_bridge", 1_000_000_000, false);
    let (e_ev, l_ev, n_ev) = elab_and_run(&src, "tb_w5_bridge", 1_000_000_000, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(
        l_vm.iter().any(|l| l.contains("add=22 q=3 r=2")),
        "{l_vm:?}"
    );
    assert!(n_vm > 0, "expected bridge calls");
    assert_eq!(n_ev, 0);
}
