//! Wave 5 (a): proven 0/1-only std_logic_vector locals (<= 64 bits) in compiled
//! subprograms. Unproven vectors keep the 9-state interpreter path.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

/// (errors, lines, compiled_subprograms, bridge_subprograms, bridge_calls)
fn run(src: &str, eval_only: bool) -> (usize, Vec<String>, usize, usize, u64) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave5_slv01.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, "tb_w5_slv", &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = if eval_only {
        Simulator::new_eval_only(&design)
    } else {
        Simulator::new(&design)
    };
    sim.set_quiet(true);
    sim.run_until(1_000_000_000);
    (
        sim.state.errors,
        sim.state.output_lines.clone(),
        sim.plan.bytecode.compiled_subprograms,
        sim.plan.bytecode.sub_by_body.len(),
        sim.state.vm_bridge_calls,
    )
}

fn tb(pkg_decl: &str, pkg_body: &str, body: &str) -> String {
    format!(
        r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
package w5_slv_pkg is
  type t_bin_file is file of character;
{pkg_decl}
end package w5_slv_pkg;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
package body w5_slv_pkg is
{pkg_body}
end package body w5_slv_pkg;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.w5_slv_pkg.all;
entity tb_w5_slv is
end entity tb_w5_slv;

architecture sim of tb_w5_slv is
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

const I32_DECL: &str = r#"
  procedure p_write_byte (file f : t_bin_file; b : natural);
  procedure p_read_byte (file f : t_bin_file; b : out integer; ok : out boolean);
  procedure p_write_i32 (file f : t_bin_file; v : integer);
  procedure p_read_i32 (file f : t_bin_file; v : out integer; ok : out boolean);
  procedure w_vals (path : string);
  procedure r_vals (path : string);
"#;

const I32_BODY: &str = r#"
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
  procedure p_write_i32 (file f : t_bin_file; v : integer) is
    variable slv : std_logic_vector(31 downto 0);
  begin
    slv := std_logic_vector(to_signed(v, 32));
    p_write_byte(f, to_integer(unsigned(slv(7 downto 0))));
    p_write_byte(f, to_integer(unsigned(slv(15 downto 8))));
    p_write_byte(f, to_integer(unsigned(slv(23 downto 16))));
    p_write_byte(f, to_integer(unsigned(slv(31 downto 24))));
  end procedure;
  procedure p_read_i32 (file f : t_bin_file; v : out integer; ok : out boolean) is
    variable b0, b1, b2, b3 : integer;
    variable slv : std_logic_vector(31 downto 0);
    variable good : boolean;
  begin
    p_read_byte(f, b0, good);
    if not good then
      v := 0;
      ok := false;
      return;
    end if;
    p_read_byte(f, b1, good);
    if not good then
      v := 0;
      ok := false;
      return;
    end if;
    p_read_byte(f, b2, good);
    if not good then
      v := 0;
      ok := false;
      return;
    end if;
    p_read_byte(f, b3, good);
    if not good then
      v := 0;
      ok := false;
      return;
    end if;
    slv(7 downto 0) := std_logic_vector(to_unsigned(b0, 8));
    slv(15 downto 8) := std_logic_vector(to_unsigned(b1, 8));
    slv(23 downto 16) := std_logic_vector(to_unsigned(b2, 8));
    slv(31 downto 24) := std_logic_vector(to_unsigned(b3, 8));
    v := to_integer(signed(slv));
    ok := true;
  end procedure;
  procedure w_vals (path : string) is
    file f : t_bin_file;
    variable st : file_open_status;
    variable s : string(1 to 2);
  begin
    s := "ab";
    file_open(st, f, path, write_mode);
    for k in -40 to 40 loop
      p_write_i32(f, k * 53687091);
    end loop;
    file_close(f);
  end procedure;
  procedure r_vals (path : string) is
    file f : t_bin_file;
    variable st : file_open_status;
    variable s : string(1 to 2);
    variable v : integer;
    variable ok : boolean;
    variable n : integer := 0;
    variable acc : integer := 0;
  begin
    s := "cd";
    file_open(st, f, path, read_mode);
    loop
      p_read_i32(f, v, ok);
      exit when not ok;
      if n = 0 or n = 80 then
        report "v" & integer'image(n) & "=" & integer'image(v);
      end if;
      acc := (acc + v / 1024) mod 1000003;
      n := n + 1;
    end loop;
    file_close(f);
    report "n=" & integer'image(n) & " acc=" & integer'image(acc);
  end procedure;
"#;

fn tmp(tag: &str) -> String {
    format!(
        "{}",
        std::env::temp_dir()
            .join(format!("fl_w5a_{tag}_{}.bin", std::process::id()))
            .display()
    )
}

#[test]
fn i32_word_io_compiles_slv_locals_and_matches_eval() {
    let body = "    w_vals(\"{p}\");\n    r_vals(\"{p}\");\n";
    let vm_src = tb(I32_DECL, I32_BODY, &body.replace("{p}", &tmp("i32_vm")));
    let ev_src = tb(I32_DECL, I32_BODY, &body.replace("{p}", &tmp("i32_ev")));
    let (e_vm, l_vm, nsub, nbridge, calls) = run(&vm_src, false);
    let (e_ev, l_ev, _, _, calls_ev) = run(&ev_src, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("n=81")), "{l_vm:?}");
    assert!(l_vm.iter().any(|l| l.contains("v0=-2147483640")), "{l_vm:?}");
    // p_write_byte, p_read_byte, p_write_i32 and p_read_i32 are all compiled and bridged.
    assert!(nsub >= 4 && nbridge >= 4, "compiled {nsub}, bridge {nbridge}");
    // 81 writes + 82 reads reach the VM straight from the interpreted wrappers.
    assert!(calls >= 163, "bridge calls {calls}");
    assert_eq!(calls_ev, 0);
}

#[test]
fn partial_write_then_read_keeps_9state_path() {
    let decl = "  procedure show_part (x : integer);\n";
    let body_pkg = r#"
  procedure show_part (x : integer) is
    variable slv : std_logic_vector(7 downto 0);
  begin
    slv(3 downto 0) := std_logic_vector(to_unsigned(x, 4));
    report "b7=" & std_logic'image(slv(7)) & " b0=" & std_logic'image(slv(0));
  end procedure;
"#;
    let src = tb(decl, body_pkg, "    show_part(5);\n");
    let (e_vm, l_vm, ..) = run(&src, false);
    let (e_ev, l_ev, ..) = run(&src, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("b7='U'")), "{l_vm:?}");
}

#[test]
fn non_01_writes_keep_9state_path() {
    let decl = "  procedure show_z (x : integer);\n  function f_z (x : integer) return integer;\n";
    let body_pkg = r#"
  procedure show_z (x : integer) is
    variable slv : std_logic_vector(7 downto 0);
  begin
    slv := std_logic_vector(to_unsigned(x, 8));
    slv(1 downto 0) := "Z-";
    report "b1=" & std_logic'image(slv(1)) & " b0=" & std_logic'image(slv(0));
  end procedure;
  function f_z (x : integer) return integer is
    variable slv : std_logic_vector(7 downto 0);
  begin
    slv := (others => 'L');
    slv(3 downto 0) := std_logic_vector(to_unsigned(x, 4));
    return to_integer(unsigned(slv));
  end function;
"#;
    let src = tb(
        decl,
        body_pkg,
        "    show_z(7);\n    report \"fz=\" & integer'image(f_z(5));\n",
    );
    let (e_vm, l_vm, ..) = run(&src, false);
    let (e_ev, l_ev, ..) = run(&src, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("b1='Z'")), "{l_vm:?}");
    assert!(l_vm.iter().any(|l| l.contains("b0='-'")), "{l_vm:?}");
}

#[test]
fn slv_passed_to_procedure_keeps_9state_path() {
    let decl = "  procedure set_z (v : out std_logic_vector);\n  procedure show_out (x : integer);\n";
    let body_pkg = r#"
  procedure set_z (v : out std_logic_vector) is
  begin
    v := (v'range => 'Z');
  end procedure;
  procedure show_out (x : integer) is
    variable slv : std_logic_vector(7 downto 0);
  begin
    slv := std_logic_vector(to_unsigned(x, 8));
    set_z(slv);
    report "b0=" & std_logic'image(slv(0));
  end procedure;
"#;
    let src = tb(decl, body_pkg, "    show_out(3);\n");
    let (e_vm, l_vm, ..) = run(&src, false);
    let (e_ev, l_ev, ..) = run(&src, true);
    assert_eq!((e_vm, &l_vm), (e_ev, &l_ev), "VM vs eval-only mismatch");
    assert!(l_vm.iter().any(|l| l.contains("b0='Z'")), "{l_vm:?}");
}
