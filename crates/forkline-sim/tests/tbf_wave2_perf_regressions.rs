//! Regression tests for TBF Wave 2 performance & semantics optimizations:
//! - 64 KiB buffered binary `file of character` I/O, explicit `flush(f)`, and read-after-write
//! - Cached package-body constant arrays initialized by pure functions (`c_Pows` / `c_InvPows`)
//! - Overload cache with unrelated nested subprograms vs. shadowed nested subprograms
//! - Wait-free (`may_wait = false`) vs. suspending (`may_wait = true`) procedure calls in wait-driven processes
//! - User-defined operator overloads (`has_user_op_subprogs = true`)

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run_vhdl(src: &str, top: &str, max_time_fs: u64) -> (usize, i32, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("wave2_test.vhd", src.to_owned());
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
    sim.run_until(max_time_fs);
    (
        sim.state.errors,
        sim.state.exit_code,
        sim.state.output_lines.clone(),
    )
}

#[test]
fn buffered_binary_file_io_exceeds_64k_threshold_and_flushes_cleanly() {
    let tmp = std::env::temp_dir().join("forkline_wave2_binio_test.bin");
    let path_str = tmp.to_string_lossy().replace('\\', "/");
    let src = format!(
        r#"
entity tb_binio_buf is
end entity tb_binio_buf;

architecture sim of tb_binio_buf is
  type t_bin is file of character;
begin
  process
    file fw : t_bin;
    file fr : t_bin;
    variable st : file_open_status;
    variable c  : character;
    variable n  : natural := 0;
  begin
    file_open(st, fw, "{path_str}", write_mode);
    assert st = open_ok report "open write failed" severity failure;
    -- Write 70,000 bytes (> 65,536 B buffer threshold) so both auto-flush and close-flush execute.
    for i in 0 to 69999 loop
      write(fw, character'val((i * 13 + 7) mod 256));
    end loop;
    flush(fw);
    -- Open for read BEFORE closing fw to verify read-after-flush consistency.
    file_open(st, fr, "{path_str}", read_mode);
    assert st = open_ok report "open read failed" severity failure;
    while not endfile(fr) loop
      read(fr, c);
      assert character'pos(c) = ((n * 13 + 7) mod 256)
        report "byte mismatch at " & integer'image(n)
        severity failure;
      n := n + 1;
    end loop;
    file_close(fr);
    file_close(fw);
    assert n = 70000 report "expected 70000 bytes, got " & integer'image(n) severity failure;
    report "BINIO_BUF_OK";
    std.env.finish;
    wait;
  end process;
end architecture sim;
"#
    );
    let (errors, exit_code, outputs) = run_vhdl(&src, "tb_binio_buf", 10_000_000);
    let _ = std::fs::remove_file(&tmp);
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert_eq!(exit_code, 0);
    assert!(outputs.iter().any(|l| l.contains("BINIO_BUF_OK")));
}

#[test]
fn pkg_const_cache_nested_subprog_shadowing_and_wait_vs_nowait_procs() {
    let src = r#"
package p_wave2 is
  type t_pow is array (0 to 5) of real;
  function f_outer(x : integer) return integer;
  function f_with_nested(x : integer) return integer;
  procedure p_fast_inc(variable v : inout integer);
  procedure p_slow_wait(variable v : inout integer);
  constant c_Pows : t_pow;
end package p_wave2;

package body p_wave2 is
  function f_init_pows return t_pow is
    variable p : t_pow := (others => 1.0);
  begin
    p(0) := 2.0;
    for i in 1 to 5 loop
      p(i) := p(i - 1) * p(i - 1);
    end loop;
    return p;
  end function f_init_pows;

  constant c_Pows : t_pow := f_init_pows;

  function f_outer(x : integer) return integer is
  begin
    return x + 10;
  end function f_outer;

  function f_with_nested(x : integer) return integer is
    function f_inner(y : integer) return integer is
    begin
      return y * 3;
    end function f_inner;
    function f_outer(y : integer) return integer is
    begin
      return y + 100;
    end function f_outer;
  begin
    -- Must resolve shadowed `f_outer` to nested (+100), not cached package (+10),
    -- while still indexing cached `c_Pows` cleanly!
    if c_Pows(3) = 256.0 then
      return f_inner(x) + f_outer(x);
    end if;
    return -1;
  end function f_with_nested;

  procedure p_fast_inc(variable v : inout integer) is
  begin
    v := v + 1;
  end procedure p_fast_inc;

  procedure p_slow_wait(variable v : inout integer) is
  begin
    wait for 10 ns;
    v := v + 50;
  end procedure p_slow_wait;
end package body p_wave2;

use work.p_wave2.all;

entity tb_wave2_semantics is
end entity tb_wave2_semantics;

architecture sim of tb_wave2_semantics is
begin
  process
    variable acc : integer := 0;
  begin
    -- Prime overload cache with package `f_outer` first.
    assert f_outer(5) = 15 report "outer f_outer failed" severity failure;
    -- Now invoke `f_with_nested` which shadows `f_outer` (+100) and calls `f_inner` (*3).
    assert f_with_nested(5) = 120 report "shadowed nested f_outer failed" severity failure;
    -- Outer `f_outer` must still resolve to +10 after returning.
    assert f_outer(5) = 15 report "post-nested f_outer failed" severity failure;

    -- Exercise wait-free blocking fast path in wait-driven process.
    for i in 1 to 20 loop
      p_fast_inc(acc);
    end loop;
    assert acc = 20 report "wait-free proc fast path failed" severity failure;
    assert now = 0 ns report "wait-free proc must not advance time" severity failure;

    -- Exercise suspending procedure (`may_wait = true`).
    p_slow_wait(acc);
    assert acc = 70 report "suspending proc failed" severity failure;
    assert now = 10 ns report "suspending proc must advance time by 10 ns" severity failure;

    report "WAVE2_SEMANTICS_OK";
    std.env.finish;
    wait;
  end process;
end architecture sim;
"#;
    let (errors, exit_code, outputs) = run_vhdl(src, "tb_wave2_semantics", 100_000_000);
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert_eq!(exit_code, 0);
    assert!(outputs.iter().any(|l| l.contains("WAVE2_SEMANTICS_OK")));
}

#[test]
fn user_defined_operator_overload_still_dispatches_correctly() {
    let src = r#"
package p_user_op is
  type t_pair is record
    a : integer;
    b : integer;
  end record;
  function "+"(l, r : t_pair) return t_pair;
end package p_user_op;

package body p_user_op is
  function "+"(l, r : t_pair) return t_pair is
  begin
    return (a => l.a + r.a, b => l.b + r.b);
  end function "+";
end package body p_user_op;

use work.p_user_op.all;

entity tb_user_op is
end entity tb_user_op;

architecture sim of tb_user_op is
begin
  process
    variable p1 : t_pair := (a => 3, b => 7);
    variable p2 : t_pair := (a => 11, b => 13);
    variable p3 : t_pair;
  begin
    p3 := p1 + p2;
    assert p3.a = 14 and p3.b = 20 report "user + overload failed" severity failure;
    report "USER_OP_OK";
    std.env.finish;
    wait;
  end process;
end architecture sim;
"#;
    let (errors, exit_code, outputs) = run_vhdl(src, "tb_user_op", 10_000_000);
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert_eq!(exit_code, 0);
    assert!(outputs.iter().any(|l| l.contains("USER_OP_OK")));
}

#[test]
fn large_string_zero_copy_inout_in_and_o1_char_access() {
    // Regression for Wave 3b (`tb_tbf_py_vec`):
    // - `buf.all(pos) := c` must be O(1) (not O(N) UTF-8 rescan)
    // - `s(i)` read must be O(1) byte indexing (not O(N) `chars().nth`)
    // - passing large `buf.all` (`inout string`) and `bdy` (`in string`) to
    //   non-nested procedures must preserve exact copy-in/copy-out semantics
    //   (including aliased `same_arg(s, s)` fallback).
    let src = r#"
library std;
use std.textio.all;

entity tb_large_str_perf is
end entity tb_large_str_perf;

architecture sim of tb_large_str_perf is
  procedure put_ch(dst : inout string; pos : inout integer; c : character) is
  begin
    dst(pos) := c;
    pos := pos + 1;
  end procedure put_ch;

  procedure count_char(s : in string; lo : integer; hi : integer; target : character; cnt : out integer) is
    variable acc : integer := 0;
  begin
    for i in lo to hi loop
      if s(s'left + i) = target then
        acc := acc + 1;
      end if;
    end loop;
    cnt := acc;
  end procedure count_char;

  procedure alias_check(a : in string; b : inout string) is
  begin
    b(1) := 'Z';
    assert a(1) = 'A' report "aliased in-param mutated unexpectedly" severity failure;
  end procedure alias_check;
begin
  process
    constant c_N : integer := 4000;
    variable buf : line;
    variable pos : integer := 1;
    variable cnt : integer := 0;
    variable l   : line;
    variable ali : string(1 to 128) := (others => 'A');
  begin
    buf := new string(1 to c_N);
    for i in 0 to c_N - 1 loop
      if (i mod 2) = 0 then
        put_ch(buf.all, pos, 'X');
      else
        buf.all(pos) := 'Y';
        pos := pos + 1;
      end if;
    end loop;
    assert pos = c_N + 1 report "pos mismatch" severity failure;

    -- Pass large string as `in` param + read back via O(1) indexing
    count_char(buf.all, 0, c_N - 1, 'X', cnt);
    assert cnt = c_N / 2 report "count mismatch: " & integer'image(cnt) severity failure;

    -- Verify aliased actuals fall back cleanly without aliasing corruption
    alias_check(ali, ali);
    assert ali(1) = 'Z' and ali(2) = 'A' report "alias writeback mismatch" severity failure;

    -- Verify in-place `write(line, ...)` accumulation
    for i in 1 to 256 loop
      write(l, character'('K'));
    end loop;
    assert l'length = 256 and l.all(256) = 'K' report "write(line) mismatch" severity failure;

    deallocate(buf);
    deallocate(l);
    report "LARGE_STR_PERF_OK";
    std.env.finish;
    wait;
  end process;
end architecture sim;
"#;
    let (errors, exit_code, outputs) = run_vhdl(src, "tb_large_str_perf", 10_000_000);
    assert_eq!(errors, 0, "unexpected errors: {outputs:?}");
    assert_eq!(exit_code, 0);
    assert!(outputs.iter().any(|l| l.contains("LARGE_STR_PERF_OK")));
}
