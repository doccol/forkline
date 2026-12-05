use std::process::Command;

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::aot::emit_aot_c99;
use forkline_sim::kernel::{SimPlan, Simulator};

fn elab(src: &str, top: &str) -> forkline_elab::ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file("m21.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(
        !ws.diags.has_errors(),
        "sema errors: {:?}",
        ws.diags.items()
    );
    elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab succeeds")
}

/// Verify that `src` traps identically in BOTH Bytecode VM (`Simulator::new`) AND `EvalCtx`
/// (`Simulator::new_eval_only`) under `strict_runtime = true`, AND does NOT trap when
/// `strict_runtime = false` (permissive mode).
fn assert_traps_both_engines(label: &str, src: &str, top: &str, expected_substr: &str) {
    let design = elab(src, top);

    // 1. Bytecode VM path (or EvalCtx fallback if process isn't VM-compiled)
    let mut sim_vm = Simulator::new(&design);
    sim_vm.run_until(100_000_000);
    assert!(
        sim_vm.state.errors > 0,
        "[{label}] expected VM/default strict_runtime error containing `{expected_substr}`, got 0 errors (output: {:?})",
        sim_vm.state.output_lines
    );
    assert!(
        sim_vm
            .state
            .output_lines
            .iter()
            .any(|l| l.contains(expected_substr)),
        "[{label}] VM output missing `{expected_substr}`: {:?}",
        sim_vm.state.output_lines
    );
    assert!(
        !sim_vm
            .state
            .output_lines
            .iter()
            .any(|l| l.contains("AFTER_UNREACHABLE")),
        "[{label}] VM executed past fatal trap (saw AFTER_UNREACHABLE): {:?}",
        sim_vm.state.output_lines
    );

    // 2. Pure EvalCtx path
    let mut sim_ev = Simulator::new_eval_only(&design);
    sim_ev.run_until(100_000_000);
    assert!(
        sim_ev.state.errors > 0,
        "[{label}] expected EvalCtx strict_runtime error containing `{expected_substr}`, got 0 errors (output: {:?})",
        sim_ev.state.output_lines
    );
    assert!(
        sim_ev
            .state
            .output_lines
            .iter()
            .any(|l| l.contains(expected_substr)),
        "[{label}] EvalCtx output missing `{expected_substr}`: {:?}",
        sim_ev.state.output_lines
    );
    assert!(
        !sim_ev
            .state
            .output_lines
            .iter()
            .any(|l| l.contains("AFTER_UNREACHABLE")),
        "[{label}] EvalCtx executed past fatal trap (saw AFTER_UNREACHABLE): {:?}",
        sim_ev.state.output_lines
    );

    // 3. Permissive mode opt-out (`strict_runtime = false`) must not trap!
    let mut sim_perm = Simulator::new_with_strict(&design, false);
    sim_perm.quiet = true;
    sim_perm.run_until(100_000_000);
    assert_eq!(
        sim_perm.state.errors, 0,
        "[{label}] expected permissive mode to suppress trap, got errors: {:?}",
        sim_perm.state.output_lines
    );
}

#[test]
fn traps_scalar_subtype_range_violations_across_vm_and_eval() {
    // 1. Negative value assigned to `natural` signal
    assert_traps_both_engines(
        "sig_natural_neg",
        r#"
entity tb is end entity;
architecture a of tb is
  signal s_int : integer := -1;
  signal s_nat : natural := 0;
begin
  process(s_int) begin s_nat <= s_int; report "AFTER_UNREACHABLE"; end process;
end architecture;
"#,
        "tb",
        "outside of",
    );

    // 2. Zero assigned to `positive` signal
    assert_traps_both_engines(
        "sig_positive_zero",
        r#"
entity tb is end entity;
architecture a of tb is
  signal s_int : integer := 0;
  signal s_pos : positive := 1;
begin
  process(s_int) begin s_pos <= s_int; report "AFTER_UNREACHABLE"; end process;
end architecture;
"#,
        "tb",
        "outside of",
    );

    // 3. Custom `integer range 0 to 15` signal out of bounds
    assert_traps_both_engines(
        "sig_custom_range_hi",
        r#"
entity tb is end entity;
architecture a of tb is
  signal s_int : integer := 16;
  signal s_nib : integer range 0 to 15 := 0;
begin
  process(s_int) begin s_nib <= s_int; report "AFTER_UNREACHABLE"; end process;
end architecture;
"#,
        "tb",
        "outside of",
    );

    // 4. Negative value assigned to `natural` local variable
    assert_traps_both_engines(
        "var_natural_neg",
        r#"
entity tb is end entity;
architecture a of tb is
  signal trig : integer := -3;
  signal outv : integer := 0;
begin
  process(trig)
    variable v_nat : natural := 0;
  begin
    v_nat := trig;
    report "AFTER_UNREACHABLE";
    outv <= v_nat;
  end process;
end architecture;
"#,
        "tb",
        "outside of",
    );

    // 5. Custom `integer range 5 to 10` local variable out of bounds
    assert_traps_both_engines(
        "var_custom_range_lo",
        r#"
entity tb is end entity;
architecture a of tb is
  signal trig : integer := 4;
  signal outv : integer := 5;
begin
  process(trig)
    variable v_r : integer range 5 to 10 := 5;
  begin
    v_r := trig;
    report "AFTER_UNREACHABLE";
    outv <= v_r;
  end process;
end architecture;
"#,
        "tb",
        "outside of",
    );

    // 6. Port-map subtype narrowing: parent `integer` (-5) driving child `natural` port!
    assert_traps_both_engines(
        "port_map_int_to_natural",
        r#"
entity child is
  port (i_n : in natural);
end entity;
architecture rtl of child is begin end architecture;

entity tb is end entity;
architecture a of tb is
  signal s_int : integer := -5;
begin
  u0 : entity work.child port map (i_n => s_int);
end architecture;
"#,
        "tb",
        "outside of",
    );

    // 7. Signal initializer out of range
    assert_traps_both_engines(
        "sig_init_out_of_range",
        r#"
entity tb is end entity;
architecture a of tb is
  signal s_pos : positive := 0;
begin
end architecture;
"#,
        "tb",
        "outside of",
    );
}

#[test]
fn traps_dynamic_vector_length_and_index_bounds_across_vm_and_eval() {
    // 1. Dynamic whole-signal vector length mismatch (`to_unsigned(5, w_dyn)` -> 8-bit signal)
    assert_traps_both_engines(
        "sig_vec_length_mismatch",
        r#"
library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity tb is end entity;
architecture a of tb is
  signal w_dyn : integer := 12;
  signal u8    : unsigned(7 downto 0) := (others => '0');
begin
  process(w_dyn)
  begin
    u8 <= to_unsigned(5, w_dyn);
  end process;
end architecture;
"#,
        "tb",
        "does not match signal",
    );

    // 2. Dynamic constrained local variable vector length mismatch
    assert_traps_both_engines(
        "var_vec_length_mismatch",
        r#"
library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity tb is end entity;
architecture a of tb is
  signal w_dyn : integer := 6;
  signal u8    : unsigned(7 downto 0) := (others => '0');
begin
  process(w_dyn)
    variable v8 : unsigned(7 downto 0) := (others => '0');
  begin
    v8 := to_unsigned(3, w_dyn);
    u8 <= v8;
  end process;
end architecture;
"#,
        "tb",
        "does not match",
    );

    // 3. Signal slice length mismatch
    assert_traps_both_engines(
        "sig_slice_length_mismatch",
        r#"
library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity tb is end entity;
architecture a of tb is
  signal w_dyn : integer := 6;
  signal u8    : unsigned(7 downto 0) := (others => '0');
begin
  process(w_dyn)
  begin
    u8(3 downto 0) <= to_unsigned(3, w_dyn);
  end process;
end architecture;
"#,
        "tb",
        "does not match signal",
    );

    // 4. Signal slice out of bounds on non-zero-based range (`7 downto 4`)
    assert_traps_both_engines(
        "sig_slice_oob",
        r#"
library ieee; use ieee.std_logic_1164.all;
entity tb is end entity;
architecture a of tb is
  signal lo : integer := 2;
  signal v  : std_logic_vector(7 downto 4) := "0000";
begin
  process(lo)
  begin
    v(5 downto lo) <= "1010";
  end process;
end architecture;
"#,
        "tb",
        "outside of",
    );

    // 5. Indexed bit write out of bounds on `to` vector (`0 to 7`, writing index 8)
    assert_traps_both_engines(
        "sig_index_oob_to",
        r#"
library ieee; use ieee.std_logic_1164.all;
entity tb is end entity;
architecture a of tb is
  signal idx : integer := 8;
  signal v   : std_logic_vector(0 to 7) := (others => '0');
begin
  process(idx)
  begin
    v(idx) <= '1';
  end process;
end architecture;
"#,
        "tb",
        "outside of",
    );
}

#[test]
fn traps_int32_arithmetic_overflow_across_vm_and_eval() {
    // 1. Signed 32-bit addition overflow
    assert_traps_both_engines(
        "int32_add_overflow",
        r#"
entity tb is end entity;
architecture a of tb is
  signal a : integer := 2000000000;
  signal b : integer := 2000000000;
  signal r : integer := 0;
begin
  process(a, b) begin r <= a + b; end process;
end architecture;
"#,
        "tb",
        "result of 2000000000 + 2000000000 cannot be represented as INTEGER",
    );

    // 2. Signed 32-bit subtraction underflow
    assert_traps_both_engines(
        "int32_sub_underflow",
        r#"
entity tb is end entity;
architecture a of tb is
  signal a : integer := -2000000000;
  signal b : integer := 2000000000;
  signal r : integer := 0;
begin
  process(a, b) begin r <= a - b; end process;
end architecture;
"#,
        "tb",
        "result of -2000000000 - 2000000000 cannot be represented as INTEGER",
    );

    // 3. Signed 32-bit multiplication overflow
    assert_traps_both_engines(
        "int32_mul_overflow",
        r#"
entity tb is end entity;
architecture a of tb is
  signal a : integer := 100000;
  signal b : integer := 100000;
  signal r : integer := 0;
begin
  process(a, b) begin r <= a * b; end process;
end architecture;
"#,
        "tb",
        "result of 100000 * 100000 cannot be represented as INTEGER",
    );

    // 4. `2 ** 31` exponentiation overflow
    assert_traps_both_engines(
        "int32_pow_overflow",
        r#"
entity tb is end entity;
architecture a of tb is
  signal e : integer := 31;
  signal r : integer := 0;
begin
  process(e) begin r <= 2 ** e; end process;
end architecture;
"#,
        "tb",
        "result of 2 ** 31 cannot be represented as INTEGER",
    );

    // 5. Unary `-` on `i32::MIN` (-2147483648)
    assert_traps_both_engines(
        "int32_neg_min",
        r#"
entity tb is end entity;
architecture a of tb is
  signal a : integer := -2147483647 - 1;
  signal r : integer := 0;
begin
  process(a) begin r <= -a; end process;
end architecture;
"#,
        "tb",
        "integer overflow",
    );

    // 6. Unary `abs` on `i32::MIN` (-2147483648)
    assert_traps_both_engines(
        "int32_abs_min",
        r#"
entity tb is end entity;
architecture a of tb is
  signal a : integer := -2147483647 - 1;
  signal r : integer := 0;
begin
  process(a) begin r <= abs(a); end process;
end architecture;
"#,
        "tb",
        "integer overflow",
    );

    // 7. Division `i32::MIN / -1` overflow
    assert_traps_both_engines(
        "int32_div_min_neg1",
        r#"
entity tb is end entity;
architecture a of tb is
  signal a : integer := -2147483647 - 1;
  signal b : integer := -1;
  signal r : integer := 0;
begin
  process(a, b) begin r <= a / b; end process;
end architecture;
"#,
        "tb",
        "result of -2147483648 / -1 cannot be represented as INTEGER",
    );
}

#[test]
fn passes_legal_boundary_values_and_64bit_vector_wraparound() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_ok is end entity;
architecture a of tb_ok is
  signal s_pos_def : positive;
  signal s_nat     : natural := 0;
  signal s_int     : integer := 0;
  signal s_nib     : integer range 0 to 15 := 0;
  signal s_nz      : std_logic_vector(7 downto 4) := (others => '0');
  signal s_u64     : unsigned(63 downto 0) := (others => '0');
begin
  process
    variable v_pos : positive;
    variable v_min : integer;
    variable v_max : integer;
  begin
    assert s_pos_def = 1 report "default positive signal must be 1" severity error;
    assert v_pos = 1 report "default positive variable must be 1" severity error;

    v_max := 2147483647;
    v_min := -2147483647 - 1;
    assert abs(-2147483647) = 2147483647 severity error;
    assert 2 ** 30 = 1073741824 severity error;

    s_nat <= v_max;
    s_int <= v_min;
    s_nib <= 15;
    s_nz(7) <= '1';
    s_nz(4) <= '1';
    -- Modular 64-bit unsigned wraparound is legal in IEEE numeric_std!
    s_u64 <= s_u64 - 1;
    wait for 1 ns;

    assert s_nat = 2147483647 severity error;
    assert s_int = -2147483647 - 1 severity error;
    assert s_nib = 15 severity error;
    assert s_nz = "1001" severity error;
    assert s_u64 = x"FFFFFFFFFFFFFFFF" severity error;
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_ok");

    // Both VM (with VERIFY_VM=1!) and EvalCtx must pass cleanly with 0 errors.
    let mut sim = Simulator::new(&design);
    sim.quiet = true;
    sim.set_verify_vm(true);
    sim.run_until(50_000_000);
    assert_eq!(sim.state.errors, 0, "VM errors: {:?}", sim.state.output_lines);

    let mut sim_ev = Simulator::new_eval_only(&design);
    sim_ev.quiet = true;
    sim_ev.run_until(50_000_000);
    assert_eq!(
        sim_ev.state.errors, 0,
        "EvalCtx errors: {:?}",
        sim_ev.state.output_lines
    );
}

fn find_c_compiler() -> Option<&'static str> {
    ["gcc", "clang", "cc"].into_iter().find(|&cc| Command::new(cc).arg("--version").output().is_ok()).map(|v| v as _)
}

#[test]
fn aot_c99_matches_vm_and_eval_on_runtime_bounds_and_int32_overflow() {
    let Some(cc) = find_c_compiler() else {
        return;
    };

    let trap_cases: &[(&str, &str)] = &[
        (
            "aot_nat_underflow",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity dut is
  port (i_clk : in std_logic; i_in : in integer; o_nat : out natural);
end entity;
architecture rtl of dut is
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      o_nat <= i_in;
    end if;
  end process;
end architecture;
"#,
        ),
        (
            "aot_int32_overflow",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity dut is
  port (i_clk : in std_logic; i_in : in integer; o_out : out integer);
end entity;
architecture rtl of dut is
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      o_out <= i_in + i_in;
    end if;
  end process;
end architecture;
"#,
        ),
    ];

    let tmp_dir = std::env::temp_dir().join("forkline_m21_aot_bounds");
    std::fs::create_dir_all(&tmp_dir).unwrap();

    for &(name, src) in trap_cases {
        let design = elab(src, "dut");
        let plan = SimPlan::build(&design);
        let aot = emit_aot_c99(&design, &plan);
        assert_eq!(
            aot.lowered_procs, aot.total_procs,
            "[{name}] expected all procs lowered to AOT, skipped={:?}",
            aot.skipped_procs
        );

        let stimulus = if name == "aot_nat_underflow" {
            "(uint64_t)(int64_t)(-1)"
        } else {
            "(uint64_t)(int64_t)(2000000000)"
        };
        let harness = format!(
            "{}\n#include <stdio.h>\nint main(void) {{\n\
             ForklineAotState st;\n\
             forkline_aot_init(&st);\n\
             forkline_aot_set_sig(&st, FL_SIG_DUT_I_IN, {stimulus}, 0ULL);\n\
             forkline_aot_step_cycle(&st, FL_SIG_DUT_I_CLK);\n\
             printf(\"ERR=%u STOP=%d\\n\", st.errors, st.stopped ? 1 : 0);\n\
             return (st.errors > 0u && st.stopped) ? 0 : 1;\n\
             }}\n",
            aot.c_source
        );
        let c_path = tmp_dir.join(format!("{name}.c"));
        let exe_path = tmp_dir.join(format!(
            "{name}{}",
            if cfg!(windows) { ".exe" } else { "" }
        ));
        std::fs::write(&c_path, &harness).unwrap();
        let build = Command::new(cc)
            .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&c_path)
            .arg("-o")
            .arg(&exe_path)
            .output()
            .expect("invoke C compiler");
        assert!(
            build.status.success(),
            "[{name}] C99 compile failed under -Werror:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let run = Command::new(&exe_path).output().expect("run AOT binary");
        assert!(
            run.status.success(),
            "[{name}] expected AOT C99 to trap with errors>0 & stopped=1, got stdout={}",
            String::from_utf8_lossy(&run.stdout)
        );
    }
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn traps_enum_succ_pred_val_bounds_vm_div_zero_and_negative_ram_index_immediately() {
    // 1. `enum'succ` past `'high` must trap and never reach `AFTER_UNREACHABLE`
    assert_traps_both_engines(
        "enum_succ_past_high",
        r#"
entity tb is end entity;
architecture a of tb is
  type t_st is (IDLE, BUSY, DONE);
begin
  process
    variable s : t_st := DONE;
  begin
    s := t_st'succ(s);
    report "AFTER_UNREACHABLE";
    wait;
  end process;
end architecture;
"#,
        "tb",
        "out of range",
    );

    // 2. `enum'val` negative and past `'high`, plus `natural'val(-1)` and `natural'pred(0)`
    assert_traps_both_engines(
        "enum_val_oob",
        r#"
entity tb is end entity;
architecture a of tb is
  type t_st is (IDLE, BUSY, DONE);
begin
  process
    variable s : t_st;
  begin
    s := t_st'val(3);
    report "AFTER_UNREACHABLE";
    wait;
  end process;
end architecture;
"#,
        "tb",
        "out of range",
    );

    assert_traps_both_engines(
        "natural_pred_underflow",
        r#"
entity tb is end entity;
architecture a of tb is
begin
  process
    variable n : natural := 0;
  begin
    n := natural'pred(n);
    report "AFTER_UNREACHABLE";
    wait;
  end process;
end architecture;
"#,
        "tb",
        "out of range",
    );

    // 3. `natural` underflow on a VM-compiled process (verifying VM compilation + immediate abort!)
    let nat_vm_src = r#"
entity tb_nat_vm is end entity;
architecture a of tb_nat_vm is
  signal a_in  : natural := 0;
  signal b_in  : natural := 1;
  signal r_nat : natural := 5;
  signal r_tag : integer := 0;
begin
  process(a_in, b_in)
  begin
    r_nat <= a_in - b_in;
    r_tag <= 99;
    report "AFTER_UNREACHABLE";
  end process;
end architecture;
"#;
    let nat_design = elab(nat_vm_src, "tb_nat_vm");
    let nat_plan = SimPlan::build(&nat_design);
    assert!(
        nat_plan.bytecode.procs[0].is_some(),
        "expected tb_nat_vm process to compile to bytecode VM"
    );
    assert_traps_both_engines("vm_natural_underflow", nat_vm_src, "tb_nat_vm", "outside of");

    // 4. Division by zero on a VM-compiled process (verifying VM compilation + immediate abort!)
    let div0_vm_src = r#"
entity tb_div0_vm is end entity;
architecture a of tb_div0_vm is
  signal num   : integer := 100;
  signal den   : integer := 0;
  signal q_out : integer := 7;
begin
  process(num, den)
  begin
    q_out <= num / den;
    report "AFTER_UNREACHABLE";
  end process;
end architecture;
"#;
    let div0_design = elab(div0_vm_src, "tb_div0_vm");
    let div0_plan = SimPlan::build(&div0_design);
    assert!(
        div0_plan.bytecode.procs[0].is_some(),
        "expected tb_div0_vm process to compile to bytecode VM"
    );
    assert_traps_both_engines("vm_div_by_zero", div0_vm_src, "tb_div0_vm", "division or modulo by zero");

    // 5. Negative RAM signal read and write index (`ram(-1)`) must trap on BOTH VM and EvalCtx
    //    instead of clamping `.max(0)` to element 0!
    assert_traps_both_engines(
        "ram_negative_read_index",
        r#"
library ieee; use ieee.std_logic_1164.all;
entity tb is end entity;
architecture a of tb is
  type t_ram is array (0 to 3) of std_logic_vector(7 downto 0);
  signal ram : t_ram := (0 => x"AA", others => x"00");
  signal idx : integer := -1;
  signal rd  : std_logic_vector(7 downto 0) := x"00";
begin
  process(idx)
  begin
    rd <= ram(idx);
    report "AFTER_UNREACHABLE";
  end process;
end architecture;
"#,
        "tb",
        "outside of",
    );

    assert_traps_both_engines(
        "ram_negative_write_index",
        r#"
library ieee; use ieee.std_logic_1164.all;
entity tb is end entity;
architecture a of tb is
  type t_ram is array (0 to 3) of std_logic_vector(7 downto 0);
  signal ram : t_ram := (others => x"00");
  signal idx : integer := -2;
begin
  process(idx)
  begin
    ram(idx) <= x"FF";
    report "AFTER_UNREACHABLE";
  end process;
end architecture;
"#,
        "tb",
        "outside of",
    );
}

/// gna issue1913: INTEGER'VALUE of a non-literal string must be a runtime error (LRM 16.2).
#[test]
fn integer_value_attr_bad_literal_is_runtime_error() {
    let src = r#"
entity t1913 is end;
architecture a of t1913 is
begin
  process
    variable v : integer := 0;
  begin
    v := integer'value("cucuc");
    report "AFTER_UNREACHABLE";
    wait;
  end process;
end;
"#;
    let design = elab(src, "t1913");
    let mut sim = Simulator::new(&design);
    sim.run_until(100_000_000);
    assert!(sim.state.errors > 0, "expected 'value error: {:?}", sim.state.output_lines);
    assert!(
        sim.state.output_lines.iter().any(|l| l.contains("invalid integer value")),
        "{:?}",
        sim.state.output_lines
    );
}
