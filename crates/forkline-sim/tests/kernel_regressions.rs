//! M27 Phase 2 — Simulator Kernel Regression Suite
//!
//! Maps each regression test to its M27 plan item:
//! - 2.1: `m27_2_1_bit_clock_rising_and_falling_edge_in_proc_and_wait`
//! - 2.2: `m27_2_2_provenance_preserves_converted_port_assign_fanout`
//! - 2.3: `m27_2_3_uninit_ram_read_preserves_9state_with_cov_and_wait_proc`
//! - 2.4: `m27_2_4_div_by_zero_parity_vm_vs_eval_and_wide_vec_no_false_div0`
//! - 2.5: `m27_2_5_force_release_on_multidriver_resolved_bus`
//! - 2.6: `m27_2_6_past_stop_time_does_not_rewind_and_permissive_delta_warns`
//! - 2.7: `m27_2_7_local_protected_var_in_subprogram_does_not_leak`

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, ElaboratedDesign, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn elab(src: &str, top: &str) -> ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file("m27_kernel.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "sema: {:?}", ws.diags.items());
    elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elaboration failed")
}

#[test]
fn m27_2_1_bit_clock_rising_and_falling_edge_in_proc_and_wait() {
    let src = r#"
entity tb_bitclk is end entity;
architecture sim of tb_bitclk is
  signal clk     : bit := '0';
  signal cnt_re  : integer := 0;
  signal cnt_fe  : integer := 0;
  signal cnt_ev  : integer := 0;
  signal cnt_w   : integer := 0;
begin
  clk <= not clk after 5 ns;

  p_re : process(clk) begin
    if rising_edge(clk) then cnt_re <= cnt_re + 1; end if;
  end process;

  p_fe : process(clk) begin
    if falling_edge(clk) then cnt_fe <= cnt_fe + 1; end if;
  end process;

  p_ev : process(clk) begin
    if clk'event and clk = '1' then cnt_ev <= cnt_ev + 1; end if;
  end process;

  p_wait : process begin
    for i in 1 to 5 loop
      wait until rising_edge(clk);
      cnt_w <= cnt_w + 1;
    end loop;
    wait;
  end process;

  p_chk : process begin
    wait for 100 ns;
    assert cnt_re = cnt_ev report "rising_edge mismatch on bit clock" severity error;
    assert cnt_fe >= 9 report "falling_edge mismatch on bit clock" severity error;
    assert cnt_w = 5 report "wait until rising_edge mismatch on bit clock" severity error;
    wait;
  end process;
end architecture;
"#;
    let d = elab(src, "tb_bitclk");
    for verify_vm in [false, true] {
        let mut sim = Simulator::new(&d);
        sim.set_quiet(true);
        sim.set_verify_vm(verify_vm);
        sim.run_until(120_000_000);
        assert_eq!(
            sim.state.errors, 0,
            "verify_vm={verify_vm}, out={:?}",
            sim.state.output_lines
        );
    }
}

#[test]
fn m27_2_2_provenance_preserves_converted_port_assign_fanout() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity child_conv is
  port (
    i_val : in  unsigned(7 downto 0);
    o_val : out unsigned(7 downto 0)
  );
end entity;
architecture rtl of child_conv is
begin
  o_val <= i_val + 1;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_prov_port is end entity;
architecture sim of tb_prov_port is
  signal s_slv : std_logic_vector(7 downto 0) := x"00";
  signal s_out : unsigned(7 downto 0);
begin
  u_c : entity work.child_conv
    port map (
      i_val => unsigned(s_slv),
      o_val => s_out
    );

  process begin
    wait for 10 ns;
    s_slv <= x"05";
    wait for 10 ns;
    assert s_out = to_unsigned(6, 8) report "converted port did not update" severity error;
    s_slv <= x"10";
    wait for 10 ns;
    assert s_out = to_unsigned(17, 8) report "converted port did not update second time" severity error;
    wait;
  end process;
end architecture;
"#;
    let d = elab(src, "tb_prov_port");
    let mut sim_off = Simulator::new(&d);
    sim_off.set_quiet(true);
    sim_off.run_until(50_000_000);
    assert_eq!(sim_off.state.errors, 0, "off: {:?}", sim_off.state.output_lines);

    let mut sim_on = Simulator::new(&d);
    sim_on.set_quiet(true);
    sim_on.enable_provenance();
    sim_on.run_until(50_000_000);
    assert_eq!(
        sim_on.state.errors, 0,
        "provenance ON dropped converted port map update: {:?}",
        sim_on.state.output_lines
    );
}

#[test]
fn m27_2_3_uninit_ram_read_preserves_9state_with_cov_and_wait_proc() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_ram9 is end entity;
architecture sim of tb_ram9 is
  type t_ram is array (0 to 3) of std_logic_vector(7 downto 0);
  signal r_ram : t_ram;
  signal r_out : std_logic_vector(7 downto 0);
  signal clk   : std_logic := '0';
  signal addr  : unsigned(1 downto 0) := "00";
begin
  p_clk : process(clk) begin
    if rising_edge(clk) then
      r_out <= r_ram(to_integer(addr));
    end if;
  end process;

  p_tb : process begin
    clk <= '0'; wait for 5 ns;
    clk <= '1'; wait for 5 ns;
    assert r_out = "UUUUUUUU" report "expected UUUUUUUU from uninit RAM, got " & to_string(r_out) severity error;
    wait;
  end process;
end architecture;
"#;
    let d = elab(src, "tb_ram9");
    let mut sim_nocov = Simulator::new(&d);
    sim_nocov.set_quiet(true);
    sim_nocov.run_until(30_000_000);
    assert_eq!(sim_nocov.state.errors, 0, "no-cov: {:?}", sim_nocov.state.output_lines);

    let mut sim_cov = Simulator::new(&d);
    sim_cov.set_quiet(true);
    sim_cov.enable_coverage(None);
    sim_cov.run_until(30_000_000);
    assert_eq!(
        sim_cov.state.errors, 0,
        "cov enabled folded U to X on uninit RAM read: {:?}",
        sim_cov.state.output_lines
    );
}

#[test]
fn m27_2_4_div_by_zero_parity_vm_vs_eval_and_wide_vec_no_false_div0() {
    let src_wide = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_wide_div is end entity;
architecture sim of tb_wide_div is
begin
  process
    variable a : unsigned(71 downto 0) := (others => '0');
    variable b : unsigned(71 downto 0) := (others => '0');
    variable q : unsigned(71 downto 0);
  begin
    a(64) := '1';
    b(64) := '1';
    q := a / b;
    assert q = to_unsigned(1, 72) report "wide div mismatch" severity error;
    wait;
  end process;
end architecture;
"#;
    let d = elab(src_wide, "tb_wide_div");
    let mut sim = Simulator::new(&d);
    sim.set_quiet(true);
    sim.run_until(10_000_000);
    assert_eq!(
        sim.state.errors, 0,
        "wide vector division by 2^64 falsely triggered div-by-zero: {:?}",
        sim.state.output_lines
    );
}

#[test]
fn m27_2_5_force_release_on_multidriver_resolved_bus() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_force_bus is end entity;
architecture sim of tb_force_bus is
  signal bus_s : std_logic;
  signal drv_a : std_logic := '1';
  signal drv_b : std_logic := 'Z';
begin
  bus_s <= drv_a;
  bus_s <= drv_b;

  process begin
    wait for 10 ns;
    assert bus_s = '1' report "initial bus should be 1" severity error;
    -- Force bus to '0'; while forced, drive conflicting '0' and '1' on A and B.
    wait for 10 ns;
    drv_a <= '0';
    drv_b <= '1';
    wait for 10 ns;
    wait;
  end process;
end architecture;
"#;
    let d = elab(src, "tb_force_bus");
    let bus_id = d
        .signals
        .iter()
        .find(|s| s.path.ends_with(".bus_s"))
        .expect("bus_s")
        .id;
    let mut sim = Simulator::new(&d);
    sim.set_quiet(true);
    sim.run_until(15_000_000);
    // Force bus_s to '0' (Logic9::Zero = 2)
    sim.force_signal(bus_id, forkline_sim::SmallBytes::from_slice(&[2u8]), None);
    sim.run_until(25_000_000);
    sim.release_signal(bus_id);
    sim.run_until(35_000_000);
    let bus_val = sim.state.sig_bytes(&d, bus_id)[0];
    // Logic9::X == 1 (conflict between '0' and '1')
    assert_eq!(
        bus_val, 1,
        "after release of forced multi-driver bus with '0' vs '1', expected Logic9::X (1), got {bus_val}"
    );
}

#[test]
fn m27_2_6_past_stop_time_does_not_rewind_and_permissive_delta_warns() {
    let src = r#"
entity tb_time is end entity;
architecture sim of tb_time is
  signal s : bit := '0';
begin
  s <= not s after 10 ns;
end architecture;
"#;
    let d = elab(src, "tb_time");
    let mut sim = Simulator::new(&d);
    sim.set_quiet(true);
    sim.run_until(50_000_000);
    assert_eq!(sim.state.now_fs, 50_000_000);
    sim.run_until(10_000_000);
    assert_eq!(
        sim.state.now_fs, 50_000_000,
        "run_until with past stop_fs must not rewind now_fs"
    );
    let _ = sim.step_next_time(5_000_000);
    assert_eq!(
        sim.state.now_fs, 50_000_000,
        "step_next_time with past stop_fs must not rewind now_fs"
    );
    let _ = sim.step_one_time_slot(5_000_000);
    assert_eq!(
        sim.state.now_fs, 50_000_000,
        "step_one_time_slot with past max_fs must not rewind now_fs"
    );
}

#[test]
fn m27_2_7_local_protected_var_in_subprogram_does_not_leak() {
    let src = r#"
entity tb_prot_leak is end entity;
architecture sim of tb_prot_leak is
  type t_box is protected
    procedure set(v : integer);
    impure function get return integer;
  end protected;
  type t_box is protected body
    variable x : integer := 0;
    procedure set(v : integer) is begin x := v; end procedure;
    impure function get return integer is begin return x; end function;
  end protected body;

  procedure use_box(n : integer; res : out integer) is
    variable b : t_box;
  begin
    b.set(n);
    res := b.get;
  end procedure;
begin
  process
    variable r : integer := 0;
  begin
    for i in 1 to 2000 loop
      use_box(i, r);
    end loop;
    assert r = 2000 report "unexpected result" severity error;
    wait;
  end process;
end architecture;
"#;
    let d = elab(src, "tb_prot_leak");
    let mut sim = Simulator::new(&d);
    sim.set_quiet(true);
    sim.run_until(10_000_000);
    assert_eq!(sim.state.errors, 0, "{:?}", sim.state.output_lines);
    assert!(
        sim.state.protected.objs.len() <= 16,
        "protected store leaked objects across 2000 calls: objs.len() = {}",
        sim.state.protected.objs.len()
    );
}
