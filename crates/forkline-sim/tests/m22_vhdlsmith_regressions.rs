//! Clean-room M22 regression tests covering every bug class surfaced by the
//! 4-way differential oracle (`Forkline` vs `Questa 2025.2` vs `NVC` vs `GHDL`)
//! and `VHDLSmith v2` VCD-level trace diffing.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::{Simulator, VcdWriter};

fn elab(src: &str, top: &str) -> forkline_elab::ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file("m22_test.vhd", src.to_owned());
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
        "strict sema errors: {:?}",
        ws.diags.items()
    );
    elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elaborate")
}

fn run_sim_lines(src: &str, top: &str, stop_ns: u64) -> (i32, Vec<String>) {
    let design = elab(src, top);
    let mut sim = Simulator::new(&design);
    sim.set_verify_vm(true);
    sim.run_until(stop_ns * 1_000_000);
    (sim.state.exit_code, sim.state.output_lines.clone())
}

#[test]
fn m22_vcd_emits_t0_dumpvars_even_without_t0_changes() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity tb_vcd0 is end entity;
architecture sim of tb_vcd0 is
  signal a : unsigned(7 downto 0) := x"0A";
  signal b : std_logic := '1';
begin
  process begin
    wait for 10 ns;
    a <= x"1F";
    wait for 10 ns;
    wait;
  end process;
end architecture;
"#;
    let design = elab(src, "tb_vcd0");
    let vcd_path = std::env::temp_dir().join(format!(
        "forkline_m22_vcd0_{}.vcd",
        std::process::id()
    ));
    let mut sim = Simulator::new(&design);
    let writer = VcdWriter::create(&vcd_path, &design, 0).expect("vcd create");
    sim.attach_vcd(writer);
    sim.run_until(30_000_000);
    sim.finish_vcd();
    let vcd = std::fs::read_to_string(&vcd_path).expect("read vcd");
    let _ = std::fs::remove_file(&vcd_path);
    assert!(vcd.contains("#0\n$dumpvars\n"), "VCD must emit #0 $dumpvars:\n{vcd}");
    assert!(vcd.contains("b00001010 "), "VCD must dump initial a=0x0A at #0:\n{vcd}");
    assert!(vcd.contains("#10000\n"), "VCD must emit transition at 10ns (#10000):\n{vcd}");
    assert!(vcd.contains("b00011111 "), "VCD must dump updated a=0x1F at 10ns:\n{vcd}");
}

#[test]
fn m22_wide_vectors_gt64_exact_arithmetic_and_compare() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity tb_wide_reg is end entity;
architecture sim of tb_wide_reg is
begin
  process
    variable u64_hi : unsigned(63 downto 0) := x"8000000000000001";
    variable u64_lo : unsigned(63 downto 0) := x"7FFFFFFFFFFFFFFF";
    variable u128_a : unsigned(127 downto 0) := x"0000000000000001FFFFFFFFFFFFFFFF";
    variable u128_b : unsigned(127 downto 0) := x"00000000000000000000000000000002";
    variable u128_s : unsigned(127 downto 0);
    variable u128_p : unsigned(127 downto 0);
    variable s96_a  : signed(95 downto 0) := x"FFFFFFFFFFFFFFFFFFFFFFFD"; -- -3
    variable s96_b  : signed(95 downto 0) := x"000000000000000000000005"; -- +5
    variable s192_p : signed(191 downto 0);
    variable u128_x : unsigned(127 downto 0) := (127 => 'X', others => '0');
  begin
    -- 64-bit unsigned MSB=1 comparison (must NOT treat as signed i64!)
    assert u64_hi > u64_lo report "64-bit unsigned compare failed" severity failure;
    assert not (u64_hi < u64_lo) report "64-bit unsigned lt failed" severity failure;

    -- 128-bit carry across bit 63 -> bit 64
    u128_s := u128_a + u128_b;
    assert u128_s = x"00000000000000020000000000000001"
      report "128-bit add carry failed: " & to_hstring(u128_s) severity failure;
    assert u128_s > u128_a report "128-bit compare failed" severity failure;

    -- 64x64 -> 128-bit exact multiplication
    u128_p := u64_hi * u64_lo;
    -- (2^63 + 1) * (2^63 - 1) = 2^126 - 1 = 0x3FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF
    assert u128_p = x"3FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      report "64x64->128 mul failed: " & to_hstring(u128_p) severity failure;

    -- Signed 96x96 -> 192-bit multiplication (-3 * +5 = -15)
    assert s96_a < s96_b report "96-bit signed compare failed" severity failure;
    s192_p := s96_a * s96_b;
    assert s192_p(7 downto 0) = x"F1" and s192_p(191 downto 184) = x"FF"
      report "96x96->192 signed mul failed" severity failure;

    -- Metalogical propagation on wide add & compare
    assert not (u128_x < u128_a) report "metalogical compare must be false" severity failure;
    u128_s := u128_x + u128_b;
    assert u128_s(0) = 'X' and u128_s(127) = 'X'
      report "metalogical wide add must yield all X" severity failure;

    report "WIDE_OK";
    wait;
  end process;
end architecture;
"#;
    let (code, lines) = run_sim_lines(src, "tb_wide_reg", 10);
    assert_eq!(code, 0, "lines: {lines:?}");
    assert!(lines.iter().any(|l| l.contains("WIDE_OK")));
}

#[test]
fn m22_logic9_const_array_multidriver_and_to01() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity tb_l9_reg is end entity;
architecture sim of tb_l9_reg is
  type t_tab is array (0 to 1) of std_logic_vector(7 downto 0);
  constant C_A : t_tab := ("UX01ZWLH", "10HLZ01-");
  constant C_B : t_tab := ("Z0Z1LHW0", "Z0101LH0");
  signal idx : integer range 0 to 1 := 0;
  signal bus_r : std_logic_vector(7 downto 0);
  signal b0    : std_logic;
  signal v_and : std_logic_vector(7 downto 0);
  signal v_t01 : std_logic_vector(7 downto 0);
  signal v_c01 : std_logic_vector(3 downto 0);
begin
  p1 : process(idx) begin
    bus_r <= C_A(idx);
    b0 <= C_A(idx)(0); -- rightmost bit (bit 0 of 7 downto 0)!
  end process;
  p2 : process(idx) begin
    bus_r <= C_B(idx);
    b0 <= 'Z';
  end process;
  v_and <= bus_r and C_A(idx);
  v_t01 <= to_01(bus_r, '1');
  v_c01 <= to_01(std_logic_vector'("01LH"), '0');

  process begin
    wait for 5 ns;
    -- C_A(0) = "UX01ZWLH", C_B(0) = "Z0Z1LHW0"
    -- Resolved: U+Z=U, X+0=X, 0+Z=0, 1+1=1, Z+L=L, W+H=W, L+W=W, H+0=0 -> "UX01LWW0"
    assert bus_r = "UX01LWW0" report "bus_r(0)=" & to_string(bus_r) severity failure;
    assert b0 = 'H' report "b0(0)=" & std_logic'image(b0) severity failure;
    -- Contains metalogical -> entire vector becomes (others => '1')!
    assert v_t01 = "11111111" report "v_t01=" & to_string(v_t01) severity failure;
    -- Pure 0/1/L/H -> converts L->0, H->1
    assert v_c01 = "0101" report "v_c01=" & to_string(v_c01) severity failure;
    -- Bitwise and with const array element
    assert v_and(5) = '0' and v_and(4) = '1' report "v_and=" & to_string(v_and) severity failure;

    idx <= 1;
    wait for 5 ns;
    -- IEEE 1164 resolution_table('-', 'Z') = 'X'
    assert b0 = 'X' report "b0(1)=" & std_logic'image(b0) severity failure;
    report "LOGIC9_OK";
    wait;
  end process;
end architecture;
"#;
    let (code, lines) = run_sim_lines(src, "tb_l9_reg", 20);
    assert_eq!(code, 0, "lines: {lines:?}");
    assert!(lines.iter().any(|l| l.contains("LOGIC9_OK")));
}

#[test]
fn m22_hier_array_of_records_2d_and_nonzero_subtype() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
package pkg_m22_h is
  subtype t_nz is unsigned(15 downto 4);
  type t_pkt is record
    valid : std_logic;
    data  : t_nz;
  end record;
  type t_pkt_arr is array (0 to 1) of t_pkt;
  type t_mat2d is array (0 to 1, 0 to 1) of unsigned(7 downto 0);
end package;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.pkg_m22_h.all;
entity m22_child is
  generic (G_ID : integer := 0);
  port (clk : in std_logic; i_p : in t_pkt; o_p : out t_pkt);
end entity;
architecture rtl of m22_child is
  signal r_d : t_nz := to_unsigned(G_ID + 1, t_nz'length);
  signal r_v : std_logic := '0';
begin
  o_p.valid <= r_v;
  o_p.data  <= r_d;
  process(clk)
    variable v_tmp : t_nz;
  begin
    if rising_edge(clk) then
      r_v <= i_p.valid;
      if i_p.valid = '1' then
        v_tmp := r_d + i_p.data;
        assert v_tmp'left = 15 and v_tmp'right = 4 and v_tmp'length = 12
          report "subtype bounds not preserved on var" severity failure;
        r_d <= v_tmp;
      end if;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.pkg_m22_h.all;
entity tb_hier_reg is end entity;
architecture sim of tb_hier_reg is
  signal clk : std_logic := '0';
  signal inp : t_pkt_arr := (others => (valid => '0', data => (others => '0')));
  signal outp : t_pkt_arr;
begin
  gen : for g in 0 to 1 generate
    u : entity work.m22_child generic map (G_ID => g)
      port map (clk => clk, i_p => inp(g), o_p => outp(g));
  end generate;

  process
    variable m : t_mat2d := (others => (others => x"02"));
  begin
    assert t_nz'length = 12 and t_nz'left = 15 and t_nz'right = 4 and not t_nz'ascending
      report "subtype attributes wrong" severity failure;
    inp(0).valid <= '1';
    inp(0).data  <= to_unsigned(10, t_nz'length);
    inp(1).valid <= '1';
    inp(1).data  <= to_unsigned(20, t_nz'length);
    wait for 5 ns; clk <= '1'; wait for 5 ns; clk <= '0';
    -- Lane 0: 1 + 10 = 11; Lane 1: 2 + 20 = 22
    assert outp(0).valid = '1' and to_integer(outp(0).data) = 11
      report "lane 0 mismatch" severity failure;
    assert outp(1).valid = '1' and to_integer(outp(1).data) = 22
      report "lane 1 mismatch" severity failure;
    m(0, 1) := m(0, 1) + resize(outp(0).data, 8);
    assert to_integer(m(0, 1)) = 13 and to_integer(m(1, 0)) = 2
      report "2D array mismatch" severity failure;
    report "HIER_OK";
    wait;
  end process;
end architecture;
"#;
    let (code, lines) = run_sim_lines(src, "tb_hier_reg", 30);
    assert_eq!(code, 0, "lines: {lines:?}");
    assert!(lines.iter().any(|l| l.contains("HIER_OK")));
}
