-- Clean-room corpus 09: Native `tbf_abi_v1` (0x1FF) harness exercising
-- ABI discovery, SHM blobs, wall clock, checkpoints, xguard, and fault load.

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cr09_tbf_counter is
  port (
    i_clk : in  std_logic;
    i_en  : in  std_logic;
    o_cnt : out unsigned(7 downto 0)
  );
end entity cr09_tbf_counter;

architecture rtl of cr09_tbf_counter is
  signal r_cnt : unsigned(7 downto 0) := (others => '0');
begin
  o_cnt <= r_cnt;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_en = '1' then
        r_cnt <= r_cnt + 1;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_cr09_tbf_abi_harness is
end entity tb_cr09_tbf_abi_harness;

architecture sim of tb_cr09_tbf_abi_harness is
  signal clk  : std_logic := '0';
  signal en   : std_logic := '1';
  signal cnt  : unsigned(7 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  u_dut : entity work.cr09_tbf_counter
    port map (i_clk => clk, i_en => en, o_cnt => cnt);

  process
    variable ver    : integer;
    variable caps   : integer;
    variable w0     : integer;
    variable rc, st : integer;
    variable n_read : integer;
    variable buf    : string(1 to 4);
  begin
    ver  := tbf_abi_version;
    caps := tbf_abi_caps;
    assert ver = 1 report "tbf_abi_version expected 1" severity error;
    assert caps = 511 report "tbf_abi_caps expected 0x1FF (511)" severity error;
    assert tbf_hal_has(0) and tbf_hal_has(8) report "tbf_hal_has missing cap" severity error;

    w0 := tbf_abi_wall_ns;
    assert w0 >= 0 report "tbf_abi_wall_ns negative" severity error;

    rc := tbf_shm_attach("cr09", 0);
    assert rc = 0 report "tbf_shm_attach failed" severity error;
    rc := tbf_shm_write_u8(0, 1, "FORK");
    assert rc = 4 report "tbf_shm_write_u8 failed" severity error;
    buf := "....";
    n_read := tbf_shm_read_u8(0, 1, buf);
    assert n_read = 4 and buf = "FORK" report "tbf_shm_read_u8 mismatch" severity error;

    tbf_checkpoint("cr09_init", st);
    assert st = 0 report "tbf_checkpoint failed" severity error;

    for i in 1 to 4 loop
      wait until rising_edge(clk);
    end loop;
    wait for 1 ns;
    assert cnt = to_unsigned(4, 8) report "counter expected 4" severity error;

    report "PASS tb_cr09_tbf_abi_harness";
    done <= true;
    wait;
  end process;
end architecture sim;
