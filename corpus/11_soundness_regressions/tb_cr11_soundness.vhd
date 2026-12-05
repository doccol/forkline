-- Clean-room corpus 11 (M27): Soundness regression block covering:
--  1. `rising_edge` / `falling_edge` on `bit` clocks (sensitivity list & `wait until`)
--  2. Compile-time `mod` sign semantics & >4096-iteration const-eval loop vs runtime parity
--  3. Multi-block same-edge clocked formal DUT (`cr11_two_blk` with `G_BUG` generic)

library ieee;
use ieee.std_logic_1164.all;

entity cr11_two_blk is
  generic (
    G_BUG : boolean := false
  );
  port (
    i_clk : in  std_logic;
    i_a   : in  std_logic;
    o_r1  : out std_logic;
    o_r2  : out std_logic
  );
end entity cr11_two_blk;

architecture rtl of cr11_two_blk is
  signal r1 : std_logic := '0';
  signal r2 : std_logic := '0';
begin
  o_r1 <= r1;
  o_r2 <= r2;

  -- psl default clock is rising_edge(i_clk);
  -- psl a_r2_never : assert never (r2 = '1');

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r1 <= i_a;
    end if;
    if rising_edge(i_clk) then
      if G_BUG then
        r2 <= '1';
      else
        r2 <= '0';
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity tb_cr11_soundness is
end entity tb_cr11_soundness;

architecture sim of tb_cr11_soundness is
  function f_mod(a, b : integer) return integer is
  begin
    return a mod b;
  end function;

  function sumto(n : integer) return integer is
    variable s : integer := 0;
  begin
    for i in 1 to n loop
      s := s + 1;
    end loop;
    return s;
  end function;

  constant C_MOD_PN : integer := f_mod(7, -3);
  constant C_SUM    : integer := sumto(5000);

  signal b_clk   : bit := '0';
  signal s_clk   : std_logic := '0';
  signal s_a     : std_logic := '1';
  signal s_r1    : std_logic;
  signal s_r2    : std_logic;
  signal cnt_re  : integer := 0;
  signal cnt_ev  : integer := 0;
  signal cnt_w   : integer := 0;
begin
  u_dut : entity work.cr11_two_blk
    generic map (G_BUG => false)
    port map (
      i_clk => s_clk,
      i_a   => s_a,
      o_r1  => s_r1,
      o_r2  => s_r2
    );

  p_re : process(b_clk)
  begin
    if rising_edge(b_clk) then
      cnt_re <= cnt_re + 1;
    end if;
  end process;

  p_ev : process(b_clk)
  begin
    if b_clk'event and b_clk = '1' then
      cnt_ev <= cnt_ev + 1;
    end if;
  end process;

  p_wait : process
  begin
    for i in 1 to 4 loop
      wait until rising_edge(b_clk);
      cnt_w <= cnt_w + 1;
    end loop;
    wait;
  end process;

  p_stim : process
    variable a : integer := 7;
    variable b : integer := -3;
  begin
    assert C_MOD_PN = -2 report "const mod(7,-3) mismatch" severity error;
    assert C_MOD_PN = (a mod b) report "const vs runtime mod mismatch" severity error;
    assert C_SUM = 5000 report "const loop >4096 truncated" severity error;

    for i in 1 to 6 loop
      b_clk <= '0';
      s_clk <= '0';
      wait for 5 ns;
      b_clk <= '1';
      s_clk <= '1';
      wait for 5 ns;
    end loop;

    assert cnt_re = cnt_ev report "rising_edge on bit clock mismatch" severity error;
    assert cnt_re = 6 report "expected 6 rising edges on bit clock" severity error;
    assert cnt_w = 4 report "wait until rising_edge on bit clock mismatch" severity error;
    assert s_r1 = '1' and s_r2 = '0' report "cr11_two_blk output mismatch" severity error;
    report "PASS tb_cr11_soundness";
    wait;
  end process;
end architecture sim;
