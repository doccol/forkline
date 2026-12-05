-- Clean-room corpus 06: Round-robin 2-client arbiter with native `-- psl` assertions & cover.
-- Generic `G_BUG` enables an intentional mutual-exclusion bug for formal BMC falsification.

library ieee;
use ieee.std_logic_1164.all;

entity cr06_psl_arbiter is
  generic (
    G_BUG : boolean := false
  );
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_req : in  std_logic_vector(1 downto 0);
    o_gnt : out std_logic_vector(1 downto 0)
  );
end entity cr06_psl_arbiter;

architecture rtl of cr06_psl_arbiter is
  signal r_gnt  : std_logic_vector(1 downto 0) := "00";
  signal r_last : std_logic := '0';
begin
  o_gnt <= r_gnt;

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_gnt  <= "00";
        r_last <= '0';
      elsif G_BUG and i_req = "11" then
        r_gnt <= "11"; -- intentional mutual-exclusion violation when G_BUG = true
      elsif i_req = "11" then
        if r_last = '0' then
          r_gnt  <= "10";
          r_last <= '1';
        else
          r_gnt  <= "01";
          r_last <= '0';
        end if;
      elsif i_req(0) = '1' then
        r_gnt  <= "01";
        r_last <= '0';
      elsif i_req(1) = '1' then
        r_gnt  <= "10";
        r_last <= '1';
      else
        r_gnt <= "00";
      end if;
    end if;
  end process;

  -- psl default clock is rising_edge(i_clk);
  -- psl a_mutex   : assert never (r_gnt = "11");
  -- psl a_gnt_ok  : assert always (i_rst = '1') -> next (r_gnt = "00");
  -- psl c_both    : cover { i_req = "11" };
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity tb_cr06_psl_arbiter is
end entity tb_cr06_psl_arbiter;

architecture sim of tb_cr06_psl_arbiter is
  signal clk  : std_logic := '0';
  signal rst  : std_logic := '1';
  signal req  : std_logic_vector(1 downto 0) := "00";
  signal gnt  : std_logic_vector(1 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  u_dut : entity work.cr06_psl_arbiter
    generic map (G_BUG => false)
    port map (i_clk => clk, i_rst => rst, i_req => req, o_gnt => gnt);

  process
  begin
    wait until rising_edge(clk);
    rst <= '0';
    req <= "11";
    wait until rising_edge(clk);
    wait until rising_edge(clk);
    assert gnt = "10" report "expected client 1 grant first" severity error;
    wait until rising_edge(clk);
    assert gnt = "01" report "expected round-robin client 0 grant next" severity error;
    req <= "00";
    wait until rising_edge(clk);
    report "PASS tb_cr06_psl_arbiter";
    done <= true;
    wait;
  end process;
end architecture sim;
