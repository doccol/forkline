-- Clean-room corpus 07: Guarded FSM with a reachable deep state (ST_UNLOCKED)
-- and a provably unreachable dead state (ST_DEAD) for `forkline formal` & `forkline close` + Z3.

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cr07_formal_lock is
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_key   : in  unsigned(3 downto 0);
    o_open  : out std_logic
  );
end entity cr07_formal_lock;

architecture rtl of cr07_formal_lock is
  type t_lock_state is (ST_LOCKED, ST_STEP1, ST_STEP2, ST_UNLOCKED, ST_DEAD);
  signal r_state : t_lock_state := ST_LOCKED;
begin
  o_open <= '1' when r_state = ST_UNLOCKED else '0';

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_state <= ST_LOCKED;
      else
        case r_state is
          when ST_LOCKED =>
            if i_key = x"A" then
              r_state <= ST_STEP1;
            end if;
          when ST_STEP1 =>
            if i_key = x"5" then
              r_state <= ST_STEP2;
            elsif i_key /= x"A" then
              r_state <= ST_LOCKED;
            end if;
          when ST_STEP2 =>
            if i_key = x"C" then
              r_state <= ST_UNLOCKED;
            else
              r_state <= ST_LOCKED;
            end if;
          when ST_UNLOCKED =>
            r_state <= ST_UNLOCKED;
          when ST_DEAD =>
            -- No transition ever enters ST_DEAD -> provably UNSAT!
            r_state <= ST_LOCKED;
        end case;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_cr07_formal_cov_hole is
end entity tb_cr07_formal_cov_hole;

architecture sim of tb_cr07_formal_cov_hole is
  signal clk  : std_logic := '0';
  signal rst  : std_logic := '1';
  signal key  : unsigned(3 downto 0) := (others => '0');
  signal open_o : std_logic;
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  u_dut : entity work.cr07_formal_lock
    port map (i_clk => clk, i_rst => rst, i_key => key, o_open => open_o);

  process
  begin
    -- Deliberately only exercises ST_LOCKED -> ST_STEP1 so ST_UNLOCKED & ST_DEAD remain coverage holes!
    wait until rising_edge(clk);
    rst <= '0';
    key <= x"A";
    wait until rising_edge(clk);
    key <= x"0";
    wait until rising_edge(clk);
    assert open_o = '0' report "lock should remain closed on partial key" severity error;
    report "PASS tb_cr07_formal_cov_hole";
    done <= true;
    wait;
  end process;
end architecture sim;
