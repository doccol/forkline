-- Clean-room corpus 05: Parity-protected pipeline for deterministic fault campaigns,
-- lockstep diff, and causal backward slicing.

library ieee;
use ieee.std_logic_1164.all;

entity cr05_parity_pipe is
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_data  : in  std_logic_vector(7 downto 0);
    o_data  : out std_logic_vector(7 downto 0);
    o_fault : out std_logic
  );
end entity cr05_parity_pipe;

architecture rtl of cr05_parity_pipe is
  signal r_stage1 : std_logic_vector(7 downto 0) := (others => '0');
  signal r_par1   : std_logic := '0';
  signal r_stage2 : std_logic_vector(7 downto 0) := (others => '0');
  signal r_fault  : std_logic := '0';

  function xor_reduce(v : std_logic_vector) return std_logic is
    variable acc : std_logic := '0';
  begin
    for i in v'range loop
      acc := acc xor v(i);
    end loop;
    return acc;
  end function;
begin
  o_data  <= r_stage2;
  o_fault <= r_fault;

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_stage1 <= (others => '0');
        r_par1   <= '0';
        r_stage2 <= (others => '0');
        r_fault  <= '0';
      else
        r_stage1 <= i_data;
        r_par1   <= xor_reduce(i_data);
        r_stage2 <= r_stage1;
        if xor_reduce(r_stage1) /= r_par1 then
          r_fault <= '1';
        else
          r_fault <= '0';
        end if;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_cr05_parity_pipe_fi is
end entity tb_cr05_parity_pipe_fi;

architecture sim of tb_cr05_parity_pipe_fi is
  signal clk   : std_logic := '0';
  signal rst   : std_logic := '1';
  signal din   : std_logic_vector(7 downto 0) := x"3C";
  signal dout  : std_logic_vector(7 downto 0);
  signal fault : std_logic;
  signal done  : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  u_dut : entity work.cr05_parity_pipe
    port map (i_clk => clk, i_rst => rst, i_data => din, o_data => dout, o_fault => fault);

  process
  begin
    wait until rising_edge(clk);
    rst <= '0';
    for i in 1 to 8 loop
      din <= std_logic_vector(to_unsigned(16#30# + i, 8));
      wait until rising_edge(clk);
      if fault = '1' then
        report "FAULT_DETECTED";
      end if;
    end loop;
    assert fault = '0' report "Unexpected parity fault in golden run" severity error;
    assert dout = std_logic_vector(to_unsigned(16#36#, 8)) report "OUT_MISMATCH" severity error;
    report "PASS tb_cr05_parity_pipe_fi";
    done <= true;
    wait;
  end process;
end architecture sim;
