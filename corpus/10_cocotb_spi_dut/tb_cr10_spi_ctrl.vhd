-- Clean-room corpus 10: SPI controller DUT for dual-interface verification
-- (tested both via standalone VHDL TB and via Python VPI / cocotb bridge).

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cr10_spi_ctrl is
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_start : in  std_logic;
    i_tx    : in  std_logic_vector(7 downto 0);
    i_miso  : in  std_logic;
    o_sclk  : out std_logic;
    o_mosi  : out std_logic;
    o_cs_n  : out std_logic;
    o_done  : out std_logic;
    o_rx    : out std_logic_vector(7 downto 0)
  );
end entity cr10_spi_ctrl;

architecture rtl of cr10_spi_ctrl is
  type t_st is (S_IDLE, S_LOW, S_HIGH, S_DONE);
  signal r_st    : t_st := S_IDLE;
  signal r_bit   : unsigned(2 downto 0) := (others => '0');
  signal r_tx    : std_logic_vector(7 downto 0) := (others => '0');
  signal r_rx    : std_logic_vector(7 downto 0) := (others => '0');
  signal r_sclk  : std_logic := '0';
  signal r_cs_n  : std_logic := '1';
  signal r_done  : std_logic := '0';
begin
  o_sclk <= r_sclk;
  o_mosi <= r_tx(7);
  o_cs_n <= r_cs_n;
  o_done <= r_done;
  o_rx   <= r_rx;

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_st   <= S_IDLE;
        r_bit  <= (others => '0');
        r_tx   <= (others => '0');
        r_rx   <= (others => '0');
        r_sclk <= '0';
        r_cs_n <= '1';
        r_done <= '0';
      else
        r_done <= '0';
        case r_st is
          when S_IDLE =>
            r_sclk <= '0';
            r_cs_n <= '1';
            if i_start = '1' then
              r_tx   <= i_tx;
              r_rx   <= (others => '0');
              r_bit  <= (others => '0');
              r_cs_n <= '0';
              r_st   <= S_LOW;
            end if;
          when S_LOW =>
            r_sclk <= '1';
            r_rx   <= r_rx(6 downto 0) & i_miso;
            r_st   <= S_HIGH;
          when S_HIGH =>
            r_sclk <= '0';
            if r_bit = 7 then
              r_cs_n <= '1';
              r_done <= '1';
              r_st   <= S_DONE;
            else
              r_tx  <= r_tx(6 downto 0) & '0';
              r_bit <= r_bit + 1;
              r_st  <= S_LOW;
            end if;
          when S_DONE =>
            r_st <= S_IDLE;
        end case;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity tb_cr10_spi_ctrl is
end entity tb_cr10_spi_ctrl;

architecture sim of tb_cr10_spi_ctrl is
  signal clk   : std_logic := '0';
  signal rst   : std_logic := '1';
  signal start : std_logic := '0';
  signal tx    : std_logic_vector(7 downto 0) := x"C3";
  signal sclk  : std_logic;
  signal mosi  : std_logic;
  signal cs_n  : std_logic;
  signal done_o: std_logic;
  signal rx    : std_logic_vector(7 downto 0);
  signal fin   : boolean := false;
begin
  clk <= not clk after 5 ns when not fin else '0';

  -- Loopback MOSI -> MISO
  u_dut : entity work.cr10_spi_ctrl
    port map (
      i_clk => clk, i_rst => rst, i_start => start, i_tx => tx,
      i_miso => mosi, o_sclk => sclk, o_mosi => mosi,
      o_cs_n => cs_n, o_done => done_o, o_rx => rx
    );

  process
    variable saw_done : boolean := false;
  begin
    wait until rising_edge(clk);
    rst <= '0';
    wait until rising_edge(clk);
    start <= '1';
    wait until rising_edge(clk);
    start <= '0';

    for i in 1 to 24 loop
      wait until rising_edge(clk);
      if done_o = '1' then
        saw_done := true;
      end if;
    end loop;

    assert saw_done report "SPI o_done never asserted" severity error;
    assert rx = x"C3" report "SPI loopback rx mismatch" severity error;
    report "PASS tb_cr10_spi_ctrl";
    fin <= true;
    wait;
  end process;
end architecture sim;
