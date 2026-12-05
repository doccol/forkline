-- Clean-room corpus 03: UART-style TX/RX loopback with records, FSMs, and generates.

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package cr03_uart_pkg is
  type t_uart_frame is record
    valid : std_logic;
    data  : std_logic_vector(7 downto 0);
  end record;
  constant C_FRAME_IDLE : t_uart_frame := (valid => '0', data => (others => '0'));
end package cr03_uart_pkg;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.cr03_uart_pkg.all;

entity cr03_uart_loop is
  generic (
    G_BAUD_DIV : positive := 2;
    G_INVERT   : boolean  := false
  );
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_tx    : in  t_uart_frame;
    o_busy  : out std_logic;
    o_rx    : out t_uart_frame
  );
end entity cr03_uart_loop;

architecture rtl of cr03_uart_loop is
  type t_tx_state is (TX_IDLE, TX_START, TX_DATA, TX_STOP);
  type t_rx_state is (RX_IDLE, RX_DATA, RX_STOP);
  signal r_tx_st  : t_tx_state := TX_IDLE;
  signal r_rx_st  : t_rx_state := RX_IDLE;
  signal r_div    : unsigned(3 downto 0) := (others => '0');
  signal w_tick   : std_logic;
  signal r_tx_bit : unsigned(2 downto 0) := (others => '0');
  signal r_tx_sh  : std_logic_vector(7 downto 0) := (others => '0');
  signal r_line   : std_logic := '1';
  signal w_line   : std_logic;
  signal r_rx_bit : unsigned(2 downto 0) := (others => '0');
  signal r_rx_sh  : std_logic_vector(7 downto 0) := (others => '0');
  signal r_rx_vld : std_logic := '0';
  signal r_rx_dat : std_logic_vector(7 downto 0) := (others => '0');
begin
  g_norm : if not G_INVERT generate
    w_line <= r_line;
  end generate;
  g_inv : if G_INVERT generate
    w_line <= not r_line;
  end generate;

  w_tick <= '1' when r_div = to_unsigned(G_BAUD_DIV - 1, r_div'length) else '0';
  o_busy <= '0' when r_tx_st = TX_IDLE else '1';
  o_rx   <= (valid => r_rx_vld, data => r_rx_dat);

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_div    <= (others => '0');
        r_tx_st  <= TX_IDLE;
        r_rx_st  <= RX_IDLE;
        r_line   <= '1';
        r_rx_vld <= '0';
        r_rx_dat <= (others => '0');
      else
        if w_tick = '1' then
          r_div <= (others => '0');
        else
          r_div <= r_div + 1;
        end if;

        r_rx_vld <= '0';

        -- TX FSM
        case r_tx_st is
          when TX_IDLE =>
            r_line <= '1';
            if i_tx.valid = '1' then
              r_tx_sh <= i_tx.data;
              r_tx_st <= TX_START;
            end if;
          when TX_START =>
            if w_tick = '1' then
              r_line   <= '0';
              r_tx_bit <= (others => '0');
              r_tx_st  <= TX_DATA;
            end if;
          when TX_DATA =>
            if w_tick = '1' then
              r_line <= r_tx_sh(0);
              r_tx_sh <= '0' & r_tx_sh(7 downto 1);
              if r_tx_bit = 7 then
                r_tx_st <= TX_STOP;
              else
                r_tx_bit <= r_tx_bit + 1;
              end if;
            end if;
          when TX_STOP =>
            if w_tick = '1' then
              r_line  <= '1';
              r_tx_st <= TX_IDLE;
            end if;
        end case;

        -- RX FSM
        if w_tick = '1' then
          case r_rx_st is
            when RX_IDLE =>
              if w_line = '0' then
                r_rx_bit <= (others => '0');
                r_rx_st  <= RX_DATA;
              end if;
            when RX_DATA =>
              r_rx_sh <= w_line & r_rx_sh(7 downto 1);
              if r_rx_bit = 7 then
                r_rx_st <= RX_STOP;
              else
                r_rx_bit <= r_rx_bit + 1;
              end if;
            when RX_STOP =>
              r_rx_dat <= r_rx_sh;
              r_rx_vld <= '1';
              r_rx_st  <= RX_IDLE;
          end case;
        end if;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use work.cr03_uart_pkg.all;

entity tb_cr03_uart_tx_rx is
end entity tb_cr03_uart_tx_rx;

architecture sim of tb_cr03_uart_tx_rx is
  signal clk  : std_logic := '0';
  signal rst  : std_logic := '1';
  signal tx   : t_uart_frame := C_FRAME_IDLE;
  signal busy : std_logic;
  signal rx   : t_uart_frame;
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';

  u_dut : entity work.cr03_uart_loop
    generic map (G_BAUD_DIV => 2, G_INVERT => false)
    port map (i_clk => clk, i_rst => rst, i_tx => tx, o_busy => busy, o_rx => rx);

  process
    variable v_got : std_logic_vector(7 downto 0) := (others => '0');
    variable v_ok  : boolean := false;
  begin
    for i in 1 to 3 loop
      wait until rising_edge(clk);
    end loop;
    rst <= '0';
    wait until rising_edge(clk);

    tx <= (valid => '1', data => x"5A");
    wait until rising_edge(clk);
    tx <= C_FRAME_IDLE;

    for i in 1 to 40 loop
      wait until rising_edge(clk);
      if rx.valid = '1' then
        v_got := rx.data;
        v_ok  := true;
      end if;
    end loop;

    assert v_ok report "UART RX valid never pulsed" severity error;
    assert v_got = x"5A" report "UART RX byte mismatch" severity error;
    report "PASS tb_cr03_uart_tx_rx";
    done <= true;
    wait;
  end process;
end architecture sim;
