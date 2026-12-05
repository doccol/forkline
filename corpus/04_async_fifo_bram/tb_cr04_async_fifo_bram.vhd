-- Clean-room corpus 04: Dual-clock Gray-code Async FIFO with >256 B BRAM (Arc CoW slab).

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cr04_async_fifo is
  generic (
    G_ADDR_W : positive := 6; -- 64 entries x 8 bits = 512 bytes (> 256 B CoW threshold!)
    G_DATA_W : positive := 8
  );
  port (
    i_wr_clk  : in  std_logic;
    i_wr_rst  : in  std_logic;
    i_wr_en   : in  std_logic;
    i_wr_data : in  std_logic_vector(G_DATA_W - 1 downto 0);
    o_full    : out std_logic;
    i_rd_clk  : in  std_logic;
    i_rd_rst  : in  std_logic;
    i_rd_en   : in  std_logic;
    o_rd_data : out std_logic_vector(G_DATA_W - 1 downto 0);
    o_empty   : out std_logic
  );
end entity cr04_async_fifo;

architecture rtl of cr04_async_fifo is
  type t_mem is array (0 to (2 ** G_ADDR_W) - 1) of std_logic_vector(G_DATA_W - 1 downto 0);
  signal r_mem       : t_mem := (others => (others => '0'));
  signal r_wr_bin    : unsigned(G_ADDR_W downto 0) := (others => '0');
  signal r_wr_gray   : unsigned(G_ADDR_W downto 0) := (others => '0');
  signal r_rd_bin    : unsigned(G_ADDR_W downto 0) := (others => '0');
  signal r_rd_gray   : unsigned(G_ADDR_W downto 0) := (others => '0');
  signal r_wr_g_sync : unsigned(G_ADDR_W downto 0) := (others => '0');
  signal r_wr_g_s2   : unsigned(G_ADDR_W downto 0) := (others => '0');
  signal r_rd_g_sync : unsigned(G_ADDR_W downto 0) := (others => '0');
  signal r_rd_g_s2   : unsigned(G_ADDR_W downto 0) := (others => '0');
  signal r_rd_data   : std_logic_vector(G_DATA_W - 1 downto 0) := (others => '0');
  signal w_full      : std_logic;
  signal w_empty     : std_logic;

  function bin2gray(b : unsigned) return unsigned is
  begin
    return b xor shift_right(b, 1);
  end function;
begin
  w_empty <= '1' when r_rd_gray = r_wr_g_s2 else '0';
  w_full  <= '1' when (r_wr_gray(G_ADDR_W downto G_ADDR_W - 1) = not r_rd_g_s2(G_ADDR_W downto G_ADDR_W - 1))
                  and (r_wr_gray(G_ADDR_W - 2 downto 0) = r_rd_g_s2(G_ADDR_W - 2 downto 0)) else '0';
  o_empty   <= w_empty;
  o_full    <= w_full;
  o_rd_data <= r_rd_data;

  process(i_wr_clk)
    variable v_next : unsigned(G_ADDR_W downto 0);
  begin
    if rising_edge(i_wr_clk) then
      if i_wr_rst = '1' then
        r_wr_bin    <= (others => '0');
        r_wr_gray   <= (others => '0');
        r_rd_g_sync <= (others => '0');
        r_rd_g_s2   <= (others => '0');
      else
        r_rd_g_sync <= r_rd_gray;
        r_rd_g_s2   <= r_rd_g_sync;
        if i_wr_en = '1' and w_full = '0' then
          r_mem(to_integer(r_wr_bin(G_ADDR_W - 1 downto 0))) <= i_wr_data;
          v_next    := r_wr_bin + 1;
          r_wr_bin  <= v_next;
          r_wr_gray <= bin2gray(v_next);
        end if;
      end if;
    end if;
  end process;

  process(i_rd_clk)
    variable v_next : unsigned(G_ADDR_W downto 0);
  begin
    if rising_edge(i_rd_clk) then
      if i_rd_rst = '1' then
        r_rd_bin    <= (others => '0');
        r_rd_gray   <= (others => '0');
        r_wr_g_sync <= (others => '0');
        r_wr_g_s2   <= (others => '0');
        r_rd_data   <= (others => '0');
      else
        r_wr_g_sync <= r_wr_gray;
        r_wr_g_s2   <= r_wr_g_sync;
        if i_rd_en = '1' and w_empty = '0' then
          r_rd_data <= r_mem(to_integer(r_rd_bin(G_ADDR_W - 1 downto 0)));
          v_next    := r_rd_bin + 1;
          r_rd_bin  <= v_next;
          r_rd_gray <= bin2gray(v_next);
        end if;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_cr04_async_fifo_bram is
end entity tb_cr04_async_fifo_bram;

architecture sim of tb_cr04_async_fifo_bram is
  signal wr_clk  : std_logic := '0';
  signal rd_clk  : std_logic := '0';
  signal rst     : std_logic := '1';
  signal wr_en   : std_logic := '0';
  signal wr_data : std_logic_vector(7 downto 0) := (others => '0');
  signal full    : std_logic;
  signal rd_en   : std_logic := '0';
  signal rd_data : std_logic_vector(7 downto 0);
  signal empty   : std_logic;
  signal done    : boolean := false;
begin
  wr_clk <= not wr_clk after 5 ns when not done else '0';
  rd_clk <= not rd_clk after 7 ns when not done else '0';

  u_dut : entity work.cr04_async_fifo
    generic map (G_ADDR_W => 6, G_DATA_W => 8)
    port map (
      i_wr_clk => wr_clk, i_wr_rst => rst, i_wr_en => wr_en, i_wr_data => wr_data, o_full => full,
      i_rd_clk => rd_clk, i_rd_rst => rst, i_rd_en => rd_en, o_rd_data => rd_data, o_empty => empty
    );

  process
  begin
    wait for 30 ns;
    rst <= '0';
    wait until rising_edge(wr_clk);
    for i in 0 to 15 loop
      wr_en   <= '1';
      wr_data <= std_logic_vector(to_unsigned(16#A0# + i, 8));
      wait until rising_edge(wr_clk);
    end loop;
    wr_en <= '0';

    -- Wait for Gray sync into read domain, then drain & verify all 16 bytes
    for w in 1 to 6 loop
      wait until rising_edge(rd_clk);
    end loop;
    for i in 0 to 15 loop
      assert empty = '0' report "FIFO unexpectedly empty" severity error;
      rd_en <= '1';
      wait until rising_edge(rd_clk);
      rd_en <= '0';
      wait until rising_edge(rd_clk);
      assert rd_data = std_logic_vector(to_unsigned(16#A0# + i, 8))
        report "FIFO readback mismatch" severity error;
    end loop;

    report "PASS tb_cr04_async_fifo_bram";
    done <= true;
    wait;
  end process;
end architecture sim;
