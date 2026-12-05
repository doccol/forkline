-- Clean-room corpus 02: IEEE 1164 multi-driver tri-state & I2C pull-up resolution
-- + IEEE 1076 inertial reject vs transport waveforms.

library ieee;
use ieee.std_logic_1164.all;

entity tb_cr02_tristate_i2c_bus is
end entity tb_cr02_tristate_i2c_bus;

architecture sim of tb_cr02_tristate_i2c_bus is
  signal sda       : std_logic;
  signal drv_a     : std_logic := 'Z';
  signal drv_b     : std_logic := 'Z';
  signal bus8      : std_logic_vector(7 downto 0);
  signal bus_drv0  : std_logic_vector(7 downto 0) := (others => 'Z');
  signal bus_drv1  : std_logic_vector(7 downto 0) := (others => 'Z');
  signal stim      : std_logic := '0';
  signal inert_out : std_logic := '0';
  signal trans_out : std_logic := '0';
begin
  -- Open-drain I2C line with weak pull-up 'H'
  sda <= 'H';
  sda <= drv_a;
  sda <= drv_b;

  -- Multi-driver 8-bit tri-state bus
  bus8 <= bus_drv0;
  bus8 <= bus_drv1;

  -- Inertial (default reject 10 ns) vs transport delay
  inert_out <= stim after 10 ns;
  trans_out <= transport stim after 10 ns;

  process
  begin
    wait for 2 ns;
    assert sda = 'H' report "I2C idle pull-up expected H" severity error;

    drv_a <= '0';
    wait for 2 ns;
    assert sda = '0' report "I2C strong 0 must override H" severity error;

    drv_a <= 'Z';
    bus_drv0 <= x"A5";
    wait for 2 ns;
    assert sda = 'H' report "I2C release expected H" severity error;
    assert bus8 = x"A5" report "tri-state Z+A5 expected A5" severity error;

    bus_drv0 <= "1111ZZZZ";
    bus_drv1 <= "ZZZZ0000";
    wait for 2 ns;
    assert bus8 = "11110000" report "split-nibble tri-state failed" severity error;

    bus_drv0 <= x"0F";
    bus_drv1 <= x"F0";
    wait for 2 ns;
    assert bus8 = "XXXXXXXX" report "bus contention expected XXXXXXXX" severity error;

    -- 4 ns glitch (< 10 ns inertial delay): rejected by inert_out, propagated by trans_out
    stim <= '1';
    wait for 4 ns;
    stim <= '0';
    wait for 8 ns;
    assert inert_out = '0' report "inertial glitch should be rejected" severity error;
    assert trans_out = '1' report "transport pulse should propagate" severity error;

    wait for 6 ns;
    assert trans_out = '0' report "transport trailing edge expected 0" severity error;

    report "PASS tb_cr02_tristate_i2c_bus";
    wait;
  end process;
end architecture sim;
