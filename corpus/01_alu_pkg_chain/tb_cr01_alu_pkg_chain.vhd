-- Clean-room corpus 01: 4-deep package chain (in IEEE 1076 bottom-up compilation order),
-- colliding package constants, pure clog2, and parameterized ALU.

package cr01_math_pkg is
  function cr01_clog2(n : positive) return natural;
end package cr01_math_pkg;

package body cr01_math_pkg is
  function cr01_clog2(n : positive) return natural is
    variable v : natural := 0;
    variable x : natural := n - 1;
  begin
    while x > 0 loop
      x := x / 2;
      v := v + 1;
    end loop;
    return v;
  end function;
end package body cr01_math_pkg;

package cr01_pkg_a is
  use work.cr01_math_pkg.all;
  constant C_STAGE_A : natural  := cr01_clog2(16); -- 4
  constant C_WIDTH   : positive := 8;
end package cr01_pkg_a;

package cr01_pkg_b is
  use work.cr01_pkg_a.all;
  constant C_STAGE_B : natural := C_STAGE_A + 1;
  constant C_WIDTH   : positive := 16; -- intentionally collides with cr01_pkg_a.C_WIDTH
end package cr01_pkg_b;

package cr01_pkg_c is
  use work.cr01_pkg_b.all;
  constant C_STAGE_C : natural := C_STAGE_B + 1;
end package cr01_pkg_c;

library ieee;
use ieee.std_logic_1164.all;
use work.cr01_pkg_c.all;

package cr01_pkg_d is
  constant C_DEPTH_BITS : natural := C_STAGE_C + 1;
end package cr01_pkg_d;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.cr01_pkg_a.all;

entity cr01_alu is
  generic (
    G_W : positive := C_WIDTH
  );
  port (
    i_op  : in  std_logic_vector(1 downto 0);
    i_a   : in  unsigned(G_W - 1 downto 0);
    i_b   : in  unsigned(G_W - 1 downto 0);
    o_res : out unsigned(G_W - 1 downto 0)
  );
end entity cr01_alu;

architecture rtl of cr01_alu is
begin
  with i_op select
    o_res <= i_a + i_b when "00",
             i_a - i_b when "01",
             i_a and i_b when "10",
             i_a xor i_b when others;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.cr01_pkg_a.all;
use work.cr01_pkg_d.all;

entity tb_cr01_alu_pkg_chain is
end entity tb_cr01_alu_pkg_chain;

architecture sim of tb_cr01_alu_pkg_chain is
  signal s_op  : std_logic_vector(1 downto 0) := "00";
  signal s_a   : unsigned(C_WIDTH - 1 downto 0) := (others => '0');
  signal s_b   : unsigned(C_WIDTH - 1 downto 0) := (others => '0');
  signal s_res : unsigned(C_WIDTH - 1 downto 0);
begin
  u_dut : entity work.cr01_alu
    generic map (G_W => C_WIDTH)
    port map (i_op => s_op, i_a => s_a, i_b => s_b, o_res => s_res);

  process
  begin
    assert C_DEPTH_BITS = 7 report "4-deep topo package chain failed" severity error;
    assert C_WIDTH = 8 report "cr01_pkg_a.C_WIDTH collision failed" severity error;
    assert work.cr01_pkg_b.C_WIDTH = 16 report "qualified cr01_pkg_b.C_WIDTH failed" severity error;

    s_a <= to_unsigned(25, C_WIDTH);
    s_b <= to_unsigned(17, C_WIDTH);
    s_op <= "00";
    wait for 5 ns;
    assert s_res = to_unsigned(42, C_WIDTH) report "ALU add mismatch" severity error;

    s_op <= "01";
    wait for 5 ns;
    assert s_res = to_unsigned(8, C_WIDTH) report "ALU sub mismatch" severity error;

    s_op <= "10";
    wait for 5 ns;
    assert s_res = to_unsigned(17, C_WIDTH) report "ALU and mismatch" severity error;

    s_op <= "11";
    wait for 5 ns;
    assert s_res = to_unsigned(8, C_WIDTH) report "ALU xor mismatch" severity error;

    report "PASS tb_cr01_alu_pkg_chain";
    wait;
  end process;
end architecture sim;
