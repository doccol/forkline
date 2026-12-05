-- Clean-room corpus 08: VHDL-2008 TB & language features:
-- protected types, access heap, std.textio, alias, block, case-generate,
-- fixed_pkg, math_real, and VHDL configuration.

library ieee;
use ieee.std_logic_1164.all;
use ieee.math_real.all;
use ieee.fixed_pkg.all;
use std.textio.all;

package cr08_prot_pkg is
  type t_counter_box is protected
    procedure inc(delta : integer);
    impure function get return integer;
  end protected t_counter_box;
end package cr08_prot_pkg;

package body cr08_prot_pkg is
  type t_counter_box is protected body
    variable v_val : integer := 0;
    procedure inc(delta : integer) is
    begin
      v_val := v_val + delta;
    end procedure;
    impure function get return integer is
    begin
      return v_val;
    end function;
  end protected body t_counter_box;
end package body cr08_prot_pkg;

library ieee;
use ieee.std_logic_1164.all;

entity cr08_leaf is
  port (
    i_x : in  std_logic;
    o_y : out std_logic
  );
end entity cr08_leaf;

architecture inv of cr08_leaf is
begin
  o_y <= not i_x;
end architecture inv;

architecture buf of cr08_leaf is
begin
  o_y <= i_x;
end architecture buf;

library ieee;
use ieee.std_logic_1164.all;
use ieee.math_real.all;
use ieee.fixed_pkg.all;
use std.textio.all;
use work.cr08_prot_pkg.all;

entity tb_cr08_vhdl2008_features is
end entity tb_cr08_vhdl2008_features;

architecture sim of tb_cr08_vhdl2008_features is
  constant C_MODE : integer := 1;
  shared variable sv_box : t_counter_box;
  signal s_word  : std_logic_vector(7 downto 0) := x"A5";
  alias  a_hi    : std_logic_vector(3 downto 0) is s_word(7 downto 4);
  signal s_in    : std_logic := '1';
  signal s_out   : std_logic;
  signal s_case  : std_logic;
begin
  u_leaf : entity work.cr08_leaf(inv)
    port map (i_x => s_in, o_y => s_out);

  g_case : case C_MODE generate
    when 0 =>
      s_case <= '0';
    when 1 =>
      s_case <= '1';
    when others =>
      s_case <= 'X';
  end generate;

  b_local : block
    signal b_flag : std_logic := '1';
  begin
    assert b_flag = '1' report "block signal mismatch" severity error;
  end block;

  process
    type t_int_ptr is access integer;
    variable p_num : t_int_ptr;
    variable l_buf : line;
    variable v_uf  : ufixed(3 downto -2);
    variable v_r   : real;
  begin
    wait for 5 ns;
    assert a_hi = x"A" report "alias slice mismatch" severity error;
    assert s_out = '0' report "leaf inv mismatch" severity error;
    assert s_case = '1' report "case-generate mismatch" severity error;

    sv_box.inc(10);
    sv_box.inc(32);
    assert sv_box.get = 42 report "protected shared variable mismatch" severity error;

    p_num := new integer'(99);
    assert p_num.all = 99 report "access heap deref mismatch" severity error;
    deallocate(p_num);

    v_uf := to_ufixed(2.5, 3, -2);
    v_r  := to_real(v_uf);
    assert abs(v_r - 2.5) < 0.01 report "fixed_pkg roundtrip mismatch" severity error;
    assert abs(sqrt(9.0) - 3.0) < 1.0e-6 report "math_real sqrt mismatch" severity error;

    write(l_buf, string'("PASS tb_cr08_vhdl2008_features"));
    writeline(output, l_buf);
    wait;
  end process;
end architecture sim;
