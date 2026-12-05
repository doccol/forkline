use forkline_base::FileId;
use forkline_sema::SemaWorkspace;

fn analyze(src: &str) -> SemaWorkspace {
    let parsed = forkline_syntax::parse(FileId(0), src);
    assert!(
        !parsed.diags.has_errors(),
        "test fixture had unexpected syntax error(s): {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    ws
}

fn assert_rejects(label: &str, expected_code: &str, src: &str) {
    let ws = analyze(src);
    let codes: Vec<&str> = ws.diags.items().iter().map(|d| d.code).collect();
    assert!(
        ws.diags.has_errors(),
        "[{label}] expected sema error `{expected_code}`, but analysis succeeded with 0 errors"
    );
    assert!(
        codes.contains(&expected_code),
        "[{label}] expected error code `{expected_code}`, got {codes:?} (msgs: {:?})",
        ws.diags.items()
    );
}

fn assert_accepts(label: &str, src: &str) {
    let ws = analyze(src);
    assert!(
        !ws.diags.has_errors(),
        "[{label}] expected valid VHDL-2008 to pass strict sema, got: {:?}",
        ws.diags.items()
    );
}

#[test]
fn rejects_undeclared_names_types_fields_and_entities() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "undeclared_rhs_signal",
            "E_UNDECLARED_NAME",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is port (o : out std_logic); end entity;
architecture a of e is begin o <= ghost_sig; end architecture;
"#,
        ),
        (
            "undeclared_lhs_signal",
            "E_UNDECLARED_NAME",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is begin ghost_sig <= '1'; end architecture;
"#,
        ),
        (
            "undeclared_var_in_process",
            "E_UNDECLARED_NAME",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal s : std_logic;
begin
  process begin s <= missing_v; wait; end process;
end architecture;
"#,
        ),
        (
            "undeclared_if_cond",
            "E_UNDECLARED_NAME",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal s : std_logic;
begin
  process begin if missing_flag then s <= '1'; end if; wait; end process;
end architecture;
"#,
        ),
        (
            "undeclared_loop_bound",
            "E_UNDECLARED_NAME",
            r#"
entity e is end entity;
architecture a of e is
begin
  process
    variable acc : integer := 0;
  begin
    for i in 0 to NO_SUCH_LIMIT loop
      acc := acc + i;
    end loop;
    wait;
  end process;
end architecture;
"#,
        ),
        (
            "undeclared_sensitivity_signal",
            "E_UNDECLARED_NAME",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal s : std_logic;
begin
  process(no_such_clk) begin s <= '1'; end process;
end architecture;
"#,
        ),
        (
            "undeclared_function_call",
            "E_UNDECLARED_NAME",
            r#"
entity e is end entity;
architecture a of e is
  signal s : integer;
begin
  s <= bogus_fn(1, 2);
end architecture;
"#,
        ),
        (
            "undeclared_procedure_call",
            "E_UNDECLARED_NAME",
            r#"
entity e is end entity;
architecture a of e is
begin
  process begin bogus_proc(42); wait; end process;
end architecture;
"#,
        ),
        (
            "undeclared_pkg_item",
            "E_UNDECLARED_NAME",
            r#"
package p is constant C_OK : integer := 1; end package;
entity e is end entity;
architecture a of e is
  signal s : integer;
begin
  s <= work.p.C_MISSING;
end architecture;
"#,
        ),
        (
            "undeclared_signal_type",
            "E_UNDECLARED_TYPE",
            r#"
entity e is end entity;
architecture a of e is
  signal s : no_such_type;
begin
end architecture;
"#,
        ),
        (
            "undeclared_port_type",
            "E_UNDECLARED_TYPE",
            r#"
entity e is port (p : in nonexistent_t); end entity;
"#,
        ),
        (
            "undeclared_var_type",
            "E_UNDECLARED_TYPE",
            r#"
entity e is end entity;
architecture a of e is
begin
  process
    variable v : missing_var_t;
  begin
    wait;
  end process;
end architecture;
"#,
        ),
        (
            "undeclared_fn_return_type",
            "E_UNDECLARED_TYPE",
            r#"
package p is
  function f(x : integer) return missing_ret_t;
end package;
"#,
        ),
        (
            "undeclared_qualified_type",
            "E_UNDECLARED_TYPE",
            r#"
entity e is end entity;
architecture a of e is
  signal s : integer;
begin
  s <= missing_t'(42);
end architecture;
"#,
        ),
        (
            "undeclared_allocator_type",
            "E_UNDECLARED_TYPE",
            r#"
entity e is end entity;
architecture a of e is
  type t_p is access string;
begin
  process
    variable p : t_p;
  begin
    p := new missing_alloc_t(1 to 4);
    wait;
  end process;
end architecture;
"#,
        ),
        (
            "unknown_record_field_read",
            "E_UNKNOWN_FIELD",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  type t_r is record valid : std_logic; end record;
  signal r : t_r;
  signal o : std_logic;
begin
  o <= r.nope;
end architecture;
"#,
        ),
        (
            "unknown_record_field_write",
            "E_UNKNOWN_FIELD",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  type t_r is record valid : std_logic; end record;
  signal r : t_r;
begin
  r.nope <= '1';
end architecture;
"#,
        ),
        (
            "arch_for_undeclared_entity",
            "E_UNDECLARED_ENTITY",
            r#"
architecture a of missing_entity is
begin
end architecture;
"#,
        ),
        (
            "inst_undeclared_entity",
            "E_UNDECLARED_ENTITY",
            r#"
entity top is end entity;
architecture a of top is
begin
  u0 : entity work.missing_child;
end architecture;
"#,
        ),
        (
            "unknown_port_in_inst",
            "E_UNKNOWN_PORT",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity child is port (i_a : in std_logic); end entity;
architecture rtl of child is begin end architecture;
library ieee; use ieee.std_logic_1164.all;
entity top is end entity;
architecture a of top is
  signal s : std_logic := '0';
begin
  u0 : entity work.child port map (i_a => s, i_bogus => s);
end architecture;
"#,
        ),
    ];

    for &(label, code, src) in cases {
        assert_rejects(label, code, src);
    }
}

#[test]
fn rejects_port_mode_object_class_and_sensitivity_violations() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "conc_write_in_port",
            "E_WRITE_IN_PORT",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is port (i_x : in std_logic); end entity;
architecture a of e is begin i_x <= '1'; end architecture;
"#,
        ),
        (
            "seq_write_in_port",
            "E_WRITE_IN_PORT",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is port (i_x : in std_logic); end entity;
architecture a of e is
begin
  process begin i_x <= '0'; wait; end process;
end architecture;
"#,
        ),
        (
            "indexed_write_in_port",
            "E_WRITE_IN_PORT",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is port (i_bus : in std_logic_vector(3 downto 0)); end entity;
architecture a of e is begin i_bus(0) <= '1'; end architecture;
"#,
        ),
        (
            "record_field_write_in_port",
            "E_WRITE_IN_PORT",
            r#"
library ieee; use ieee.std_logic_1164.all;
package p is type t_r is record v : std_logic; end record; end package;
library ieee; use ieee.std_logic_1164.all; use work.p.all;
entity e is port (i_r : in t_r); end entity;
architecture a of e is begin i_r.v <= '1'; end architecture;
"#,
        ),
        (
            "connect_in_port_to_child_out",
            "E_WRITE_IN_PORT",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity child is port (o_y : out std_logic); end entity;
architecture rtl of child is begin o_y <= '1'; end architecture;
library ieee; use ieee.std_logic_1164.all;
entity top is port (i_x : in std_logic); end entity;
architecture a of top is
begin
  u0 : entity work.child port map (o_y => i_x);
end architecture;
"#,
        ),
        (
            "connect_in_port_to_child_inout",
            "E_WRITE_IN_PORT",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity child is port (io_b : inout std_logic); end entity;
architecture rtl of child is begin io_b <= 'Z'; end architecture;
library ieee; use ieee.std_logic_1164.all;
entity top is port (i_x : in std_logic); end entity;
architecture a of top is
begin
  u0 : entity work.child port map (io_b => i_x);
end architecture;
"#,
        ),
        (
            "write_constant_sig_assign",
            "E_WRITE_CONSTANT",
            r#"
entity e is end entity;
architecture a of e is
  constant C_K : integer := 5;
begin
  C_K <= 6;
end architecture;
"#,
        ),
        (
            "write_constant_var_assign",
            "E_WRITE_CONSTANT",
            r#"
entity e is end entity;
architecture a of e is
  constant C_K : integer := 5;
begin
  process begin C_K := 6; wait; end process;
end architecture;
"#,
        ),
        (
            "write_generic",
            "E_WRITE_CONSTANT",
            r#"
entity e is generic (G_N : integer := 8); end entity;
architecture a of e is
begin
  process begin G_N := 16; wait; end process;
end architecture;
"#,
        ),
        (
            "write_for_loop_param",
            "E_WRITE_CONSTANT",
            r#"
entity e is end entity;
architecture a of e is
begin
  process
  begin
    for i in 0 to 3 loop
      i := i + 1;
    end loop;
    wait;
  end process;
end architecture;
"#,
        ),
        (
            "write_for_generate_param",
            "E_WRITE_CONSTANT",
            r#"
entity e is end entity;
architecture a of e is
begin
  g : for k in 0 to 1 generate
    process begin k := 2; wait; end process;
  end generate;
end architecture;
"#,
        ),
        (
            "connect_literal_to_child_out",
            "E_WRITE_CONSTANT",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity child is port (o_y : out std_logic); end entity;
architecture rtl of child is begin o_y <= '1'; end architecture;
library ieee; use ieee.std_logic_1164.all;
entity top is end entity;
architecture a of top is
begin
  u0 : entity work.child port map (o_y => '0');
end architecture;
"#,
        ),
        (
            "connect_const_to_child_out",
            "E_WRITE_CONSTANT",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity child is port (o_y : out std_logic); end entity;
architecture rtl of child is begin o_y <= '1'; end architecture;
library ieee; use ieee.std_logic_1164.all;
entity top is end entity;
architecture a of top is
  constant C_Z : std_logic := '0';
begin
  u0 : entity work.child port map (o_y => C_Z);
end architecture;
"#,
        ),
        (
            "sig_assign_to_variable",
            "E_SIG_VS_VAR_ASSIGN",
            r#"
entity e is end entity;
architecture a of e is
begin
  process
    variable v : integer := 0;
  begin
    v <= 1;
    wait;
  end process;
end architecture;
"#,
        ),
        (
            "var_assign_to_signal",
            "E_SIG_VS_VAR_ASSIGN",
            r#"
entity e is end entity;
architecture a of e is
  signal s : integer := 0;
begin
  process
  begin
    s := 1;
    wait;
  end process;
end architecture;
"#,
        ),
        (
            "var_assign_to_out_port",
            "E_SIG_VS_VAR_ASSIGN",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is port (o_y : out std_logic); end entity;
architecture a of e is
begin
  process begin o_y := '1'; wait; end process;
end architecture;
"#,
        ),
        (
            "unmapped_in_port_no_default",
            "E_UNMAPPED_IN_PORT",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity child is port (i_a : in std_logic; i_b : in std_logic); end entity;
architecture rtl of child is begin end architecture;
library ieee; use ieee.std_logic_1164.all;
entity top is end entity;
architecture a of top is
  signal s : std_logic := '0';
begin
  u0 : entity work.child port map (i_a => s);
end architecture;
"#,
        ),
        (
            "constant_in_sensitivity_list",
            "E_INVALID_SENSITIVITY",
            r#"
entity e is end entity;
architecture a of e is
  constant C_K : integer := 1;
  signal s : integer;
begin
  process(C_K) begin s <= C_K; end process;
end architecture;
"#,
        ),
        (
            "generic_in_sensitivity_list",
            "E_INVALID_SENSITIVITY",
            r#"
entity e is generic (G_K : integer := 1); end entity;
architecture a of e is
  signal s : integer;
begin
  process(G_K) begin s <= G_K; end process;
end architecture;
"#,
        ),
    ];

    for &(label, code, src) in cases {
        assert_rejects(label, code, src);
    }
}

#[test]
fn rejects_type_operator_and_overload_errors() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "assign_int_to_slv",
            "E_TYPE_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal s : std_logic_vector(7 downto 0);
begin
  s <= 42;
end architecture;
"#,
        ),
        (
            "assign_unsigned_to_slv_no_cast",
            "E_TYPE_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity e is end entity;
architecture a of e is
  signal u : unsigned(7 downto 0) := (others => '0');
  signal s : std_logic_vector(7 downto 0);
begin
  s <= u;
end architecture;
"#,
        ),
        (
            "assign_signed_to_unsigned_no_cast",
            "E_TYPE_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity e is end entity;
architecture a of e is
  signal sg : signed(7 downto 0) := (others => '0');
  signal u  : unsigned(7 downto 0);
begin
  u <= sg;
end architecture;
"#,
        ),
        (
            "assign_sl_to_boolean",
            "E_TYPE_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal b : boolean;
  signal x : std_logic := '1';
begin
  b <= x;
end architecture;
"#,
        ),
        (
            "after_clause_int_not_time",
            "E_TYPE_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal x : std_logic;
begin
  x <= '1' after 5;
end architecture;
"#,
        ),
        (
            "if_cond_integer",
            "E_TYPE_MISMATCH",
            r#"
entity e is end entity;
architecture a of e is
  signal x : integer := 1;
  signal y : integer := 0;
begin
  process(x) begin if x then y <= 1; end if; end process;
end architecture;
"#,
        ),
        (
            "if_cond_slv",
            "E_TYPE_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal v : std_logic_vector(3 downto 0) := "0001";
  signal y : std_logic;
begin
  process(v) begin if v then y <= '1'; end if; end process;
end architecture;
"#,
        ),
        (
            "while_cond_integer",
            "E_TYPE_MISMATCH",
            r#"
entity e is end entity;
architecture a of e is
begin
  process
    variable k : integer := 3;
  begin
    while k loop k := k - 1; end loop;
    wait;
  end process;
end architecture;
"#,
        ),
        (
            "assert_cond_integer",
            "E_TYPE_MISMATCH",
            r#"
entity e is end entity;
architecture a of e is
begin
  process begin assert 42 report "bad"; wait; end process;
end architecture;
"#,
        ),
        (
            "slv_plus_slv_no_pkg",
            "E_NO_OVERLOAD",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal x, y, z : std_logic_vector(7 downto 0) := (others => '0');
begin
  z <= x + y;
end architecture;
"#,
        ),
        (
            "slv_plus_int_no_pkg",
            "E_NO_OVERLOAD",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal x, z : std_logic_vector(7 downto 0) := (others => '0');
begin
  z <= x + 1;
end architecture;
"#,
        ),
        (
            "unsigned_plus_signed",
            "E_NO_OVERLOAD",
            r#"
library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity e is end entity;
architecture a of e is
  signal u : unsigned(7 downto 0) := (others => '0');
  signal s : signed(7 downto 0) := (others => '0');
  signal r : unsigned(7 downto 0);
begin
  r <= u + s;
end architecture;
"#,
        ),
        (
            "int_bitwise_and",
            "E_NO_OVERLOAD",
            r#"
entity e is end entity;
architecture a of e is
  signal x, y, z : integer := 0;
begin
  z <= x and y;
end architecture;
"#,
        ),
        (
            "unary_not_integer",
            "E_NO_OVERLOAD",
            r#"
entity e is end entity;
architecture a of e is
  signal x, z : integer := 0;
begin
  z <= not x;
end architecture;
"#,
        ),
        (
            "unary_minus_unsigned",
            "E_NO_OVERLOAD",
            r#"
library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity e is end entity;
architecture a of e is
  signal u, z : unsigned(7 downto 0) := (others => '0');
begin
  z <= -u;
end architecture;
"#,
        ),
        (
            "illegal_cast_int_to_slv",
            "E_TYPE_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal z : std_logic_vector(7 downto 0);
begin
  z <= std_logic_vector(42);
end architecture;
"#,
        ),
        (
            "illegal_cast_slv_to_int",
            "E_TYPE_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal v : std_logic_vector(7 downto 0) := (others => '0');
  signal z : integer;
begin
  z <= integer(v);
end architecture;
"#,
        ),
        (
            "wrong_function_return_type",
            "E_TYPE_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  function bad_fn(x : integer) return std_logic is
  begin
    return x;
  end function;
begin
end architecture;
"#,
        ),
        (
            "wrong_proc_arg_count",
            "E_NO_OVERLOAD",
            r#"
entity e is end entity;
architecture a of e is
  procedure p_one(x : in integer) is begin null; end procedure;
begin
  process begin p_one(1, 2); wait; end process;
end architecture;
"#,
        ),
        (
            "wrong_fn_arg_type",
            "E_NO_OVERLOAD",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  function f_int(x : integer) return integer is begin return x; end function;
  signal s : integer;
begin
  s <= f_int('1');
end architecture;
"#,
        ),
        (
            "signal_init_type_mismatch",
            "E_TYPE_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal s : std_logic := 42;
begin
end architecture;
"#,
        ),
    ];

    for &(label, code, src) in cases {
        assert_rejects(label, code, src);
    }
}

#[test]
fn rejects_static_width_and_case_violations() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "width_sig_8_vs_16",
            "E_WIDTH_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal s8  : std_logic_vector(7 downto 0);
  signal s16 : std_logic_vector(15 downto 0) := (others => '0');
begin
  s8 <= s16;
end architecture;
"#,
        ),
        (
            "width_bit_string_lit",
            "E_WIDTH_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal s8 : std_logic_vector(7 downto 0);
begin
  s8 <= x"FFFF";
end architecture;
"#,
        ),
        (
            "width_string_lit",
            "E_WIDTH_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal s8 : std_logic_vector(7 downto 0);
begin
  s8 <= "1010";
end architecture;
"#,
        ),
        (
            "width_slice_mismatch",
            "E_WIDTH_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal s8  : std_logic_vector(7 downto 0);
  signal s16 : std_logic_vector(15 downto 0) := (others => '0');
begin
  s8 <= s16(3 downto 0);
end architecture;
"#,
        ),
        (
            "width_concat_mismatch",
            "E_WIDTH_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal s8 : std_logic_vector(7 downto 0);
  signal s4 : std_logic_vector(3 downto 0) := "0000";
begin
  s8 <= s4 & '1';
end architecture;
"#,
        ),
        (
            "width_to_unsigned_mismatch",
            "E_WIDTH_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
entity e is end entity;
architecture a of e is
  signal u8 : unsigned(7 downto 0);
begin
  u8 <= to_unsigned(5, 12);
end architecture;
"#,
        ),
        (
            "width_signal_init_mismatch",
            "E_WIDTH_MISMATCH",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal s8 : std_logic_vector(7 downto 0) := x"FF00";
begin
end architecture;
"#,
        ),
        (
            "case_duplicate_int",
            "E_CASE_DUPLICATE",
            r#"
entity e is end entity;
architecture a of e is
  signal x : integer := 0;
  signal y : integer := 0;
begin
  process(x)
  begin
    case x is
      when 0 => y <= 1;
      when 0 => y <= 2;
      when others => y <= 3;
    end case;
  end process;
end architecture;
"#,
        ),
        (
            "case_overlapping_range",
            "E_CASE_DUPLICATE",
            r#"
entity e is end entity;
architecture a of e is
  signal x, y : integer := 0;
begin
  process(x)
  begin
    case x is
      when 0 to 4 => y <= 1;
      when 4 to 8 => y <= 2;
      when others => y <= 3;
    end case;
  end process;
end architecture;
"#,
        ),
        (
            "case_duplicate_enum",
            "E_CASE_DUPLICATE",
            r#"
entity e is end entity;
architecture a of e is
  type t_st is (S0, S1, S2);
  signal st : t_st := S0;
  signal y  : integer := 0;
begin
  process(st)
  begin
    case st is
      when S0 => y <= 1;
      when S1 => y <= 2;
      when S0 => y <= 3;
      when S2 => y <= 4;
    end case;
  end process;
end architecture;
"#,
        ),
        (
            "case_non_exhaustive_enum",
            "E_CASE_NON_EXHAUSTIVE",
            r#"
entity e is end entity;
architecture a of e is
  type t_st is (S0, S1, S2);
  signal st : t_st := S0;
  signal y  : integer := 0;
begin
  process(st)
  begin
    case st is
      when S0 => y <= 1;
      when S1 => y <= 2;
    end case;
  end process;
end architecture;
"#,
        ),
        (
            "case_non_exhaustive_slv",
            "E_CASE_NON_EXHAUSTIVE",
            r#"
library ieee; use ieee.std_logic_1164.all;
entity e is end entity;
architecture a of e is
  signal sel : std_logic_vector(1 downto 0) := "00";
  signal y   : std_logic;
begin
  process(sel)
  begin
    case sel is
      when "00" => y <= '0';
      when "01" => y <= '1';
      when "10" => y <= '1';
      when "11" => y <= '0';
    end case;
  end process;
end architecture;
"#,
        ),
        (
            "case_others_not_last",
            "E_CASE_OTHERS_NOT_LAST",
            r#"
entity e is end entity;
architecture a of e is
  signal x, y : integer := 0;
begin
  process(x)
  begin
    case x is
      when others => y <= 0;
      when 1 => y <= 1;
    end case;
  end process;
end architecture;
"#,
        ),
    ];

    for &(label, code, src) in cases {
        assert_rejects(label, code, src);
    }
}

#[test]
fn accepts_valid_vhdl2008_idioms_without_false_positives() {
    // 1. Reading `out` port (IEEE 1076-2008 §6.5.2), implicit `??` on std_logic,
    //    exhaustive enum `case` without `others`, generic-guarded width, and `case?`.
    assert_accepts(
        "vhdl2008_positive_controls",
        r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity valid_dut is
  generic (G_W : positive := 16);
  port (
    i_clk : in  std_logic;
    i_en  : in  std_logic;
    o_q   : out unsigned(G_W - 1 downto 0);
    o_slv : out std_logic_vector(7 downto 0)
  );
end entity;

architecture rtl of valid_dut is
  type t_fsm is (ST_IDLE, ST_RUN);
  signal r_st  : t_fsm := ST_IDLE;
  signal r_vec : std_logic_vector(3 downto 0) := "1010";
begin
  -- Generic-guarded branch must NOT trigger a false E_WIDTH_MISMATCH!
  g8 : if G_W = 8 generate
    o_q <= unsigned'(x"FF");
  end generate;

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_en then
        case r_st is
          when ST_IDLE => r_st <= ST_RUN;
          when ST_RUN  => r_st <= ST_IDLE;
        end case;
        -- Reading an `out` port is legal in VHDL-2008!
        if o_q = 0 then
          o_slv <= std_logic_vector(to_unsigned(42, 8));
        end if;
      end if;
      case? r_vec is
        when "1---" => o_slv <= x"A5";
        when others => o_slv <= x"00";
      end case?;
    end if;
  end process;
end architecture;
"#,
    );
}
