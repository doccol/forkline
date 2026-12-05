pub mod lower;
pub mod model;

pub use lower::{lower_file, parse_vhdl_int, parse_vhdl_real};
pub use model::*;

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_base::{FileId, SymbolInterner};

    #[test]
    fn lowers_entity_arch_generates_records_and_psl() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package types_p is
  type t_rec is record
    valid : std_logic;
    data  : std_logic_vector(7 downto 0);
  end record;
  constant C_HEX : integer := 16#2A#;
  constant C_REAL : real := 3.5e1;
end package types_p;

library ieee;
use ieee.std_logic_1164.all;
use work.types_p.all;

entity top is
  generic (G_N : natural := 4);
  port (
    i_clk : in  std_logic;
    o_bus : out std_logic_vector(G_N - 1 downto 0)
  );
end entity top;

architecture rtl of top is
  signal r_q : std_logic_vector(G_N - 1 downto 0) := (others => '0');
begin
  g_bits : for i in 0 to G_N - 1 generate
    o_bus(i) <= r_q(i);
  end generate;
  -- psl default clock is rising_edge(i_clk);
  -- psl a_ok : assert always r_q = r_q;
end architecture rtl;
"#;
        let parsed = forkline_syntax::parse(FileId(0), src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut interner = SymbolInterner::new();
        let hir = lower_file(&parsed.tree, src, &mut interner);
        assert_eq!(hir.units.len(), 3);
        assert!(matches!(hir.units[0].unit, UnitKind::Package(_)));
        assert!(matches!(hir.units[1].unit, UnitKind::Entity(_)));
        let UnitKind::Arch(ref arch) = hir.units[2].unit else {
            panic!("expected architecture");
        };
        assert_eq!(arch.psl_stmts.len(), 2);
        assert!(arch
            .stmts
            .iter()
            .any(|s| matches!(s, ConcStmt::ForGenerate { .. })));
        assert_eq!(parse_vhdl_int("16#2A#"), Some(42));
        assert_eq!(parse_vhdl_int("2#1010_0101#"), Some(0xA5));
        assert!((parse_vhdl_real("3.5e1").unwrap() - 35.0).abs() < 1e-9);
    }

    #[test]
    fn parse_vhdl_int_and_real_validate_bases_and_based_reals() {
        // Invalid bases must return None and never panic
        for bad in ["0#0#", "1#0#", "17#1#", "20#G#", "99#1#", "16##", "16#Z#"] {
            assert_eq!(parse_vhdl_int(bad), None, "expected None for {bad}");
        }
        assert_eq!(parse_vhdl_int("16#FF#e1"), Some(255 * 16));
        assert_eq!(parse_vhdl_int("2#101#E+2"), Some(5 * 4));

        // Based reals per IEEE 1076-2008 §15.5.3
        assert!((parse_vhdl_real("16#1.8#").unwrap() - 1.5).abs() < 1e-12);
        assert!((parse_vhdl_real("2#1.1#e2").unwrap() - 6.0).abs() < 1e-12);
        assert!((parse_vhdl_real("16#F.FF#E+2").unwrap() - 4095.0).abs() < 1e-9);
        assert!((parse_vhdl_real("16#8.0#e-1").unwrap() - 0.5).abs() < 1e-12);
        for bad_r in ["0#1.0#", "1#0.0#", "17#1.0#", "99#1.5#", "16#.5#", "16#1.#"] {
            assert_eq!(parse_vhdl_real(bad_r), None, "expected None for {bad_r}");
        }
    }

    #[test]
    fn lowers_cond_var_assign_without_else_and_selected_var_assign() {
        let src = r#"
entity e is end entity;
architecture a of e is
  signal s_sel : bit_vector(1 downto 0);
  signal s_out : integer := 0;
begin
  process
    variable v : integer := 0;
  begin
    v := 10 when s_sel = "00";
    with s_sel select?
      v := 1 when "0-",
           2 when others;
    with s_sel select
      s_out <= 3 when "00",
               4 when others;
    wait;
  end process;
end architecture;
"#;
        let parsed = forkline_syntax::parse(FileId(0), src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut interner = SymbolInterner::new();
        let hir = lower_file(&parsed.tree, src, &mut interner);
        let UnitKind::Arch(ref arch) = hir.units[1].unit else {
            panic!("expected arch");
        };
        let ConcStmt::Process { ref body, .. } = arch.stmts[0] else {
            panic!("expected process");
        };

        // 1. `v := 10 when s_sel = "00";` must preserve `target` as fallback else value
        let SeqStmt::VarAssign {
            target,
            ref cond_else,
            ..
        } = body[0]
        else {
            panic!("expected VarAssign");
        };
        assert_eq!(cond_else.len(), 1);
        assert_eq!(cond_else[0].1, target);

        // 2. `with s_sel select? v := ...` -> matching Case with VarAssign branches
        let SeqStmt::Case {
            ref alts,
            matching,
            ..
        } = body[1]
        else {
            panic!("expected Case from selected var assign");
        };
        assert!(matching);
        assert_eq!(alts.len(), 2);
        assert!(matches!(alts[0].1[0], SeqStmt::VarAssign { .. }));
        assert!(matches!(alts[1].1[0], SeqStmt::VarAssign { .. }));

        // 3. `with s_sel select s_out <= ...` -> non-matching Case with SigAssign branches
        let SeqStmt::Case {
            alts: ref sig_alts,
            matching: sig_matching,
            ..
        } = body[2]
        else {
            panic!("expected Case from selected sig assign");
        };
        assert!(!sig_matching);
        assert!(matches!(sig_alts[0].1[0], SeqStmt::SigAssign { .. }));
    }

    #[test]
    fn subprogram_generics_do_not_clobber_parameters() {
        let src = r#"
package p is
  function f_both generic (G_W : positive := 8) parameter (x : integer; y : integer) return integer;
  function f_gen_only generic (G_W : positive := 8) return integer;
end package;
"#;
        let parsed = forkline_syntax::parse(FileId(0), src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut interner = SymbolInterner::new();
        let hir = lower_file(&parsed.tree, src, &mut interner);
        let UnitKind::Package(ref pkg) = hir.units[0].unit else {
            panic!("expected package");
        };
        let Decl::Subprogram {
            params: ref params_both,
            ..
        } = pkg.decls[0]
        else {
            panic!("expected subprogram f_both");
        };
        assert_eq!(params_both.len(), 2);
        assert_eq!(interner.resolve(params_both[0].names[0]), "x");
        assert_eq!(interner.resolve(params_both[1].names[0]), "y");

        let Decl::Subprogram {
            params: ref params_gen_only,
            ..
        } = pkg.decls[1]
        else {
            panic!("expected subprogram f_gen_only");
        };
        assert!(params_gen_only.is_empty());
    }
}
