pub mod cst;
pub mod kind;
pub mod lexer;
pub mod parser;

pub use cst::{NodeId, SyntaxElement, SyntaxNode, SyntaxTree, TokenId};
pub use kind::SyntaxKind;
pub use lexer::{Token, lex};
pub use parser::{ParseResult, parse};

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_base::FileId;

    fn assert_clean_roundtrip(src: &str) -> SyntaxTree {
        let res = parse(FileId(0), src);
        assert!(
            !res.diags.has_errors(),
            "unexpected parse errors: {:?}",
            res.diags.items()
        );
        assert_eq!(res.tree.reconstruct_text(src), src, "CST must be lossless");
        res.tree
    }

    #[test]
    fn parses_entity_arch_and_psl_losslessly() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
context vunit_lib.vunit_context;

/* VHDL-2008 block comment */
entity counter is
  generic (G_WIDTH : positive := 8);
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    o_cnt : out unsigned(G_WIDTH - 1 downto 0)
  );
end entity counter;

architecture rtl of counter is
  type t_state is (s_Idle, s_Run);
  signal r_state : t_state := s_Idle;
  signal r_cnt   : unsigned(G_WIDTH - 1 downto 0) := (others => '0');
  alias a_ext is <<signal .tb.u_dut.r_cnt : unsigned(7 downto 0)>>;
  -- psl default clock is rising_edge(i_clk);
begin
  p_main : process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_cnt <= (others => '0');
        r_state <= s_Idle;
      else
        r_cnt <= r_cnt + 1;
        r_state <= s_Run;
      end if;
    end if;
  end process;

  p_comb : process(all)
  begin
    o_cnt <= r_cnt;
  end process;
end architecture rtl;
"#;
        let tree = assert_clean_roundtrip(src);
        assert_eq!(tree.psl_comments().count(), 1);
    }

    #[test]
    fn handles_char_literal_vs_tick_and_bit_strings() {
        let src = r#"
package p is
  constant C_A : std_logic_vector(7 downto 0) := 8x"A5";
  constant C_B : std_logic := std_logic'('1');
  constant C_C : integer := C_A'length;
  constant C_D : integer := 16#DEAD#;
end package p;
"#;
        assert_clean_roundtrip(src);
    }

    #[test]
    fn rejects_excessive_nesting_without_stack_overflow_and_preserves_roundtrip() {
        let deep_expr = format!(
            "package p is constant C : integer := {}1{}; end package;",
            "(".repeat(600),
            ")".repeat(600)
        );
        let res = parse(FileId(0), &deep_expr);
        assert!(
            res.diags.items().iter().any(|d| d.code == "E_PARSE_DEPTH"),
            "expected E_PARSE_DEPTH on 600-deep expression, got {:?}",
            res.diags.items()
        );
        assert_eq!(
            res.tree.reconstruct_text(&deep_expr),
            deep_expr,
            "lossless CST round-trip must hold even after E_PARSE_DEPTH"
        );

        let deep_ifs = format!(
            "entity e is end entity; architecture a of e is begin process begin {}null;{} end process; end architecture;",
            "if true then ".repeat(400),
            " end if;".repeat(400)
        );
        let res2 = parse(FileId(1), &deep_ifs);
        assert!(
            res2.diags.items().iter().any(|d| d.code == "E_PARSE_DEPTH"),
            "expected E_PARSE_DEPTH on 400-deep if statements"
        );
        assert_eq!(res2.tree.reconstruct_text(&deep_ifs), deep_ifs);

        let deep_cfgs = format!(
            "configuration c of e is {} end configuration;",
            "for rtl ".repeat(150) + &"end for; ".repeat(150)
        );
        let res3 = parse(FileId(2), &deep_cfgs);
        assert!(
            res3.diags.items().iter().any(|d| d.code == "E_PARSE_DEPTH"),
            "expected E_PARSE_DEPTH on 150-deep block configurations"
        );
        assert_eq!(res3.tree.reconstruct_text(&deep_cfgs), deep_cfgs);
    }

    #[test]
    fn malformed_record_and_loops_never_hang_or_oom() {
        let cases = [
            "package p is type r is record for i in 1 to 4 loop d : integer; end record; end package;",
            "package p is type t is range 0 to 10 units ns; ); end units; end package;",
            "package p is alias a is f[; return integer]; end package;",
            "configuration c of e is begin end configuration;",
            "configuration c of e is for rtl begin end for; end configuration;",
        ];
        for (i, src) in cases.iter().enumerate() {
            let res = parse(FileId(i as u32), src);
            assert!(
                res.diags.has_errors(),
                "expected parse error on malformed input: {src}"
            );
            assert_eq!(
                res.tree.reconstruct_text(src),
                *src,
                "lossless roundtrip failed on: {src}"
            );
        }
    }

    #[test]
    fn lexes_latin1_non_ascii_char_literals() {
        let src = "package p is type u is ('µ', '°', 'a'); constant C : u := 'µ'; end package;";
        let mut diags = forkline_base::DiagBag::new();
        let toks = lex(FileId(0), src, &mut diags);
        assert!(!diags.has_errors(), "unexpected lex errors: {:?}", diags.items());
        let char_lits: Vec<&str> = toks
            .iter()
            .filter(|t| t.kind == SyntaxKind::CharLit)
            .map(|t| &src[t.span.start as usize..t.span.end as usize])
            .collect();
        assert_eq!(char_lits, vec!["'µ'", "'°'", "'a'", "'µ'"]);
        assert_clean_roundtrip(src);
    }

    #[test]
    fn enforces_ieee_1076_2008_unary_sign_and_logical_operator_grammar() {
        // Legal leading unary signs & associative logical operators
        let valid = r#"
package p is
  constant A : integer := -5 mod 3;
  constant B : integer := -2 * 3 + (-4);
  constant C : real    := 2.0 ** (-3);
  constant D : boolean := (1 < -2) and (-3 < 4) and true;
  constant E : boolean := true xor false xor true;
end package;
"#;
        assert_clean_roundtrip(valid);

        // Illegal unparenthesized unary signs and mixed/non-associative logical ops
        let invalid_exprs = [
            "5 mod -3",
            "a * -b",
            "a / +b",
            "a rem -2",
            "a ** -2",
            "a and b or c",
            "a nand b nand c",
            "a nor b nor c",
        ];
        for expr in invalid_exprs {
            let src = format!("package p is constant X : integer := {expr}; end package;");
            let res = parse(FileId(0), &src);
            assert!(
                res.diags.has_errors(),
                "expected grammar error for `{expr}`, got none"
            );
            assert_eq!(res.tree.reconstruct_text(&src), src);
        }
    }

    #[test]
    fn m27_3_9_non_associative_chains_and_backtick_directives_rejected() {
        for expr in ["a = b = c", "a < b = c", "a sll 1 sll 2", "a ** b ** c"] {
            let src = format!("package p is constant X : integer := {expr}; end package;");
            let res = parse(FileId(0), &src);
            assert!(
                res.diags.has_errors(),
                "expected non-associativity error for `{expr}`, got none"
            );
            assert_eq!(res.tree.reconstruct_text(&src), src);
        }
        // Parenthesized versions remain valid
        assert_clean_roundtrip(
            "package p is constant X : boolean := (a = b) = c; constant Y : integer := (a ** b) ** c; end package;",
        );
        // VHDL-2019 backtick conditional analysis directive emits explicit diagnostic
        let src_dir = "`if true then\npackage p is end package;\n`end if\n";
        let res = parse(FileId(0), src_dir);
        assert!(
            res.diags
                .items()
                .iter()
                .any(|d| d.code == "E_UNSUPPORTED_DIRECTIVE"),
            "expected E_UNSUPPORTED_DIRECTIVE, got {:?}",
            res.diags.items()
        );
        assert_eq!(res.tree.reconstruct_text(src_dir), src_dir);
    }
}
