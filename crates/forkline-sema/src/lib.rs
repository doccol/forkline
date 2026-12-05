pub mod analyze;
pub mod const_eval;
pub mod overload;
pub mod stdlib;
pub mod types;

pub use analyze::{SemaWorkspace, UnitRef};
pub use const_eval::{ConstEnv, ConstVal, apply_declared_const_type, coerce_const_to_type, eval_const_expr, eval_range, fold_record_const};
pub use overload::{CandidateSet, ExpectedType, OverloadResolver, ResolvedExpr, ScopeStack};
pub use stdlib::{BuiltinTypes, ObjectKind, PackageScope};
pub use types::{ArrayBound, ParamSig, SubprogId, SubprogSig, TypeArena, TypeId, TypeKind};

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_base::FileId;

    #[test]
    fn resolves_numeric_std_and_overloaded_probe_calls() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package my_probe is
  procedure p_force(constant path : string; constant value : integer);
  procedure p_force(constant path : string; constant value : std_logic);
  procedure p_force(constant path : string; constant value : unsigned);
end package my_probe;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.my_probe.all;

entity tb is
end entity tb;

architecture sim of tb is
  constant C_W : positive := 8;
  signal r_cnt : unsigned(C_W - 1 downto 0) := (others => '0');
  signal r_en  : std_logic := '0';
begin
  process
  begin
    r_cnt <= r_cnt + 1;
    p_force(".tb.r_cnt", 42);
    p_force(".tb.r_en", '1');
    p_force(".tb.r_cnt", to_unsigned(7, C_W));
    wait;
  end process;
end architecture sim;
"#;
        let parsed = forkline_syntax::parse(FileId(0), src);
        assert!(!parsed.diags.has_errors());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        assert!(
            !ws.diags.has_errors(),
            "unexpected sema errors: {:?}",
            ws.diags.items()
        );
    }

    #[test]
    fn evaluates_pure_constant_clog2_function() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package math_p is
  function clog2(n : positive) return natural;
  constant C_BITS : natural := clog2(256);
end package math_p;

package body math_p is
  function clog2(n : positive) return natural is
    variable v : natural := 0;
    variable x : natural := n - 1;
  begin
    while x > 0 loop
      x := x / 2;
      v := v + 1;
    end loop;
    return v;
  end function;
end package body math_p;
"#;
        let parsed = forkline_syntax::parse(FileId(0), src);
        assert!(!parsed.diags.has_errors());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let pkg = ws.interner.lookup_vhdl("math_p").unwrap();
        let csym = ws.interner.lookup_vhdl("c_bits").unwrap();
        let val = ws
            .package_consts
            .get(&(ws.work_lib, pkg))
            .and_then(|c| c.get(csym));
        assert_eq!(val, Some(&ConstVal::Int(8)));
    }

    #[test]
    fn topologically_sorts_four_deep_reverse_ordered_package_chain() {
        // Loaded strictly in reverse dependency order: pkg_d -> pkg_c -> pkg_b -> pkg_a!
        let files = [
            "use work.pkg_c.all;\npackage pkg_d is constant C_D : natural := C_C + 1000; end package;",
            "use work.pkg_b.all;\npackage pkg_c is constant C_C : natural := C_B + 100; end package;",
            "use work.pkg_a.all;\npackage pkg_b is constant C_B : natural := C_A + 10; end package;",
            "package pkg_a is constant C_A : natural := 7; end package;",
        ];
        let mut ws = SemaWorkspace::new();
        for (i, src) in files.iter().enumerate() {
            let parsed = forkline_syntax::parse(FileId(i as u32), src);
            assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
            ws.add_parsed_file("work", &parsed.tree, src);
        }
        ws.analyze_all();
        assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
        let pkg_d = ws.interner.lookup_vhdl("pkg_d").unwrap();
        let c_d = ws.interner.lookup_vhdl("c_d").unwrap();
        let val = ws
            .package_consts
            .get(&(ws.work_lib, pkg_d))
            .and_then(|c| c.get(c_d));
        assert_eq!(val, Some(&ConstVal::Int(1117)));
    }

    #[test]
    fn rejects_intra_file_forward_package_use_and_evaluates_cr01_corpus() {
        let bad_intra = r#"
use work.later_pkg.all;
package earlier_pkg is
  constant C_X : integer := C_LATER;
end package;

package later_pkg is
  constant C_LATER : integer := 42;
end package;
"#;
        let parsed = forkline_syntax::parse(FileId(0), bad_intra);
        assert!(!parsed.diags.has_errors());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, bad_intra);
        ws.analyze_all();
        assert!(
            ws.diags.has_errors(),
            "expected intra-file forward `use work.later_pkg` error"
        );

        // Verify reordered corpus/01_alu_pkg_chain/tb_cr01_alu_pkg_chain.vhd passes cleanly
        // and resolves colliding qualified constant `work.cr01_pkg_b.C_WIDTH` = 16 vs `C_WIDTH` = 8!
        let cr01_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../corpus/01_alu_pkg_chain/tb_cr01_alu_pkg_chain.vhd");
        let cr01_src = std::fs::read_to_string(&cr01_path).expect("read cr01");
        let cr01_parsed = forkline_syntax::parse(FileId(1), &cr01_src);
        assert!(
            !cr01_parsed.diags.has_errors(),
            "cr01 syntax errors: {:?}",
            cr01_parsed.diags.items()
        );
        let mut ws2 = SemaWorkspace::new();
        ws2.add_parsed_file("work", &cr01_parsed.tree, &cr01_src);
        ws2.analyze_all();
        assert!(
            !ws2.diags.has_errors(),
            "cr01 sema errors: {:?}",
            ws2.diags.items()
        );
    }

    #[test]
    fn detects_ambiguous_string_and_bit_string_operator_overloads() {
        let ambig_cases = [
            r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity e is end entity;
architecture a of e is
begin
  process begin
    assert ("01" & "10") = "0110";
    wait;
  end process;
end architecture;
"#,
            r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity e is end entity;
architecture a of e is
begin
  process begin
    assert (x"0F" sll 4) = x"F0";
    wait;
  end process;
end architecture;
"#,
        ];
        for (i, src) in ambig_cases.iter().enumerate() {
            let parsed = forkline_syntax::parse(FileId(i as u32), src);
            assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
            let mut ws = SemaWorkspace::new();
            ws.add_parsed_file("work", &parsed.tree, src);
            ws.analyze_all();
            assert!(
                ws.diags.has_errors(),
                "expected overload ambiguity error for case {i}"
            );
        }

        // Qualified expressions disambiguate cleanly
        let legal = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity e is end entity;
architecture a of e is
begin
  process begin
    assert std_logic_vector'("01" & "10") = "0110";
    assert (unsigned'(x"0F") sll 4) = x"F0";
    wait;
  end process;
end architecture;
"#;
        let parsed = forkline_syntax::parse(FileId(10), legal);
        assert!(!parsed.diags.has_errors());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, legal);
        ws.analyze_all();
        assert!(
            !ws.diags.has_errors(),
            "unexpected errors on qualified expressions: {:?}",
            ws.diags.items()
        );
    }

    #[test]
    fn wide_64bit_ranges_and_empty_enums_never_overflow_or_hang() {
        let mut arena = TypeArena::new();
        let mut interner = forkline_base::SymbolInterner::new();
        let empty_sym = interner.intern_vhdl("t_empty");
        let empty_enum = arena.alloc(TypeKind::Enum {
            name: empty_sym,
            lits: Vec::new(),
        });
        assert_eq!(arena.static_width(empty_enum), Some(1));

        let wide_bound = ArrayBound::Constrained {
            left: i64::MIN,
            dir: forkline_hir::Dir::To,
            right: i64::MAX,
        };
        assert_eq!(wide_bound.len(), None);

        let int_ty = arena.alloc(TypeKind::Integer {
            lo: i64::MIN,
            hi: i64::MAX,
        });
        let wide_sub = arena.alloc(TypeKind::Subtype {
            name: interner.intern_vhdl("t_wide"),
            base: int_ty,
            range: Some((i64::MIN, forkline_hir::Dir::To, i64::MAX)),
            index_bounds: Vec::new(),
            elem_subtype: None,
                        resolved: false,
        });
        assert_eq!(arena.static_width(wide_sub), Some(64));

        // Case statement over extreme 64-bit integer range must not overflow or loop 2^64 times
        let src = format!(
            r#"
entity e is end entity;
architecture a of e is
  type t_i64 is range {} to {};
begin
  process
    variable v : t_i64 := 0;
  begin
    case v is
      when {} to {} => null;
    end case;
    wait;
  end process;
end architecture;
"#,
            i64::MIN + 1,
            i64::MAX,
            i64::MIN + 1,
            i64::MAX
        );
        let parsed = forkline_syntax::parse(FileId(0), &src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, &src);
        ws.analyze_all();
    }

    #[test]
    fn checks_decl_inits_and_subprog_bodies_inside_if_and_case_generate() {
        let src = r#"
entity e is
  generic (G_SEL : integer := 0);
end entity;
architecture a of e is
begin
  g_case : case G_SEL generate
    when 0 =>
      function bad_fn return integer is
      begin
        return undeclared_var;
      end function;
    begin
    when others =>
  end generate;
end architecture;
"#;
        let parsed = forkline_syntax::parse(FileId(0), src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        assert!(
            ws.diags.has_errors(),
            "expected error for undeclared_var inside case-generate subprogram body"
        );
    }

    #[test]
    fn qualified_const_eval_disambiguates_colliding_package_constants() {
        let src = r#"
package pkg_a is
  constant C_W : integer := 8;
end package;

package pkg_b is
  constant C_W : integer := 16;
end package;

use work.pkg_a.all;
package pkg_user is
  constant C_UNQUAL : integer := C_W;
  constant C_QUAL   : integer := work.pkg_b.C_W;
end package;
"#;
        let parsed = forkline_syntax::parse(FileId(0), src);
        assert!(!parsed.diags.has_errors());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
        let pkg_u = ws.interner.lookup_vhdl("pkg_user").unwrap();
        let c_unqual = ws.interner.lookup_vhdl("c_unqual").unwrap();
        let c_qual = ws.interner.lookup_vhdl("c_qual").unwrap();
        let env = ws.package_consts.get(&(ws.work_lib, pkg_u)).unwrap();
        assert_eq!(env.get(c_unqual), Some(&ConstVal::Int(8)));
        assert_eq!(env.get(c_qual), Some(&ConstVal::Int(16)));
    }

    #[test]
    fn overloaded_const_funcs_record_bounds_and_bit_const_eval() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use ieee.std_logic_misc.all;

package oss_idioms_pkg is
  type bounds_t is record
    hi : integer;
    lo : integer;
  end record;
  subtype slice_rng_t is natural range 3 downto 0;
  function log2ceil(arg : natural) return natural;
  function log2ceil(arg : real) return natural;
  function make_bounds(w : positive) return bounds_t;
  constant C_ADDR_W : natural := log2ceil(16);
  constant C_LO     : integer := make_bounds(8).lo;
  constant C_BASE   : std_ulogic_vector(31 downto 0) := x"80000000";
end package;

package body oss_idioms_pkg is
  function log2ceil(arg : natural) return natural is
    variable v : natural := arg * 2 - 1;
    variable r : natural := 0;
  begin
    while v > 1 loop
      v := v / 2;
      r := r + 1;
    end loop;
    return r;
  end function;

  function log2ceil(arg : real) return natural is
    variable v : real := arg;
    variable r : natural := 0;
  begin
    while v > 1.0 loop
      v := v / 2.0;
      r := r + 1;
    end loop;
    return r;
  end function;

  function make_bounds(w : positive) return bounds_t is
    variable res : bounds_t;
  begin
    res.hi := w - 1;
    res.lo := -(w / 2 + 1);
    return res;
  end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use ieee.std_logic_misc.all;
use work.oss_idioms_pkg.all;

entity oss_idioms_ent is
  generic (
    G_DEPTH : positive := 16
  );
  port (
    a_i : in  std_logic_vector(log2ceil(G_DEPTH) - 1 downto 0);
    b_i : in  unsigned(7 downto 0);
    y_o : out std_logic
  );
end entity;

architecture rtl of oss_idioms_ent is
  signal s_nib : std_logic_vector(3 downto 0);
begin
  s_nib <= a_i(slice_rng_t);
  y_o   <= '1' when is_x(b_i) else or_reduce(s_nib);
end architecture;
"#;
        let parsed = forkline_syntax::parse(FileId(0), src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
        let pkg = ws.interner.lookup_vhdl("oss_idioms_pkg").unwrap();
        let env = ws.package_consts.get(&(ws.work_lib, pkg)).unwrap();
        let c_w = ws.interner.lookup_vhdl("c_addr_w").unwrap();
        let c_lo = ws.interner.lookup_vhdl("c_lo").unwrap();
        let c_base = ws.interner.lookup_vhdl("c_base").unwrap();
        assert_eq!(env.get(c_w), Some(&ConstVal::Int(4)));
        assert_eq!(env.get(c_lo), Some(&ConstVal::Int(-5)));
        assert_eq!(
            env.get(c_base),
            Some(&ConstVal::Bits("10000000000000000000000000000000".to_owned()))
        );
    }
}
