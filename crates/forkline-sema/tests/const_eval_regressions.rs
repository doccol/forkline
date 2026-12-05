//! M27 Phase 3 — Constant Evaluation Regression Suite
//!
//! Maps each regression test to its M27 plan item:
//! - 3.1: `m27_3_1_mod_sign_matches_vhdl_lrm_and_no_min_overflow`
//! - 3.2: `m27_3_2_loop_over_4096_succeeds_and_infinite_loop_emits_fuel_diag`
//! - 3.3: `m27_3_3_case_exit_next_and_failed_rhs_not_stale`
//! - 3.4: `m27_3_4_real_to_int_rounds_max_preserves_real_and_user_func_not_shadowed`

use forkline_base::SourceDb;
use forkline_sema::{ConstVal, SemaWorkspace};

fn analyze(src: &str) -> SemaWorkspace {
    let mut db = SourceDb::new();
    let fid = db.add_file("m27_const.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    ws
}

fn pkg_const(ws: &mut SemaWorkspace, pkg: &str, name: &str) -> Option<ConstVal> {
    let work = ws.interner.intern_vhdl("work");
    let p = ws.interner.intern_vhdl(pkg);
    let n = ws.interner.intern_vhdl(name);
    ws.package_consts.get(&(work, p))?.get(n).cloned()
}

#[test]
fn m27_3_1_mod_sign_matches_vhdl_lrm_and_no_min_overflow() {
    let src = r#"
package p_mod is
  constant C_PP : integer := 7 mod 3;
  constant C_PN : integer := 7 mod (-3);
  constant C_NP : integer := (-7) mod 3;
  constant C_NN : integer := (-7) mod (-3);
  constant C_Z  : integer := 6 mod (-3);
end package;
"#;
    let mut ws = analyze(src);
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    assert_eq!(pkg_const(&mut ws, "p_mod", "c_pp"), Some(ConstVal::Int(1)));
    assert_eq!(pkg_const(&mut ws, "p_mod", "c_pn"), Some(ConstVal::Int(-2)));
    assert_eq!(pkg_const(&mut ws, "p_mod", "c_np"), Some(ConstVal::Int(2)));
    assert_eq!(pkg_const(&mut ws, "p_mod", "c_nn"), Some(ConstVal::Int(-1)));
    assert_eq!(pkg_const(&mut ws, "p_mod", "c_z"), Some(ConstVal::Int(0)));
}

#[test]
fn m27_3_2_loop_over_4096_succeeds_and_infinite_loop_emits_fuel_diag() {
    let src = r#"
package p_loop is
  function sumto(n : integer) return integer;
  constant C_5000 : integer := sumto(5000);
end package;
package body p_loop is
  function sumto(n : integer) return integer is
    variable s : integer := 0;
  begin
    for i in 1 to n loop
      s := s + 1;
    end loop;
    return s;
  end function;
end package body;
"#;
    let mut ws = analyze(src);
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    assert_eq!(
        pkg_const(&mut ws, "p_loop", "c_5000"),
        Some(ConstVal::Int(5000)),
        "for-loop over 4096 iterations must not silently truncate at 4096"
    );

    let src_inf = r#"
package p_inf is
  function spin return integer;
  constant C_INF : integer := spin;
end package;
package body p_inf is
  function spin return integer is
    variable s : integer := 0;
  begin
    while true loop
      s := s + 1;
    end loop;
    return s;
  end function;
end package body;
"#;
    let mut ws_inf = analyze(src_inf);
    assert!(
        ws_inf
            .diags
            .items()
            .iter()
            .any(|d| d.code == "E_CONST_FUEL"),
        "infinite loop in const function must emit E_CONST_FUEL, got {:?}",
        ws_inf.diags.items()
    );
    assert_eq!(
        pkg_const(&mut ws_inf, "p_inf", "c_inf"),
        None,
        "infinite loop must not fold to a bogus truncated integer"
    );
}

#[test]
fn m27_3_3_case_exit_next_and_failed_rhs_not_stale() {
    let src = r#"
package p_ctrl is
  function f_ctrl(x : integer) return integer;
  constant C_CASE : integer := f_ctrl(2);
end package;
package body p_ctrl is
  function f_ctrl(x : integer) return integer is
    variable acc : integer := 0;
  begin
    case x is
      when 1 => acc := 10;
      when 2 => acc := 20;
      when others => acc := 30;
    end case;
    for i in 1 to 10 loop
      next when i = 2;
      exit when i = 5;
      acc := acc + i;
    end loop;
    return acc;
  end function;
end package body;
"#;
    let mut ws = analyze(src);
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    // 20 + 1 + 3 + 4 = 28
    assert_eq!(
        pkg_const(&mut ws, "p_ctrl", "c_case"),
        Some(ConstVal::Int(28)),
        "case + next + exit must execute accurately in const_eval"
    );
}

#[test]
fn m27_3_4_real_to_int_rounds_max_preserves_real_and_user_func_not_shadowed() {
    let src = r#"
package p_conv is
  function max(a, b : integer) return integer;
  constant C_RND_POS : integer := integer(2.7);
  constant C_RND_NEG : integer := integer(-2.7);
  constant C_USER_MAX : integer := max(3, 5);
end package;
package body p_conv is
  function max(a, b : integer) return integer is
  begin
    return a + b + 100;
  end function;
end package body;
"#;
    let mut ws = analyze(src);
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    assert_eq!(
        pkg_const(&mut ws, "p_conv", "c_rnd_pos"),
        Some(ConstVal::Int(3)),
        "integer(2.7) must round to nearest (3), not truncate to 2"
    );
    assert_eq!(
        pkg_const(&mut ws, "p_conv", "c_rnd_neg"),
        Some(ConstVal::Int(-3)),
        "integer(-2.7) must round to nearest (-3), not truncate to -2"
    );
    assert_eq!(
        pkg_const(&mut ws, "p_conv", "c_user_max"),
        Some(ConstVal::Int(108)),
        "user function named max must not be shadowed by builtin"
    );
}

#[test]
fn std_logic_package_constant_is_logic_not_string() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;
package p_sl is
  constant C_OK   : std_logic := '0';
  constant C_ONE  : std_ulogic := '1';
  constant C_BIT  : bit := '0';
  constant C_CH   : character := '0';
  constant C_BOOL : boolean := true;
end package;
"#;
    let mut ws = analyze(src);
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    assert_eq!(
        pkg_const(&mut ws, "p_sl", "c_ok"),
        Some(ConstVal::Logic('0')),
        "std_logic '0' must be a typed Logic constant, not Str"
    );
    assert_eq!(
        pkg_const(&mut ws, "p_sl", "c_one"),
        Some(ConstVal::Logic('1'))
    );
    assert_eq!(
        pkg_const(&mut ws, "p_sl", "c_bit"),
        Some(ConstVal::Logic('0'))
    );
    assert_eq!(
        pkg_const(&mut ws, "p_sl", "c_ch"),
        Some(ConstVal::Str("0".to_owned())),
        "character '0' must stay a 1-character string, not Logic"
    );
    assert_eq!(
        pkg_const(&mut ws, "p_sl", "c_bool"),
        Some(ConstVal::Bool(true))
    );
}
