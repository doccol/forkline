//! Index bounds of arrays indexed by a constrained enumeration (including
//! CHARACTER subtypes). Length must come from the constrained range, not the
//! base type — e.g. `character range 'a' to 'd'` has length 4, not 256.

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(src: &str, top: &str, eval_only: bool, fs: u64) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("enum_index_bounds.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
        .unwrap_or_else(|d| panic!("elab errors: {:?}", d.items()));
    let mut sim = if eval_only {
        Simulator::new_eval_only(&design)
    } else {
        Simulator::new(&design)
    };
    sim.set_quiet(true);
    sim.run_until(fs);
    (sim.state.errors, sim.state.output_lines.clone())
}

fn both(src: &str, top: &str, fs: u64) -> Vec<String> {
    let (ve, vm) = run(src, top, false, fs);
    let (ee, ev) = run(src, top, true, fs);
    assert_eq!(ve, ee, "error count differs: vm {vm:?} eval {ev:?}");
    assert_eq!(vm, ev, "vm output differs from eval-only");
    assert_eq!(ve, 0, "unexpected errors: {vm:?}");
    vm
}

const SRC: &str = r#"
entity tb is end entity;
architecture a of tb is
  subtype st_ind3 is character range 'a' to 'd';
  type t_usa is array (st_ind3 range <>) of bit;
  subtype t_csa is t_usa (st_ind3);

  type t_ua2 is array (character range <>) of bit;
  subtype t_anon is t_ua2 ('a' to 'd');
  subtype t_tm is t_ua2 (character range 'a' to 'd');

  subtype st_down is character range 'd' downto 'a';
  type t_ud is array (st_down range <>) of bit;
  subtype t_cd is t_ud (st_down);

  type color is (red, green, blue, yellow);
  subtype st_col is color range green to yellow;
  type t_uc is array (st_col range <>) of integer;
  subtype t_cc is t_uc (st_col);

  type mybit is ('0', '1', 'Z');
  subtype st_mb is mybit range '0' to '1';
  type t_umb is array (st_mb range <>) of boolean;
  subtype t_cmb is t_umb (st_mb);

  signal s_named : t_csa := ('1', '1', '0', '0');
  signal s_anon  : t_anon := ('1', '1', '0', '0');
  signal s_tm    : t_tm := ('1', '1', '0', '0');
  signal s_down  : t_cd := ('1', '1', '0', '0');
  signal s_enum  : t_cc := (1, 2, 3);
  signal s_mb    : t_cmb := (true, false);
  signal s_obj   : t_usa(st_ind3) := ('1', '0', '1', '0');
  signal s_anon2 : t_usa('a' to 'd') := ('0', '0', '1', '1');
  signal s_down2 : t_usa('d' downto 'a') := ('1', '0', '0', '1');
begin
  process
    variable v_named : t_csa := ('1', '1', '0', '0');
  begin
    report "S named=" & integer'image(s_named'length)
         & " anon=" & integer'image(s_anon'length)
         & " tm=" & integer'image(s_tm'length)
         & " down=" & integer'image(s_down'length)
         & " enum=" & integer'image(s_enum'length)
         & " mb=" & integer'image(s_mb'length)
         & " obj=" & integer'image(s_obj'length)
         & " anon2=" & integer'image(s_anon2'length)
         & " down2=" & integer'image(s_down2'length)
         & " V named=" & integer'image(v_named'length)
         & " left=" & character'image(s_named'left)
         & " right=" & character'image(s_named'right)
         & " dleft=" & character'image(s_down'left)
         & " eleft=" & color'image(s_enum'left);
    assert s_named = ('1', '1', '0', '0') report "named value" severity failure;
    assert s_down = ('1', '1', '0', '0') report "down value" severity failure;
    assert s_enum = (1, 2, 3) report "enum value" severity failure;
    wait;
  end process;
end architecture;
"#;

#[test]
fn enum_and_character_index_constraints_have_constrained_length() {
    let out = both(SRC, "tb", 1_000_000);
    let all = out.join("\n");
    assert!(
        all.contains(
            "S named=4 anon=4 tm=4 down=4 enum=3 mb=2 obj=4 anon2=4 down2=4 V named=4 left='a' right='d' dleft='d' eleft=green"
        ),
        "{all}"
    );
}


#[test]
fn character_digit_index_on_constant() {
    // VESTS clifton-labs character-index-constant: subtype constraint `'0' to '9'`
    // has length 10 (positions 48 to 57). Indexing with `'0'` must use CHARACTER
    // `'pos` 48, not the typeless std_ulogic value 0.
    let src = r#"
entity tb is end entity;
architecture only of tb is
  type int_array_char_index_unconstrained is array (character range <>) of integer;
  subtype int_array_char_index_constrained is int_array_char_index_unconstrained('0' to '9');
  constant my_constant : int_array_char_index_constrained := (0, 1, 2, 3, 4, 5, 6, 7, 8, 9);
  signal s : int_array_char_index_constrained := (0, 1, 2, 3, 4, 5, 6, 7, 8, 9);
begin
  process
    variable v : int_array_char_index_constrained := (0, 1, 2, 3, 4, 5, 6, 7, 8, 9);
  begin
    assert my_constant('0') = 0 report "const 0" severity failure;
    assert my_constant('9') = 9 report "const 9" severity failure;
    assert s('0') = 0 report "sig 0" severity failure;
    assert s('5') = 5 report "sig 5" severity failure;
    assert v('0') = 0 report "var 0" severity failure;
    assert v('9') = 9 report "var 9" severity failure;
    report "len=" & integer'image(my_constant'length)
         & " c0=" & integer'image(my_constant('0'))
         & " c9=" & integer'image(my_constant('9'))
         & " v0=" & integer'image(v('0'))
         & " v9=" & integer'image(v('9'));
    wait;
  end process;
end architecture;
"#;
    let out = both(src, "tb", 1_000_000);
    let all = out.join("\n");
    assert!(all.contains("len=10 c0=0 c9=9 v0=0 v9=9"), "{all}");
}
