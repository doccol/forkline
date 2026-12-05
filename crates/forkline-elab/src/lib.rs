pub mod cdc;
pub mod elaborate;
pub mod model;
pub mod static_model;

pub use cdc::{CdcClass, CdcConfig, CdcCrossing, CdcDomain, CdcReport, analyze_cdc};
pub use elaborate::{ElabOptions, MAX_CONC_NESTING, elaborate};
pub use model::*;
pub use static_model::to_static_model_json;

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_base::SourceDb;
    use forkline_sema::SemaWorkspace;

    #[test]
    fn elaborates_hierarchy_generates_fsm_and_flat_arena() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity leaf is
  generic (G_W : positive := 8);
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_en  : in  std_logic;
    o_val : out unsigned(G_W - 1 downto 0)
  );
end entity leaf;

architecture rtl of leaf is
  type t_fsm is (s_Idle, s_Active, s_Done);
  signal r_state : t_fsm := s_Idle;
  signal r_cnt   : unsigned(G_W - 1 downto 0) := (others => '0');
begin
  p_main : process(i_clk, i_rst)
  begin
    if i_rst = '1' then
      r_state <= s_Idle;
      r_cnt   <= (others => '0');
    elsif rising_edge(i_clk) then
      case r_state is
        when s_Idle =>
          if i_en = '1' then
            r_state <= s_Active;
          end if;
        when s_Active =>
          r_cnt   <= r_cnt + 1;
          r_state <= s_Done;
        when s_Done =>
          r_state <= s_Idle;
      end case;
    end if;
  end process;
  o_val <= r_cnt;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity top is
  generic (G_LANES : positive := 3);
  port (
    i_clk : in std_logic;
    i_rst : in std_logic
  );
end entity top;

architecture rtl of top is
  type t_arr is array (0 to G_LANES - 1) of unsigned(7 downto 0);
  signal s_out : t_arr;
begin
  gen_lane : for k in 0 to G_LANES - 1 generate
    u_leaf : entity work.leaf
      generic map (G_W => 8)
      port map (
        i_clk => i_clk,
        i_rst => i_rst,
        i_en  => '1',
        o_val => s_out(k)
      );
  end generate;
end architecture rtl;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("design.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors());

        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();

        let design = elaborate(&mut ws, &db, "top", &ElabOptions::new()).expect("elab succeeds");

        // Expect 3 unrolled leaf instances: `.top.gen_lane(0).u_leaf`, `(1)`, `(2)`
        assert!(design.path_to_inst.contains_key(".top.gen_lane(0).u_leaf"));
        assert!(design.path_to_inst.contains_key(".top.gen_lane(1).u_leaf"));
        assert!(design.path_to_inst.contains_key(".top.gen_lane(2).u_leaf"));

        // Expect FSM extracted with original RTL state casing and transitions
        assert_eq!(design.fsms.len(), 3);
        let fsm = &design.fsms[0];
        assert_eq!(fsm.states, vec!["s_Idle", "s_Active", "s_Done"]);
        assert!(fsm.transitions.iter().any(|t| t.from == "s_Idle" && t.to == "s_Active"));
        assert!(fsm.transitions.iter().any(|t| t.from == "s_Active" && t.to == "s_Done"));

        // Expect clocked + async-reset driver metadata on `r_cnt`
        let cnt_drivers = design.drivers_for(".top.gen_lane(0).u_leaf.r_cnt");
        assert!(cnt_drivers.iter().any(|d| d.seq && d.clk.as_deref() == Some("i_clk")));
        assert!(cnt_drivers.iter().any(|d| d.areset.as_deref() == Some("i_rst")));

        // Flat arena size must be positive and non-overlapping
        assert!(design.total_state_bytes > 0);

        // StaticModel JSON must serialize cleanly
        let json = to_static_model_json(&design).to_string_compact();
        assert!(json.contains("\"provider\":\"forkline\""));
        assert!(json.contains("gen_lane(2).u_leaf"));
    }

    #[test]
    fn elaborates_package_signals_multidim_arrays_and_preserves_shared_hir_arcs() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package shared_pkg is
  signal g_bus : std_logic_vector(15 downto 0) := (others => '0');
  signal g_cnt : integer := 0;
end package shared_pkg;

library ieee;
use ieee.std_logic_1164.all;
use work.shared_pkg.all;

entity child_undriven is
  port (
    o_unused : out std_logic
  );
end entity child_undriven;

architecture rtl of child_undriven is
begin
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use work.shared_pkg.all;

entity top_md is
  port (
    i_clk : in std_logic;
    o_y   : out std_logic
  );
end entity top_md;

architecture rtl of top_md is
  type t_mat2d is array (0 to 3, 0 to 2) of std_logic_vector(7 downto 0);
  type t_cube3d is array (0 to 1, 0 to 2, 0 to 3) of std_logic;
  signal s_mat  : t_mat2d;
  signal s_cube : t_cube3d;
  signal s_ch   : std_logic;
begin
  u_ch : entity work.child_undriven
    port map (
      o_unused => s_ch
    );
  o_y <= s_ch;
end architecture rtl;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("md.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());

        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());

        // Keep an extra Arc clone to verify `elaborate` never clones-on-write ws.files[0] via Arc::make_mut
        let orig_arc = ws.files[0].clone();
        let orig_ptr = std::sync::Arc::as_ptr(&orig_arc);

        let design = elaborate(&mut ws, &db, "top_md", &ElabOptions::new()).expect("elab succeeds");
        assert_eq!(
            std::sync::Arc::as_ptr(&ws.files[0]),
            orig_ptr,
            "elaborate must not mutate ws.files[0] via Arc::make_mut"
        );

        // Package signals allocate their full resolved subtype layouts instead of 1-byte std_logic
        let g_bus_id = *design.path_to_sig.get(".pkg.g_bus").expect("pkg g_bus");
        assert_eq!(design.signal(g_bus_id).state_bytes, 16);
        let g_cnt_id = *design.path_to_sig.get(".pkg.g_cnt").expect("pkg g_cnt");
        assert_eq!(design.signal(g_cnt_id).state_bytes, 8);

        // 2D array (4 x 3 x 8-byte logic9 vector = 96 bytes) and 3D array (2 x 3 x 4 x 1 = 24 bytes)
        let mat_id = *design.path_to_sig.get(".top_md.s_mat").expect("s_mat");
        assert_eq!(design.signal(mat_id).state_bytes, 4 * 3 * 8);
        assert!(matches!(
            &design.signal(mat_id).layout,
            ValueLayout::Array { elem_bytes: 24, elem, .. }
                if matches!(**elem, ValueLayout::Array { elem_bytes: 8, .. })
        ));

        let cube_id = *design.path_to_sig.get(".top_md.s_cube").expect("s_cube");
        assert_eq!(design.signal(cube_id).state_bytes, 2 * 3 * 4);
    }
}
