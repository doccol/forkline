//! M27 Phase 4 — Static CDC Regression Suite (item 4.6)
//!
//! Maps each regression test to its M27 plan item:
//! - 4.6: `m27_4_6_crc_xor_and_gray_named_bus_not_classified_ok_gray`

use forkline_base::SourceDb;
use forkline_elab::cdc::{CdcClass, CdcConfig, analyze_cdc};
use forkline_elab::{ElabOptions, ElaboratedDesign, elaborate};
use forkline_sema::SemaWorkspace;

fn elab(src: &str, top: &str) -> ElaboratedDesign {
    let mut db = SourceDb::new();
    let fid = db.add_file("m27_cdc.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "sema: {:?}", ws.diags.items());
    elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elaboration failed")
}

#[test]
fn m27_4_6_crc_xor_and_gray_named_bus_not_classified_ok_gray() {
    let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity cdc_false_gray is
  port (
    i_clk_a : in  std_logic;
    i_clk_b : in  std_logic;
    i_din   : in  std_logic_vector(7 downto 0);
    o_crc   : out std_logic_vector(7 downto 0);
    o_gray  : out std_logic_vector(7 downto 0)
  );
end entity;

architecture rtl of cdc_false_gray is
  signal r_crc       : std_logic_vector(7 downto 0) := (others => '0');
  signal r_crc_s1    : std_logic_vector(7 downto 0) := (others => '0');
  signal r_crc_s2    : std_logic_vector(7 downto 0) := (others => '0');
  signal r_gray_bug  : std_logic_vector(7 downto 0) := (others => '0');
  signal r_gray_s1   : std_logic_vector(7 downto 0) := (others => '0');
  signal r_gray_s2   : std_logic_vector(7 downto 0) := (others => '0');
begin
  process(i_clk_a) begin
    if rising_edge(i_clk_a) then
      r_crc      <= r_crc xor i_din;
      r_gray_bug <= i_din;
    end if;
  end process;

  process(i_clk_b) begin
    if rising_edge(i_clk_b) then
      r_crc_s1  <= r_crc;
      r_crc_s2  <= r_crc_s1;
      r_gray_s1 <= r_gray_bug;
      r_gray_s2 <= r_gray_s1;
    end if;
  end process;

  o_crc  <= r_crc_s2;
  o_gray <= r_gray_s2;
end architecture;
"#;
    let d = elab(src, "cdc_false_gray");
    let rep = analyze_cdc(&d, &CdcConfig::default());
    let crc_c = rep
        .crossings
        .iter()
        .find(|c| c.src_path.ends_with(".r_crc"))
        .expect("r_crc crossing");
    assert_ne!(
        crc_c.class,
        CdcClass::OkGray,
        "CRC register using xor must NOT be classified as OkGray: {:?}",
        crc_c
    );
    let gray_c = rep
        .crossings
        .iter()
        .find(|c| c.src_path.ends_with(".r_gray_bug"))
        .expect("r_gray_bug crossing");
    assert_ne!(
        gray_c.class,
        CdcClass::OkGray,
        "unencoded bus named r_gray_bug must NOT be classified as OkGray: {:?}",
        gray_c
    );
}
