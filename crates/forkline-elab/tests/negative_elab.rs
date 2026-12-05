use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;

fn run_elab(src: &str, top: &str) -> Result<forkline_elab::ElaboratedDesign, Vec<&'static str>> {
    let mut db = SourceDb::new();
    let fid = db.add_file("test.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "unexpected parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(
        !ws.diags.has_errors(),
        "unexpected sema errors: {:?}",
        ws.diags.items()
    );
    elaborate(&mut ws, &db, top, &ElabOptions::new())
        .map_err(|d| d.items().iter().map(|i| i.code).collect())
}

#[test]
fn rejects_multiple_drivers_on_unresolved_signals_and_port_width_mismatch() {
    // 1. Multiple concurrent drivers on `std_ulogic`
    let err = run_elab(
        r#"
library ieee; use ieee.std_logic_1164.all;
entity top is end entity;
architecture a of top is
  signal u : std_ulogic;
begin
  u <= '0';
  u <= '1';
end architecture;
"#,
        "top",
    )
    .expect_err("expected E_MULTI_DRIVER_UNRESOLVED on std_ulogic");
    assert!(err.contains(&"E_MULTI_DRIVER_UNRESOLVED"), "got {err:?}");

    // 2. Multiple process drivers on `bit`
    let err = run_elab(
        r#"
entity top is end entity;
architecture a of top is
  signal b : bit;
begin
  p1 : process begin b <= '0'; wait; end process;
  p2 : process begin b <= '1'; wait; end process;
end architecture;
"#,
        "top",
    )
    .expect_err("expected E_MULTI_DRIVER_UNRESOLVED on bit");
    assert!(err.contains(&"E_MULTI_DRIVER_UNRESOLVED"), "got {err:?}");

    // 3. Multiple drivers on `integer`
    let err = run_elab(
        r#"
entity top is end entity;
architecture a of top is
  signal n : integer;
begin
  n <= 1;
  n <= 2;
end architecture;
"#,
        "top",
    )
    .expect_err("expected E_MULTI_DRIVER_UNRESOLVED on integer");
    assert!(err.contains(&"E_MULTI_DRIVER_UNRESOLVED"), "got {err:?}");

    // 4. Overlapping slices on `std_ulogic_vector`
    let err = run_elab(
        r#"
library ieee; use ieee.std_logic_1164.all;
entity top is end entity;
architecture a of top is
  signal v : std_ulogic_vector(3 downto 0);
begin
  v(3 downto 1) <= "101";
  v(1 downto 0) <= "01";
end architecture;
"#,
        "top",
    )
    .expect_err("expected E_MULTI_DRIVER_UNRESOLVED on overlapping slices");
    assert!(err.contains(&"E_MULTI_DRIVER_UNRESOLVED"), "got {err:?}");

    // 5. Two child `out` ports driving the same unresolved `bit` signal
    let err = run_elab(
        r#"
entity drv is port (o : out bit); end entity;
architecture rtl of drv is begin o <= '1'; end architecture;
entity top is end entity;
architecture a of top is
  signal bus_bit : bit;
begin
  u0 : entity work.drv port map (o => bus_bit);
  u1 : entity work.drv port map (o => bus_bit);
end architecture;
"#,
        "top",
    )
    .expect_err("expected E_MULTI_DRIVER_UNRESOLVED on dual child out-port drivers");
    assert!(err.contains(&"E_MULTI_DRIVER_UNRESOLVED"), "got {err:?}");

    // 6. Port map static width mismatch (`8`-bit formal vs `16`-bit actual)
    let err = run_elab(
        r#"
library ieee; use ieee.std_logic_1164.all;
entity child is port (i_d : in std_logic_vector(7 downto 0)); end entity;
architecture rtl of child is begin end architecture;
library ieee; use ieee.std_logic_1164.all;
entity top is end entity;
architecture a of top is
  signal wide : std_logic_vector(15 downto 0) := (others => '0');
begin
  u0 : entity work.child port map (i_d => wide);
end architecture;
"#,
        "top",
    )
    .expect_err("expected E_WIDTH_MISMATCH on port map");
    assert!(err.contains(&"E_WIDTH_MISMATCH"), "got {err:?}");
}

#[test]
fn accepts_resolved_multi_drivers_and_disjoint_unresolved_subelements() {
    // 1. Resolved `std_logic` & `std_logic_vector` with multiple drivers -> LEGAL!
    run_elab(
        r#"
library ieee; use ieee.std_logic_1164.all;
entity top is end entity;
architecture a of top is
  signal bus_sl  : std_logic;
  signal bus_slv : std_logic_vector(3 downto 0);
begin
  bus_sl  <= 'Z';
  bus_sl  <= '1';
  bus_slv <= "ZZZZ";
  bus_slv <= "1010";
end architecture;
"#,
        "top",
    )
    .expect("resolved std_logic/std_logic_vector multi-drivers must be allowed");

    // 2. Disjoint `for generate` bit drivers on unresolved `bit_vector` -> LEGAL!
    run_elab(
        r#"
entity top is end entity;
architecture a of top is
  signal bv : bit_vector(3 downto 0);
begin
  g : for i in 0 to 3 generate
    bv(i) <= '1';
  end generate;
end architecture;
"#,
        "top",
    )
    .expect("disjoint for-generate drivers on bit_vector must be allowed");

    // 3. Disjoint record field drivers on unresolved record -> LEGAL!
    run_elab(
        r#"
entity top is end entity;
architecture a of top is
  type t_pair is record a : bit; b : integer; end record;
  signal r : t_pair;
begin
  r.a <= '1';
  r.b <= 42;
end architecture;
"#,
        "top",
    )
    .expect("disjoint record field drivers must be allowed");
}

#[test]
fn unresolved_multi_driver_uses_nvc_wording() {
    let mut db = forkline_base::SourceDb::new();
    let src = r#"
entity driver9 is
end entity;
architecture test of driver9 is
    signal x : integer;
begin
    x <= 1;
    x <= 2;
end architecture;
"#;
    let fid = db.add_file("driver9.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    let err = elaborate(&mut ws, &db, "driver9", &ElabOptions::new())
        .expect_err("expected E_MULTI_DRIVER_UNRESOLVED");
    let msgs: Vec<_> = err
        .items()
        .iter()
        .map(|i| format!("{}: {}", i.code, i.message))
        .collect();
    assert!(
        msgs.iter()
            .any(|m| m.contains("E_MULTI_DRIVER_UNRESOLVED")
                && m.contains("unresolved signal X has multiple sources")),
        "NVC wording missing in {msgs:?}"
    );
}
