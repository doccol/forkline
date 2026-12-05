//! Package-body-only procedures must be callable from other body procedures
//! after a wait (tb_tbf_apb / `p_note_slverr`).
use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run_sim(src: &str, top: &str, stop_ns: u64) -> (i32, usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("pkg_priv.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(
        !parsed.diags.has_errors(),
        "parse errors: {:?}",
        parsed.diags.items()
    );
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(
        !ws.diags.has_errors(),
        "sema errors: {:?}",
        ws.diags.items()
    );
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab");
    let mut sim = Simulator::new(&design);
    sim.set_verify_vm(true);
    sim.run_until(stop_ns * 1_000_000);
    (
        sim.state.exit_code,
        sim.state.errors,
        sim.state.output_lines.clone(),
    )
}

const SRC: &str = r#"
library ieee;
use ieee.std_logic_1164.all;

package p is
  procedure txn(signal clk : in std_logic; variable resp : out std_logic);
  procedure pub(
    signal clk : in std_logic;
    what : string := "";
    exp_slverr : std_logic := '0'
  );
end package p;

package body p is
  procedure p_note_slverr(
    resp : std_logic;
    exp_slverr : std_logic;
    addr : natural;
    what : string
  ) is
  begin
    if resp /= exp_slverr then
      report "pslverr mismatch" severity failure;
    end if;
    report "NOTE_SLVERR_OK " & what;
  end procedure p_note_slverr;

  procedure txn(signal clk : in std_logic; variable resp : out std_logic) is
  begin
    wait until rising_edge(clk);
    resp := '0';
  end procedure txn;

  procedure pub(
    signal clk : in std_logic;
    what : string := "";
    exp_slverr : std_logic := '0'
  ) is
    variable v_resp : std_logic;
  begin
    txn(clk, v_resp);
    p_note_slverr(v_resp, exp_slverr, 0, what);
  end procedure pub;
end package body p;

library ieee;
use ieee.std_logic_1164.all;
use work.p.all;

entity tb is
end entity tb;

architecture a of tb is
  signal clk : std_logic := '0';
begin
  clk <= not clk after 5 ns;
  process
  begin
    pub(clk, "hello");
    report "PRIV_CALL_OK";
    wait;
  end process;
end architecture a;
"#;

#[test]
fn package_body_private_proc_after_wait() {
    let (code, errs, lines) = run_sim(SRC, "tb", 100);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("PRIV_CALL_OK")),
        "lines={lines:?}"
    );
    assert!(
        lines.iter().any(|l| l.contains("NOTE_SLVERR_OK")),
        "lines={lines:?}"
    );
    assert!(
        !lines.iter().any(|l| l.contains("unresolved procedure call")),
        "lines={lines:?}"
    );
}


const SRC_AWAIT_RISING: &str = r#"
library ieee;
use ieee.std_logic_1164.all;

package tbfh is
  procedure await_rising(signal clk : in std_logic);
end package tbfh;
package body tbfh is
  procedure await_rising(signal clk : in std_logic) is
  begin
    wait until rising_edge(clk);
  end procedure await_rising;
end package body tbfh;

library ieee;
use ieee.std_logic_1164.all;
use work.tbfh.all;

package p is
  procedure txn(signal clk : in std_logic; variable resp : out std_logic);
  procedure pub(
    signal clk : in std_logic;
    what : string := "";
    exp_slverr : std_logic := '0'
  );
end package p;

package body p is
  procedure p_note_slverr(
    resp : std_logic;
    exp_slverr : std_logic;
    addr : natural;
    what : string
  ) is
  begin
    if resp /= exp_slverr then
      report "pslverr mismatch" severity failure;
    end if;
    report "NOTE_SLVERR_OK " & what;
  end procedure p_note_slverr;

  procedure txn(signal clk : in std_logic; variable resp : out std_logic) is
  begin
    await_rising(clk);
    resp := '0';
  end procedure txn;

  procedure pub(
    signal clk : in std_logic;
    what : string := "";
    exp_slverr : std_logic := '0'
  ) is
    variable v_resp : std_logic;
  begin
    txn(clk, v_resp);
    p_note_slverr(v_resp, exp_slverr, 0, what);
  end procedure pub;
end package body p;

library ieee;
use ieee.std_logic_1164.all;
use work.p.all;

entity tb is
end entity tb;

architecture a of tb is
  signal clk : std_logic := '0';
begin
  clk <= not clk after 5 ns;
  process
  begin
    pub(clk, "hello");
    report "PRIV_CALL_OK";
    wait;
  end process;
end architecture a;
"#;

#[test]
fn package_body_private_proc_after_foreign_await_rising() {
    let (code, errs, lines) = run_sim(SRC_AWAIT_RISING, "tb", 100);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("PRIV_CALL_OK")),
        "lines={lines:?}"
    );
    assert!(
        !lines.iter().any(|l| l.contains("unresolved procedure call")),
        "lines={lines:?}"
    );
}


const SRC_CONST_DEFAULT: &str = r#"
library ieee;
use ieee.std_logic_1164.all;

package p is
  constant c_ok : std_logic := '0';
  procedure txn(signal clk : in std_logic; variable resp : out std_logic);
  procedure pub(
    signal clk : in std_logic;
    what : string := "";
    exp_slverr : std_logic := c_ok
  );
end package p;

package body p is
  procedure p_note_slverr(
    resp : std_logic;
    exp_slverr : std_logic;
    addr : natural;
    what : string
  ) is
  begin
    if resp /= exp_slverr then
      report "pslverr mismatch" severity failure;
    end if;
    report "NOTE_SLVERR_OK " & what;
  end procedure p_note_slverr;

  procedure txn(signal clk : in std_logic; variable resp : out std_logic) is
  begin
    wait until rising_edge(clk);
    resp := '0';
  end procedure txn;

  procedure pub(
    signal clk : in std_logic;
    what : string := "";
    exp_slverr : std_logic := c_ok
  ) is
    variable v_resp : std_logic;
  begin
    txn(clk, v_resp);
    p_note_slverr(v_resp, exp_slverr, 0, what);
  end procedure pub;
end package body p;

library ieee;
use ieee.std_logic_1164.all;
use work.p.all;

entity tb is
end entity tb;

architecture a of tb is
  signal clk : std_logic := '0';
begin
  clk <= not clk after 5 ns;
  process
  begin
    pub(clk, "hello");
    report "PRIV_CALL_OK";
    wait;
  end process;
end architecture a;
"#;

#[test]
fn std_logic_const_default_is_logic_not_string() {
    let (code, errs, lines) = run_sim(SRC_CONST_DEFAULT, "tb", 100);
    assert_eq!(code, 0, "lines={lines:?}");
    assert_eq!(errs, 0, "lines={lines:?}");
    assert!(
        lines.iter().any(|l| l.contains("PRIV_CALL_OK")),
        "lines={lines:?}"
    );
    assert!(
        !lines.iter().any(|l| l.contains("unresolved procedure call")),
        "lines={lines:?}"
    );
}

