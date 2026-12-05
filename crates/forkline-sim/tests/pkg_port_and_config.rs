//! Package signals used as port actuals, and `use configuration` bindings
//! of generate/block implicit instances (VESTS tc849 family). Elab-only wiring;
//! no per-cycle cost.

use forkline_base::SourceDb;
use forkline_elab::{elaborate, ElabOptions};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn run(top: &str, src: &str, eval_only: bool) -> (usize, Vec<String>) {
    let mut db = SourceDb::new();
    let fid = db.add_file("c.vhd", src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    assert!(!ws.diags.has_errors(), "{:?}", ws.diags.items());
    let design = elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab");
    let mut sim = if eval_only {
        Simulator::new_eval_only(&design)
    } else {
        Simulator::new(&design)
    };
    sim.run_until(10_000_000_000);
    (sim.state.errors, sim.state.output_lines.clone())
}

fn check(top: &str, src: &str, want: &[&str]) {
    let (e_vm, vm) = run(top, src, false);
    let (e_ev, ev) = run(top, src, true);
    assert_eq!(vm, ev, "VM vs eval-only output differs");
    assert_eq!((e_vm, e_ev), (0, 0), "{vm:?}");
    for w in want {
        assert!(vm.iter().any(|l| l.contains(w)), "missing `{w}` in {vm:?}");
    }
}

const BUF: &str = r#"
entity buf is
  port (i : in bit; o : out bit);
end;
architecture behav of buf is
begin
  o <= i;
end;
"#;

/// Package scalar signals as port actuals (default binding, entity top).
#[test]
fn package_scalar_signals_through_port_map() {
    let src = format!(
        r#"
package p is
  signal a, b, c : bit;
end;
{BUF}
use work.p.all;
entity tb is
end;
architecture a of tb is
  component buf port (i : in bit; o : out bit); end component;
begin
  a <= '1';
  u0: buf port map (a, b);
  u1: buf port map (b, c);
  p1: process
  begin
    wait for 1 ns;
    assert a = c report "pkg scalar chain failed" severity failure;
    report "pkg-scalar-ok";
    wait;
  end process;
end;
"#
    );
    check("tb", &src, &["pkg-scalar-ok"]);
}

/// Indexed package array signals through a generate port map (default binding).
#[test]
fn package_indexed_signals_through_generate_port_map() {
    let src = format!(
        r#"
package p is
  signal s : bit_vector(0 to 2);
end;
{BUF}
use work.p.all;
entity tb is
end;
architecture a of tb is
  component buf port (i : in bit; o : out bit); end component;
begin
  s(0) <= '1';
  g: for k in 0 to 1 generate
    u: buf port map (s(k), s(k+1));
  end generate;
  p1: process
  begin
    wait for 1 ns;
    assert s(0) = s(2) report "pkg generate chain failed" severity failure;
    report "pkg-generate-ok";
    wait;
  end process;
end;
"#
    );
    check("tb", &src, &["pkg-generate-ok"]);
}

/// `use configuration` of implicit generate blocks, local signals (entity is not the config name).
#[test]
fn use_configuration_binds_generate_instances() {
    let src = format!(
        r#"
{BUF}
configuration bufcfg of buf is
  for behav
  end for;
end;

entity tb is
end;
architecture a of tb is
  component buf port (i : in bit; o : out bit); end component;
  signal s : bit_vector(0 to 2);
begin
  s(0) <= '1';
  g: for k in 0 to 1 generate
    u: buf port map (s(k), s(k+1));
  end generate;
  p1: process
  begin
    wait for 1 ns;
    assert s(0) = s(2) report "use-config generate chain failed" severity failure;
    report "use-config-ok";
    wait;
  end process;
end;
configuration tbcfg of tb is
  for a
    for g
      for u:buf use configuration work.bufcfg;
      end for;
    end for;
  end for;
end;
"#
    );
    check("tbcfg", &src, &["use-config-ok"]);
}

/// tc849 shape: package signals through a block + generate, bound with `use configuration`.
#[test]
fn package_signals_through_configured_generate_block() {
    let src = format!(
        r#"
package p is
  signal s : bit_vector(0 to 2);
end;
{BUF}
configuration bufcfg of buf is
  for behav
  end for;
end;

use work.p.all;
entity tb is
end;
architecture a of tb is
  component buf port (i : in bit; o : out bit); end component;
begin
  s(0) <= '1';
  k: block
  begin
    g: for idx in 0 to 1 generate
      u: buf port map (s(idx), s(idx+1));
    end generate;
  end block;
  p1: process
  begin
    wait for 1 ns;
    assert s(0) = s(2) report "pkg+cfg chain failed" severity failure;
    report "pkg-cfg-ok";
    wait;
  end process;
end;
configuration tbcfg of tb is
  for a
    for k
      for g
        for u:buf use configuration work.bufcfg;
        end for;
      end for;
    end for;
  end for;
end;
"#
    );
    check("tbcfg", &src, &["pkg-cfg-ok"]);
}
