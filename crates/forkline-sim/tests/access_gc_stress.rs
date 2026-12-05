//! Access-heap GC stress: `FORKLINE_ACCESS_GC_STRESS` forces a collection on every `new`, so any
//! in-flight temporary that is not a GC root is freed and the assertions fail. Every test in this
//! binary runs stressed on both the VM and the eval-only interpreter.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;

fn enable_stress() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    // SAFETY: set once before any simulator (and so any AccessHeap) is created in this binary.
    ONCE.call_once(|| unsafe { std::env::set_var("FORKLINE_ACCESS_GC_STRESS", "1") });
}

/// GC stress: collect on every `new` and check in-flight temporaries survive.
fn gc_stress(src: &str, top: &str) {
    enable_stress();
    for eval_only in [false, true] {
        let mut db = SourceDb::new();
        let fid = db.add_file("gc.vhd", src.to_string());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "parse: {:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, top, &ElabOptions::new())
            .unwrap_or_else(|d| panic!("elab: {:?}", d.items()));
        let mut sim = if eval_only { Simulator::new_eval_only(&design) } else { Simulator::new(&design) };
        sim.set_quiet(true);
        sim.run_until(1_000_000_000);
        assert_eq!(sim.state.errors, 0, "eval_only={eval_only}: {:?}", sim.state.output_lines);
        if sim.state.heap.gc_always {
            assert!(sim.state.heap.gc_runs >= 3, "eval_only={eval_only}: GC barely ran ({})", sim.state.heap.gc_runs);
        }
        assert!(!sim.state.stopped || sim.state.exit_code == 0, "eval_only={eval_only} stopped: {:?}", sim.state.output_lines);
    }
}

const GC_TYPES: &str = r#"
  type int_ptr is access integer;
  type node; type node_ptr is access node;
  type node is record v : integer; next_n : node_ptr; end record;
  type two is record a : int_ptr; b : int_ptr; end record;
  type ptr_arr is array (0 to 2) of int_ptr;
"#;

#[test]
fn gc_stress_function_args_and_nested_new() {
    let src = format!(r#"
entity gcs1 is end entity;
architecture t of gcs1 is
{GC_TYPES}
  function f(a : node_ptr; b : node_ptr) return node_ptr is
  begin
    assert a.v = 1 and b.v = 2;
    return a;
  end function;
  function mk(x : integer) return node_ptr is
  begin
    return new node'(v => x, next_n => null);
  end function;
begin
  process is
    variable p, q : node_ptr;
  begin
    p := f(new node'(v => 1, next_n => null), new node'(v => 2, next_n => null));
    assert p.v = 1;
    q := new node'(v => 5, next_n => new node'(v => 6, next_n => new node'(v => 7, next_n => null)));
    assert q.v = 5 and q.next_n.v = 6 and q.next_n.next_n.v = 7;
    p := f(mk(1), mk(2));
    assert p.v = 1;
    q := new node'(v => mk(3).v, next_n => mk(4));
    assert q.v = 3 and q.next_n.v = 4;
    wait;
  end process;
end architecture;
"#);
    gc_stress(&src, "gcs1");
}

#[test]
fn gc_stress_record_array_aggregates_and_locals() {
    let src = format!(r#"
entity gcs2 is end entity;
architecture t of gcs2 is
{GC_TYPES}
begin
  process is
    variable r : two;
    variable arr : ptr_arr;
    variable keep : node_ptr;
  begin
    r := (a => new integer'(11), b => new integer'(22));
    assert r.a.all = 11 and r.b.all = 22;
    arr := (new integer'(1), new integer'(2), new integer'(3));
    assert arr(0).all = 1 and arr(1).all = 2 and arr(2).all = 3;
    keep := new node'(v => 9, next_n => null);
    r.a := new integer'(33);
    arr(1) := new integer'(44);
    assert keep.v = 9 and r.a.all = 33 and r.b.all = 22 and arr(1).all = 44 and arr(2).all = 3;
    wait for 1 ns;
    assert keep.v = 9 and r.b.all = 22;
    wait;
  end process;
end architecture;
"#);
    gc_stress(&src, "gcs2");
}

#[test]
fn gc_stress_out_params_and_nested_procedures() {
    let src = format!(r#"
entity gcs3 is end entity;
architecture t of gcs3 is
{GC_TYPES}
  procedure fill(variable p : inout node_ptr; variable r : out two; n : integer) is
    variable tmp : node_ptr;
  begin
    tmp := new node'(v => n, next_n => p);
    r := (a => new integer'(n), b => new integer'(n + 1));
    p := new node'(v => n + 100, next_n => tmp);
    assert r.a.all = n and r.b.all = n + 1;
  end procedure;
  procedure waiter(variable p : inout node_ptr) is
  begin
    p := new node'(v => 77, next_n => p);
    wait for 1 ns;
    p := new node'(v => 78, next_n => p);
  end procedure;
begin
  process is
    variable p : node_ptr;
    variable r : two;
  begin
    for i in 1 to 5 loop
      fill(p, r, i);
      assert r.a.all = i and r.b.all = i + 1 and p.v = i + 100;
    end loop;
    waiter(p);
    assert p.v = 78 and p.next_n.v = 77;
    wait;
  end process;
end architecture;
"#);
    gc_stress(&src, "gcs3");
}

#[test]
fn gc_stress_protected_methods_and_shared_state() {
    let src = format!(r#"
entity gcs4 is end entity;
architecture t of gcs4 is
{GC_TYPES}
  type holder is protected
    procedure push(x : integer);
    impure function top return integer;
  end protected;
  type holder is protected body
    variable head : node_ptr;
    procedure push(x : integer) is
      variable tmp : node_ptr;
    begin
      tmp := new node'(v => x, next_n => head);
      head := new node'(v => x, next_n => tmp);
    end procedure;
    impure function top return integer is
    begin
      return head.v;
    end function;
  end protected body;
  shared variable h : holder;
begin
  process is
    variable ip : int_ptr;
  begin
    for i in 1 to 20 loop
      h.push(i);
      ip := new integer'(i);
      assert h.top = i and ip.all = i;
    end loop;
    wait;
  end process;
end architecture;
"#);
    gc_stress(&src, "gcs4");
}

#[test]
fn gc_stress_function_loops_and_waits_in_callees() {
    let src = format!(r#"
entity gcs5 is end entity;
architecture t of gcs5 is
{GC_TYPES}
  function chain(n : integer) return node_ptr is
    variable h : node_ptr := null;
  begin
    for i in 1 to n loop
      h := new node'(v => i, next_n => h);
    end loop;
    return h;
  end function;
  procedure grow(variable p : inout node_ptr; n : integer) is
    variable keep : node_ptr;
  begin
    keep := new node'(v => 1000, next_n => null);
    for i in 1 to n loop
      p := new node'(v => i, next_n => p);
      wait for 1 ns;
    end loop;
    assert keep.v = 1000;
  end procedure;
begin
  process is
    variable c, p : node_ptr;
    variable cnt : integer;
  begin
    c := chain(10);
    assert c.v = 10 and c.next_n.v = 9;
    grow(p, 4);
    assert p.v = 4 and p.next_n.v = 3 and p.next_n.next_n.next_n.v = 1;
    c := null;
    for i in 1 to 50 loop
      c := new node'(v => i, next_n => null);
    end loop;
    assert c.v = 50 and p.v = 4;
    wait;
  end process;
end architecture;
"#);
    gc_stress(&src, "gcs5");
}
