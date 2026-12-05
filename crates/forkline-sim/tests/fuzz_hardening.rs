//! M18 Zero-Panic Frontend, Waveform/Replay Parser Fuzzing & Watchdog Hardening Suite.
//!
//! Deterministic, zero-external-dependency fuzzing and DoS resilience tests:
//!   1. 1,500+ adversarial & mutated VHDL inputs through Lexer + Parser + Lossless CST Roundtrip
//!      + HIR Lowerer + Sema + Elaborator (0 panics, 0 stack overflows, 100% lossless roundtrip).
//!   2. 300+ adversarial / truncated / malformed VCD, CSV, and `probe-capture-1` JSON inputs
//!      through `forkline_sim::hw_replay` parsers (0 panics, 0 hangs).
//!   3. Resource/DoS watchdog tests: infinite loops in both Bytecode VM and wait-driven EvalCtx,
//!      plus runaway `access` heap allocations -> fail loudly and halt cleanly.

use forkline_base::SourceDb;
use forkline_elab::{ElabOptions, elaborate};
use forkline_sema::SemaWorkspace;
use forkline_sim::Simulator;
use forkline_sim::hw_replay::{parse_capture_json, parse_csv_capture, parse_vcd_capture};

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn range(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }
}

const VHDL_TOKENS: &[&str] = &[
    "library", "ieee", "use", "work", "all", "entity", "architecture", "of", "is", "begin",
    "end", "package", "body", "process", "signal", "variable", "constant", "type", "subtype",
    "record", "array", "range", "to", "downto", "port", "generic", "map", "in", "out", "inout",
    "if", "then", "elsif", "else", "case", "case?", "when", "others", "loop", "for", "while",
    "next", "exit", "wait", "until", "after", "transport", "reject", "inertial", "return",
    "function", "procedure", "impure", "protected", "shared", "access", "new", "null", "alias",
    "generate", "assert", "report", "severity", "force", "release", "and", "or", "xor", "nand",
    "nor", "xnor", "not", "abs", "mod", "rem", "sll", "srl", "rol", "ror", "std_logic",
    "std_logic_vector", "unsigned", "signed", "integer", "boolean", "a", "b", "clk", "0", "1",
    "42", "x\"A5\"", "\"1010\"", "'1'", "'0'", "'-'", "(", ")", ";", ":", ",", ".", "=>", "<=",
    ":=", "=", "/=", "<", ">", "+", "-", "*", "/", "&", "|", "'", "?", "-- cmt\n", "/* blk */",
    "\n", " ", "\t", "\0",
];

const SEED_SNIPPETS: &[&str] = &[
    "library ieee; use ieee.std_logic_1164.all; entity e is port(a:in std_logic; b:out std_logic); end; architecture r of e is begin b <= not a; end;",
    "entity f is end; architecture a of f is signal x : integer := 0; begin process(x) begin if x > 0 then x <= x - 1; end if; end process; end;",
    "package p is type t is (S0, S1, S2); function g(x:integer) return integer; end; package body p is function g(x:integer) return integer is begin return x+1; end; end;",
    "entity g is generic(N:integer:=4); end; architecture a of g is begin gl: for i in 0 to N-1 generate end generate; end;",
];

fn run_frontend_pipeline(src: &str, name: &str) {
    let mut db = SourceDb::new();
    let fid = db.add_file(name.to_owned(), src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    // Invariant 1: lossless CST round-trip MUST hold on 100% of inputs, even total garbage!
    let reconstructed = parsed.tree.reconstruct_text(src);
    assert_eq!(
        reconstructed, src,
        "lossless CST round-trip violated on `{name}` (len={})",
        src.len()
    );
    // Invariant 2: HIR lowering + Sema + Elaboration must NEVER panic!
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    let _ = elaborate(&mut ws, &db, "e", &ElabOptions::new());
}

#[test]
fn fuzz_frontend_1500_random_token_soup_and_mutated_vhdl_lossless_no_panic() {
    let mut rng = Rng::new(0xF02C_11AE_5EED_0018);

    // 1. 600 random token-soup VHDL programs
    for i in 0..600 {
        let n_toks = 1 + rng.range(48);
        let mut s = String::with_capacity(n_toks * 6);
        for _ in 0..n_toks {
            s.push_str(VHDL_TOKENS[rng.range(VHDL_TOKENS.len())]);
            if rng.range(3) != 0 {
                s.push(' ');
            }
        }
        run_frontend_pipeline(&s, &format!("soup_{i}.vhd"));
    }

    // 2. 500 byte/slice mutations and truncations of valid VHDL seeds
    for i in 0..500 {
        let base = SEED_SNIPPETS[rng.range(SEED_SNIPPETS.len())];
        let mut bytes = base.as_bytes().to_vec();
        let ops = 1 + rng.range(8);
        for _ in 0..ops {
            match rng.range(5) {
                0 if !bytes.is_empty() => {
                    // Truncate
                    let cut = rng.range(bytes.len());
                    bytes.truncate(cut);
                }
                1 if !bytes.is_empty() => {
                    // Replace random byte with ASCII/control/punct
                    let pos = rng.range(bytes.len());
                    bytes[pos] = (rng.next_u64() & 0x7F) as u8;
                }
                2 => {
                    // Insert random token
                    let pos = rng.range(bytes.len() + 1);
                    let tok = VHDL_TOKENS[rng.range(VHDL_TOKENS.len())].as_bytes();
                    bytes.splice(pos..pos, tok.iter().copied());
                }
                3 if bytes.len() > 2 => {
                    // Delete random slice
                    let a = rng.range(bytes.len());
                    let b = (a + 1 + rng.range(16)).min(bytes.len());
                    bytes.drain(a..b);
                }
                _ => {
                    // Duplicate slice
                    if !bytes.is_empty() && bytes.len() < 4096 {
                        let a = rng.range(bytes.len());
                        let b = (a + 1 + rng.range(12)).min(bytes.len());
                        let chunk = bytes[a..b].to_vec();
                        bytes.extend_from_slice(&chunk);
                    }
                }
            }
        }
        let s = String::from_utf8_lossy(&bytes).into_owned();
        run_frontend_pipeline(&s, &format!("mut_{i}.vhd"));
    }

    // 3. 400 raw random UTF-8 / control / punctuation strings
    let alphabet = "abcdefghijklmnopqrstuvwxyz0123456789()[]{}<>:=;,'\"-+/\\*?&|!@# \t\r\n\0";
    let ab = alphabet.as_bytes();
    for i in 0..400 {
        let len = rng.range(160);
        let mut s = String::with_capacity(len);
        for _ in 0..len {
            s.push(ab[rng.range(ab.len())] as char);
        }
        run_frontend_pipeline(&s, &format!("raw_{i}.vhd"));
    }

    // 4. Adversarial nesting & pathological lexer/parser patterns (must cap cleanly, 0 stack overflow!)
    let adversarial = [
        format!("entity e is end; architecture a of e is signal x:integer:={}1{}; begin end;", "(".repeat(600), ")".repeat(600)),
        format!("entity e is end; architecture a of e is begin {} end;", "if a = '1' then ".repeat(400)),
        format!("entity e is end; architecture a of e is begin {} end;", "g: if true generate ".repeat(400)),
        format!("entity e is end; architecture a of e is begin process begin {} end process; end;", "loop ".repeat(400)),
        "\"unterminated string literal\0with nul".to_owned(),
        "/* unterminated block comment /* nested".to_owned(),
        "\\unterminated extended ident\n".to_owned(),
        "16#FFFF_FFFF_FFFF_FFFF_FFFF_FFFF#e999999".to_owned(),
        "x\"ZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZ\"".to_owned(),
        "".to_owned(),
        "\0\0\0\0".to_owned(),
    ];
    for (i, case) in adversarial.iter().enumerate() {
        run_frontend_pipeline(case, &format!("adv_{i}.vhd"));
    }
}

#[test]
fn fuzz_hw_replay_vcd_csv_json_parsers_no_panic() {
    let mut rng = Rng::new(0xC0DE_BA5E_1076_2008);

    let vcd_seeds = [
        "$timescale 1ns $end\n$scope module top $end\n$var wire 1 ! clk $end\n$var wire 8 \" data $end\n$upscope $end\n$enddefinitions $end\n#0\n0!\nb00001111 \"\n#10\n1!\nb10101010 \"\n",
        "$timescale 999999999999999999999999999999s $end\n$var wire 999999999 ! big $end\n$enddefinitions $end\n#99999999999999999999999\nb1010 !\n",
        "$timescale\n$scope\n$var\n#abc\nb\nrNaN !\n",
    ];
    let csv_seeds = [
        "time_ns,clk,data\n0,0,0x00\n10,1,0xA5\n20,0,0xFF\n",
        "sample,a,b,c\n0,1,0\n1,X,Z,1,EXTRA\n-5,bad,\n",
        ",,,,\n\"unterminated\n\0\0\0",
    ];
    let json_seeds = [
        r#"{"format":"probe-capture-1","tick_fs":1000000,"end_fs":2000000,"signals":{"clk":{"width":1,"changes":[[0,"0"],[1000000,"1"]]}}}"#,
        r#"{"format":"probe-capture-1","signals":{"bad":{"width":-5,"changes":[["nope",123],[]]}}}"#,
        r#"{{{{[[[[""""null true false 1e999999"#,
    ];

    for seed in vcd_seeds {
        let _ = parse_vcd_capture(seed, "seed.vcd", None);
    }
    for seed in csv_seeds {
        let _ = parse_csv_capture(seed, "seed.csv", 1_000_000);
    }
    for seed in json_seeds {
        let _ = parse_capture_json(seed, "seed.json");
    }

    // 300 mutated/random inputs across VCD, CSV, and JSON parsers
    for i in 0..100 {
        let mut s = vcd_seeds[i % vcd_seeds.len()].as_bytes().to_vec();
        let cut = rng.range(s.len().max(1));
        if rng.range(2) == 0 {
            s.truncate(cut);
        } else if !s.is_empty() {
            let p = rng.range(s.len());
            s[p] = (rng.next_u64() & 0x7F) as u8;
        }
        let text = String::from_utf8_lossy(&s);
        let _ = parse_vcd_capture(&text, "fuzz.vcd", None);

        let mut c = csv_seeds[i % csv_seeds.len()].as_bytes().to_vec();
        if !c.is_empty() {
            let p = rng.range(c.len());
            c[p] = (rng.next_u64() & 0x7F) as u8;
        }
        let _ = parse_csv_capture(&String::from_utf8_lossy(&c), "fuzz.csv", 1_000_000);

        let mut j = json_seeds[i % json_seeds.len()].as_bytes().to_vec();
        if !j.is_empty() {
            let p = rng.range(j.len());
            j[p] = (rng.next_u64() & 0x7F) as u8;
        }
        let _ = parse_capture_json(&String::from_utf8_lossy(&j), "fuzz.json");
    }
}

#[test]
fn watchdog_halts_infinite_loops_in_vm_and_eval_and_runaway_heap() {
    let elab_one = |src: &str, top: &str| {
        let mut db = SourceDb::new();
        let fid = db.add_file(format!("{top}.vhd"), src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        elaborate(&mut ws, &db, top, &ElabOptions::new()).unwrap()
    };

    // 1. Infinite `while true loop` inside a bytecode-compiled clocked process -> VM step watchdog!
    let vm_inf = r#"
library ieee;
use ieee.std_logic_1164.all;
entity tb_vm_inf is end entity;
architecture sim of tb_vm_inf is
  signal clk : std_logic := '0';
  signal cnt : integer := 0;
begin
  clk <= not clk after 5 ns;
  process(clk)
    variable n : integer := 0;
  begin
    if rising_edge(clk) then
      while n >= 0 loop
        n := n + 1;
      end loop;
      cnt <= n;
    end if;
  end process;
end architecture;
"#;
    let d1 = elab_one(vm_inf, "tb_vm_inf");
    let mut s1 = Simulator::new(&d1);
    s1.state.max_loop_iters = 5_000;
    s1.run_until(100_000_000);
    assert!(s1.state.stopped, "VM infinite loop must halt");
    assert!(s1.state.errors > 0, "VM infinite loop must report error");

    // 2. Infinite `while true loop` inside a wait-driven EvalCtx process -> EvalCtx step watchdog!
    let eval_inf = r#"
entity tb_eval_inf is end entity;
architecture sim of tb_eval_inf is
begin
  process
    variable k : integer := 0;
  begin
    wait for 1 ns;
    while true loop
      k := k + 1;
    end loop;
  end process;
end architecture;
"#;
    let d2 = elab_one(eval_inf, "tb_eval_inf");
    let mut s2 = Simulator::new(&d2);
    s2.state.max_loop_iters = 5_000;
    s2.run_until(100_000_000);
    assert!(s2.state.stopped, "EvalCtx infinite loop must halt");
    assert!(s2.state.errors > 0, "EvalCtx infinite loop must report error");

    // 3. Runaway `access` heap allocation -> AccessHeap::max_cells guard halts cleanly without OOM!
    let heap_bomb = r#"
entity tb_heap_bomb is end entity;
architecture sim of tb_heap_bomb is
  type node;
  type t_ptr is access node;
  type node is record
    v    : integer;
    next_n : t_ptr;
  end record;
begin
  process
    variable p : t_ptr;
  begin
    wait for 1 ns;
    -- Reachable chain: a leak-free GC must still hit the max_cells guard.
    for i in 1 to 1000 loop
      p := new node'(v => i, next_n => p);
    end loop;
    wait;
  end process;
end architecture;
"#;
    let d3 = elab_one(heap_bomb, "tb_heap_bomb");
    let mut s3 = Simulator::new(&d3);
    s3.state.heap.max_cells = 64;
    s3.run_until(100_000_000);
    assert!(s3.state.stopped, "runaway heap allocation must halt");
    assert!(s3.state.errors > 0, "runaway heap allocation must report error");
    assert!(s3.state.heap.live_count() <= 64);
}

fn elab_result(src: &str) -> Result<(), String> {
    let mut db = SourceDb::new();
    let fid = db.add_file("nest.vhd".to_owned(), src.to_owned());
    let parsed = forkline_syntax::parse(fid, src);
    let mut ws = SemaWorkspace::new();
    ws.add_parsed_file("work", &parsed.tree, src);
    ws.analyze_all();
    elaborate(&mut ws, &db, "e", &ElabOptions::new())
        .map(|_| ())
        .map_err(|d| format!("{d:?}"))
}

#[test]
fn deep_generate_nesting_is_a_clean_diagnostic_not_a_stack_overflow() {
    let nest = |n: usize| {
        format!(
            "entity e is end; architecture a of e is begin {} {} end;",
            (0..n).map(|i| format!("g{i}: if true generate ")).collect::<String>(),
            "end generate; ".repeat(n)
        )
    };
    // Runs on the default 2 MiB test thread stack (debug build).
    let deep = elab_result(&nest(400)).expect_err("400-deep nesting must be rejected");
    assert!(deep.contains("E_ELAB_NESTING"), "{deep}");
    let ok = elab_result(&nest(forkline_elab::MAX_CONC_NESTING - 1));
    assert!(ok.as_ref().map_or_else(|e| !e.contains("E_ELAB_NESTING"), |_| true), "{ok:?}");
}
