use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use forkline_base::{Json, SourceDb};
use forkline_elab::{ElabOptions, elaborate, to_static_model_json};
use forkline_sema::{ConstVal, SemaWorkspace};
use forkline_mcp::McpServer;
mod cache;
mod cmd_cert;
mod cmd_chaos;
mod cmd_cov;
mod cmd_debug;
mod cmd_formal;
mod cmd_fuzz;
mod cmd_mine;
mod cmd_tvr;
mod manifest;

use cache::{CachedFileEntry, DiskCache, cmd_cache};
use cmd_cert::cmd_cert;
use cmd_chaos::{cmd_cdc, cmd_chaos};

use cmd_cov::{cmd_cov, cmd_test};
use cmd_debug::{cmd_diff, cmd_fault, cmd_fix, cmd_mutate, cmd_slice, cmd_why};
use cmd_formal::{cmd_atpg, cmd_close, cmd_eq, cmd_formal};
use cmd_fuzz::cmd_fuzz;
use cmd_mine::{cmd_hw_replay, cmd_mine};
use cmd_tvr::cmd_tvr;
use forkline_sim::{
    FstWriter, Simulator, StopReason, VcdWriter, WaveRingBuffer, write_coverage_json,
};
use manifest::{LibrarySpec, ProjectManifest, path_matches_exclude};

fn main() -> ExitCode {
    std::thread::Builder::new()
        .name("forkline-main".to_owned())
        .stack_size(forkline_sim::state::CLI_STACK_BYTES)
        .spawn(cli_main)
        .expect("failed to spawn forkline main thread")
        .join()
        .unwrap_or(ExitCode::FAILURE)
}

fn cli_main() -> ExitCode {
    // This thread has a CLI_STACK_BYTES stack (see `main`): allow deep legal recursion.
    forkline_sim::state::set_thread_max_call_depth(forkline_sim::state::CLI_MAX_CALL_DEPTH);
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        print_usage();
        return ExitCode::SUCCESS;
    }
    if args[0] == "help" {
        if let Some(sub) = args.get(1) {
            return print_subcommand_help(sub, &args[2..]);
        }
        print_usage();
        return ExitCode::SUCCESS;
    }
    if args[0] == "--tbf-abi" {
        println!("{}", forkline_sim::format_tbf_abi_discovery());
        return ExitCode::SUCCESS;
    }
    if matches!(args[0].as_str(), "--version" | "-V") {
        println!("forkline {} +tbf-abi", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }
    if args[1..]
        .iter()
        .take_while(|a| a.as_str() != "--")
        .any(|a| a == "-h" || a == "--help")
    {
        return print_subcommand_help(&args[0], &args[1..]);
    }

    match args[0].as_str() {
        "parse" => cmd_parse(&args[1..]),
        "check" => cmd_check(&args[1..]),
        "elab" => cmd_elab(&args[1..], ElabMode::Summary),
        "tree" => cmd_elab(&args[1..], ElabMode::Tree),
        "static-model" => cmd_elab(&args[1..], ElabMode::StaticModel),
        "sim" => cmd_sim(&args[1..]),
        "test" => cmd_test(&args[1..]),
        "fault" => cmd_fault(&args[1..]),
        "fuzz" => cmd_fuzz(&args[1..]),
        "cert" => cmd_cert(&args[1..]),
        "chaos" => cmd_chaos(&args[1..]),
        "cdc" => cmd_cdc(&args[1..]),
        "mine" => cmd_mine(&args[1..]),
        "hw-replay" => cmd_hw_replay(&args[1..]),
        "slice" => cmd_slice(&args[1..]),
        "diff" => cmd_diff(&args[1..]),
        "why" | "whatif" => cmd_why(&args[1..]),
        "fix" => cmd_fix(&args[1..]),
        "mutate" => cmd_mutate(&args[1..]),
        "cov" => cmd_cov(&args[1..]),
        "formal" => cmd_formal(&args[1..]),
        "eq" => cmd_eq(&args[1..]),
        "atpg" => cmd_atpg(&args[1..]),
        "close" => cmd_close(&args[1..]),
        "tvr" => cmd_tvr(&args[1..]),
        "aot" => cmd_aot(&args[1..]),
        "cache" => cmd_cache(&args[1..]),
        "mcp" => cmd_mcp(&args[1..]),
        other => {
            eprintln!("forkline: unknown subcommand `{other}`");
            print_usage();
            ExitCode::FAILURE
        }
    }
}

fn print_usage() {
    eprintln!(
        "forkline — clean-room Rust VHDL-2008 compiler & verification engine\n\n\
         Common flags: [--manifest FILE] [--lib NAME=PATH] [--exclude GLOB] [-gNAME=VAL] [--arch ARCH] [--strict-entities] [--relaxed] [--json]\n\n\
         Commands:\n\
           forkline parse [--cache|--no-cache] [--exclude GLOB] [--json] <file-or-dir>...\n\
           forkline check [--top <ENTITY>] [--permissive-sema] [--exclude GLOB] [--json] <file-or-dir>...\n\
           forkline elab --top <ENTITY> [-gNAME=VAL] [--json] <file-or-dir>...\n\
           forkline tree --top <ENTITY> [-gNAME=VAL] <file-or-dir>...\n\
           forkline static-model --top <ENTITY> [-gNAME=VAL] [--pretty] <file-or-dir>...\n\
           forkline sim --top <TB> [--stop <TIME>] [--fail-on-timeout] [--require-finish] [--wave <out.fst|out.vcd>] [--fst <out.fst>] [--wave-scope <SCOPE>] [--wave-from <TIME>] [--wave-on-error <out.vcd>] [--wave-window N] [--provenance] [--verify-vm] [--vm-stats] [--permissive] [--relaxed] [--cov out.fcov.json] [--json] <file-or-dir>...\n\
           forkline test [-j N] [--filter SUBSTR|GLOB] [--pattern GLOB] [--top TB1,TB2] [--stop <TIME>] [--fail-on-timeout] [--require-finish] [--verbose] [--strict-entities] [--json] <file-or-dir>...\n\
           forkline fault --top <TB> [--scope <PATH>] [--at TIME1,TIME2] [--stop <TIME>] [--model seu|mbu2|set:2ns|sa0|sa1] [--coi-prune] [--formal-prove [z3]] [--formal-dut ENT] [--manifest-out out.json] [--csv out.csv] [--html out.html] [-j N] <files>\n\
           forkline fuzz --top <DUT> [--budget 5s] [--iters N] [--xguard] [--target PATH=VAL] [--emit-tb out.vhd] [--emit-wave out.fst] [--cov out.fcov.json] [-j N] [--json] <files>\n\
           forkline cert [pack|verify|check] --plan <safety_plan.toml> --out <bundle_dir> [--oracle questa|nvc|both] [--require-verified] [--json] <files>\n\
           forkline chaos --top <TB> [--scope PATH] [--at TIME] [--stop TIME] [--xprop] [--rdw] [--seeds N] [--qual DATA=QUAL[:0|1]] [--json] <files>\n\
           forkline cdc --top <DUT|TB> [--related-clocks A:B] [--sdc FILE] [--waive GLOB] [--async-inputs] [--json] <files>\n\
           forkline mine --top <TB> [--scope PATH] [--start TIME] [--stop TIME] [--rank-mutants] [--emit-hw-monitor out.vhd] [--top-n N] [-o mine.json] [--json] <files>\n\
           forkline hw-replay --capture <file.vcd|csv|json> [--top <DUT>] [--scope S] [--start TIME] [--map CAP=PORT] [--emit-tb tb.vhd] [--json] <files>\n\
           forkline slice --top <TB> --sig <PATH> [--at TIME] [--stop TIME] [--depth N] [--inject PATH --bit N --at-inject TIME] [--json] <files>\n\
           forkline diff --top <TB> --inject PATH [--bit N] --at TIME --stop TIME [--sig PATH] [--json] <files>\n\
           forkline why --top <TB> [--scope PATH] [--sig PATH] [--whatif SIG=VAL@TIME[..REL]] [--emit-wave diff.vcd] [--stop TIME] [--json] <files>\n\
           forkline fix --top <TB|DUT> [--psl --solve z3 --cycles 6] [--scope PATH] [--apply] [--all] [--json] <files>\n\
           forkline mutate --top <TB> [--dut <DUT> --elim-equiv [z3]] [--min-score PCT] [-j N] [--json] <files>\n\
           forkline cov merge <in1.fcov.json> <in2.fcov.json>... -o <merged.fcov.json>\n\
           forkline cov report <file.fcov.json> [--waivers w.json] [--lcov out.info] [--cobertura out.xml] [--uncovered] [--json]\n\
           forkline formal --top <DUT> [--cycles 10] [--clock SIG] [--prove] [--from-sim-cycles N] [--strict|--allow-partial] [--btor2 out.btor2] [--target PATH=VAL] [--psl] [--solve [z3|bitwuzla|cvc5]] [--verify-witness] [-o out.smt2] [--json] <files>\n\
           forkline eq --ref <REF> --impl <IMPL> [--cycles 10] [--prove] [--solve z3|bitwuzla|cvc5] [--output PORT] [-o miter.smt2] [--json] <files>\n\
           forkline atpg --top <DUT> [--models sa0,sa1,seu] [--cycles 6] [--prove] [--solve z3|bitwuzla|cvc5] [--signals SIG] [--outputs PORT] [--emit-tb out.vhd] [--json] <files>\n\
           forkline close --cov <file.fcov.json> --top <DUT> [--cycles 10] [--solve [z3|bitwuzla|cvc5]] [--out-dir DIR] [--json] <files>\n\
           forkline tvr [--corpus corpus] [--require-solvers] [--out tvr.json] [--html tvr.html] [--json]\n\
           forkline aot --top <DUT> [-o out.c] [--json] <files>\n\
           forkline cache [status|clean] [--json]\n\
           forkline mcp [--root <DIR>] [--max-sessions N]\n\n\
         Run `forkline <command> --help` for detailed subcommand options."
    );
}

fn print_subcommand_help(cmd: &str, sub_args: &[String]) -> ExitCode {
    let sub = sub_args
        .iter()
        .find(|a| !a.starts_with('-'))
        .map(String::as_str);
    let msg = match (cmd, sub) {
        ("parse", _) => {
            "Usage: forkline parse [OPTIONS] <file-or-dir>...\n\n\
             Parse VHDL-93/2008 source files and verify lossless CST round-tripping.\n\n\
             Options:\n  \
               --cache / --no-cache   Enable/disable SHA-256 disk parse cache\n  \
               --exclude <GLOB>       Exclude matching files (e.g. \"synth/**\", \"*_synth.vhd\")\n  \
               --manifest <FILE>      Load project settings from forkline.toml\n  \
               --json                 Emit machine-readable JSON diagnostics"
        }
        ("check", _) => {
            "Usage: forkline check [OPTIONS] <file-or-dir>...\n\n\
             Analyze VHDL packages, entities, architectures, and optional top elaboration.\n\n\
             Options:\n  \
               --top <ENTITY>         Also elaborate <ENTITY> after semantic analysis\n  \
               --strict-entities      Fail if any instantiated entity/component is unbound\n  \
               --permissive-sema      Downgrade strict IEEE 1076 static checks\n  \
               --std <YEAR>          IEEE 1076 year (87/93/93c/02/08/19; default 2008)\n  \
               --relaxed             Allow NVC-style relaxed rules (signal as generic actual)\n  \
               --lib <NAME=PATH>      Map VHDL library NAME to file or directory PATH\n  \
               --exclude <GLOB>       Exclude matching files or globs\n  \
               -g<NAME>=<VAL>         Override top-level generic parameter\n  \
               --json                 Emit machine-readable JSON diagnostics"
        }
        ("elab" | "tree" | "static-model", _) => {
            "Usage: forkline <elab|tree|static-model> --top <ENTITY> [OPTIONS] <file-or-dir>...\n\n\
             Elaborate a VHDL hierarchy and inspect summary metrics (`elab`), signal layout tree (`tree`),\n\
             or static JSON netlist model (`static-model`).\n\n\
             Options:\n  \
               --top <ENTITY>         Top-level entity name (required unless set in forkline.toml)\n  \
               --arch <ARCH>          Select specific architecture of top entity\n  \
               -g<NAME>=<VAL>         Override top-level generic parameter\n  \
               --strict-entities      Fail on unbound component/entity instances\n  \
               --relaxed             Allow NVC-style relaxed rules (signal as generic actual)\n  \
               --lib <NAME=PATH>      Map VHDL library NAME to PATH\n  \
               --exclude <GLOB>       Exclude matching files or globs\n  \
               --pretty / --json      Format JSON output"
        }
        ("sim", _) => {
            "Usage: forkline sim --top <TB> [OPTIONS] <file-or-dir>...\n\n\
             Compile and simulate an elaborated VHDL-2008 design or testbench.\n\n\
             Options:\n  \
               --top <TB>                 Top-level testbench or DUT entity\n  \
               --stop <TIME>              Stop time ceiling (e.g. 50us, 10ms; default: 10us)\n  \
               --fail-on-timeout          Fail if active events remain when hitting --stop\n  \
               --require-finish           Require explicit std.env.finish / std.env.stop(0)\n  \
               --allow-timeout            Override manifest fail_on_timeout = true\n  \
               --wave <FILE.fst|vcd>      Write FST or VCD waveform trace\n  \
               --fst <FILE.fst>           Write compressed FST waveform trace\n  \
               --wave-scope <SCOPE>       Restrict waveform dump to hierarchical scope\n  \
               --wave-from <TIME>         Start waveform recording at TIME\n  \
               --wave-on-error <FILE.vcd> Flight-recorder ring buffer flushed only on failure\n  \
               --wave-window <N>          Ring-buffer event capacity for --wave-on-error (default: 1024)\n  \
               --cov <FILE.fcov.json>     Record statement/branch/toggle/FSM coverage JSON\n  \
               --verify-vm                Cross-check bytecode VM against 9-state AST evaluator\n  \
               --vm-stats                 Report bytecode VM compilation & fast-path statistics\n  \
               --provenance               Track causal write provenance for debugging\n  \
               --permissive               Disable strict runtime overflow/bounds traps\n  \
               --relaxed                 Allow NVC-style relaxed rules (signal as generic actual)\n  \
               -g<NAME>=<VAL>             Override top-level generic\n  \
               --lib <NAME=PATH>          Map VHDL library NAME to PATH\n  \
               --exclude <GLOB>           Exclude matching source files\n  \
               --json                     Emit JSON simulation report"
        }
        ("test", _) => {
            "Usage: forkline test [OPTIONS] [file-or-dir...]\n\n\
             Discover and run zero-port VHDL testbenches in parallel over a single shared analysis pass.\n\n\
             Options:\n  \
               --filter <SUBSTR|GLOB>     Run only testbenches matching substring or glob (repeatable)\n  \
               --pattern <GLOB>           Glob filter alias for testbench entity names\n  \
               --top <TB1,TB2>            Explicit comma-separated list of testbench entities\n  \
               -j, --jobs <N>             Parallel worker threads (default: logical CPUs)\n  \
               --stop <TIME>              Per-testbench stop ceiling (default: 10ms)\n  \
               --fail-on-timeout          Fail testbenches that hit --stop without finishing/quiescing\n  \
               --require-finish           Require explicit std.env.finish / std.env.stop(0)\n  \
               --verbose, --notes         Print VHDL `report` / textio lines for each testbench\n  \
               --strict-entities          Fail on unbound component/entity instances\n  \
               --lib <NAME=PATH>          Map VHDL library NAME to PATH\n  \
               --exclude <GLOB>           Exclude matching source files\n  \
               --json [--pretty]          Emit JSON test suite summary"
        }
        ("formal", _) => {
            "Usage: forkline formal --top <DUT> [OPTIONS] <file-or-dir>...\n\n\
             Bounded Model Checking (BMC), unbounded k-induction (`--prove`), snapshot-seeded concolic\n\
             formal (`--from-sim-cycles`), PSL property verification, and reachability lowering\n\
             to SMT-LIB2 (`QF_BV` / `QF_ABV`) and BTOR2.\n\n\
             Options:\n  \
               --top <DUT>                Top-level RTL entity to verify\n  \
               --cycles <N>               Unroll depth / max k-induction depth (default: 10)\n  \
               --psl                      Check embedded `-- psl` assertions/covers\n  \
               --prove                    Unbounded k-induction proof for all time (with simple-path constraints)\n  \
               --from-sim-cycles <N>      Simulate N cycles past reset first, freeze CoW snapshot as s_0, then run formal\n  \
               --target <PATH=VAL>        Synthesize trace reaching signal PATH == VAL\n  \
               --clock <SIG>              Primary clock name (gates other domains with free enables)\n  \
               --solve [z3|bitwuzla|cvc5] Invoke SMT solver (defaults to z3 when bare `--solve`)\n  \
               --verify-witness           Replay any SAT witness in 9-state Simulator to confirm\n  \
               --strict / --allow-partial Fail loudly (default) vs warn on unmodeled constructs\n  \
               -o, --out <FILE.smt2>      Write SMT-LIB2 output to file\n  \
               --btor2 <FILE.btor2>       Write word-level BTOR2 model to file\n  \
               -g<NAME>=<VAL>             Override top-level generic\n  \
               --lib <NAME=PATH>          Map VHDL library NAME to PATH\n  \
               --exclude <GLOB>           Exclude matching source files\n  \
               --json                     Emit JSON formal verification summary"
        }
        ("eq", _) => {
            "Usage: forkline eq --ref <REF_ENTITY> --impl <IMPL_ENTITY> [OPTIONS] <file-or-dir>...\n\n\
             Formal combinational & sequential equivalence checking (QF_BV miter + optional unbounded k-induction).\n\n\
             Options:\n  \
               --ref <ENTITY>             Reference RTL entity name\n  \
               --impl <ENTITY>            Implementation RTL entity name to verify against reference\n  \
               --ref-arch / --impl-arch   Optional architecture overrides\n  \
               --cycles <N>               Bounded depth or max k-induction depth (default: 10)\n  \
               --prove                    Run unbounded k-induction equivalence proof for all time\n  \
               --output <PORT>            Restrict comparison to specific output port(s) (repeatable)\n  \
               --clock <SIG>              Primary clock filter for multi-clock designs\n  \
               --solve [z3|bitwuzla|cvc5] SMT solver (default: z3)\n  \
               --no-solve                 Emit SMT-LIB2 miter without invoking solver\n  \
               -o, --out <FILE.smt2>      Write miter SMT-LIB2 to file\n  \
               --json [--pretty]          Emit JSON equivalence report"
        }
        ("close", _) => {
            "Usage: forkline close --cov <FILE.fcov.json> --top <DUT> [OPTIONS] <file-or-dir>...\n\n\
             Synthesize formal witnesses (VHDL TB, cocotb, forkline_tb) for uncovered FSM/toggle holes.\n\n\
             Options:\n  \
               --cov <FILE.fcov.json>     Input coverage report from `forkline sim --cov`\n  \
               --top <DUT>                DUT entity name\n  \
               --cycles <N>               Bounded reachability depth (default: 10)\n  \
               --solve [z3|bitwuzla|cvc5] Solve and replay-verify witnesses\n  \
               -o, --out-dir <DIR>        Write generated `.smt2` and stimulus testbenches to DIR\n  \
               --json                     Emit JSON hole-closure report"
        }
        ("cdc", _) => {
            "Usage: forkline cdc --top <DUT|TB> [OPTIONS] <file-or-dir>...\n\n\
             Static Clock-Domain-Crossing (CDC) & async-reset glitch analyzer.\n\n\
             Options:\n  \
               --top <ENTITY>             Top-level DUT or testbench entity\n  \
               --related-clocks <A:B[:C]> Treat clocks A, B, C as synchronous (e.g. `sclk:eclk`)\n  \
               --sdc <FILE.sdc|pdc>       Ingest `create_generated_clock`, `set_clock_groups`, `set_false_path`\n  \
               --waive, --ignore <GLOB>   Waive crossings matching destination/source/class glob\n  \
               --async-inputs             Also flag unsynchronized top-level input ports\n  \
               --lib <NAME=PATH>          Map VHDL library NAME to PATH\n  \
               --exclude <GLOB>           Exclude matching source files\n  \
               --json                     Emit JSON CDC report"
        }
        ("chaos", _) => {
            "Usage: forkline chaos --top <TB> [OPTIONS] <file-or-dir>...\n\n\
             CoW power-up register randomization, X-propagation, and BRAM read-during-write (RDW) campaign.\n\n\
             Options:\n  \
               --top <TB>                 Top-level testbench entity\n  \
               --scope <PATH>             Restrict perturbations to hierarchy scope\n  \
               --at <TIME>                Snapshot/perturbation time (default: 0fs)\n  \
               --stop <TIME>              Simulation stop time\n  \
               --xprop                    Check 0x00 vs 0xFF initialization sensitivity\n  \
               --rdw                      Perturb synchronous BRAM read-during-write collisions\n  \
               --seeds <N>                Additional pseudo-random power-up seed pairs\n  \
               --qual <DATA=QUAL[:0|1]>   Register valid/enable qualifier for data bus\n  \
               --observe <P1,P2>          Restrict divergence checks to specific signals\n  \
               --no-isolate / --no-auto-qual\n  \
               --json                     Emit JSON chaos report"
        }
        ("fault", _) => {
            "Usage: forkline fault --top <TB> [OPTIONS] <file-or-dir>...\n\n\
             Parallel CoW timeline fault-injection campaign (ISO 26262 / DO-254 diagnostic coverage).\n\n\
             Options:\n  \
               --top <TB>                 Top-level testbench entity\n  \
               --scope <PATH>             Target DUT scope (default: .<TB>.u_dut)\n  \
               --include <PREFIX>         Signal name prefix filter (default: r_)\n  \
               --exclude <S1,S2>          Comma-separated signal substrings to skip\n  \
               --at <T1,T2>               Fault injection timestamps (e.g. 100ns,250ns)\n  \
               --stop <TIME>              Stop time per fault fork (default: 10us)\n  \
               --model <MODEL>            seu | mbu2 | set:<DUR> | sa0 | sa1 (default: seu)\n  \
               --detect <SUBSTR>          Detection report/signal substring (default: FI_ALARM)\n  \
               --out <SUBSTR>             Primary output substring (default: FI_OUT)\n  \
               --coi-prune                Prune structurally unreachable cone-of-influence bits\n  \
               --force / --no-early-stop / --provenance / --seed <N> / -j <THREADS>\n  \
               --manifest-out <FILE.json> / --csv <FILE.csv> / --html <FILE.html>\n  \
               --json                     Emit JSON fault campaign summary"
        }
        ("slice", _) => {
            "Usage: forkline slice --top <TB> --sig <PATH> [OPTIONS] <file-or-dir>...\n\n\
             Dynamic backward causal slice explaining why signal <PATH> holds its value.\n\n\
             Options:\n  \
               --top <TB>                 Top-level testbench entity\n  \
               --sig <PATH>               Target signal hierarchical path (required)\n  \
               --at <TIME>                Query timestamp (default: end of run)\n  \
               --stop <TIME>              Simulation stop time (default: 10us)\n  \
               --depth <N>                Maximum causal hop depth (default: 64)\n  \
               --inject <PATH>            Optional fault-injection signal path before slicing\n  \
               --bit <N>                  Bit index for --inject (default: 0)\n  \
               --at-inject <TIME>         Injection timestamp (required when --inject is set)\n  \
               --json                     Emit JSON causal slice"
        }
        ("diff", _) => {
            "Usage: forkline diff --top <TB> --inject <PATH> --at <TIME> --stop <TIME> [OPTIONS] <files>...\n\n\
             Lockstep CoW golden-vs-faulty timeline comparison pinpointing the exact first divergence.\n\n\
             Options:\n  \
               --top <TB>                 Top-level testbench entity (required)\n  \
               --inject <PATH>            Signal path to flip in the faulty timeline (required)\n  \
               --bit <N>                  Bit index to flip (default: 0)\n  \
               --at <TIME>                Fault injection timestamp (required)\n  \
               --stop <TIME>              Simulation stop time (required)\n  \
               --sig <PATH>               Optional observation signal filter\n  \
               --json                     Emit JSON divergence report"
        }
        ("cov", Some("merge")) => {
            "Usage: forkline cov merge <in1.fcov.json> <in2.fcov.json>... -o <merged.fcov.json>\n\n\
             Merge multiple Forkline coverage runs into a single `.fcov.json` database."
        }
        ("cov", Some("report")) => {
            "Usage: forkline cov report <file.fcov.json> [OPTIONS]\n\n\
             Summarize coverage metrics or export LCOV / Cobertura reports.\n\n\
             Options:\n  \
               --waivers <FILE.json>      Apply coverage waiver rules\n  \
               --lcov <OUT.info>          Export LCOV tracefile\n  \
               --cobertura <OUT.xml>      Export Cobertura XML\n  \
               --uncovered                List uncovered statement/branch/toggle/FSM holes\n  \
               --json                     Emit JSON report"
        }
        ("cov", _) => {
            "Usage:\n  \
               forkline cov merge <in1.fcov.json>... -o <merged.fcov.json>\n  \
               forkline cov report <file.fcov.json> [--waivers w.json] [--lcov out.info] [--cobertura out.xml] [--uncovered] [--json]"
        }
        ("mine", _) => {
            "Usage: forkline mine --top <TB> [OPTIONS] <file-or-dir>...\n\n\
             Mine temporal & combinational RTL invariants from simulation traces and optionally\n\
             emit synthesizable VHDL-2008 hardware assertion monitors.\n\n\
             Options:\n  \
               --top <TB>                 Top-level testbench entity\n  \
               --scope <PATH>             Target DUT scope\n  \
               --clock <SIG> / --reset <SIG>\n  \
               --start <TIME> / --stop <TIME>\n  \
               --rank-mutants [--max-mutants N]\n  \
               --emit-hw-monitor <OUT.vhd> [--monitor-entity NAME] [--top-n N]\n  \
               -o, --out <FILE.json> / --json"
        }
        ("hw-replay", _) => {
            "Usage: forkline hw-replay --capture <FILE.vcd|csv|json> [OPTIONS] <file-or-dir>...\n\n\
             Replay silicon logic-analyzer captures against RTL or emit a standalone VHDL testbench.\n\n\
             Options:\n  \
               --capture <FILE>           Input VCD, CSV, or JSON capture file\n  \
               --top <DUT>                DUT entity name\n  \
               --scope <SCOPE>            Capture signal scope prefix\n  \
               --tick-ns <N>              Sample period for CSV captures (default: 10)\n  \
               --start <TIME> / --skip <N>\n  \
               --map <CAPTURE=PORT>       Explicit capture-to-port mapping (repeatable)\n  \
               --emit-tb <OUT.vhd>        Generate standalone VHDL replay testbench\n  \
               --json                     Emit JSON replay comparison report"
        }
        ("cert", _) => {
            "Usage:\n  \
               forkline cert pack --plan <safety_plan.toml> --out <bundle_dir> [OPTIONS] <files>...\n  \
               forkline cert verify <bundle_dir> --oracle <questa|nvc|both> [-j N] [--json]\n  \
               forkline cert check <bundle_dir> [--require-verified] [--check-sources] [--json]"
        }
        ("tvr", _) => {
            "Usage: forkline tvr [--corpus DIR] [--require-solvers] [-o tvr.json] [--html tvr.html] [--json]\n\n\
             Execute Tool Verification Report (TVR) self-qualification suite (ISO 26262 TCL3 / DO-330 TQL-5)."
        }
        ("aot", _) => {
            "Usage: forkline aot --top <DUT> [-o out.c] [--json] <file-or-dir>...\n\n\
             Ahead-of-Time lower an elaborated VHDL-2008 design to standalone ISO C99."
        }
        ("cache", _) => {
            "Usage: forkline cache [status|clean] [--json]\n\n\
             Inspect or purge the `.forkline/cache` SHA-256 parse & check cache."
        }
        ("fuzz", _) => {
            "Usage: forkline fuzz --top <DUT> [OPTIONS] <file-or-dir>...\n\n\
             CoW state-snapshotting coverage-guided greybox RTL fuzzer & auto-shrinker.\n\n\
             Options:\n  \
               --top <DUT>              Top-level RTL entity to fuzz (required unless in forkline.toml)\n  \
               --budget <TIME>          Wall-clock fuzzing budget (e.g. 5s, 2000ms; default: 5s)\n  \
               --iters <N>              Max total fuzz iterations (0 = run until --budget)\n  \
               -j, --jobs <N>           Parallel worker threads (default: auto up to 8)\n  \
               --seed <N>               Deterministic PRNG seed (decimal or 0x hex)\n  \
               --clock <SIG[:RATIO]>    Primary clock port (or secondary clock with ratio, e.g. eclk:5)\n  \
               --pin <PORT=VAL>         Pin static config/mode input port to constant value (repeatable)\n  \
               --concolic [SOLVER]      Use SMT solver (z3/bitwuzla/cvc5) from deepest CoW snapshot if fuzz stalls\n  \
               --concolic-cycles <N>    SMT unroll depth for concolic teleportation (default: 8)\n  \
               --reset <SIG>            Reset port name (auto-detected if omitted)\n  \
               --reset-active-low       Force active-low reset polarity\n  \
               --reset-active-high      Force active-high reset polarity\n  \
               --reset-cycles <N>       Reset cycles before base CoW snapshot S0 (default: 2)\n  \
               --clock-period <TIME>    Clock period (default: 10ns)\n  \
               --burst <MIN..MAX>       Cycles mutated per burst from a corpus snapshot (default: 4..24)\n  \
               --max-depth <N>          Max cycle depth from S0 for corpus snapshots (default: 256)\n  \
               --max-corpus <N>         Max CoW snapshots retained in corpus (default: 256)\n  \
               --xguard                 Flag 'U'/'X'/'W'/'-' on top-level outputs as a bug\n  \
               --target <PATH=VAL>      Synthesize stimulus reaching internal signal PATH == VAL\n  \
               --keep-going             Keep fuzzing after first bug to collect multiple findings\n  \
               --fuzz-unknowns          Allow injecting 'X'/'Z' on logic inputs\n  \
               --no-shrink              Disable 3-pass automatic delta-debugging shrinker\n  \
               --emit-tb <OUT.vhd>      Emit standalone VHDL-2008 testbench reproducing first finding\n  \
               --emit-wave <OUT.fst>    Replay first shrunk finding to FST or VCD waveform\n  \
               --cov <OUT.fcov.json>    Write merged fuzz corpus coverage JSON\n  \
               --json [--pretty]        Emit JSON fuzzing report"
        }
        ("mcp", _) => {
            "Usage: forkline mcp [--root <DIR>] [--max-sessions N]\n\n\
             Start resident JSON-RPC 2.0 Model Context Protocol (MCP) server over stdio."
        }
        ("atpg", _) => {
            "Usage: forkline atpg --top <DUT> [OPTIONS] <file-or-dir>...\n\n\
             Formal fault equivalence prover & symbolic Automatic Test Pattern Generator (ATPG).\n\
             Builds golden-vs-faulty QF_BV miters to prove redundant/TMR/dead faults unobservable\n\
             for all time (`--prove`) and synthesize concrete killer input vectors for detectable faults.\n\n\
             Options:\n  \
               --top <DUT>              Top-level RTL entity\n  \
               --models <LIST>          Comma-separated fault models: sa0,sa1,seu,seu@CYCLE (default: sa0,sa1)\n  \
               --cycles <N>             BMC unroll depth / max k-induction depth (default: 6)\n  \
               --prove                  Attempt unbounded k-induction unobservability proof (0..infinity)\n  \
               --solve <SOLVER>         SMT solver: z3, bitwuzla, cvc5 (default: z3)\n  \
               --signals <LIST>         Restrict to specific target signal names/paths\n  \
               --outputs <LIST>         Restrict observable top-level output ports\n  \
               --include <PREFIX>       Filter clocked registers by leaf name prefix\n  \
               --exclude <LIST>         Exclude signal paths matching comma-separated substrings\n  \
               --max-faults <N>         Cap total fault sites evaluated (0 = unlimited)\n  \
               --emit-tb <OUT.vhd>      Emit standalone VHDL-2008 ATPG regression testbench\n  \
               --allow-partial          Allow partial QF_BV lowering\n  \
               --json [--pretty]        Emit JSON ATPG & formal safety certificate report"
        }
        ("why" | "whatif", _) => {
            "Usage: forkline why --top <TB> [OPTIONS] <file-or-dir>...\n\n\
             Counterfactual time-travel root-cause localizer & explicit what-if simulator.\n\
             - Auto-Root-Cause Mode (default): runs a failing TB, extracts causal writes, forks O(1)\n\
               CoW counterfactual universes, and pinpoints the earliest VHDL file:line whose single\n\
               intervention cures the failure.\n\
             - What-If Mode (`--whatif`): compares Original vs Counterfactual universes and optionally\n\
               emits a side-by-side Dual-Universe VCD (`orig.*` vs `whatif.*`).\n\n\
             Options:\n  \
               --top <TB>                   Top-level testbench entity\n  \
               --stop <TIME>                Simulation horizon (default: 10us)\n  \
               --scope <PATH>               Restrict auto-root-cause candidates to scope prefix\n  \
               --sig <PATH>                 Restrict auto-root-cause to backward slice of signal\n  \
               --window <TIME>              Lookback window before failure timestamp\n  \
               --max-trials <N>             Max CoW counterfactual universes to test (default: 256)\n  \
               --include-clocks             Allow perturbing clock signals in auto-root-cause mode\n  \
               --whatif SIG=VAL@T[..REL]    Explicit counterfactual force (`=` force, `:=` deposit)\n  \
               --emit-wave <OUT.vcd>        Emit side-by-side Dual-Universe VCD (`orig` vs `whatif`)\n  \
               --json [--pretty]            Emit JSON counterfactual report"
        }
        ("fix", _) => {
            "Usage: forkline fix --top <TB|DUT> [OPTIONS] <file-or-dir>...\n\n\
             Counterexample-Guided Automated VHDL Repair (CEGAR Patch Synthesizer).\n\
             Localizes failing RTL via counterfactual time-travel (`forkline why`) or `--psl` formal\n\
             checks, tests minimal 1-line VHDL repairs purely in memory, verifies via simulation or\n\
             unbounded SMT k-induction (`--psl --solve z3`), and emits a verified unified diff.\n\n\
             Options:\n  \
               --top <TB|DUT>               Top-level testbench (sim mode) or DUT (`--psl` mode)\n  \
               --stop <TIME>                Simulation horizon for TB verification (default: 10us)\n  \
               --scope <PATH>               Restrict counterfactual localization to DUT scope\n  \
               --file <SUBSTR>              Restrict mutations to files matching substring\n  \
               --psl / --prove              Verify candidate repairs with unbounded k-induction on `-- psl`\n  \
               --solve <SOLVER>             SMT solver for `--psl`: z3, bitwuzla, cvc5 (default: z3)\n  \
               --cycles <N>                 Max k-induction depth in `--psl` mode (default: 6)\n  \
               --max-candidates <N>         Max candidate patches to compile & verify (default: 96)\n  \
               --all                        Find up to 5 verified candidate patches instead of stopping at first\n  \
               --apply                      Write the first verified patch directly to disk\n  \
               --json [--pretty]            Emit JSON repair report with unified diffs"
        }
        ("mutate", _) => {
            "Usage: forkline mutate --top <TB> [OPTIONS] <file-or-dir>...\n\n\
             Formal-aware parallel in-memory VHDL mutation testing engine.\n\
             Measures true testbench bug-killing strength (Mutation Score) and automatically\n\
             eliminates equivalent mutants using `forkline eq` (`--elim-equiv`).\n\n\
             Options:\n  \
               --top <TB>                   Top-level testbench entity\n  \
               --dut <ENTITY>               DUT entity to mutate (and check equivalence on)\n  \
               --elim-equiv [SOLVER]        Use SMT equivalence checking (z3/bitwuzla/cvc5) on survivors\n  \
               --eq-cycles <N>              Equivalence miter depth / max k (default: 6)\n  \
               --eq-bounded                 Use bounded BMC instead of k-induction for equivalence\n  \
               --stop <TIME>                Simulation horizon per mutant (default: 10us)\n  \
               --file <SUBSTR>              Only mutate source files matching substring\n  \
               --max-mutants <N>            Cap generated mutants (default: 128)\n  \
               --min-score <PCT>            Exit non-zero if mutation score < PCT (CI gate)\n  \
               -j, --jobs <N>               Parallel worker threads (default: auto up to 8)\n  \
               --json [--pretty]            Emit JSON mutation testing report"
        }
        (other, _) => {
            eprintln!("forkline: unknown subcommand `{other}`\n");
            print_usage();
            return ExitCode::FAILURE;
        }
    };
    println!("{msg}");
    ExitCode::SUCCESS
}

#[derive(Copy, Clone, Eq, PartialEq)]
enum ElabMode {
    Summary,
    Tree,
    StaticModel,
}


pub(crate) fn parse_vhdl_std(raw: &str) -> Result<u16, String> {
    Ok(match raw.trim().trim_start_matches("std=").to_ascii_lowercase().as_str() {
        "87" | "1987" => 1987,
        "93" | "93c" | "1993" => 1993,
        "00" | "02" | "2000" | "2002" => 2002,
        "08" | "2008" => 2008,
        "19" | "2019" => 2019,
        other => {
            return Err(format!(
                "unknown --std `{other}` (expected 87/93/93c/02/08/19 or 1987/1993/2002/2008/2019)"
            ));
        }
    })
}

pub(crate) struct CommonArgs {
    pub(crate) json: bool,
    pub(crate) pretty: bool,
    pub(crate) strict_entities: bool,
    pub(crate) permissive_sema: bool,
    /// IEEE 1076 year (default 2008). Accepts GHDL-style --std=02/93/93c/08.
    pub(crate) vhdl_std: u16,
    /// NVC `--relaxed`: allow a signal as a generic actual, etc.
    pub(crate) relaxed: bool,
    pub(crate) use_cache: bool,
    pub(crate) top: Option<String>,
    pub(crate) arch: Option<String>,
    pub(crate) generics: Vec<(String, ConstVal)>,
    pub(crate) libs: Vec<LibrarySpec>,
    pub(crate) paths: Vec<PathBuf>,
    pub(crate) excludes: Vec<String>,
    pub(crate) manifest_sim_stop: Option<String>,
    pub(crate) manifest_wave_scope: Option<String>,
    pub(crate) manifest_fail_on_timeout: bool,
    pub(crate) manifest_require_finish: bool,
    pub(crate) manifest_test_filter: Option<String>,
    pub(crate) manifest_formal_solver: Option<String>,
    pub(crate) manifest_formal_cycles: Option<usize>,
    pub(crate) manifest_formal_clock: Option<String>,
    pub(crate) manifest_cdc_waives: Vec<String>,
    pub(crate) manifest_cdc_related_clocks: Vec<String>,
    pub(crate) manifest_cdc_sdc: Option<PathBuf>,
    pub(crate) manifest_cdc_async_inputs: bool,
}

impl CommonArgs {
    pub(crate) fn load(&self) -> (SourceDb, SemaWorkspace, usize, usize) {
        load_and_analyze_filtered_cached(
            &self.paths,
            &self.libs,
            &self.excludes,
            !self.permissive_sema,
            self.use_cache,
            self.vhdl_std,
        )
    }
}

pub(crate) fn parse_common_args(args: &[String]) -> Result<CommonArgs, String> {
    let mut out = CommonArgs {
        json: false,
        pretty: false,
        strict_entities: false,
        permissive_sema: false,
        vhdl_std: 2008,
        relaxed: false,
        use_cache: true,
        top: None,
        arch: None,
        generics: Vec::new(),
        libs: Vec::new(),
        paths: Vec::new(),
        excludes: Vec::new(),
        manifest_sim_stop: None,
        manifest_wave_scope: None,
        manifest_fail_on_timeout: false,
        manifest_require_finish: false,
        manifest_test_filter: None,
        manifest_formal_solver: None,
        manifest_formal_cycles: None,
        manifest_formal_clock: None,
        manifest_cdc_waives: Vec::new(),
        manifest_cdc_related_clocks: Vec::new(),
        manifest_cdc_sdc: None,
        manifest_cdc_async_inputs: false,
    };
    let mut manifest_path: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a == "--manifest" {
            i += 1;
            let Some(val) = args.get(i) else {
                return Err("expected path after --manifest".to_owned());
            };
            manifest_path = Some(PathBuf::from(val));
        } else if let Some(val) = a.strip_prefix("--manifest=") {
            manifest_path = Some(PathBuf::from(val));
        } else if a == "--json" {
            out.json = true;
        } else if a == "--pretty" {
            out.pretty = true;
        } else if a == "--strict-entities" {
            out.strict_entities = true;
        } else if a == "--permissive-sema" {
            out.permissive_sema = true;
        } else if a == "--std" {
            i += 1;
            let Some(val) = args.get(i) else {
                return Err("expected year after --std".to_owned());
            };
            out.vhdl_std = parse_vhdl_std(val)?;
        } else if let Some(val) = a.strip_prefix("--std=") {
            out.vhdl_std = parse_vhdl_std(val)?;
        } else if a == "--relaxed" {
            out.relaxed = true;
        } else if a == "--no-cache" {
            out.use_cache = false;
        } else if a == "--cache" {
            out.use_cache = true;
        } else if a == "--top" {
            i += 1;
            let Some(val) = args.get(i) else {
                return Err("expected entity name after --top".to_owned());
            };
            out.top = Some(val.clone());
        } else if let Some(val) = a.strip_prefix("--top=") {
            out.top = Some(val.to_owned());
        } else if a == "--arch" {
            i += 1;
            let Some(val) = args.get(i) else {
                return Err("expected architecture name after --arch".to_owned());
            };
            out.arch = Some(val.clone());
        } else if let Some(val) = a.strip_prefix("--arch=") {
            out.arch = Some(val.to_owned());
        } else if a == "--exclude" {
            i += 1;
            let Some(val) = args.get(i) else {
                return Err("expected glob pattern after --exclude".to_owned());
            };
            for part in val.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                out.excludes.push(part.to_owned());
            }
        } else if let Some(val) = a.strip_prefix("--exclude=") {
            for part in val.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                out.excludes.push(part.to_owned());
            }
        } else if a == "--lib" {
            i += 1;
            let Some(val) = args.get(i) else {
                return Err("expected NAME=PATH after --lib".to_owned());
            };
            let Some((lname, lpath)) = val.split_once('=') else {
                return Err(format!("expected NAME=PATH for --lib, got `{val}`"));
            };
            out.libs.push(LibrarySpec {
                name: lname.to_ascii_lowercase(),
                sources: vec![PathBuf::from(lpath)],
                excludes: Vec::new(),
            });
        } else if let Some(val) = a.strip_prefix("--lib=") {
            let Some((lname, lpath)) = val.split_once('=') else {
                return Err(format!("expected NAME=PATH for --lib=, got `{val}`"));
            };
            out.libs.push(LibrarySpec {
                name: lname.to_ascii_lowercase(),
                sources: vec![PathBuf::from(lpath)],
                excludes: Vec::new(),
            });
        } else if let Some(kv) = a.strip_prefix("-g") {
            let Some((k, v)) = kv.split_once('=') else {
                return Err(format!("expected -gNAME=VAL, got `{a}`"));
            };
            let cv = if let Ok(n) = v.parse::<i64>() {
                ConstVal::Int(n)
            } else if v.eq_ignore_ascii_case("true") {
                ConstVal::Bool(true)
            } else if v.eq_ignore_ascii_case("false") {
                ConstVal::Bool(false)
            } else {
                ConstVal::Str(v.to_owned())
            };
            out.generics.push((k.to_ascii_lowercase(), cv));
        } else if a.starts_with('-') && a != "-" {
            return Err(format!("unknown option `{a}` (run with --help for usage)"));
        } else {
            out.paths.push(PathBuf::from(a));
        }
        i += 1;
    }
    // Auto-discover `./forkline.toml` when invoked without explicit paths or when `--manifest` is given
    let mpath = manifest_path.or_else(|| {
        if out.paths.is_empty() {
            let def = PathBuf::from("forkline.toml");
            if def.is_file() { Some(def) } else { None }
        } else {
            None
        }
    });
    if let Some(mp) = mpath {
        let mf = ProjectManifest::load(&mp)?;
        if out.top.is_none() {
            out.top = mf.top;
        }
        if out.arch.is_none() {
            out.arch = mf.arch;
        }
        if !out.strict_entities {
            out.strict_entities = mf.strict_entities;
        }
        if out.paths.is_empty() {
            out.paths = mf.sources;
        }
        if !mf.excludes.is_empty() {
            let mut merged = mf.excludes;
            merged.extend(out.excludes);
            out.excludes = merged;
        }
        // Prepend manifest libs & generics so explicit CLI flags override/augment them
        if !mf.libraries.is_empty() {
            let mut merged = mf.libraries;
            merged.extend(out.libs);
            out.libs = merged;
        }
        if !mf.generics.is_empty() {
            let mut merged = mf.generics;
            merged.extend(out.generics);
            out.generics = merged;
        }
        out.manifest_sim_stop = mf.sim_stop;
        out.manifest_wave_scope = mf.wave_scope;
        out.manifest_fail_on_timeout = mf.sim_fail_on_timeout;
        out.manifest_require_finish = mf.sim_require_finish;
        out.manifest_test_filter = mf.test_filter;
        out.manifest_formal_solver = mf.formal_solver;
        out.manifest_formal_cycles = mf.formal_cycles;
        out.manifest_formal_clock = mf.formal_clock;
        out.manifest_cdc_waives = mf.cdc_waives;
        out.manifest_cdc_related_clocks = mf.cdc_related_clocks;
        out.manifest_cdc_sdc = mf.cdc_sdc;
        out.manifest_cdc_async_inputs = mf.cdc_async_inputs;
    }
    if out.paths.is_empty() && out.libs.is_empty() {
        return Err("expected at least one VHDL file or directory (or a forkline.toml manifest)".to_owned());
    }
    Ok(out)
}

fn cmd_parse(args: &[String]) -> ExitCode {
    let mut use_cache = false;
    let mut filtered = Vec::with_capacity(args.len());
    for a in args {
        if a == "--cache" {
            use_cache = true;
        } else if a == "--no-cache" {
            use_cache = false;
        } else {
            filtered.push(a.clone());
        }
    }
    let parsed_args = match parse_common_args(&filtered) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline parse: {e}");
            return ExitCode::FAILURE;
        }
    };

    let t0 = Instant::now();
    let cache = DiskCache::open(None, use_cache);
    let files = collect_all_filtered(&parsed_args.paths, &parsed_args.excludes);
    let mut db = SourceDb::new();
    let mut ok_files = 0usize;
    let mut err_files = 0usize;
    let mut total_errors = 0usize;
    let mut roundtrip_failures = 0usize;
    let mut cache_hits = 0usize;
    let mut err_entries = Vec::new();

    for path in &files {
        let fid = match db.load_file(path) {
            Ok(id) => id,
            Err(e) => {
                eprintln!("{}: error reading file: {e}", path.display());
                err_files += 1;
                continue;
            }
        };
        let src = db.get(fid).unwrap().text.clone();
        let sha = if cache.is_enabled() {
            let h = DiskCache::hash_source(&src);
            if let Some(hit) = cache.get(&h)
                && hit.ok
                && hit.roundtrip_ok
            {
                ok_files += 1;
                cache_hits += 1;
                continue;
            }
            Some(h)
        } else {
            None
        };
        let res = forkline_syntax::parse(fid, &src);
        let rt_ok = res.tree.reconstruct_text(&src) == src;
        if !rt_ok {
            roundtrip_failures += 1;
        }
        if res.diags.has_errors() || !rt_ok {
            err_files += 1;
            total_errors += res.diags.error_count();
            for d in res.diags.items() {
                if !parsed_args.json {
                    eprintln!("{}", d.format(&db));
                }
                err_entries.push(Json::obj(vec![
                    ("file", Json::from(path.display().to_string())),
                    ("code", Json::from(d.code)),
                    ("msg", Json::from(d.format(&db))),
                ]));
            }
        } else {
            ok_files += 1;
            if let Some(h) = sha {
                cache.put(&CachedFileEntry {
                    sha256: h,
                    ok: true,
                    errors: 0,
                    roundtrip_ok: true,
                    units: Vec::new(),
                });
            }
        }
    }

    let ms = t0.elapsed().as_millis() as u64;
    if parsed_args.json {
        let out = Json::obj(vec![
            ("ok", Json::from(err_files == 0 && roundtrip_failures == 0)),
            ("files", Json::from(files.len())),
            ("ok_files", Json::from(ok_files)),
            ("cache_hits", Json::from(cache_hits)),
            ("err_files", Json::from(err_files)),
            ("errors", Json::from(total_errors)),
            ("roundtrip_failures", Json::from(roundtrip_failures)),
            ("wall_ms", Json::UInt(ms)),
            ("diagnostics", Json::Array(err_entries)),
        ]);
        println!("{}", out.to_string_compact());
    } else if cache_hits > 0 {
        println!(
            "forkline parse: {}/{} files clean ({} cache hits, {} errors, {} roundtrip failures) in {} ms",
            ok_files,
            files.len(),
            cache_hits,
            total_errors,
            roundtrip_failures,
            ms
        );
    } else {
        println!(
            "forkline parse: {}/{} files clean ({} errors, {} roundtrip failures) in {} ms",
            ok_files,
            files.len(),
            total_errors,
            roundtrip_failures,
            ms
        );
    }

    if err_files == 0 && roundtrip_failures == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

pub(crate) fn load_and_analyze(
    paths: &[PathBuf],
    libs: &[LibrarySpec],
) -> (SourceDb, SemaWorkspace, usize, usize) {
    load_and_analyze_filtered(paths, libs, &[], true)
}

fn compute_workspace_check_key(
    db: &SourceDb,
    loaded: &[(String, forkline_base::FileId)],
    strict_sema: bool,
    strict_entities: bool,
    top: Option<&str>,
    arch: Option<&str>,
    generics: &[(String, ConstVal)],
    vhdl_std: u16,
) -> String {
    let mut h = forkline_base::Sha256::new();
    h.update(if strict_sema { b"strict=1\0" } else { b"strict=0\0" });
    h.update(b"std=");
    h.update(&vhdl_std.to_le_bytes());
    h.update(b"\0");
    h.update(if strict_entities { b"se=1\0" } else { b"se=0\0" });
    if let Some(t) = top {
        h.update(b"top=");
        h.update(t.as_bytes());
        h.update(b"\0");
    }
    if let Some(a) = arch {
        h.update(b"arch=");
        h.update(a.as_bytes());
        h.update(b"\0");
    }
    for (k, v) in generics {
        h.update(b"g=");
        h.update(k.as_bytes());
        h.update(b"=");
        h.update(format!("{v:?}").as_bytes());
        h.update(b"\0");
    }
    for (lib_name, fid) in loaded {
        if let Some(sf) = db.get(*fid) {
            h.update(lib_name.as_bytes());
            h.update(b"\0");
            h.update(sf.path.to_string_lossy().as_bytes());
            h.update(b"\0");
            h.update(&(sf.text.len() as u64).to_le_bytes());
            h.update(sf.text.as_bytes());
            h.update(b"\0");
        }
    }
    let digest = h.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(hex, "{b:02x}");
    }
    hex
}

pub(crate) fn load_and_analyze_filtered(
    paths: &[PathBuf],
    libs: &[LibrarySpec],
    excludes: &[String],
    strict_sema: bool,
) -> (SourceDb, SemaWorkspace, usize, usize) {
    load_and_analyze_filtered_cached(paths, libs, excludes, strict_sema, true, 2008)
}

pub(crate) fn load_and_analyze_filtered_cached(
    paths: &[PathBuf],
    libs: &[LibrarySpec],
    excludes: &[String],
    strict_sema: bool,
    use_cache: bool,
    vhdl_std: u16,
) -> (SourceDb, SemaWorkspace, usize, usize) {
    let mut db = SourceDb::new();
    let mut ws = SemaWorkspace::new();
    ws.vhdl_std = vhdl_std;
    let mut parse_errors = 0usize;

    let mut loaded: Vec<(String, forkline_base::FileId)> = Vec::new();
    for lib in libs {
        let mut combined_excl = excludes.to_vec();
        combined_excl.extend(lib.excludes.iter().cloned());
        let lib_files = collect_all_filtered(&lib.sources, &combined_excl);
        for path in &lib_files {
            if let Ok(fid) = db.load_file(path) {
                loaded.push((lib.name.clone(), fid));
            }
        }
    }
    let files = collect_all_filtered(paths, excludes);
    for path in &files {
        if let Ok(fid) = db.load_file(path) {
            loaded.push(("work".to_owned(), fid));
        }
    }
    let total_files = loaded.len();

    let cache = cache::DiskCache::open(None, use_cache);
    let sema_key = if strict_sema && cache.is_enabled() && total_files > 0 {
        Some(compute_workspace_check_key(
            &db, &loaded, true, false, None, None, &[], vhdl_std,
        ))
    } else {
        None
    };
    let sema_cache_hit = sema_key
        .as_deref()
        .is_some_and(|k| cache.get_check(k).is_some());
    // When this exact source snapshot already passed full strict semantic analysis on the
    // exact same forkline build, skip redundant per-expression static error re-checks while
    // still building full symbol/type/const tables for elaboration.
    ws.strict_sema = strict_sema && !sema_cache_hit;

    let parsed: Vec<forkline_syntax::ParseResult> = if total_files >= 4 {
        let n_threads = std::thread::available_parallelism()
            .map(|n| n.get().min(8))
            .unwrap_or(4)
            .min(total_files);
        let chunk = total_files.div_ceil(n_threads);
        let mut out: Vec<Option<forkline_syntax::ParseResult>> =
            (0..total_files).map(|_| None).collect();
        std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(n_threads);
            let db_ref = &db;
            let loaded_ref = &loaded;
            for start in (0..total_files).step_by(chunk) {
                let end = (start + chunk).min(total_files);
                handles.push(s.spawn(move || {
                    let mut local = Vec::with_capacity(end - start);
                    for &(_, fid) in &loaded_ref[start..end] {
                        let src = &db_ref.get(fid).unwrap().text;
                        local.push(forkline_syntax::parse(fid, src));
                    }
                    (start, local)
                }));
            }
            for h in handles {
                let (start, local) = h.join().unwrap();
                for (i, res) in local.into_iter().enumerate() {
                    out[start + i] = Some(res);
                }
            }
        });
        out.into_iter().map(Option::unwrap).collect()
    } else {
        loaded
            .iter()
            .map(|&(_, fid)| {
                let src = &db.get(fid).unwrap().text;
                forkline_syntax::parse(fid, src)
            })
            .collect()
    };

    for ((lib_name, fid), res) in loaded.iter().zip(parsed) {
        if res.diags.has_errors() {
            parse_errors += res.diags.error_count();
            ws.diags.extend(res.diags);
        }
        let src = &db.get(*fid).unwrap().text;
        ws.add_parsed_file(lib_name, &res.tree, src);
    }
    ws.analyze_all();
    if let Some(ref k) = sema_key
        && !sema_cache_hit
        && parse_errors == 0
        && !ws.diags.has_errors()
    {
        cache.put_check(&cache::CachedCheckEntry {
            workspace_sha256: k.clone(),
            files: total_files,
            entities: ws.entities.len(),
            packages: ws.packages.len(),
        });
    }
    (db, ws, total_files, parse_errors)
}

fn cmd_check(args: &[String]) -> ExitCode {
    let parsed_args = match parse_common_args(args) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline check: {e}");
            return ExitCode::FAILURE;
        }
    };
    if parsed_args.permissive_sema && !parsed_args.json {
        eprintln!("warning: --permissive-sema disables strict IEEE 1076 static semantic checks");
    }
    let t0 = Instant::now();
    let cache = cache::DiskCache::open(None, parsed_args.use_cache);
    let mut full_check_key: Option<String> = None;
    if cache.is_enabled() {
        let mut db_scan = SourceDb::new();
        let mut loaded_scan: Vec<(String, forkline_base::FileId)> = Vec::new();
        for lib in &parsed_args.libs {
            let mut combined_excl = parsed_args.excludes.clone();
            combined_excl.extend(lib.excludes.iter().cloned());
            for path in &collect_all_filtered(&lib.sources, &combined_excl) {
                if let Ok(fid) = db_scan.load_file(path) {
                    loaded_scan.push((lib.name.clone(), fid));
                }
            }
        }
        for path in &collect_all_filtered(&parsed_args.paths, &parsed_args.excludes) {
            if let Ok(fid) = db_scan.load_file(path) {
                loaded_scan.push(("work".to_owned(), fid));
            }
        }
        if !loaded_scan.is_empty() {
            let key = compute_workspace_check_key(
                &db_scan,
                &loaded_scan,
                !parsed_args.permissive_sema,
                parsed_args.strict_entities,
                parsed_args.top.as_deref(),
                parsed_args.arch.as_deref(),
                &parsed_args.generics,
                parsed_args.vhdl_std,
            );
            if let Some(hit) = cache.get_check(&key) {
                let ms = t0.elapsed().as_millis() as u64;
                if parsed_args.json {
                    let out = Json::obj(vec![
                        ("ok", Json::from(true)),
                        ("cached", Json::from(true)),
                        ("files", Json::from(hit.files)),
                        ("entities", Json::from(hit.entities)),
                        ("packages", Json::from(hit.packages)),
                        ("errors", Json::from(0usize)),
                        ("wall_ms", Json::UInt(ms)),
                        ("diagnostics", Json::Array(Vec::new())),
                    ]);
                    println!("{}", out.to_string_compact());
                } else {
                    println!(
                        "forkline check: {} files, {} entities, {} packages, 0 errors in {} ms (cached)",
                        hit.files, hit.entities, hit.packages, ms
                    );
                }
                return ExitCode::SUCCESS;
            }
            full_check_key = Some(key);
        }
    }
    let (db, mut ws, n_files, _) = parsed_args.load();
    if !ws.diags.has_errors()
        && let Some(ref top) = parsed_args.top
    {
        let mut opts = ElabOptions::new();
        opts.relaxed = parsed_args.relaxed;
        opts.arch_override = parsed_args.arch.clone();
        opts.strict_entities = parsed_args.strict_entities;
        for (k, v) in &parsed_args.generics {
            opts.top_generics.insert(k.clone(), v.clone());
        }
        if let Err(elab_diags) = elaborate(&mut ws, &db, top, &opts) {
            ws.diags.extend(elab_diags);
        }
    }
    let ms = t0.elapsed().as_millis() as u64;
    let n_err = ws.diags.error_count();
    if n_err == 0
        && ws.diags.items().is_empty()
        && let Some(ref key) = full_check_key
    {
        cache.put_check(&cache::CachedCheckEntry {
            workspace_sha256: key.clone(),
            files: n_files,
            entities: ws.entities.len(),
            packages: ws.packages.len(),
        });
    }

    if parsed_args.json {
        let diag_json = ws
            .diags
            .items()
            .iter()
            .map(|d| {
                Json::obj(vec![
                    ("severity", Json::from(d.severity.as_str())),
                    ("code", Json::from(d.code)),
                    ("msg", Json::from(d.format(&db))),
                ])
            })
            .collect();
        let out = Json::obj(vec![
            ("ok", Json::from(n_err == 0)),
            ("files", Json::from(n_files)),
            ("entities", Json::from(ws.entities.len())),
            ("packages", Json::from(ws.packages.len())),
            ("errors", Json::from(n_err)),
            ("wall_ms", Json::UInt(ms)),
            ("diagnostics", Json::Array(diag_json)),
        ]);
        println!("{}", out.to_string_compact());
    } else {
        for d in ws.diags.items() {
            eprintln!("{}", d.format(&db));
        }
        println!(
            "forkline check: {} files, {} entities, {} packages, {} errors in {} ms",
            n_files,
            ws.entities.len(),
            ws.packages.len(),
            n_err,
            ms
        );
    }

    if n_err == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn cmd_elab(args: &[String], mode: ElabMode) -> ExitCode {
    let parsed_args = match parse_common_args(args) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline elab: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(ref top) = parsed_args.top else {
        eprintln!("forkline: --top <ENTITY> is required");
        return ExitCode::FAILURE;
    };

    let t0 = Instant::now();
    let (db, mut ws, n_files, _) = parsed_args.load();
    if !parsed_args.permissive_sema && ws.diags.has_errors() {
        for d in ws.diags.items() {
            eprintln!("{}", d.format(&db));
        }
        return ExitCode::FAILURE;
    }
    let mut opts = ElabOptions::new();
    opts.relaxed = parsed_args.relaxed;
    opts.arch_override = parsed_args.arch;
    for (k, v) in parsed_args.generics {
        opts.top_generics.insert(k, v);
    }

    let design = match elaborate(&mut ws, &db, top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("{}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };
    let ms = t0.elapsed().as_millis() as u64;

    match mode {
        ElabMode::StaticModel => {
            let j = to_static_model_json(&design);
            if parsed_args.pretty {
                println!("{}", j.to_string_pretty());
            } else {
                println!("{}", j.to_string_compact());
            }
        }
        ElabMode::Tree => {
            for inst in &design.instances {
                let tag = if inst.is_generate_scope {
                    "gen"
                } else {
                    "inst"
                };
                println!(
                    "{} [{} {}] ({} sigs)",
                    inst.path,
                    tag,
                    inst.entity_name,
                    inst.signals.len()
                );
                for &sid in &inst.signals {
                    let s = design.signal(sid);
                    let w = s
                        .width
                        .map(|n| format!("{n}b"))
                        .unwrap_or_else(|| "?b".to_owned());
                    println!(
                        "  {} ({}, off={}, bytes={})",
                        s.path, w, s.state_offset, s.state_bytes
                    );
                }
            }
        }
        ElabMode::Summary => {
            let real_insts = design
                .instances
                .iter()
                .filter(|i| !i.is_generate_scope)
                .count();
            let gen_scopes = design.instances.len() - real_insts;
            if parsed_args.json {
                let out = Json::obj(vec![
                    ("ok", Json::from(true)),
                    ("top", Json::from(design.top_name.clone())),
                    ("files", Json::from(n_files)),
                    ("instances", Json::from(real_insts)),
                    ("generate_scopes", Json::from(gen_scopes)),
                    ("signals", Json::from(design.signals.len())),
                    ("drivers", Json::from(design.drivers.len())),
                    ("fsms", Json::from(design.fsms.len())),
                    ("connections", Json::from(design.connections.len())),
                    ("state_bytes", Json::from(design.total_state_bytes)),
                    ("wall_ms", Json::UInt(ms)),
                ]);
                println!("{}", out.to_string_compact());
            } else {
                println!(
                    "forkline elab `{}`: {} instances (+{} gen scopes), {} signals, {} drivers, {} FSMs, {} state bytes ({} ms)",
                    design.top_name,
                    real_insts,
                    gen_scopes,
                    design.signals.len(),
                    design.drivers.len(),
                    design.fsms.len(),
                    design.total_state_bytes,
                    ms
                );
            }
        }
    }

    ExitCode::SUCCESS
}

/// Parses a human time string into femtoseconds (`fs`) with checked arithmetic.
/// Bare integers default to nanoseconds (`ns`). Note: `"fs"` is checked before `'s'`
/// so `"500fs"` parses as `500` femtoseconds rather than `500` seconds!
pub(crate) fn parse_time_fs(raw: &str) -> Result<u64, String> {
    let s = raw.trim().to_ascii_lowercase();
    if s.is_empty() {
        return Err("empty time specification".to_owned());
    }
    // `max` / `none`: run to TIME'HIGH (2**63-1 fs), like GHDL without --stop-time.
    if s == "max" || s == "none" {
        return Ok(i64::MAX as u64);
    }
    let (num_str, mult_fs): (&str, u64) = if let Some(n) = s.strip_suffix("hr") {
        (n.trim(), 3_600_000_000_000_000_000)
    } else if let Some(n) = s.strip_suffix("min") {
        (n.trim(), 60_000_000_000_000_000)
    } else if let Some(n) = s.strip_suffix("sec") {
        (n.trim(), 1_000_000_000_000_000)
    } else if let Some(n) = s.strip_suffix("ms") {
        (n.trim(), 1_000_000_000_000)
    } else if let Some(n) = s.strip_suffix("us") {
        (n.trim(), 1_000_000_000)
    } else if let Some(n) = s.strip_suffix("ns") {
        (n.trim(), 1_000_000)
    } else if let Some(n) = s.strip_suffix("ps") {
        (n.trim(), 1_000)
    } else if let Some(n) = s.strip_suffix("fs") {
        (n.trim(), 1)
    } else if let Some(n) = s.strip_suffix('s') {
        (n.trim(), 1_000_000_000_000_000)
    } else {
        (s.as_str(), 1_000_000)
    };

    if let Ok(v) = num_str.parse::<u64>() {
        return v
            .checked_mul(mult_fs)
            .ok_or_else(|| format!("time `{raw}` overflows 64-bit femtoseconds"));
    }
    if let Ok(f) = num_str.parse::<f64>()
        && f.is_finite()
        && f >= 0.0
    {
        let scaled = f * (mult_fs as f64);
        if scaled <= (u64::MAX as f64) {
            return Ok(scaled.round() as u64);
        }
        return Err(format!("time `{raw}` overflows 64-bit femtoseconds"));
    }
    Err(format!(
        "invalid time `{raw}` (expected <N>[fs|ps|ns|us|ms|s|sec|min|hr] or max)"
    ))
}

pub(crate) fn parse_time_ns(raw: &str) -> Result<u64, String> {
    parse_time_fs(raw).map(|fs| fs / 1_000_000)
}

fn cmd_sim(args: &[String]) -> ExitCode {
    let mut stop_fs: Option<u64> = None;
    let mut wave_path: Option<PathBuf> = None;
    let mut fst_path: Option<PathBuf> = None;
    let mut wave_scope: Option<String> = None;
    let mut wave_on_error_path: Option<PathBuf> = None;
    let mut wave_window: usize = 1024;
    let mut wave_from_fs: u64 = 0;
    let mut cov_path: Option<PathBuf> = None;
    let mut provenance = false;
    let mut permissive = false;
    let mut verify_vm = false;
    let mut vm_stats = false;
    let mut fail_on_timeout: Option<bool> = None;
    let mut require_finish: Option<bool> = None;
    let mut filtered = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--stop" {
            i += 1;
            let Some(v) = args.get(i) else {
                eprintln!("forkline sim: expected time after --stop");
                return ExitCode::FAILURE;
            };
            match parse_time_fs(v) {
                Ok(fs) => stop_fs = Some(fs),
                Err(e) => {
                    eprintln!("forkline sim: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else if let Some(v) = args[i].strip_prefix("--stop=") {
            match parse_time_fs(v) {
                Ok(fs) => stop_fs = Some(fs),
                Err(e) => {
                    eprintln!("forkline sim: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else if args[i] == "--wave" {
            i += 1;
            if let Some(v) = args.get(i) {
                wave_path = Some(PathBuf::from(v));
            }
        } else if let Some(v) = args[i].strip_prefix("--wave=") {
            wave_path = Some(PathBuf::from(v));
        } else if args[i] == "--wave-scope" {
            i += 1;
            if let Some(v) = args.get(i) {
                wave_scope = Some(v.clone());
            }
        } else if let Some(v) = args[i].strip_prefix("--wave-scope=") {
            wave_scope = Some(v.to_owned());
        } else if args[i] == "--fst" {
            i += 1;
            if let Some(v) = args.get(i) {
                fst_path = Some(PathBuf::from(v));
            }
        } else if let Some(v) = args[i].strip_prefix("--fst=") {
            fst_path = Some(PathBuf::from(v));
        } else if args[i] == "--wave-on-error" {
            i += 1;
            if let Some(v) = args.get(i) {
                wave_on_error_path = Some(PathBuf::from(v));
            }
        } else if let Some(v) = args[i].strip_prefix("--wave-on-error=") {
            wave_on_error_path = Some(PathBuf::from(v));
        } else if args[i] == "--wave-window" {
            i += 1;
            if let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                wave_window = v.max(1);
            }
        } else if let Some(v) = args[i].strip_prefix("--wave-window=") {
            if let Ok(n) = v.parse::<usize>() {
                wave_window = n.max(1);
            }
        } else if args[i] == "--wave-from" {
            i += 1;
            let Some(v) = args.get(i) else {
                eprintln!("forkline sim: expected time after --wave-from");
                return ExitCode::FAILURE;
            };
            match parse_time_fs(v) {
                Ok(fs) => wave_from_fs = fs,
                Err(e) => {
                    eprintln!("forkline sim: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else if let Some(v) = args[i].strip_prefix("--wave-from=") {
            match parse_time_fs(v) {
                Ok(fs) => wave_from_fs = fs,
                Err(e) => {
                    eprintln!("forkline sim: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else if args[i] == "--cov" {
            i += 1;
            if let Some(v) = args.get(i) {
                cov_path = Some(PathBuf::from(v));
            }
        } else if let Some(v) = args[i].strip_prefix("--cov=") {
            cov_path = Some(PathBuf::from(v));
        } else if args[i] == "--provenance" {
            provenance = true;
        } else if args[i] == "--permissive" {
            permissive = true;
        } else if args[i] == "--verify-vm" {
            verify_vm = true;
        } else if args[i] == "--vm-stats" {
            vm_stats = true;
        } else if args[i] == "--fail-on-timeout" {
            fail_on_timeout = Some(true);
        } else if args[i] == "--allow-timeout" {
            fail_on_timeout = Some(false);
        } else if args[i] == "--require-finish" {
            require_finish = Some(true);
        } else {
            filtered.push(args[i].clone());
        }
        i += 1;
    }
    let parsed_args = match parse_common_args(&filtered) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline sim: {e}");
            return ExitCode::FAILURE;
        }
    };
    let fail_on_timeout = fail_on_timeout.unwrap_or(parsed_args.manifest_fail_on_timeout);
    let require_finish = require_finish.unwrap_or(parsed_args.manifest_require_finish);
    let stop_fs = match stop_fs {
        Some(fs) => fs,
        None => match parsed_args.manifest_sim_stop.as_deref() {
            Some(s) => match parse_time_fs(s) {
                Ok(fs) => fs,
                Err(e) => {
                    eprintln!("forkline sim (manifest): {e}");
                    return ExitCode::FAILURE;
                }
            },
            None => 10_000_000_000, // 10 us default in fs
        },
    };
    let wave_scope = wave_scope.or(parsed_args.manifest_wave_scope.clone());
    let Some(top) = parsed_args.top.clone() else {
        eprintln!("forkline sim: --top <TB> is required");
        return ExitCode::FAILURE;
    };

    let t0 = Instant::now();
    let (db, mut ws, _, _) = parsed_args.load();
    if !parsed_args.permissive_sema && ws.diags.has_errors() {
        for d in ws.diags.items() {
            eprintln!("{}", d.format(&db));
        }
        return ExitCode::FAILURE;
    }
    let mut opts = ElabOptions::new();
    opts.relaxed = parsed_args.relaxed;
    opts.arch_override = parsed_args.arch;
    opts.strict_entities = parsed_args.strict_entities;
    for (k, v) in parsed_args.generics {
        opts.top_generics.insert(k, v);
    }
    let design = match elaborate(&mut ws, &db, &top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("{}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };
    if !parsed_args.json {
        for w in &design.warnings {
            eprintln!("{w}");
        }
    }
    let t_sim = Instant::now();
    let mut sim = Simulator::new_with_strict(&design, !permissive);
    if verify_vm {
        sim.set_verify_vm(true);
    }
    if provenance {
        sim.enable_provenance();
    }
    let cov_plan = if cov_path.is_some() {
        Some(sim.enable_coverage(Some(&db)))
    } else {
        None
    };
    if let Some(ref fp) = fst_path {
        match FstWriter::create_filtered(
            fp,
            &design,
            wave_from_fs,
            wave_scope.as_deref(),
        ) {
            Ok(w) => sim.attach_fst(w),
            Err(e) => {
                eprintln!("forkline sim: failed to create FST `{}`: {e}", fp.display());
                return ExitCode::FAILURE;
            }
        }
    } else if let Some(ref wp) = wave_on_error_path {
        sim.attach_wave_on_error(WaveRingBuffer::new(wp, &design, wave_window));
    } else if let Some(ref wp) = wave_path {
        let is_fst = wp
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("fst"));
        if is_fst {
            match FstWriter::create_filtered(
                wp,
                &design,
                wave_from_fs,
                wave_scope.as_deref(),
            ) {
                Ok(w) => sim.attach_fst(w),
                Err(e) => {
                    eprintln!("forkline sim: failed to create FST `{}`: {e}", wp.display());
                    return ExitCode::FAILURE;
                }
            }
        } else {
            match VcdWriter::create(wp, &design, wave_from_fs) {
                Ok(w) => sim.attach_vcd(w),
                Err(e) => {
                    eprintln!("forkline sim: failed to create VCD `{}`: {e}", wp.display());
                    return ExitCode::FAILURE;
                }
            }
        }
    }
    sim.run_until(stop_fs);
    let stop_reason = sim.state.stop_reason;
    let mut timeout_err: Option<String> = None;
    if sim.state.errors == 0 && sim.state.exit_code == 0 {
        if require_finish && stop_reason != StopReason::Finished {
            timeout_err = Some(format!(
                "** Error: simulation did not call std.env.finish/stop before {} ns (stop_reason={})",
                sim.state.now_fs / 1_000_000,
                stop_reason.as_str()
            ));
        } else if fail_on_timeout && stop_reason == StopReason::TimeLimit {
            timeout_err = Some(format!(
                "** Error: simulation timed out at --stop={} ns with pending events (possible deadlock/hang)",
                sim.state.now_fs / 1_000_000
            ));
        }
    }
    if timeout_err.is_some() {
        sim.state.errors += 1;
    }
    sim.finish_wave();
    let sim_ms = t_sim.elapsed().as_secs_f64() * 1000.0;
    let total_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let ok = sim.state.errors == 0 && sim.state.exit_code == 0;

    if let (Some(cp), Some(plan), Some(cov_state)) =
        (&cov_path, &cov_plan, sim.state.coverage.as_deref())
    {
        if let Some(parent) = cp.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = std::fs::create_dir_all(parent);
        }
        let summary = match std::fs::File::create(cp)
            .and_then(|f| {
                let mut bw = std::io::BufWriter::with_capacity(64 * 1024, f);
                let s = write_coverage_json(&mut bw, &design, Some(&db), plan, cov_state)?;
                std::io::Write::flush(&mut bw)?;
                Ok(s)
            }) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("forkline sim: failed to write coverage `{}`: {e}", cp.display());
                return ExitCode::FAILURE;
            }
        };
        if !parsed_args.json {
            println!(
                "forkline cov `{}`: stmt={}/{} branch={}/{} toggle={}/{} fsm_edge={}/{} -> {}",
                design.top_name,
                summary.stmt_hit,
                summary.stmt_total,
                summary.br_hit,
                summary.br_total,
                summary.tog_hit,
                summary.tog_total,
                summary.fsm_hit,
                summary.fsm_total,
                cp.display()
            );
        }
    }

    if parsed_args.json {
        let mut out_lines = sim.state.output_lines.clone();
        if let Some(ref te) = timeout_err {
            out_lines.push(te.clone());
        }
        let mut fields = vec![
            ("ok", Json::from(ok)),
            ("top", Json::from(design.top_name.clone())),
            ("stop_reason", Json::from(stop_reason.as_str())),
            ("t_ns", Json::UInt(sim.state.now_fs / 1_000_000)),
            ("checks", Json::from(sim.state.probe.checks)),
            ("errors", Json::from(sim.state.errors)),
            ("cow_reg_bytes", Json::from(sim.state.cow_register_bytes())),
            ("state_bytes", Json::from(design.total_state_bytes)),
            ("bytecode_procs", Json::from(sim.plan.bytecode.compiled_count)),
            ("total_procs", Json::from(design.processes.len())),
            ("sim_ms", Json::Float(sim_ms)),
            ("wall_ms", Json::Float(total_ms)),
            (
                "output",
                Json::Array(out_lines.into_iter().map(Json::from).collect()),
            ),
        ];
        if vm_stats {
            let st = sim.plan.vm_stats();
            let reasons = st
                .fallback_reasons
                .iter()
                .map(|(r, c)| Json::obj(vec![("reason", Json::from(*r)), ("count", Json::from(*c))]))
                .collect();
            fields.push((
                "vm_stats",
                Json::obj(vec![
                    ("total_procs", Json::from(st.total_procs)),
                    ("compiled_vm", Json::from(st.compiled_vm)),
                    ("collapsed_ports", Json::from(st.collapsed_ports)),
                    ("fallback_eval", Json::from(st.fallback_eval)),
                    ("fast_path_pct", Json::Float(st.fast_path_pct())),
                    ("fallback_reasons", Json::Array(reasons)),
                ]),
            ));
        }
        let out = Json::obj(fields);
        println!("{}", out.to_string_compact());
    } else {
        let mut spans = sim.state.error_spans.iter().peekable();
        for (i, line) in sim.state.output_lines.iter().enumerate() {
            println!("{line}");
            while let Some(&(_, sp)) = spans.next_if(|(li, _)| *li == i) {
                let sp = tighten_range_error_span(&db, line, sp);
                for s in db.snippet_lines(sp) {
                    println!("{s}");
                }
            }
            if let Some((li, frames)) = &sim.state.error_trace
                && *li == i
            {
                for f in frames {
                    println!("{f}");
                }
                // NVC sometimes prints the file name after the call stack (bounds16).
                if let Some((_, sp)) = sim.state.error_spans.iter().find(|(li2, _)| *li2 == i) {
                    if let Some(f) = db.get(sp.file) {
                        if let Some(name) = f.path.file_name() {
                            println!("{}", name.to_string_lossy());
                        }
                    }
                }
            }
        }
        if let Some(ref te) = timeout_err {
            eprintln!("{te}");
        }
        if std::env::var_os("FORKLINE_FINAL_TIME").is_some() {
            // Conformance harness: final simulation time and delta, compared to GHDL's
            // `--disp-time` (report-only). `state.delta` counts delta cycles run at
            // `now`; GHDL prints the index of the last one, hence `- 1`.
            println!(
                "forkline final-time: {} fs +{}",
                sim.state.now_fs,
                sim.state.delta.saturating_sub(1)
            );
        }
        let status_label = match (ok, stop_reason) {
            (true, StopReason::TimeLimit) => "PASS (time_limit)",
            (true, _) => "PASS",
            (false, _) => "FAIL",
        };
        println!(
            "forkline sim `{}`: {} at {} ns (stop={}, checks={}, errors={}, cow={} B, vm={}/{} procs, sim={:.2} ms, total={:.2} ms)",
            design.top_name,
            status_label,
            sim.state.now_fs / 1_000_000,
            stop_reason.as_str(),
            sim.state.probe.checks,
            sim.state.errors,
            sim.state.cow_register_bytes(),
            sim.plan.bytecode.compiled_count,
            design.processes.len(),
            sim_ms,
            total_ms
        );
        if vm_stats {
            let st = sim.plan.vm_stats();
            let reasons_str = if st.fallback_reasons.is_empty() {
                "none".to_owned()
            } else {
                st.fallback_reasons
                    .iter()
                    .map(|(r, c)| format!("{r}={c}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            println!(
                "forkline vm-stats: fast_path={:.1}% (vm={}, collapsed_ports={}, fallback={}, total={}) reasons=[{}]",
                st.fast_path_pct(),
                st.compiled_vm,
                st.collapsed_ports,
                st.fallback_eval,
                st.total_procs,
                reasons_str
            );
            println!(
                "forkline vm-stats: compiled_subprograms={} bridge_subprograms={} bridge_calls={}",
                sim.plan.bytecode.compiled_subprograms,
                sim.plan.bytecode.sub_by_body.len(),
                sim.state.vm_bridge_calls
            );
        }
    }

    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}


fn collect_all(paths: &[PathBuf]) -> Vec<PathBuf> {
    collect_all_filtered(paths, &[])
}

fn collect_all_filtered(paths: &[PathBuf], excludes: &[String]) -> Vec<PathBuf> {
    let mut files = Vec::new();
    for p in paths {
        let p_str = p.to_string_lossy();
        if p_str.contains('*') || p_str.contains('?') {
            let norm = p_str.replace('\\', "/");
            let prefix_end = norm
                .find(['*', '?'])
                .and_then(|idx| norm[..idx].rfind('/'))
                .map(|slash| PathBuf::from(&norm[..slash]))
                .unwrap_or_else(|| PathBuf::from("."));
            let mut cand = Vec::new();
            collect_vhdl_files(&prefix_end, &mut cand);
            for c in cand {
                if path_matches_exclude(&c, &norm) {
                    files.push(c);
                }
            }
        } else {
            collect_vhdl_files(p, &mut files);
        }
    }
    if !excludes.is_empty() {
        files.retain(|f| !excludes.iter().any(|ex| path_matches_exclude(f, ex)));
    }
    files.sort();
    files.dedup();
    files
}


fn cmd_mcp(args: &[String]) -> ExitCode {
    let mut root: Option<PathBuf> = None;
    let mut max_sessions: usize = 16;
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a == "-h" || a == "--help" {
            eprintln!(
                "forkline mcp [--root <DIR>] [--max-sessions N]\n\n\
                 Start a resident stdio MCP server.\n\
                 --root defaults to the current directory.\n\
                 --max-sessions defaults to 16 (must be > 0).\n\
                 Logs go to stderr; stdout is JSON-RPC only."
            );
            return ExitCode::SUCCESS;
        } else if a == "--root" {
            i += 1;
            let Some(val) = args.get(i) else {
                eprintln!("forkline mcp: expected directory after --root");
                return ExitCode::FAILURE;
            };
            root = Some(PathBuf::from(val));
        } else if let Some(val) = a.strip_prefix("--root=") {
            if val.is_empty() {
                eprintln!("forkline mcp: expected directory after --root=");
                return ExitCode::FAILURE;
            }
            root = Some(PathBuf::from(val));
        } else if a == "--max-sessions" {
            i += 1;
            let Some(val) = args.get(i) else {
                eprintln!("forkline mcp: expected N after --max-sessions");
                return ExitCode::FAILURE;
            };
            match parse_max_sessions(val) {
                Ok(n) => max_sessions = n,
                Err(e) => {
                    eprintln!("forkline mcp: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else if let Some(val) = a.strip_prefix("--max-sessions=") {
            match parse_max_sessions(val) {
                Ok(n) => max_sessions = n,
                Err(e) => {
                    eprintln!("forkline mcp: {e}");
                    return ExitCode::FAILURE;
                }
            }
        } else {
            eprintln!("forkline mcp: unknown argument `{a}`");
            return ExitCode::FAILURE;
        }
        i += 1;
    }

    let root = match root {
        Some(p) => p,
        None => match std::env::current_dir() {
            Ok(p) => p,
            Err(e) => {
                eprintln!("forkline mcp: {e}");
                return ExitCode::FAILURE;
            }
        },
    };

    let mut server = match McpServer::new(&root, max_sessions) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("forkline mcp: {err}");
            return ExitCode::FAILURE;
        }
    };
    server.serve_stdio();
    ExitCode::SUCCESS
}

fn cmd_aot(args: &[String]) -> ExitCode {
    let mut out_path: Option<PathBuf> = None;
    let mut rest: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a == "-o" || a == "--out" {
            i += 1;
            let Some(val) = args.get(i) else {
                eprintln!("forkline aot: expected file path after {a}");
                return ExitCode::FAILURE;
            };
            out_path = Some(PathBuf::from(val));
        } else if let Some(val) = a.strip_prefix("--out=") {
            out_path = Some(PathBuf::from(val));
        } else {
            rest.push(a.clone());
        }
        i += 1;
    }

    let parsed_args = match parse_common_args(&rest) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("forkline aot: {e}");
            return ExitCode::FAILURE;
        }
    };
    let Some(top) = parsed_args.top.as_deref() else {
        eprintln!("forkline aot: missing required --top <ENTITY>");
        return ExitCode::FAILURE;
    };

    let t0 = Instant::now();
    let (db, mut ws, _n_files, parse_errs) = parsed_args.load();
    if parse_errs > 0 {
        eprintln!("forkline aot: {parse_errs} parse error(s)");
        return ExitCode::FAILURE;
    }

    let mut opts = ElabOptions::new();
    opts.relaxed = parsed_args.relaxed;
    opts.arch_override = parsed_args.arch.clone();
    opts.top_generics = parsed_args.generics.iter().cloned().collect();
    opts.strict_entities = parsed_args.strict_entities;
    let design = match elaborate(&mut ws, &db, top, &opts) {
        Ok(d) => d,
        Err(diags) => {
            for d in diags.items() {
                eprintln!("forkline aot: {}", d.format(&db));
            }
            return ExitCode::FAILURE;
        }
    };

    let plan = forkline_sim::SimPlan::build(&design);
    let emission = forkline_sim::emit_aot_c99(&design, &plan);
    let ms = t0.elapsed().as_millis() as u64;

    if let Some(ref p) = out_path {
        if let Some(parent) = p.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = std::fs::create_dir_all(parent);
        }
        if let Err(e) = std::fs::write(p, &emission.c_source) {
            eprintln!("forkline aot: failed to write `{}`: {e}", p.display());
            return ExitCode::FAILURE;
        }
    }

    if parsed_args.json {
        let mut pairs = vec![
            ("ok", Json::Bool(true)),
            ("wall_ms", Json::UInt(ms)),
            ("emission", emission.to_json()),
        ];
        if let Some(ref p) = out_path {
            pairs.push(("out", Json::from(p.display().to_string())));
        }
        println!("{}", Json::obj(pairs).to_string_compact());
    } else if let Some(ref p) = out_path {
        println!(
            "forkline aot `{}` -> {} ({} / {} procs lowered, {} signals, {} bytes, {} ms)",
            emission.top_entity,
            p.display(),
            emission.lowered_procs,
            emission.total_procs,
            emission.signal_count,
            emission.c_source.len(),
            ms
        );
    } else {
        print!("{}", emission.c_source);
    }

    ExitCode::SUCCESS
}

fn parse_max_sessions(val: &str) -> Result<usize, String> {
    let n: usize = val
        .parse()
        .map_err(|_| format!("invalid --max-sessions `{val}`"))?;
    if n == 0 {
        return Err("--max-sessions must be greater than 0".to_owned());
    }
    Ok(n)
}


fn collect_vhdl_files(path: &Path, out: &mut Vec<PathBuf>) {
    if path.is_file() {
        out.push(path.to_path_buf());
        return;
    }
    if let Ok(rd) = std::fs::read_dir(path) {
        for entry in rd.flatten() {
            let p = entry.path();
            if p.is_dir() {
                collect_vhdl_files(&p, out);
            } else if let Some(ext) = p.extension().and_then(|e| e.to_str())
                && (ext.eq_ignore_ascii_case("vhd") || ext.eq_ignore_ascii_case("vhdl"))
            {
                out.push(p);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{parse_time_fs, parse_time_ns};

    #[test]
    fn parse_time_handles_femtoseconds_picoseconds_and_overflow() {
        assert_eq!(parse_time_fs("500fs"), Ok(500));
        assert_eq!(parse_time_fs("500ps"), Ok(500_000));
        assert_eq!(parse_time_fs("10ns"), Ok(10_000_000));
        assert_eq!(parse_time_fs("10"), Ok(10_000_000));
        assert_eq!(parse_time_fs("1 min"), Ok(60_000_000_000_000_000));
        assert_eq!(parse_time_fs("2hr"), Ok(7_200_000_000_000_000_000));
        assert_eq!(parse_time_fs("max"), Ok(i64::MAX as u64));
        assert_eq!(parse_time_fs("2us"), Ok(2_000_000_000));
        assert_eq!(parse_time_fs("3ms"), Ok(3_000_000_000_000));
        assert_eq!(parse_time_fs("1s"), Ok(1_000_000_000_000_000));
        assert_eq!(parse_time_fs("1sec"), Ok(1_000_000_000_000_000));
        assert_eq!(parse_time_fs("0.5ns"), Ok(500_000));
        assert!(parse_time_fs("999999999999999999s").is_err());
        assert!(parse_time_fs("bogus").is_err());

        // `parse_time_ns` must NOT misparse `"500fs"` as `"500"` + `'s'` (`1_000_000_000 ns`)!
        assert_eq!(parse_time_ns("500fs"), Ok(0));
        assert_eq!(parse_time_ns("2000000fs"), Ok(2));
        assert_eq!(parse_time_ns("500ps"), Ok(0));
        assert_eq!(parse_time_ns("2000ps"), Ok(2));
        assert_eq!(parse_time_ns("1s"), Ok(1_000_000_000));
        assert_eq!(parse_time_ns("1.5us"), Ok(1_500));
        assert!(parse_time_ns("abcns").is_err());
        assert!(parse_time_ns("badsec").is_err());
    }
}

fn tighten_range_error_span(db: &forkline_base::SourceDb, err_line: &str, span: forkline_base::Span) -> forkline_base::Span {
    // NVC points declaration/init errors at the object name (bounds16:
    // `variable r : natural := x` carets `r`), but assignment errors at the
    // value expression (bounds11 `i + 1`, bounds28 `n * fs`).
    if !range_error_is_on_decl(db, span) {
        return span;
    }
    let lower = err_line.to_ascii_lowercase();
    for key in [" for variable ", " for signal ", " for constant "] {
        if let Some(i) = lower.rfind(key) {
            let rest = &err_line[i + key.len()..];
            let ident: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if !ident.is_empty() {
                return db.tighten_span_to_ident(span, &ident);
            }
        }
    }
    span
}

fn range_error_is_on_decl(db: &forkline_base::SourceDb, span: forkline_base::Span) -> bool {
    let Some(f) = db.get(span.file) else {
        return false;
    };
    if span.file.is_synthetic() || span.start as usize > f.text.len() {
        return false;
    }
    let lc = f.line_col(span.start);
    let line_start = span.start as usize - (lc.col as usize - 1);
    let line_end = f.text[line_start..].find('\n').map_or(f.text.len(), |i| line_start + i);
    let line = f.text[line_start..line_end].trim_start().to_ascii_lowercase();
    line.starts_with("variable ")
        || line.starts_with("shared variable ")
        || line.starts_with("constant ")
        || line.starts_with("signal ")
}
