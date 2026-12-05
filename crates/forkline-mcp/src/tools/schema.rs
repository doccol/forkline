use forkline_base::Json;

use super::ToolSpec;

fn prop_string() -> Json {
    Json::obj(vec![("type", Json::from("string"))])
}

fn prop_string_pat(pattern: &str) -> Json {
    Json::obj(vec![
        ("type", Json::from("string")),
        ("pattern", Json::from(pattern)),
    ])
}

fn schema(props: Vec<(&str, Json)>, required: &[&str]) -> Json {
    Json::obj(vec![
        ("type", Json::from("object")),
        ("additionalProperties", Json::Bool(false)),
        (
            "properties",
            Json::Object(props.into_iter().map(|(k, v)| (k.to_owned(), v)).collect()),
        ),
        (
            "required",
            Json::Array(required.iter().copied().map(Json::from).collect()),
        ),
    ])
}

fn ann(read_only: bool, destructive: bool) -> Json {
    Json::obj(vec![
        ("readOnlyHint", Json::Bool(read_only)),
        ("destructiveHint", Json::Bool(destructive)),
    ])
}

fn str_array_prop() -> Json {
    Json::obj(vec![
        ("type", Json::from("array")),
        ("items", prop_string()),
        ("maxItems", Json::from(64_i64)),
    ])
}

pub(super) fn build_specs() -> Vec<ToolSpec> {
    let ident = "^[A-Za-z_][A-Za-z0-9_]{0,63}$";
    let signal = "^[A-Za-z0-9_.:()\\[\\]*/]{1,256}$";
    let time = r"^\d+(\.\d+)?(fs|ps|ns|us|ms|s)?$";
    let regex = r"^[^\x00-\x1f]{1,200}$";
    let expr = "^[A-Za-z0-9_.:()\\[\\]*<>=!&| '\"~+\\-/]{1,200}$";
    let cp = "^[A-Za-z0-9_.-]{1,64}$";

    let mut specs = Vec::new();
    let push = |specs: &mut Vec<ToolSpec>,
                name: &'static str,
                description: &'static str,
                input_schema: Json,
                read_only: bool,
                destructive: bool| {
        specs.push(ToolSpec {
            name,
            description,
            input_schema,
            annotations: ann(read_only, destructive),
        });
    };

    push(
        &mut specs,
        "forkline_load",
        "Compile VHDL sources inside the project root and open a simulation session.",
        schema(
            vec![
                ("top", prop_string_pat(ident)),
                ("src", str_array_prop()),
                (
                    "generics",
                    Json::obj(vec![
                        ("type", Json::from("array")),
                        ("items", prop_string()),
                    ]),
                ),
                (
                    "auto_checkpoint_ns",
                    Json::obj(vec![(
                        "description",
                        Json::from("Nanoseconds as a number, or a time string."),
                    )]),
                ),
                ("session_id", prop_string()),
                ("provenance", Json::obj(vec![("type", Json::from("boolean"))])),
                ("coverage", Json::obj(vec![("type", Json::from("boolean"))])),
            ],
            &["top", "src"],
        ),
        false,
        false,
    );
    push(
        &mut specs,
        "forkline_close",
        "Close a simulation session and release its memory slot.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
            ],
            &["session_id"],
        ),
        false,
        true,
    );
    push(
        &mut specs,
        "forkline_tree",
        "List hierarchical signal paths for a session.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
            ],
            &[],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_find",
        "Filter signal paths by a substring or star wildcard.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("regex", prop_string_pat(regex)),
                ("pattern", prop_string_pat(regex)),
                ("query", prop_string_pat(regex)),
            ],
            &[],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_static_model",
        "Return the elaborated static model for a session.",
        schema(vec![("session_id", prop_string())], &["session_id"]),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_run",
        "Advance a session until a time or a number of rising clock edges.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("until", prop_string_pat(time)),
                ("time", prop_string_pat(time)),
                ("cycles", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("clock", prop_string_pat(signal)),
            ],
            &["session_id"],
        ),
        false,
        false,
    );
    push(
        &mut specs,
        "forkline_step",
        "Advance a session by one nanosecond, or until a time or cycle count.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("until", prop_string_pat(time)),
                ("time", prop_string_pat(time)),
                ("cycles", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("clock", prop_string_pat(signal)),
            ],
            &["session_id"],
        ),
        false,
        false,
    );
    push(
        &mut specs,
        "forkline_checkpoint",
        "Name the active simulation state so it can be restored later.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("name", prop_string_pat(cp)),
                ("note", prop_string()),
            ],
            &["session_id", "name"],
        ),
        false,
        false,
    );
    push(
        &mut specs,
        "forkline_rewind",
        "Restore a named checkpoint or rewind the active branch to a time.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("name", prop_string_pat(cp)),
                ("at", prop_string_pat(time)),
            ],
            &["session_id"],
        ),
        false,
        true,
    );
    push(
        &mut specs,
        "forkline_branch",
        "Create a branch from the active head or from a checkpoint and switch to it.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("name", prop_string_pat(cp)),
                ("from", prop_string_pat(cp)),
            ],
            &["session_id", "name"],
        ),
        false,
        false,
    );
    push(
        &mut specs,
        "forkline_get",
        "Read a signal value, optionally after moving the active branch to a time.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("path", prop_string_pat(signal)),
                ("at", prop_string_pat(time)),
            ],
            &["session_id", "path"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_when",
        "List rising times of a path-compare predicate on a 1 ns grid.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("expr", prop_string_pat(expr)),
                ("from", prop_string_pat(time)),
                ("to", prop_string_pat(time)),
            ],
            &["session_id", "expr"],
        ),
        false,
        true,
    );
    push(
        &mut specs,
        "forkline_changes",
        "Record value changes of one signal on a 1 ns grid.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("path", prop_string_pat(signal)),
                ("from", prop_string_pat(time)),
                ("to", prop_string_pat(time)),
            ],
            &["session_id", "path"],
        ),
        false,
        true,
    );
    push(
        &mut specs,
        "forkline_force",
        "Force a signal to a logic value, optionally for a duration.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("path", prop_string_pat(signal)),
                ("value", prop_string()),
                ("bit", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(0_i64))])),
                ("for", prop_string_pat(time)),
            ],
            &["session_id", "path", "value"],
        ),
        false,
        true,
    );
    push(
        &mut specs,
        "forkline_deposit",
        "Deposit a logic value without holding a force.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("path", prop_string_pat(signal)),
                ("value", prop_string()),
                ("bit", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(0_i64))])),
            ],
            &["session_id", "path", "value"],
        ),
        false,
        true,
    );
    push(
        &mut specs,
        "forkline_release",
        "Clear a force on a signal.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("path", prop_string_pat(signal)),
            ],
            &["session_id", "path"],
        ),
        false,
        true,
    );
    let vcd_schema = schema(
        vec![
            ("session_id", prop_string()),
            ("session", prop_string()),
            ("from", prop_string_pat(time)),
            ("to", prop_string_pat(time)),
        ],
        &["from", "to"],
    );
    push(
        &mut specs,
        "forkline_vcd",
        "Write a VCD window and restore the session to its previous head.",
        vcd_schema.clone(),
        false,
        false,
    );
    push(
        &mut specs,
        "forkline_wave_window",
        "Write a VCD window and restore the session to its previous head.",
        vcd_schema,
        false,
        false,
    );
    let diff_schema = schema(
        vec![
            ("session_id", prop_string()),
            ("session", prop_string()),
            ("inject", prop_string_pat(signal)),
            ("path", prop_string_pat(signal)),
            ("bit", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(0_i64))])),
            ("at", prop_string_pat(time)),
            ("until", prop_string_pat(time)),
            ("stop", prop_string_pat(time)),
            ("to", prop_string_pat(time)),
            ("sig", prop_string_pat(signal)),
            ("signal", prop_string_pat(signal)),
        ],
        &["at"],
    );
    push(
        &mut specs,
        "forkline_diff",
        "One-shot lockstep diff: deposit-flip a bit on a copy and report the root cause and causal chain.",
        diff_schema.clone(),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_diff_branches",
        "Lockstep-diff two branches of a provenance-enabled session.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("left", prop_string()),
                ("from", prop_string()),
                ("right", prop_string()),
                ("to", prop_string()),
                ("until", prop_string_pat(time)),
                ("stop", prop_string_pat(time)),
                ("sig", prop_string_pat(signal)),
                ("signal", prop_string_pat(signal)),
            ],
            &[],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_slice",
        "Backward causal slice of a signal on the active branch.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("path", prop_string_pat(signal)),
                ("signal", prop_string_pat(signal)),
                ("at", prop_string_pat(time)),
                ("depth", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(0_i64))])),
            ],
            &[],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "probe_run",
        "Run a session, loading top and src first when no session_id is given.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("top", prop_string_pat(ident)),
                ("toplevel", prop_string_pat(ident)),
                ("src", str_array_prop()),
                ("files", str_array_prop()),
                ("sources", str_array_prop()),
                ("generics", Json::obj(vec![("type", Json::from("array")), ("items", prop_string())])),
                ("auto_checkpoint_ns", Json::obj(vec![("description", Json::from("number or time"))])),
                ("until", prop_string_pat(time)),
                ("time", prop_string_pat(time)),
                ("cycles", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("clock", prop_string_pat(signal)),
            ],
            &[],
        ),
        false,
        false,
    );
    push(
        &mut specs,
        "probe_get",
        "Read a signal. Accepts path or signal.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("path", prop_string_pat(signal)),
                ("signal", prop_string_pat(signal)),
                ("at", prop_string_pat(time)),
            ],
            &[],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "probe_when",
        "Rising predicate times. Accepts expr or expression.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("expr", prop_string_pat(expr)),
                ("expression", prop_string_pat(expr)),
                ("from", prop_string_pat(time)),
                ("to", prop_string_pat(time)),
            ],
            &[],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "probe_changes",
        "Signal changes on a 1 ns grid. Accepts path or signal.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("path", prop_string_pat(signal)),
                ("signal", prop_string_pat(signal)),
                ("from", prop_string_pat(time)),
                ("to", prop_string_pat(time)),
            ],
            &[],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "probe_tree",
        "List signal paths for a session.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
            ],
            &[],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "probe_find",
        "Filter signal paths. Accepts regex, pattern, or query.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("regex", prop_string_pat(regex)),
                ("pattern", prop_string_pat(regex)),
                ("query", prop_string_pat(regex)),
            ],
            &[],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "probe_setup",
        "List .vhd and .vhdl files under the project root.",
        schema(vec![], &[]),
        true,
        false,
    );
    push(
        &mut specs,
        "probe_diff",
        "One-shot lockstep diff. Alias of forkline_diff.",
        diff_schema.clone(),
        true,
        false,
    );
    push(
        &mut specs,
        "probe_diff_last_pass",
        "One-shot lockstep diff. Alias of forkline_diff.",
        diff_schema,
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_cov_report",
        "Run or query native statement/branch/toggle/FSM coverage on a session up to `until`.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("until", prop_string_pat(time)),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_psl_status",
        "Return native `-- psl` assertion errors and `cover { P }` hit counts on the active branch.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_formal_smt2",
        "Lower the session design into QF_BV SMT-LIB2 for reachability or PSL BMC, optionally solving with z3/bitwuzla.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("cycles", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("target", prop_string()),
                ("check_psl", Json::obj(vec![("type", Json::from("boolean"))])),
                ("strict", Json::obj(vec![("type", Json::from("boolean"))])),
                ("allow_partial", Json::obj(vec![("type", Json::from("boolean"))])),
                (
                    "solver",
                    Json::obj(vec![
                        ("type", Json::from("string")),
                        (
                            "enum",
                            Json::Array(
                                forkline_formal::ALLOWED_SOLVERS
                                    .iter()
                                    .map(|&s| Json::from(s))
                                    .collect(),
                            ),
                        ),
                    ]),
                ),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_tbf_xguard",
        "Arm, disarm, or query native `tbf_xguard` U/X monitoring on the active branch.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("arm", Json::obj(vec![("type", Json::from("boolean"))])),
                ("scope", prop_string()),
            ],
            &["session_id"],
        ),
        false,
        true,
    );
    push(
        &mut specs,
        "forkline_fault_campaign",
        "Run a parallel CoW Fault Engine v2 campaign (SEU/MBU/SET/SA0/SA1 + COI pruning + causal clusters) on the loaded design.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("scope", prop_string()),
                ("include_prefix", prop_string()),
                ("model", prop_string()),
                ("at", Json::obj(vec![("type", Json::from("array")), ("items", prop_string())])),
                ("stop", prop_string()),
                ("detect", prop_string()),
                ("out", prop_string()),
                ("coi_prune", Json::obj(vec![("type", Json::from("boolean"))])),
                ("threads", Json::obj(vec![("type", Json::from("integer"))])),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_close_holes",
        "Inspect live uncovered FSM/toggle coverage holes on the active branch and lower/solve formal witnesses (SMT2 + BTOR2).",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("cycles", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("max_holes", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("solver", prop_string()),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_wave_sparkline",
        "Render compact LLM-friendly ASCII waveform sparklines and transition timelines across a time window using an isolated CoW branch.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("signals", Json::obj(vec![("type", Json::from("array")), ("items", prop_string())])),
                ("from", prop_string()),
                ("to", prop_string()),
                ("samples", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(2_i64))])),
            ],
            &["session_id", "signals", "to"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_formal_btor2",
        "Export word-level BTOR2 transition system for unbounded model checking (pono/avr/bitwuzla).",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("target", prop_string()),
                ("check_psl", Json::obj(vec![("type", Json::from("boolean"))])),
                ("strict", Json::obj(vec![("type", Json::from("boolean"))])),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_cdc",
        "Run static Clock-Domain-Crossing (CDC) & async-reset analysis on the elaborated design (0 simulation cost).",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("ignore", Json::obj(vec![("type", Json::from("array")), ("items", prop_string())])),
                ("async_inputs", Json::obj(vec![("type", Json::from("boolean"))])),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_chaos",
        "Run paired CoW power-up seed chaos (0x55/0xAA or xprop 0x00/0xFF), optional BRAM RDW collision perturbation, valid-qualified comparison, and single-target culprit isolation.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("scope", prop_string()),
                ("at", prop_string()),
                ("stop", prop_string()),
                ("xprop", Json::obj(vec![("type", Json::from("boolean"))])),
                ("rdw", Json::obj(vec![("type", Json::from("boolean"))])),
                ("seeds", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(0_i64))])),
                ("isolate", Json::obj(vec![("type", Json::from("boolean"))])),
                ("no_auto_qual", Json::obj(vec![("type", Json::from("boolean"))])),
                ("observe", Json::obj(vec![("type", Json::from("array")), ("items", prop_string())])),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_mine",
        "Mine RTL invariants (onehot, onehot0, mutex, gray, range, implies, implies_next, reqack, fsm) from a passing run, optionally rank by CoW mutant kills, and emit a synthesizable VHDL-2008 flight-recorder monitor.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("scope", prop_string()),
                ("clock", prop_string()),
                ("reset", prop_string()),
                ("start", prop_string()),
                ("stop", prop_string()),
                ("rank_mutants", Json::obj(vec![("type", Json::from("boolean"))])),
                ("max_mutants", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("emit_hw_monitor", Json::obj(vec![("type", Json::from("boolean"))])),
                ("top_n", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_hw_replay",
        "Replay a captured VCD, CSV (SignalTap/ILA/Saleae), or probe-capture-1 JSON waveform directly against the loaded DUT and report the first hardware-vs-RTL mismatch.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("capture", prop_string()),
                ("scope", prop_string()),
                ("tick_ns", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("skip_samples", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(0_i64))])),
                ("port_map", Json::obj(vec![("type", Json::from("object"))])),
                ("emit_tb", Json::obj(vec![("type", Json::from("boolean"))])),
            ],
            &["session_id", "capture"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_fuzz",
        "Run a CoW state-snapshotting coverage-guided greybox RTL fuzzer with HIR magic-constant dictionary and 3-pass auto-shrinker on the loaded DUT.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("budget_ms", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("max_iters", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("seed", Json::obj(vec![("type", Json::from("integer"))])),
                ("clock", prop_string()),
                ("reset", prop_string()),
                ("reset_active_low", Json::obj(vec![("type", Json::from("boolean"))])),
                ("xguard", Json::obj(vec![("type", Json::from("boolean"))])),
                ("target", prop_string()),
                ("keep_going", Json::obj(vec![("type", Json::from("boolean"))])),
                ("emit_tb", Json::obj(vec![("type", Json::from("boolean"))])),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_formal_prove",
        "Run unbounded k-induction (base case + inductive step with simple-path constraints) via z3/bitwuzla/cvc5 to prove all `-- psl` properties for all time.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("cycles", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("clock", prop_string()),
                ("allow_partial", Json::obj(vec![("type", Json::from("boolean"))])),
                (
                    "solver",
                    Json::obj(vec![
                        ("type", Json::from("string")),
                        (
                            "enum",
                            Json::Array(
                                forkline_formal::ALLOWED_SOLVERS
                                    .iter()
                                    .map(|&s| Json::from(s))
                                    .collect(),
                            ),
                        ),
                    ]),
                ),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_formal_atpg",
        "Run formal fault equivalence proving and symbolic ATPG (golden-vs-faulty QF_BV miter): proves TMR/redundant/dead register faults unobservable for all time (`--prove`) and synthesizes minimal killer input vectors for detectable faults.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("cycles", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("prove", Json::obj(vec![("type", Json::from("boolean"))])),
                ("models", Json::obj(vec![("type", Json::from("array")), ("items", prop_string())])),
                ("signals", Json::obj(vec![("type", Json::from("array")), ("items", prop_string())])),
                ("outputs", Json::obj(vec![("type", Json::from("array")), ("items", prop_string())])),
                ("include_prefix", prop_string()),
                ("max_faults", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("clock", prop_string()),
                ("allow_partial", Json::obj(vec![("type", Json::from("boolean"))])),
                (
                    "solver",
                    Json::obj(vec![
                        ("type", Json::from("string")),
                        (
                            "enum",
                            Json::Array(
                                forkline_formal::ALLOWED_SOLVERS
                                    .iter()
                                    .map(|&s| Json::from(s))
                                    .collect(),
                            ),
                        ),
                    ]),
                ),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_why",
        "Counterfactual time-travel root-cause localizer & what-if simulator: automatically finds the earliest VHDL file:line whose single CoW intervention cures a failing testbench, or compares Original vs explicit what-if interventions.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("stop", prop_string()),
                ("scope", prop_string()),
                ("sig", prop_string()),
                ("max_trials", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("include_clocks", Json::obj(vec![("type", Json::from("boolean"))])),
                (
                    "whatif",
                    Json::obj(vec![
                        ("type", Json::from("array")),
                        (
                            "items",
                            Json::obj(vec![
                                ("type", Json::from("object")),
                                (
                                    "properties",
                                    Json::obj(vec![
                                        ("signal", prop_string()),
                                        ("value", prop_string()),
                                        ("at", prop_string()),
                                        ("release", prop_string()),
                                        ("deposit", Json::obj(vec![("type", Json::from("boolean"))])),
                                    ]),
                                ),
                            ]),
                        ),
                    ]),
                ),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_fix",
        "Counterexample-Guided Automated VHDL Repair (CEGAR): localizes bugs via counterfactual time-travel or PSL checks, compiles & verifies minimal 1-line repairs in memory (via simulation or Z3 k-induction), and returns verified unified diffs.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("stop", prop_string()),
                ("scope", prop_string()),
                ("file_filter", prop_string()),
                ("psl", Json::obj(vec![("type", Json::from("boolean"))])),
                ("cycles", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("max_candidates", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("all", Json::obj(vec![("type", Json::from("boolean"))])),
                (
                    "solver",
                    Json::obj(vec![
                        ("type", Json::from("string")),
                        (
                            "enum",
                            Json::Array(
                                forkline_formal::ALLOWED_SOLVERS
                                    .iter()
                                    .map(|&s| Json::from(s))
                                    .collect(),
                            ),
                        ),
                    ]),
                ),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    push(
        &mut specs,
        "forkline_mutate",
        "Run parallel in-memory VHDL mutation testing to measure testbench bug-killing strength and optionally eliminate equivalent mutants via Z3/Bitwuzla formal equivalence checking.",
        schema(
            vec![
                ("session_id", prop_string()),
                ("session", prop_string()),
                ("dut", prop_string()),
                ("stop", prop_string()),
                ("file_filter", prop_string()),
                ("max_mutants", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                ("elim_equiv", Json::obj(vec![("type", Json::from("boolean"))])),
                ("eq_cycles", Json::obj(vec![("type", Json::from("integer")), ("minimum", Json::from(1_i64))])),
                (
                    "solver",
                    Json::obj(vec![
                        ("type", Json::from("string")),
                        (
                            "enum",
                            Json::Array(
                                forkline_formal::ALLOWED_SOLVERS
                                    .iter()
                                    .map(|&s| Json::from(s))
                                    .collect(),
                            ),
                        ),
                    ]),
                ),
            ],
            &["session_id"],
        ),
        true,
        false,
    );
    specs
}

