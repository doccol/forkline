//! Formal-Aware In-Memory VHDL Mutation Testing Engine (`forkline mutate`).
//!
//! Measures the true bug-killing strength of a VHDL testbench by injecting minimal, deterministic
//! 1-line RTL mutations purely in memory across parallel worker threads — never writing mutant
//! files to disk — and optionally eliminating **equivalent mutants** via an SMT equivalence
//! checker callback (`forkline eq` / Z3 k-induction):
//!
//! - **`Killed`**: mutant caused the testbench to fail (assertion/PSL error, fatal trap, or hang).
//! - **`EquivalentProved` / `EquivalentBounded`**: surviving mutant was formally proved equivalent
//!   to the golden DUT (`orig == mutant`), automatically solving the equivalent-mutant problem!
//! - **`SurvivedDistinguishable`**: surviving mutant was formally proved *non-equivalent* to golden
//!   (confirmed testbench blind spot!).
//! - **`Survived`**: mutant passed the testbench (equivalence check not requested or inconclusive).

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use forkline_base::{FileId, Json, SourceDb};
use forkline_elab::{ElabOptions, ElaboratedDesign, elaborate};
use forkline_sema::{ConstVal, SemaWorkspace};

use crate::kernel::Simulator;
use crate::platform::Instant;
use crate::state::StopReason;

/// Verdict from an optional formal equivalence checker (`orig_dut == mutant_dut`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MutantEquivVerdict {
    /// Unbounded k-induction proved `orig_dut == mutant_dut` for all time (`0 .. infinity`).
    ProvedEquivalent { k: usize },
    /// Bounded BMC proved `orig_dut == mutant_dut` up to `cycles`.
    BoundedEquivalent { cycles: usize },
    /// Distinguishing input sequence exists within `k` cycles — confirmed testbench blind spot!
    NotEquivalent { k: usize },
    /// Solver returned unknown or could not lower.
    Unknown(String),
}

/// Classification of a single evaluated RTL mutant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MutantStatus {
    /// Testbench caught the mutant (`errors > 0`, fatal trap, or hang).
    Killed { reason: String },
    /// Mutant passed the testbench (and was not formally checked / inconclusive).
    Survived,
    /// Mutant passed the testbench AND formal equivalence proved a distinguishing trace exists!
    SurvivedDistinguishable { k: usize },
    /// Mutant passed the testbench, and unbounded k-induction proved it semantically identical!
    EquivalentProved { k: usize },
    /// Mutant passed the testbench, and bounded BMC proved it equivalent up to `cycles`.
    EquivalentBounded { cycles: usize },
    /// Mutant failed syntax/semantic/elaboration check (excluded from mutation score).
    CompileError,
}

impl MutantStatus {
    pub fn as_str(&self) -> &'static str {
        match self {
            MutantStatus::Killed { .. } => "killed",
            MutantStatus::Survived => "survived",
            MutantStatus::SurvivedDistinguishable { .. } => "survived_distinguishable",
            MutantStatus::EquivalentProved { .. } => "equivalent_proved",
            MutantStatus::EquivalentBounded { .. } => "equivalent_bounded",
            MutantStatus::CompileError => "compile_error",
        }
    }
}

/// Configuration for [`run_mutation_campaign`].
#[derive(Clone, Debug)]
pub struct MutateConfig {
    /// Top-level testbench entity to execute against every mutant.
    pub top: String,
    /// Optional DUT entity name for formal equivalent-mutant elimination (`--dut`).
    pub dut: Option<String>,
    /// Optional architecture override for `top`.
    pub arch: Option<String>,
    /// Optional top-level generics.
    pub generics: HashMap<String, ConstVal>,
    /// Simulation stop horizon (fs) per mutant run (default: 10 us).
    pub stop_fs: u64,
    /// Optional file substring filter (only mutate files matching this substring).
    pub file_filter: Option<String>,
    /// Maximum number of mutants to generate & evaluate (`0` = all up to 256).
    pub max_mutants: usize,
    /// Number of parallel worker threads (`0` = auto up to 8).
    pub jobs: usize,
    /// Strict entity checking during elaboration.
    pub strict_entities: bool,
    /// Treat `StopReason::TimeLimit` as killed (catches infinite-loop / deadlock mutants when golden finishes cleanly).
    pub kill_on_timeout: bool,
}

impl Default for MutateConfig {
    fn default() -> Self {
        Self {
            top: String::new(),
            dut: None,
            arch: None,
            generics: HashMap::new(),
            stop_fs: 10_000_000_000, // 10 us
            file_filter: None,
            max_mutants: 128,
            jobs: 0,
            strict_entities: false,
            kill_on_timeout: true,
        }
    }
}

/// Result for a single evaluated RTL mutant.
#[derive(Clone, Debug)]
pub struct MutantResult {
    pub id: usize,
    pub file_path: String,
    pub line: u32,
    pub operator: String,
    pub original_line: String,
    pub mutated_line: String,
    pub status: MutantStatus,
    pub wall_ms: u64,
}

impl MutantResult {
    pub fn to_json(&self) -> Json {
        let mut fields = vec![
            ("id", Json::from(self.id)),
            ("file", Json::from(self.file_path.as_str())),
            ("line", Json::UInt(self.line as u64)),
            ("operator", Json::from(self.operator.as_str())),
            ("original_line", Json::from(self.original_line.as_str())),
            ("mutated_line", Json::from(self.mutated_line.as_str())),
            ("status", Json::from(self.status.as_str())),
            ("wall_ms", Json::UInt(self.wall_ms)),
        ];
        match &self.status {
            MutantStatus::Killed { reason } => {
                fields.push(("kill_reason", Json::from(reason.as_str())));
            }
            MutantStatus::SurvivedDistinguishable { k } => {
                fields.push(("distinguishing_k", Json::from(*k)));
            }
            MutantStatus::EquivalentProved { k } => {
                fields.push(("proved_k", Json::from(*k)));
            }
            MutantStatus::EquivalentBounded { cycles } => {
                fields.push(("bounded_cycles", Json::from(*cycles)));
            }
            _ => {}
        }
        Json::obj(fields)
    }
}

/// Aggregate report from [`run_mutation_campaign`].
#[derive(Clone, Debug)]
pub struct MutateReport {
    pub top: String,
    pub dut: Option<String>,
    pub total_mutants: usize,
    pub killed: usize,
    pub survived: usize,
    pub survived_distinguishable: usize,
    pub equivalent_proved: usize,
    pub equivalent_bounded: usize,
    pub compile_errors: usize,
    /// True mutation score: `killed / (killed + survived + survived_distinguishable) * 100.0`.
    pub mutation_score_pct: f64,
    pub wall_ms: u64,
    pub results: Vec<MutantResult>,
}

impl MutateReport {
    pub fn to_json(&self) -> Json {
        Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("top", Json::from(self.top.as_str())),
            (
                "dut",
                self.dut
                    .as_deref()
                    .map(Json::from)
                    .unwrap_or(Json::Null),
            ),
            ("total_mutants", Json::from(self.total_mutants)),
            ("killed", Json::from(self.killed)),
            ("survived", Json::from(self.survived)),
            (
                "survived_distinguishable",
                Json::from(self.survived_distinguishable),
            ),
            ("equivalent_proved", Json::from(self.equivalent_proved)),
            ("equivalent_bounded", Json::from(self.equivalent_bounded)),
            ("compile_errors", Json::from(self.compile_errors)),
            ("mutation_score_pct", Json::Float(self.mutation_score_pct)),
            ("wall_ms", Json::UInt(self.wall_ms)),
            (
                "results",
                Json::Array(self.results.iter().map(MutantResult::to_json).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug)]
struct MutantSpec {
    id: usize,
    file_id: FileId,
    file_path: String,
    line: u32,
    operator: String,
    original_line: String,
    mutated_line: String,
}

fn compile_entity_in_memory(
    sources: &[(PathBuf, String, String)],
    entity: &str,
    arch: Option<&str>,
    generics: &HashMap<String, ConstVal>,
    strict_entities: bool,
) -> Result<ElaboratedDesign, String> {
    let mut db = SourceDb::new();
    let mut ws = SemaWorkspace::new();
    for (path, lib, text) in sources {
        let fid = db.add_file(path.clone(), text.clone());
        let parsed = forkline_syntax::parse(fid, text);
        if parsed.diags.has_errors() {
            return Err("parse error".to_owned());
        }
        ws.add_parsed_file(lib, &parsed.tree, text);
    }
    ws.analyze_all();
    if ws.diags.has_errors() {
        return Err("sema error".to_owned());
    }
    let mut opts = ElabOptions::new();
    opts.arch_override = arch.map(str::to_owned);
    opts.strict_entities = strict_entities;
    opts.top_generics = generics.clone();
    elaborate(&mut ws, &db, entity, &opts).map_err(|_| "elab error".to_owned())
}

/// Generate clean, deterministic 1-line VHDL RTL mutants across non-testbench architectures.
fn generate_rtl_mutants(
    sources: &[(PathBuf, String, String)],
    cfg: &MutateConfig,
) -> Vec<MutantSpec> {
    let top_low = cfg.top.to_ascii_lowercase();
    let dut_low = cfg.dut.as_ref().map(|d| d.to_ascii_lowercase());
    let max_m = if cfg.max_mutants == 0 {
        256
    } else {
        cfg.max_mutants
    };

    let mut out = Vec::new();
    let mut next_id = 1usize;

    'files: for (fidx, (path, _, text)) in sources.iter().enumerate() {
        let fpath = path.display().to_string();
        if let Some(ref ff) = cfg.file_filter
            && !fpath.to_ascii_lowercase().contains(&ff.to_ascii_lowercase())
        {
            continue;
        }
        let fid = FileId(fidx as u32);
        let mut cur_arch_entity: Option<String> = None;

        for (lidx, orig) in text.lines().enumerate() {
            let trimmed = orig.trim();
            if trimmed.is_empty() || trimmed.starts_with("--") {
                continue;
            }
            let low = trimmed.to_ascii_lowercase();

            // Track which entity's architecture we are currently inside so we NEVER mutate testbenches!
            if low.starts_with("architecture ") {
                let parts: Vec<&str> = low.split_whitespace().collect();
                if let Some(of_pos) = parts.iter().position(|&w| w == "of")
                    && let Some(&ent) = parts.get(of_pos + 1)
                {
                    cur_arch_entity = Some(ent.trim_end_matches(';').to_owned());
                }
                continue;
            }
            if low.starts_with("end architecture") || low.starts_with("entity ") {
                cur_arch_entity = None;
                continue;
            }

            let Some(ref ent_name) = cur_arch_entity else {
                continue;
            };
            // Skip the top-level testbench architecture when a DUT is present or ent == top.
            if let Some(ref want_dut) = dut_low {
                if ent_name != want_dut {
                    continue;
                }
            } else if ent_name == &top_low || ent_name.starts_with("tb_") {
                continue;
            }

            // Skip declarations & structural keywords
            if low.starts_with("signal ")
                || low.starts_with("constant ")
                || low.starts_with("type ")
                || low.starts_with("subtype ")
                || low.starts_with("variable ")
                || low.starts_with("begin")
                || low.starts_with("end ")
                || low.starts_with("process")
                || low.starts_with("port map")
                || low.starts_with("generic map")
                || low.starts_with("report ")
                || low.starts_with("assert ")
            {
                continue;
            }

            // Preserve trailing comments
            let (code_part, comment_part) = if let Some(cpos) = orig.find("--") {
                (&orig[..cpos], &orig[cpos..])
            } else {
                (orig, "")
            };
            let code_low = code_part.to_ascii_lowercase();
            let line_no = (lidx + 1) as u32;
            let mut seen_line: HashSet<String> = HashSet::new();
            seen_line.insert(orig.to_owned());

            let mut push_mut = |op: &str, new_code: String| -> bool {
                if out.len() >= max_m {
                    return false;
                }
                let full = format!("{new_code}{comment_part}");
                if seen_line.insert(full.clone()) {
                    out.push(MutantSpec {
                        id: next_id,
                        file_id: fid,
                        file_path: fpath.clone(),
                        line: line_no,
                        operator: op.to_owned(),
                        original_line: orig.to_owned(),
                        mutated_line: full,
                    });
                    next_id += 1;
                }
                out.len() < max_m
            };

            // 1. Relational / conditional mutations (`<` -> `<=`, `/=`, etc.)
            let is_cond = code_low.contains("if ")
                || code_low.contains("elsif ")
                || code_low.contains(" when ");
            if is_cond {
                for (pat, rep, op) in [
                    (" < ", " <= ", "ROR_lt_le"),
                    (" < ", " /= ", "ROR_lt_neq"),
                    (" <= ", " < ", "ROR_le_lt"),
                    (" > ", " >= ", "ROR_gt_ge"),
                    (" >= ", " > ", "ROR_ge_gt"),
                    (" = '1'", " = '0'", "POL_1_0"),
                    (" = '0'", " = '1'", "POL_0_1"),
                    (" = ", " /= ", "ROR_eq_neq"),
                    (" /= ", " = ", "ROR_neq_eq"),
                    (" and ", " or ", "LCR_and_or"),
                    (" or ", " and ", "LCR_or_and"),
                ] {
                    if let Some(pos) = code_part.find(pat) {
                        // Avoid mutating signal assignment `<=` before `when`
                        if pat == " <= "
                            && let Some(wpos) = code_low.find(" when ")
                            && pos < wpos
                        {
                            continue;
                        }
                        let mut m = String::with_capacity(code_part.len() + 4);
                        m.push_str(&code_part[..pos]);
                        m.push_str(rep);
                        m.push_str(&code_part[pos + pat.len()..]);
                        if !push_mut(op, m) {
                            break 'files;
                        }
                    }
                }
            }

            // 2. Arithmetic / bitwise / shift mutations on expressions
            for (pat, rep, op) in [
                (" + 1", " + 2", "AOR_inc1_inc2"),
                (" + ", " - ", "AOR_add_sub"),
                (" - ", " + ", "AOR_sub_add"),
                (" and ", " or ", "BOR_and_or"),
                (" or ", " and ", "BOR_or_and"),
                (" xor ", " or ", "BOR_xor_or"),
                ("shift_left(", "shift_right(", "SHF_l_r"),
                ("shift_right(", "shift_left(", "SHF_r_l"),
            ] {
                if let Some(pos) = code_part.find(pat) {
                    let mut m = String::with_capacity(code_part.len() + 4);
                    m.push_str(&code_part[..pos]);
                    m.push_str(rep);
                    m.push_str(&code_part[pos + pat.len()..]);
                    if !push_mut(op, m) {
                        break 'files;
                    }
                }
            }

            // 3. `to_unsigned(N, W)` / `to_signed(N, W)` constant +/- 1 mutations
            for fn_name in ["to_unsigned(", "to_signed("] {
                if let Some(rel) = code_low.find(fn_name) {
                    let start = rel + fn_name.len();
                    if let Some(comma) = code_part[start..].find(',')
                        && let Ok(n) = code_part[start..start + comma].trim().parse::<i64>()
                    {
                        let nn = n + 1;
                        let mut m = String::with_capacity(code_part.len() + 4);
                        m.push_str(&code_part[..start]);
                        write!(m, "{nn}").unwrap();
                        m.push_str(&code_part[start + comma..]);
                        if !push_mut("COR_const_inc1", m) {
                            break 'files;
                        }
                    }
                }
            }

            // 4. Statement deletion (`SDL`: replace sequential `<=` assignment with `null;`)
            if !is_cond
                && code_part.contains("<=")
                && code_part.trim_end().ends_with(';')
                && !code_low.contains("rising_edge")
            {
                let indent: String = code_part.chars().take_while(|c| c.is_whitespace()).collect();
                if !push_mut("SDL_null", format!("{indent}null;")) {
                    break 'files;
                }
            }
        }
    }

    out
}

/// Run a parallel in-memory VHDL mutation testing campaign with optional formal equivalent-mutant
/// elimination (`check_equiv`).
pub fn run_mutation_campaign<F>(
    sources: &[(PathBuf, String, String)],
    cfg: &MutateConfig,
    check_equiv: Option<F>,
) -> Result<MutateReport, String>
where
    F: Fn(&ElaboratedDesign, &ElaboratedDesign) -> MutantEquivVerdict + Sync,
{
    let t0 = Instant::now();

    // 1. Verify golden testbench compiles AND passes cleanly before mutating!
    let golden_tb = compile_entity_in_memory(
        sources,
        &cfg.top,
        cfg.arch.as_deref(),
        &cfg.generics,
        cfg.strict_entities,
    )
    .map_err(|e| format!("golden testbench `{}` failed to compile: {e}", cfg.top))?;
    let mut gsim = Simulator::new(&golden_tb);
    gsim.set_quiet(true);
    let g_err = gsim.run_until_first_error(cfg.stop_fs);
    if g_err.is_some() || gsim.state.errors > 0 {
        return Err(format!(
            "golden testbench `{}` already fails ({} error(s)) — fix golden TB before running `forkline mutate`",
            cfg.top, gsim.state.errors
        ));
    }
    let golden_finished_before_limit = gsim.state.stop_reason != StopReason::TimeLimit;

    // Optionally pre-elaborate the golden DUT for formal equivalent-mutant elimination.
    let golden_dut: Option<ElaboratedDesign> = if check_equiv.is_some()
        && let Some(ref dut_name) = cfg.dut
    {
        Some(
            compile_entity_in_memory(
                sources,
                dut_name,
                None,
                &cfg.generics,
                cfg.strict_entities,
            )
            .map_err(|e| format!("golden DUT `{dut_name}` failed to compile: {e}"))?,
        )
    } else {
        None
    };

    let mutants = generate_rtl_mutants(sources, cfg);
    let total_mutants = mutants.len();
    let n_threads = if cfg.jobs > 0 {
        cfg.jobs
    } else {
        crate::platform::available_parallelism_or(1).clamp(1, 8)
    }
    .min(total_mutants.max(1));

    let next_idx = AtomicUsize::new(0);
    let mut slot_results: Vec<Option<MutantResult>> = vec![None; total_mutants];

    let mut panic_msg: Option<String> = None;
    crate::platform::scope(|scope| {
        let mut handles = Vec::with_capacity(n_threads);
        for _ in 0..n_threads {
            let next_ref = &next_idx;
            let mutants_ref = &mutants;
            let golden_dut_ref = &golden_dut;
            let check_equiv_ref = &check_equiv;
            handles.push(scope.spawn(move || {
                let mut local: Vec<(usize, MutantResult)> = Vec::new();
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= mutants_ref.len() {
                        break;
                    }
                    let m = &mutants_ref[idx];
                    let mt0 = Instant::now();

                    // Build patched in-memory source bundle
                    let mut patched = sources.to_vec();
                    let orig_text = &sources[m.file_id.0 as usize].2;
                    let mut lines: Vec<&str> = orig_text.lines().collect();
                    let li = (m.line as usize).saturating_sub(1);
                    if li >= lines.len() {
                        continue;
                    }
                    lines[li] = &m.mutated_line;
                    let nl = if orig_text.ends_with('\n') { "\n" } else { "" };
                    patched[m.file_id.0 as usize].2 = format!("{}{nl}", lines.join("\n"));

                    let status = match compile_entity_in_memory(
                        &patched,
                        &cfg.top,
                        cfg.arch.as_deref(),
                        &cfg.generics,
                        cfg.strict_entities,
                    ) {
                        Err(_) => MutantStatus::CompileError,
                        Ok(mut_tb) => {
                            let mut msim = Simulator::new(&mut_tb);
                            msim.set_quiet(true);
                            let err_t = msim.run_until_first_error(cfg.stop_fs);
                            if let Some(tf) = err_t {
                                MutantStatus::Killed {
                                    reason: format!(
                                        "assertion/error at {:.3} ns",
                                        tf as f64 / 1_000_000.0
                                    ),
                                }
                            } else if msim.state.errors > 0 {
                                MutantStatus::Killed {
                                    reason: format!("{} error(s)", msim.state.errors),
                                }
                            } else if cfg.kill_on_timeout
                                && golden_finished_before_limit
                                && msim.state.stop_reason == StopReason::TimeLimit
                            {
                                MutantStatus::Killed {
                                    reason: "timeout/hang".to_owned(),
                                }
                            } else if let (Some(vf), Some(gdut), Some(dut_name)) =
                                (check_equiv_ref, golden_dut_ref, cfg.dut.as_deref())
                            {
                                // Surviving mutant -> invoke formal equivalence miter (`orig == mutant`)!
                                match compile_entity_in_memory(
                                    &patched,
                                    dut_name,
                                    None,
                                    &cfg.generics,
                                    cfg.strict_entities,
                                ) {
                                    Ok(mdut) => match vf(gdut, &mdut) {
                                        MutantEquivVerdict::ProvedEquivalent { k } => {
                                            MutantStatus::EquivalentProved { k }
                                        }
                                        MutantEquivVerdict::BoundedEquivalent { cycles } => {
                                            MutantStatus::EquivalentBounded { cycles }
                                        }
                                        MutantEquivVerdict::NotEquivalent { k } => {
                                            MutantStatus::SurvivedDistinguishable { k }
                                        }
                                        MutantEquivVerdict::Unknown(_) => MutantStatus::Survived,
                                    },
                                    Err(_) => MutantStatus::Survived,
                                }
                            } else {
                                MutantStatus::Survived
                            }
                        }
                    };

                    local.push((
                        idx,
                        MutantResult {
                            id: m.id,
                            file_path: m.file_path.clone(),
                            line: m.line,
                            operator: m.operator.clone(),
                            original_line: m.original_line.clone(),
                            mutated_line: m.mutated_line.clone(),
                            status,
                            wall_ms: mt0.elapsed().as_millis() as u64,
                        },
                    ));
                }
                local
            }));
        }
        for h in handles {
            match h.join() {
                Ok(batch) => {
                    for (idx, r) in batch {
                        slot_results[idx] = Some(r);
                    }
                }
                Err(e) => {
                    if panic_msg.is_none() {
                        let m = e
                            .downcast_ref::<&str>()
                            .copied()
                            .or_else(|| e.downcast_ref::<String>().map(String::as_str))
                            .unwrap_or("unknown panic");
                        panic_msg = Some(m.to_owned());
                    }
                }
            }
        }
    });
    if let Some(msg) = panic_msg {
        return Err(format!("mutation worker panicked: {msg}"));
    }

    let results: Vec<MutantResult> = slot_results.into_iter().flatten().collect();
    let mut killed = 0usize;
    let mut survived = 0usize;
    let mut survived_distinguishable = 0usize;
    let mut equivalent_proved = 0usize;
    let mut equivalent_bounded = 0usize;
    let mut compile_errors = 0usize;

    for r in &results {
        match r.status {
            MutantStatus::Killed { .. } => killed += 1,
            MutantStatus::Survived => survived += 1,
            MutantStatus::SurvivedDistinguishable { .. } => survived_distinguishable += 1,
            MutantStatus::EquivalentProved { .. } => equivalent_proved += 1,
            MutantStatus::EquivalentBounded { .. } => equivalent_bounded += 1,
            MutantStatus::CompileError => compile_errors += 1,
        }
    }

    let killable = killed + survived + survived_distinguishable + equivalent_bounded;
    let mutation_score_pct = if killable == 0 {
        if equivalent_proved > 0 { 100.0 } else { 0.0 }
    } else {
        (killed as f64 / killable as f64) * 100.0
    };

    Ok(MutateReport {
        top: cfg.top.clone(),
        dut: cfg.dut.clone(),
        total_mutants: results.len(),
        killed,
        survived,
        survived_distinguishable,
        equivalent_proved,
        equivalent_bounded,
        compile_errors,
        mutation_score_pct,
        wall_ms: t0.elapsed().as_millis() as u64,
        results,
    })
}
