//! Counterexample-Guided Automated VHDL Repair Engine (`forkline fix`).
//!
//! Combines Forkline's O(1) Copy-on-Write counterfactual root-cause localizer (`run_why_root_cause`),
//! sub-millisecond in-memory VHDL-2008 compiler (`parse` -> `SemaWorkspace` -> `elaborate`),
//! fast `Simulator` verification, and optional SMT k-induction proof verification (`--psl --solve z3`)
//! to synthesize, verify, and emit minimal unified-diff patches for broken VHDL RTL — cleanly,
//! deterministically, and without touching disk unless `--apply` is explicitly requested.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::path::PathBuf;
use std::time::Instant;

use forkline_base::{FileId, Json, SourceDb};
use forkline_elab::{ElabOptions, ElaboratedDesign, elaborate};
use forkline_sema::{ConstVal, SemaWorkspace};

use crate::kernel::Simulator;
use crate::why::{WhyConfig, run_why_root_cause};

/// Outcome returned by an optional formal proof verifier callback on a candidate patched design.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FormalPatchVerdict {
    /// Mathematically proved for all time at induction depth `k`!
    Proved { k: usize },
    /// Counterexample still exists (patch rejected).
    Falsified { k: usize },
    /// Bounded safe up to `max_k` (no counterexample, inductive step did not close).
    BoundedSafe { max_k: usize },
    /// Solver returned unknown / error (patch rejected).
    Failed(String),
}

/// Configuration for [`run_cegar_fix`].
#[derive(Clone, Debug)]
pub struct FixConfig {
    /// Top-level entity to elaborate & verify (testbench in sim mode, DUT in `--psl` formal mode).
    pub top: String,
    /// Optional architecture override.
    pub arch: Option<String>,
    /// Optional top-level generics.
    pub generics: HashMap<String, ConstVal>,
    /// Simulation horizon for testbench verification (fs).
    pub stop_fs: u64,
    /// Optional scope prefix to focus counterfactual localization (e.g. `".tb.u_dut"`).
    pub scope: Option<String>,
    /// Optional target file filter (only mutate files whose path contains this substring).
    pub file_filter: Option<String>,
    /// Maximum number of candidate patches to compile & verify (default: 96).
    pub max_candidates: usize,
    /// If true, keep searching after the first verified patch to collect up to `max_verified` patches.
    pub find_all: bool,
    /// Maximum verified patches to return when `find_all == true` (default: 5).
    pub max_verified: usize,
    /// If true, skip simulation check and verify purely via the formal verifier callback (`--psl` mode).
    pub formal_only: bool,
    /// Strict entity checking during elaboration.
    pub strict_entities: bool,
}

impl Default for FixConfig {
    fn default() -> Self {
        Self {
            top: String::new(),
            arch: None,
            generics: HashMap::new(),
            stop_fs: 10_000_000_000, // 10 us
            scope: None,
            file_filter: None,
            max_candidates: 96,
            find_all: false,
            max_verified: 5,
            formal_only: false,
            strict_entities: false,
        }
    }
}

/// A single machine-verified VHDL source patch.
#[derive(Clone, Debug)]
pub struct VerifiedPatch {
    pub file_path: String,
    pub file_id: FileId,
    /// 1-based line number modified.
    pub line: u32,
    pub rule: String,
    pub original_line: String,
    pub patched_line: String,
    pub unified_diff: String,
    /// Full patched file text (ready for `--apply` if requested).
    pub patched_file_text: String,
    pub sim_passed: bool,
    pub formal_proved_k: Option<usize>,
}

impl VerifiedPatch {
    pub fn to_json(&self) -> Json {
        Json::obj(vec![
            ("file", Json::from(self.file_path.as_str())),
            ("line", Json::UInt(self.line as u64)),
            ("rule", Json::from(self.rule.as_str())),
            ("original_line", Json::from(self.original_line.as_str())),
            ("patched_line", Json::from(self.patched_line.as_str())),
            ("sim_passed", Json::Bool(self.sim_passed)),
            (
                "formal_proved_k",
                self.formal_proved_k
                    .map(|k| Json::UInt(k as u64))
                    .unwrap_or(Json::Null),
            ),
            ("unified_diff", Json::from(self.unified_diff.as_str())),
        ])
    }
}

/// Complete report from [`run_cegar_fix`].
#[derive(Clone, Debug)]
pub struct FixReport {
    pub top: String,
    pub already_passing: bool,
    pub localized_lines: Vec<(String, u32)>,
    pub candidates_generated: usize,
    pub candidates_tested: usize,
    pub wall_ms: u64,
    pub patches: Vec<VerifiedPatch>,
}

impl FixReport {
    pub fn to_json(&self) -> Json {
        Json::obj(vec![
            ("ok", Json::Bool(true)),
            ("top", Json::from(self.top.as_str())),
            ("already_passing", Json::Bool(self.already_passing)),
            ("fixed", Json::Bool(!self.patches.is_empty())),
            ("candidates_generated", Json::from(self.candidates_generated)),
            ("candidates_tested", Json::from(self.candidates_tested)),
            ("wall_ms", Json::UInt(self.wall_ms)),
            (
                "localized_lines",
                Json::Array(
                    self.localized_lines
                        .iter()
                        .map(|(f, l)| {
                            Json::obj(vec![
                                ("file", Json::from(f.as_str())),
                                ("line", Json::UInt(*l as u64)),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "patches",
                Json::Array(self.patches.iter().map(VerifiedPatch::to_json).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug)]
struct PatchCandidate {
    file_id: FileId,
    file_path: String,
    /// 1-based line number.
    line: u32,
    rule: String,
    original_line: String,
    patched_line: String,
    priority: u8,
}

/// Re-compile an in-memory `(path, library, text)` source bundle into an `ElaboratedDesign`.
fn compile_in_memory(
    sources: &[(PathBuf, String, String)],
    cfg: &FixConfig,
) -> Result<(SourceDb, ElaboratedDesign), String> {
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
    opts.arch_override = cfg.arch.clone();
    opts.strict_entities = cfg.strict_entities;
    opts.top_generics = cfg.generics.clone();
    let design = elaborate(&mut ws, &db, &cfg.top, &opts).map_err(|_| "elab error".to_owned())?;
    Ok((db, design))
}

/// Build a clean unified diff for a 1-line edit at 1-based `line_no`.
fn make_unified_diff(file_path: &str, lines: &[&str], line_no: u32, patched_line: &str) -> String {
    let idx = (line_no as usize).saturating_sub(1);
    let ctx_start = idx.saturating_sub(2);
    let ctx_end = (idx + 3).min(lines.len());
    let span = ctx_end - ctx_start;
    let mut out = String::new();
    writeln!(out, "--- a/{file_path}").unwrap();
    writeln!(out, "+++ b/{file_path}").unwrap();
    writeln!(
        out,
        "@@ -{},{} +{},{} @@",
        ctx_start + 1,
        span,
        ctx_start + 1,
        span
    )
    .unwrap();
    for (i, &orig) in lines.iter().enumerate().take(ctx_end).skip(ctx_start) {
        if i == idx {
            writeln!(out, "-{orig}").unwrap();
            writeln!(out, "+{patched_line}").unwrap();
        } else {
            writeln!(out, " {orig}").unwrap();
        }
    }
    out
}

/// Generate targeted, minimal 1-line VHDL repair mutations for a single source line.
fn generate_line_mutations(
    file_id: FileId,
    file_path: &str,
    line_no: u32,
    orig: &str,
    allow_stmt_delete: bool,
) -> Vec<PatchCandidate> {
    let mut out = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    seen.insert(orig.to_owned());

    // Split off trailing `--` comment so we never mutate comments or `-- psl` directives!
    let trimmed = orig.trim_start();
    if trimmed.is_empty() || trimmed.starts_with("--") {
        return out;
    }
    let (code_part, comment_part) = if let Some(cpos) = orig.find("--") {
        (&orig[..cpos], &orig[cpos..])
    } else {
        (orig, "")
    };

    let mut push_cand = |priority: u8, rule: &str, new_code: String| {
        let full = format!("{new_code}{comment_part}");
        if seen.insert(full.clone()) {
            out.push(PatchCandidate {
                file_id,
                file_path: file_path.to_owned(),
                line: line_no,
                rule: rule.to_owned(),
                original_line: orig.to_owned(),
                patched_line: full,
                priority,
            });
        }
    };

    // Guard: don't mutate entity/port/signal declaration lines (except `:=` defaults)
    let low = code_part.to_ascii_lowercase();
    let is_decl_header = low.trim_start().starts_with("entity ")
        || low.trim_start().starts_with("architecture ")
        || low.trim_start().starts_with("end ")
        || low.trim_start().starts_with("library ")
        || low.trim_start().starts_with("use ")
        || low.trim_start().starts_with("port ");
    if is_decl_header {
        return out;
    }

    // 1. Relational operator off-by-one & polarity repairs (skip signal assignment `<=`!)
    //    Only mutate `<` / `<=` / `>` / `>=` / `=` / `/=` inside conditions (`if`, `elsif`, `when`, `while`, `(`).
    let is_cond_line = low.contains("if ")
        || low.contains("elsif ")
        || low.contains(" when ")
        || low.contains("while ")
        || low.contains("assert ");
    if is_cond_line {
        for (pat, rep, rule) in [
            (" = '1'", " = '0'", "polarity_1_to_0"),
            (" = '0'", " = '1'", "polarity_0_to_1"),
            (" <= ", " < ", "rel_le_to_lt"),
            (" < ", " <= ", "rel_lt_to_le"),
            (" >= ", " > ", "rel_ge_to_gt"),
            (" > ", " >= ", "rel_gt_to_ge"),
            (" = ", " /= ", "rel_eq_to_neq"),
            (" /= ", " = ", "rel_neq_to_eq"),
            (" and ", " or ", "bool_and_to_or"),
            (" or ", " and ", "bool_or_to_and"),
        ] {
            for (pos, _) in code_part.match_indices(pat) {
                // Never touch signal assignment `<=` if it precedes `then`? Actually inside `if ... then`, `<=` IS relational!
                // If `when` appears BEFORE `pos`, `<=` before `when` is signal assign; skip `<=` before `when`!
                if pat == " <= "
                    && let Some(wpos) = low.find(" when ")
                    && pos < wpos
                {
                    continue;
                }
                let mut mutated = String::with_capacity(code_part.len() + 4);
                mutated.push_str(&code_part[..pos]);
                mutated.push_str(rep);
                mutated.push_str(&code_part[pos + pat.len()..]);
                push_cand(1, rule, mutated);
            }
        }
    }

    // 2. Arithmetic operator & off-by-one repairs on assignments & expressions!
    for (pat, rep, rule) in [
        (" + 2", " + 1", "arith_plus2_to_plus1"),
        (" + 1", " - 1", "arith_plus1_to_minus1"),
        (" - 1", " + 1", "arith_minus1_to_plus1"),
        (" + ", " - ", "arith_add_to_sub"),
        (" - ", " + ", "arith_sub_to_add"),
        ("shift_left(", "shift_right(", "shift_left_to_right"),
        ("shift_right(", "shift_left(", "shift_right_to_left"),
        (" and ", " or ", "bitwise_and_to_or"),
        (" or ", " and ", "bitwise_or_to_and"),
        (" = '1'", " = '0'", "bit_1_to_0"),
        (" = '0'", " = '1'", "bit_0_to_1"),
        ("'1'", "'0'", "lit_1_to_0"),
        ("'0'", "'1'", "lit_0_to_1"),
        ("true", "false", "bool_true_to_false"),
        ("false", "true", "bool_false_to_true"),
    ] {
        if let Some(pos) = code_part.find(pat) {
            let mut mutated = String::with_capacity(code_part.len() + 4);
            mutated.push_str(&code_part[..pos]);
            mutated.push_str(rep);
            mutated.push_str(&code_part[pos + pat.len()..]);
            push_cand(2, rule, mutated);
        }
    }

    // 3. `to_unsigned(N, W)` / `to_signed(N, W)` constant +/- 1 repairs!
    for fn_name in ["to_unsigned(", "to_signed("] {
        let mut search_from = 0usize;
        while let Some(rel) = low[search_from..].find(fn_name) {
            let start = search_from + rel + fn_name.len();
            if let Some(comma) = code_part[start..].find(',') {
                let num_slice = code_part[start..start + comma].trim();
                if let Ok(n) = num_slice.parse::<i64>() {
                    for (delta, rule) in [(-1i64, "const_dec_1"), (1i64, "const_inc_1")] {
                        let nn = n + delta;
                        if fn_name == "to_unsigned(" && nn < 0 {
                            continue;
                        }
                        let mut mutated = String::with_capacity(code_part.len() + 4);
                        mutated.push_str(&code_part[..start]);
                        write!(mutated, "{nn}").unwrap();
                        mutated.push_str(&code_part[start + comma..]);
                        push_cand(2, rule, mutated);
                    }
                }
            }
            search_from = start;
        }
    }

    // 4. Statement neutralization (`hold_prev` cure): if counterfactual `why` showed that NOT executing
    //    this assignment cures the failure (e.g. an accidental zeroing/overwrite branch!), try `null;`.
    if allow_stmt_delete && code_part.contains("<=") && code_part.trim_end().ends_with(';') {
        let indent: String = code_part.chars().take_while(|c| c.is_whitespace()).collect();
        push_cand(3, "neutralize_assign_to_null", format!("{indent}null;"));
    }

    out
}

type SuspiciousLine = (FileId, String, u32, bool);

/// Collect candidate suspicious `(FileId, file_path, line_no, allow_stmt_delete)` locations.
fn localize_suspicious_lines(
    sources: &[(PathBuf, String, String)],
    db: &SourceDb,
    design: &ElaboratedDesign,
    cfg: &FixConfig,
) -> Result<(bool, Vec<SuspiciousLine>), String> {
    let mut ranked: Vec<(FileId, String, u32, bool)> = Vec::new();
    let mut seen: HashSet<(FileId, u32)> = HashSet::new();

    let file_allowed = |path: &str| -> bool {
        match &cfg.file_filter {
            Some(f) => path.to_ascii_lowercase().contains(&f.to_ascii_lowercase()),
            None => true,
        }
    };

    if !cfg.formal_only {
        // Use Counterfactual Time-Travel `run_why_root_cause` to pinpoint the exact curing lines!
        let why_cfg = WhyConfig {
            stop_fs: cfg.stop_fs,
            scope: cfg.scope.clone(),
            ..WhyConfig::default()
        };
        let wrep = run_why_root_cause(design, Some(db), &why_cfg)?;
        if !wrep.failed {
            return Ok((true, Vec::new())); // Already passing!
        }

        // Map each curing intervention's `(file, line)` — plus its immediate enclosing `if`/`elsif` guard lines!
        for cause in &wrep.causes {
            let (Some(cfile), Some(cline)) = (&cause.file, cause.line) else {
                continue;
            };
            if !file_allowed(cfile) {
                continue;
            }
            let Some((fidx, _)) = sources
                .iter()
                .enumerate()
                .find(|(_, (p, _, _))| p.display().to_string() == *cfile)
            else {
                continue;
            };
            let fid = FileId(fidx as u32);
            let allow_del = cause.intervention_kind.contains("hold_prev")
                || cause.intervention_kind.contains("zero")
                || cause.intervention_kind.contains("flip");

            // Prioritize the exact curing assignment line first
            if seen.insert((fid, cline)) {
                ranked.push((fid, cfile.clone(), cline, allow_del));
            }
            // Also include up to 3 lines immediately above (e.g. the `if` / `elsif` condition guarding it!)
            for back in 1..=3u32 {
                if let Some(prev_l) = cline.checked_sub(back)
                    && prev_l >= 1
                    && seen.insert((fid, prev_l))
                {
                    ranked.push((fid, cfile.clone(), prev_l, false));
                }
            }
        }
    }

    // Fallback / Formal-mode localization: scan architecture process lines inside target files
    // (prioritizing lines with `if`, `elsif`, `<=`, `+`, `-`, `to_unsigned`, `to_signed`).
    for (fidx, (path, _, text)) in sources.iter().enumerate() {
        let fpath = path.display().to_string();
        if !file_allowed(&fpath) {
            continue;
        }
        let fid = FileId(fidx as u32);
        let mut in_arch = false;
        let mut in_tb = false;
        for (lidx, line) in text.lines().enumerate() {
            let low = line.to_ascii_lowercase();
            if low.trim_start().starts_with("architecture ") {
                in_arch = true;
                // Deprioritize testbench architectures when DUT architectures exist.
                in_tb = low.contains(" of tb_") || low.contains(" of test");
            }
            if !in_arch {
                continue;
            }
            if in_tb && !ranked.is_empty() {
                continue;
            }
            let trimmed = low.trim_start();
            if trimmed.starts_with("--") || trimmed.is_empty() {
                continue;
            }
            if trimmed.contains("if ")
                || trimmed.contains("elsif ")
                || trimmed.contains("<=")
                || trimmed.contains("when ")
            {
                let lno = (lidx + 1) as u32;
                if seen.insert((fid, lno)) {
                    ranked.push((fid, fpath.clone(), lno, false));
                }
            }
        }
    }

    Ok((false, ranked))
}

/// Run Counterexample-Guided Automated VHDL Repair (`forkline fix`).
///
/// - `sources`: `(file_path, library_name, file_text)` for every source file in the workspace.
/// - `cfg`: [`FixConfig`].
/// - `verify_formal`: optional formal proof verifier callback (e.g. `run_kinduction_proof` via Z3).
///   When `Some`, a candidate patch is accepted ONLY if the formal verifier returns
///   [`FormalPatchVerdict::Proved`] (or [`FormalPatchVerdict::BoundedSafe`] when sim passes).
pub fn run_cegar_fix<F>(
    sources: &[(PathBuf, String, String)],
    cfg: &FixConfig,
    verify_formal: Option<F>,
) -> Result<FixReport, String>
where
    F: Fn(&ElaboratedDesign) -> FormalPatchVerdict,
{
    let t0 = Instant::now();
    let (db, design) = compile_in_memory(sources, cfg)?;

    // Check if the design ALREADY passes!
    if cfg.formal_only
        && let Some(ref vf) = verify_formal
        && matches!(vf(&design), FormalPatchVerdict::Proved { .. })
    {
        return Ok(FixReport {
            top: cfg.top.clone(),
            already_passing: true,
            localized_lines: Vec::new(),
            candidates_generated: 0,
            candidates_tested: 0,
            wall_ms: t0.elapsed().as_millis() as u64,
            patches: Vec::new(),
        });
    }

    let (already_ok, suspicious) = localize_suspicious_lines(sources, &db, &design, cfg)?;
    if already_ok {
        return Ok(FixReport {
            top: cfg.top.clone(),
            already_passing: true,
            localized_lines: Vec::new(),
            candidates_generated: 0,
            candidates_tested: 0,
            wall_ms: t0.elapsed().as_millis() as u64,
            patches: Vec::new(),
        });
    }

    let localized_lines: Vec<(String, u32)> = suspicious
        .iter()
        .take(12)
        .map(|(_, p, l, _)| (p.clone(), *l))
        .collect();

    // Build ranked candidate mutations across localized lines (ordered by line localization rank, then rule priority).
    let mut candidates: Vec<PatchCandidate> = Vec::new();
    for &(fid, ref fpath, lno, allow_del) in &suspicious {
        let text = &sources[fid.0 as usize].2;
        let Some(orig_line) = text.lines().nth((lno as usize).saturating_sub(1)) else {
            continue;
        };
        let mut line_cands = generate_line_mutations(fid, fpath, lno, orig_line, allow_del);
        line_cands.sort_by_key(|c| c.priority);
        candidates.extend(line_cands);
    }

    let candidates_generated = candidates.len();
    let max_cands = if cfg.max_candidates == 0 {
        96
    } else {
        cfg.max_candidates
    };
    let max_verified = cfg.max_verified.max(1);

    let mut candidates_tested = 0usize;
    let mut verified_patches: Vec<VerifiedPatch> = Vec::new();

    for cand in candidates.into_iter().take(max_cands) {
        candidates_tested += 1;

        // Apply 1-line mutation purely in memory.
        let mut patched_sources = sources.to_vec();
        let orig_text = &sources[cand.file_id.0 as usize].2;
        let orig_lines: Vec<&str> = orig_text.lines().collect();
        let line_idx = (cand.line as usize).saturating_sub(1);
        if line_idx >= orig_lines.len() {
            continue;
        }
        let mut new_lines: Vec<&str> = orig_lines.clone();
        new_lines[line_idx] = &cand.patched_line;
        let trailing_nl = if orig_text.ends_with('\n') { "\n" } else { "" };
        let patched_file_text = format!("{}{trailing_nl}", new_lines.join("\n"));
        patched_sources[cand.file_id.0 as usize].2 = patched_file_text.clone();

        // Fast in-memory compile check (rejects syntax/type/elab errors immediately!).
        let Ok((_, patched_design)) = compile_in_memory(&patched_sources, cfg) else {
            continue;
        };

        // Simulation verification (unless formal-only mode).
        let sim_passed = if cfg.formal_only {
            true
        } else {
            let mut sim = Simulator::new(&patched_design);
            sim.set_quiet(true);
            sim.run_until_first_error(cfg.stop_fs).is_none()
                && sim.state.errors == 0
                && sim.state.stop_reason != crate::state::StopReason::TimeLimit
        };
        if !sim_passed {
            continue;
        }

        // Optional formal proof verification (`--psl --solve z3`)!
        let formal_proved_k = if let Some(ref vf) = verify_formal {
            match vf(&patched_design) {
                FormalPatchVerdict::Proved { k } => Some(k),
                FormalPatchVerdict::BoundedSafe { .. } if !cfg.formal_only => None,
                _ => continue,
            }
        } else {
            None
        };

        let unified_diff =
            make_unified_diff(&cand.file_path, &orig_lines, cand.line, &cand.patched_line);
        verified_patches.push(VerifiedPatch {
            file_path: cand.file_path,
            file_id: cand.file_id,
            line: cand.line,
            rule: cand.rule,
            original_line: cand.original_line,
            patched_line: cand.patched_line,
            unified_diff,
            patched_file_text,
            sim_passed,
            formal_proved_k,
        });

        if !cfg.find_all || verified_patches.len() >= max_verified {
            break;
        }
    }

    Ok(FixReport {
        top: cfg.top.clone(),
        already_passing: false,
        localized_lines,
        candidates_generated,
        candidates_tested,
        wall_ms: t0.elapsed().as_millis() as u64,
        patches: verified_patches,
    })
}
