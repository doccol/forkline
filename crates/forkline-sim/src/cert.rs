//! Safety-Certification Evidence Pack Engine (ISO 26262 & DO-254).
//!
//! Turns Forkline's deterministic Copy-on-Write fault injection campaigns and
//! causal provenance slicer into a tamper-evident, independently replayable
//! evidence bundle (`manifest.json`, `faults.json`, `traceability.json`,
//! `fmeda.csv`, `checklist.json`, `dossier.html`, plus standalone Questa `.do`
//! and IEEE 1076-2008 external-name VHDL replay wrappers).
//!
//! Regulatory positioning:
//! - ISO 26262-5: FIT-weighted SPFM / LFM metrics with `Detected` / `Masked` /
//!   `Residual` / `Latent` (MPF-L) classification and optional dual-fault SM check.
//! - ISO 26262-8 Clause 11: Independent replay on an assessor-accepted simulator
//!   (Questa / NVC) provides TD1 error detection -> TCL1 (no Forkline tool
//!   qualification required).
//! - DO-254 / ED-80 Section 11.4: Bidirectional requirements traceability,
//!   unmapped-register audit, and cryptographic FIPS 180-4 SHA-256 chain of custody.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use forkline_base::{Json, SourceDb, sha256_file, sha256_hex};
use forkline_elab::{ElaboratedDesign, SigId, ValueLayout, VhdlTypeNode};
use forkline_hir::PortMode;

use crate::coverage::{CoverageSummary, write_coverage_json};
use crate::fault::{
    FaultClass, FaultConfig, FaultModel, FaultRow, FaultTargetMode,
    run_cow_fault_campaign_with_plan, vhdl_leaf_bit_index, vhdl_root_external_type,
};
use crate::kernel::{FaultLeafKind, SimPlan, Simulator};
use crate::provenance::WriteKind;
use crate::slice::{SliceHop, backward_slice, lockstep_until_diverge};

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum StandardMode {
    Iso26262,
    Do254,
    Both,
}

impl StandardMode {
    pub fn as_str(self) -> &'static str {
        match self {
            StandardMode::Iso26262 => "iso26262",
            StandardMode::Do254 => "do254",
            StandardMode::Both => "both",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "iso26262" | "iso-26262" => Ok(StandardMode::Iso26262),
            "do254" | "do-254" => Ok(StandardMode::Do254),
            "both" | "unified" => Ok(StandardMode::Both),
            other => Err(format!(
                "invalid standard `{other}` (expected: iso26262, do254, both)"
            )),
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ScopeRole {
    Functional,
    SafetyMechanism,
}

impl ScopeRole {
    pub fn as_str(self) -> &'static str {
        match self {
            ScopeRole::Functional => "functional",
            ScopeRole::SafetyMechanism => "safety_mechanism",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "functional" | "func" => Ok(ScopeRole::Functional),
            "safety_mechanism" | "sm" | "safety-mechanism" => Ok(ScopeRole::SafetyMechanism),
            other => Err(format!(
                "invalid role `{other}` (expected: functional, safety_mechanism)"
            )),
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum CausalChainMode {
    All,
    Critical,
    None,
}

impl CausalChainMode {
    pub fn as_str(self) -> &'static str {
        match self {
            CausalChainMode::All => "all",
            CausalChainMode::Critical => "critical",
            CausalChainMode::None => "none",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "all" => Ok(CausalChainMode::All),
            "critical" => Ok(CausalChainMode::Critical),
            "none" => Ok(CausalChainMode::None),
            other => Err(format!(
                "invalid causal_chains mode `{other}` (expected: all, critical, none)"
            )),
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ReplayPolicy {
    All,
    CriticalPlusSample,
    ClusterRepresentatives,
}

impl ReplayPolicy {
    pub fn as_str(self) -> &'static str {
        match self {
            ReplayPolicy::All => "all",
            ReplayPolicy::CriticalPlusSample => "critical-plus-sample",
            ReplayPolicy::ClusterRepresentatives => "cluster-representatives",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "all" => Ok(ReplayPolicy::All),
            "critical-plus-sample" | "critical_plus_sample" => Ok(ReplayPolicy::CriticalPlusSample),
            "cluster-representatives" | "cluster_representatives" => {
                Ok(ReplayPolicy::ClusterRepresentatives)
            }
            other => Err(format!(
                "invalid replay policy `{other}` (expected: all, critical-plus-sample, cluster-representatives)"
            )),
        }
    }
}

#[derive(Clone, Debug)]
pub struct SafetyGoalSpec {
    pub id: String,
    pub title: String,
    pub asil: String,
    pub dal: String,
    pub violation_substr: String,
    pub spfm_target_pct: Option<f64>,
    pub lfm_target_pct: Option<f64>,
}

#[derive(Clone, Debug)]
pub struct WaiverSpec {
    pub id: String,
    pub fault_pattern: String,
    pub model: String,
    pub justification: String,
    pub approver: String,
    pub ticket: String,
}

#[derive(Clone, Debug)]
pub struct RequirementSpec {
    pub id: String,
    pub safety_goal: String,
    pub title: String,
    pub verification_method: String,
    pub scopes: Vec<String>,
    pub role: ScopeRole,
    pub safety_mechanism: String,
    pub fit_weight: f64,
}

#[derive(Clone, Debug)]
pub struct SafetyMechanismSpec {
    pub id: String,
    pub title: String,
    pub detect_substr: String,
    pub diagnostic_interval_ns: u64,
}

#[derive(Clone, Debug)]
pub struct SafetyPlan {
    pub schema_version: u32,
    pub project: String,
    pub standard: StandardMode,
    pub asil: String,
    pub dal: String,
    pub spfm_target_pct: f64,
    pub lfm_target_pct: f64,
    pub author: String,
    pub revision: String,

    pub top: String,
    pub scope: String,
    pub include_prefix: String,
    pub exclude: Vec<String>,
    pub models: Vec<FaultModel>,
    pub inject_times_ns: Vec<u64>,
    pub stop_ns: u64,
    pub detect_substr: String,
    pub out_substr: String,
    pub coi_prune: bool,
    pub seed: u64,
    pub causal_chains: CausalChainMode,
    pub latent_dual_check: bool,
    pub attach_coverage: bool,
    pub target_mode: FaultTargetMode,
    pub max_array_elems: usize,
    pub data_files: Vec<String>,
    pub threads: usize,

    pub replay_policy: ReplayPolicy,
    pub replay_sample_size: usize,
    pub coi_spot_check: usize,
    pub replay_targets: Vec<String>,

    pub safety_goals: Vec<SafetyGoalSpec>,
    pub requirements: Vec<RequirementSpec>,
    pub safety_mechanisms: Vec<SafetyMechanismSpec>,
    pub waivers: Vec<WaiverSpec>,
}

impl Default for SafetyPlan {
    fn default() -> Self {
        Self {
            schema_version: 1,
            project: String::new(),
            standard: StandardMode::Both,
            asil: "ASIL-D".to_owned(),
            dal: "DAL-A".to_owned(),
            spfm_target_pct: 99.0,
            lfm_target_pct: 90.0,
            author: String::new(),
            revision: "1.0".to_owned(),
            top: String::new(),
            scope: String::new(),
            include_prefix: "r_".to_owned(),
            exclude: Vec::new(),
            models: vec![FaultModel::Seu],
            inject_times_ns: vec![100],
            stop_ns: 10_000,
            detect_substr: "FI_ALARM".to_owned(),
            out_substr: "FI_OUT".to_owned(),
            coi_prune: true,
            seed: 1,
            causal_chains: CausalChainMode::Critical,
            latent_dual_check: false,
            attach_coverage: false,
            target_mode: FaultTargetMode::Prefix,
            max_array_elems: 16,
            data_files: Vec::new(),
            threads: 0,
            replay_policy: ReplayPolicy::All,
            replay_sample_size: 50,
            coi_spot_check: 5,
            replay_targets: vec!["questa_do".to_owned(), "vhdl2008".to_owned()],
            safety_goals: Vec::new(),
            requirements: Vec::new(),
            safety_mechanisms: Vec::new(),
            waivers: Vec::new(),
        }
    }
}

impl SafetyPlan {
    pub fn load_toml(path: &Path) -> Result<(Self, String), String> {
        let text = std::fs::read_to_string(path)
            .map_err(|e| format!("failed to read safety plan `{}`: {e}", path.display()))?;
        let plan = Self::parse_toml(&text)?;
        Ok((plan, text))
    }

    pub fn parse_toml(text: &str) -> Result<Self, String> {
        let mut plan = Self::default();
        let mut section = String::new();
        let mut pending_key: Option<String> = None;
        let mut pending_buf = String::new();
        let mut models_specified = false;
        let mut times_specified = false;
        let mut targets_specified = false;

        for (idx, raw_line) in text.lines().enumerate() {
            let lineno = idx + 1;
            let line = strip_toml_comment(raw_line).trim();
            if line.is_empty() {
                continue;
            }
            if let Some(ref k) = pending_key {
                pending_buf.push(' ');
                pending_buf.push_str(line);
                if brackets_balanced(&pending_buf) {
                    let key = k.clone();
                    let val = std::mem::take(&mut pending_buf);
                    pending_key = None;
                    plan.apply_kv(
                        &section,
                        &key,
                        &val,
                        lineno,
                        &mut models_specified,
                        &mut times_specified,
                        &mut targets_specified,
                    )?;
                }
                continue;
            }
            if line.starts_with("[[") && line.ends_with("]]") {
                section = line[2..line.len() - 2].trim().to_ascii_lowercase();
                match section.as_str() {
                    "safety_goal" => plan.safety_goals.push(SafetyGoalSpec {
                        id: String::new(),
                        title: String::new(),
                        asil: plan.asil.clone(),
                        dal: plan.dal.clone(),
                        violation_substr: String::new(),
                        spfm_target_pct: None,
                        lfm_target_pct: None,
                    }),
                    "requirement" => plan.requirements.push(RequirementSpec {
                        id: String::new(),
                        safety_goal: String::new(),
                        title: String::new(),
                        verification_method: "fault_injection_and_oracle_replay".to_owned(),
                        scopes: Vec::new(),
                        role: ScopeRole::Functional,
                        safety_mechanism: "NONE".to_owned(),
                        fit_weight: 1.0,
                    }),
                    "safety_mechanism" => plan.safety_mechanisms.push(SafetyMechanismSpec {
                        id: String::new(),
                        title: String::new(),
                        detect_substr: String::new(),
                        diagnostic_interval_ns: 10,
                    }),
                    "waiver" => plan.waivers.push(WaiverSpec {
                        id: String::new(),
                        fault_pattern: String::new(),
                        model: String::new(),
                        justification: String::new(),
                        approver: String::new(),
                        ticket: String::new(),
                    }),
                    other => {
                        return Err(format!(
                            "safety_plan.toml:{lineno}: unknown array table `[[{other}]]`"
                        ));
                    }
                }
                continue;
            }
            if line.starts_with('[') && line.ends_with(']') {
                section = line[1..line.len() - 1].trim().to_ascii_lowercase();
                if !matches!(section.as_str(), "plan" | "campaign" | "replay") {
                    return Err(format!(
                        "safety_plan.toml:{lineno}: unknown section `[{section}]`"
                    ));
                }
                continue;
            }
            let Some((k_raw, v_raw)) = line.split_once('=') else {
                return Err(format!(
                    "safety_plan.toml:{lineno}: expected `key = value`"
                ));
            };
            let key = k_raw.trim().to_owned();
            let val = v_raw.trim();
            if val.starts_with('[') && !brackets_balanced(val) {
                pending_key = Some(key);
                pending_buf = val.to_owned();
                continue;
            }
            plan.apply_kv(
                &section,
                &key,
                val,
                lineno,
                &mut models_specified,
                &mut times_specified,
                &mut targets_specified,
            )?;
        }
        if let Some(k) = pending_key {
            return Err(format!("safety_plan.toml: unterminated array for `{k}`"));
        }
        plan.validate()?;
        Ok(plan)
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_kv(
        &mut self,
        section: &str,
        key: &str,
        val: &str,
        lineno: usize,
        models_specified: &mut bool,
        times_specified: &mut bool,
        targets_specified: &mut bool,
    ) -> Result<(), String> {
        let kl = key.to_ascii_lowercase();
        match section {
            "plan" => match kl.as_str() {
                "schema_version" => {
                    self.schema_version = val
                        .parse::<u32>()
                        .map_err(|_| format!("safety_plan.toml:{lineno}: invalid schema_version"))?;
                }
                "project" => self.project = unquote(val),
                "standard" => {
                    self.standard = StandardMode::parse(&unquote(val))
                        .map_err(|e| format!("safety_plan.toml:{lineno}: {e}"))?;
                }
                "asil" => self.asil = unquote(val),
                "dal" => self.dal = unquote(val),
                "spfm_target_pct" => {
                    self.spfm_target_pct = val
                        .parse::<f64>()
                        .map_err(|_| format!("safety_plan.toml:{lineno}: invalid spfm_target_pct"))?;
                }
                "lfm_target_pct" => {
                    self.lfm_target_pct = val
                        .parse::<f64>()
                        .map_err(|_| format!("safety_plan.toml:{lineno}: invalid lfm_target_pct"))?;
                }
                "author" => self.author = unquote(val),
                "revision" => self.revision = unquote(val),
                other => {
                    return Err(format!(
                        "safety_plan.toml:{lineno}: unknown key `{other}` in [plan]"
                    ));
                }
            },
            "campaign" => match kl.as_str() {
                "top" => self.top = unquote(val),
                "scope" => self.scope = unquote(val),
                "include_prefix" => self.include_prefix = unquote(val),
                "exclude" => self.exclude = parse_string_array(val, lineno)?,
                "models" => {
                    if !*models_specified {
                        self.models.clear();
                        *models_specified = true;
                    }
                    for raw in parse_string_array(val, lineno)? {
                        let m = FaultModel::parse(&raw)
                            .map_err(|e| format!("safety_plan.toml:{lineno}: {e}"))?;
                        self.models.push(m);
                    }
                }
                "inject_times_ns" => {
                    if !*times_specified {
                        self.inject_times_ns.clear();
                        *times_specified = true;
                    }
                    self.inject_times_ns = parse_u64_array(val, lineno)?;
                }
                "stop_ns" => {
                    self.stop_ns = val
                        .parse::<u64>()
                        .map_err(|_| format!("safety_plan.toml:{lineno}: invalid stop_ns"))?;
                }
                "detect_substr" => self.detect_substr = unquote(val),
                "out_substr" => self.out_substr = unquote(val),
                "coi_prune" => self.coi_prune = parse_bool(val, lineno)?,
                "seed" => {
                    self.seed = val
                        .parse::<u64>()
                        .map_err(|_| format!("safety_plan.toml:{lineno}: invalid seed"))?;
                }
                "causal_chains" => {
                    self.causal_chains = CausalChainMode::parse(&unquote(val))
                        .map_err(|e| format!("safety_plan.toml:{lineno}: {e}"))?;
                }
                "latent_dual_check" => self.latent_dual_check = parse_bool(val, lineno)?,
                "attach_coverage" => self.attach_coverage = parse_bool(val, lineno)?,
                "target_mode" => {
                    self.target_mode = FaultTargetMode::parse(&unquote(val))
                        .map_err(|e| format!("safety_plan.toml:{lineno}: {e}"))?;
                }
                "max_array_elems" => {
                    self.max_array_elems = val
                        .parse::<usize>()
                        .map_err(|_| format!("safety_plan.toml:{lineno}: invalid max_array_elems"))?;
                }
                "data_files" => self.data_files = parse_string_array(val, lineno)?,
                "threads" => {
                    self.threads = val
                        .parse::<usize>()
                        .map_err(|_| format!("safety_plan.toml:{lineno}: invalid threads"))?;
                }
                other => {
                    return Err(format!(
                        "safety_plan.toml:{lineno}: unknown key `{other}` in [campaign]"
                    ));
                }
            },
            "replay" => match kl.as_str() {
                "policy" => {
                    self.replay_policy = ReplayPolicy::parse(&unquote(val))
                        .map_err(|e| format!("safety_plan.toml:{lineno}: {e}"))?;
                }
                "sample_size" => {
                    self.replay_sample_size = val
                        .parse::<usize>()
                        .map_err(|_| format!("safety_plan.toml:{lineno}: invalid sample_size"))?;
                }
                "coi_spot_check" => {
                    self.coi_spot_check = val
                        .parse::<usize>()
                        .map_err(|_| format!("safety_plan.toml:{lineno}: invalid coi_spot_check"))?;
                }
                "targets" => {
                    if !*targets_specified {
                        self.replay_targets.clear();
                        *targets_specified = true;
                    }
                    self.replay_targets = parse_string_array(val, lineno)?;
                }
                other => {
                    return Err(format!(
                        "safety_plan.toml:{lineno}: unknown key `{other}` in [replay]"
                    ));
                }
            },
            "safety_goal" => {
                let sg = self
                    .safety_goals
                    .last_mut()
                    .ok_or_else(|| format!("safety_plan.toml:{lineno}: missing [[safety_goal]]"))?;
                match kl.as_str() {
                    "id" => sg.id = unquote(val),
                    "title" => sg.title = unquote(val),
                    "asil" => sg.asil = unquote(val),
                    "dal" => sg.dal = unquote(val),
                    "violation_substr" => sg.violation_substr = unquote(val),
                    "spfm_target_pct" => {
                        sg.spfm_target_pct = Some(val.parse::<f64>().map_err(|_| {
                            format!("safety_plan.toml:{lineno}: invalid spfm_target_pct")
                        })?);
                    }
                    "lfm_target_pct" => {
                        sg.lfm_target_pct = Some(val.parse::<f64>().map_err(|_| {
                            format!("safety_plan.toml:{lineno}: invalid lfm_target_pct")
                        })?);
                    }
                    other => {
                        return Err(format!(
                            "safety_plan.toml:{lineno}: unknown key `{other}` in [[safety_goal]]"
                        ));
                    }
                }
            }
            "requirement" => {
                let req = self
                    .requirements
                    .last_mut()
                    .ok_or_else(|| format!("safety_plan.toml:{lineno}: missing [[requirement]]"))?;
                match kl.as_str() {
                    "id" => req.id = unquote(val),
                    "safety_goal" => req.safety_goal = unquote(val),
                    "title" => req.title = unquote(val),
                    "verification_method" => req.verification_method = unquote(val),
                    "scopes" => req.scopes = parse_string_array(val, lineno)?,
                    "role" => {
                        req.role = ScopeRole::parse(&unquote(val))
                            .map_err(|e| format!("safety_plan.toml:{lineno}: {e}"))?;
                    }
                    "safety_mechanism" => req.safety_mechanism = unquote(val),
                    "fit_weight" => {
                        req.fit_weight = val
                            .parse::<f64>()
                            .map_err(|_| format!("safety_plan.toml:{lineno}: invalid fit_weight"))?;
                    }
                    other => {
                        return Err(format!(
                            "safety_plan.toml:{lineno}: unknown key `{other}` in [[requirement]]"
                        ));
                    }
                }
            }
            "safety_mechanism" => {
                let sm = self.safety_mechanisms.last_mut().ok_or_else(|| {
                    format!("safety_plan.toml:{lineno}: missing [[safety_mechanism]]")
                })?;
                match kl.as_str() {
                    "id" => sm.id = unquote(val),
                    "title" => sm.title = unquote(val),
                    "detect_substr" => sm.detect_substr = unquote(val),
                    "diagnostic_interval_ns" => {
                        sm.diagnostic_interval_ns = val.parse::<u64>().map_err(|_| {
                            format!("safety_plan.toml:{lineno}: invalid diagnostic_interval_ns")
                        })?;
                    }
                    other => {
                        return Err(format!(
                            "safety_plan.toml:{lineno}: unknown key `{other}` in [[safety_mechanism]]"
                        ));
                    }
                }
            }
            "waiver" => {
                let w = self
                    .waivers
                    .last_mut()
                    .ok_or_else(|| format!("safety_plan.toml:{lineno}: missing [[waiver]]"))?;
                match kl.as_str() {
                    "id" => w.id = unquote(val),
                    "fault_pattern" => w.fault_pattern = unquote(val),
                    "model" => w.model = unquote(val),
                    "justification" => w.justification = unquote(val),
                    "approver" => w.approver = unquote(val),
                    "ticket" => w.ticket = unquote(val),
                    other => {
                        return Err(format!(
                            "safety_plan.toml:{lineno}: unknown key `{other}` in [[waiver]]"
                        ));
                    }
                }
            }
            _ => {
                return Err(format!(
                    "safety_plan.toml:{lineno}: key `{key}` outside of any section"
                ));
            }
        }
        Ok(())
    }

    pub fn validate(&self) -> Result<(), String> {
        if self.schema_version != 1 {
            return Err(format!(
                "unsupported safety plan schema_version {} (expected 1)",
                self.schema_version
            ));
        }
        if self.top.trim().is_empty() {
            return Err("safety_plan.toml: [campaign].top is required".to_owned());
        }
        if !matches!(
            self.asil.as_str(),
            "QM" | "ASIL-A" | "ASIL-B" | "ASIL-C" | "ASIL-D"
        ) {
            return Err(format!(
                "safety_plan.toml: invalid [plan].asil `{}` (expected QM, ASIL-A..ASIL-D)",
                self.asil
            ));
        }
        if !matches!(
            self.dal.as_str(),
            "DAL-E" | "DAL-D" | "DAL-C" | "DAL-B" | "DAL-A"
        ) {
            return Err(format!(
                "safety_plan.toml: invalid [plan].dal `{}` (expected DAL-A..DAL-E)",
                self.dal
            ));
        }
        if self.models.is_empty() {
            return Err("safety_plan.toml: [campaign].models must not be empty".to_owned());
        }
        if self.inject_times_ns.is_empty() {
            return Err("safety_plan.toml: [campaign].inject_times_ns must not be empty".to_owned());
        }
        for tgt in &self.replay_targets {
            if !matches!(tgt.as_str(), "questa_do" | "vhdl2008") {
                return Err(format!(
                    "safety_plan.toml: unknown replay target `{tgt}` (expected questa_do, vhdl2008)"
                ));
            }
        }
        let sg_ids: BTreeSet<&str> = self.safety_goals.iter().map(|s| s.id.as_str()).collect();
        let sm_ids: BTreeSet<&str> = self
            .safety_mechanisms
            .iter()
            .map(|s| s.id.as_str())
            .collect();
        for sg in &self.safety_goals {
            if sg.id.trim().is_empty() {
                return Err("safety_plan.toml: [[safety_goal]].id cannot be empty".to_owned());
            }
        }
        for sm in &self.safety_mechanisms {
            if sm.id.trim().is_empty() {
                return Err("safety_plan.toml: [[safety_mechanism]].id cannot be empty".to_owned());
            }
        }
        for req in &self.requirements {
            if req.id.trim().is_empty() {
                return Err("safety_plan.toml: [[requirement]].id cannot be empty".to_owned());
            }
            if !req.safety_goal.is_empty() && !sg_ids.contains(req.safety_goal.as_str()) {
                return Err(format!(
                    "safety_plan.toml: requirement `{}` references undeclared safety_goal `{}`",
                    req.id, req.safety_goal
                ));
            }
            if !req.safety_mechanism.is_empty()
                && !req.safety_mechanism.eq_ignore_ascii_case("none")
                && !sm_ids.contains(req.safety_mechanism.as_str())
            {
                return Err(format!(
                    "safety_plan.toml: requirement `{}` references undeclared safety_mechanism `{}`",
                    req.id, req.safety_mechanism
                ));
            }
            if req.fit_weight < 0.0 || !req.fit_weight.is_finite() {
                return Err(format!(
                    "safety_plan.toml: requirement `{}` has invalid fit_weight {}",
                    req.id, req.fit_weight
                ));
            }
        }
        for w in &self.waivers {
            if w.id.trim().is_empty() {
                return Err("safety_plan.toml: [[waiver]].id cannot be empty".to_owned());
            }
            if w.fault_pattern.trim().is_empty() {
                return Err(format!(
                    "safety_plan.toml: waiver `{}` requires non-empty fault_pattern",
                    w.id
                ));
            }
            if w.justification.trim().is_empty() {
                return Err(format!(
                    "safety_plan.toml: waiver `{}` requires non-empty justification",
                    w.id
                ));
            }
            if w.approver.trim().is_empty() {
                return Err(format!(
                    "safety_plan.toml: waiver `{}` requires non-empty approver",
                    w.id
                ));
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> Json {
        Json::obj(vec![
            ("schema_version", Json::UInt(self.schema_version as u64)),
            ("project", Json::from(self.project.as_str())),
            ("standard", Json::from(self.standard.as_str())),
            ("asil", Json::from(self.asil.as_str())),
            ("dal", Json::from(self.dal.as_str())),
            ("spfm_target_pct", Json::Float(self.spfm_target_pct)),
            ("lfm_target_pct", Json::Float(self.lfm_target_pct)),
            ("author", Json::from(self.author.as_str())),
            ("revision", Json::from(self.revision.as_str())),
            (
                "campaign",
                Json::obj(vec![
                    ("top", Json::from(self.top.as_str())),
                    ("scope", Json::from(self.scope.as_str())),
                    ("include_prefix", Json::from(self.include_prefix.as_str())),
                    (
                        "exclude",
                        Json::Array(self.exclude.iter().map(|s| Json::from(s.as_str())).collect()),
                    ),
                    (
                        "models",
                        Json::Array(
                            self.models
                                .iter()
                                .map(|m| Json::from(m.as_str()))
                                .collect(),
                        ),
                    ),
                    (
                        "inject_times_ns",
                        Json::Array(self.inject_times_ns.iter().map(|&t| Json::UInt(t)).collect()),
                    ),
                    ("stop_ns", Json::UInt(self.stop_ns)),
                    ("detect_substr", Json::from(self.detect_substr.as_str())),
                    ("out_substr", Json::from(self.out_substr.as_str())),
                    ("coi_prune", Json::from(self.coi_prune)),
                    ("seed", Json::UInt(self.seed)),
                    ("causal_chains", Json::from(self.causal_chains.as_str())),
                    ("latent_dual_check", Json::from(self.latent_dual_check)),
                    ("attach_coverage", Json::from(self.attach_coverage)),
                    ("target_mode", Json::from(self.target_mode.as_str())),
                    ("max_array_elems", Json::from(self.max_array_elems)),
                    (
                        "data_files",
                        Json::Array(
                            self.data_files
                                .iter()
                                .map(|s| Json::from(s.as_str()))
                                .collect(),
                        ),
                    ),
                ]),
            ),
            (
                "replay",
                Json::obj(vec![
                    ("policy", Json::from(self.replay_policy.as_str())),
                    ("sample_size", Json::from(self.replay_sample_size)),
                    ("coi_spot_check", Json::from(self.coi_spot_check)),
                    (
                        "targets",
                        Json::Array(
                            self.replay_targets
                                .iter()
                                .map(|s| Json::from(s.as_str()))
                                .collect(),
                        ),
                    ),
                ]),
            ),
            (
                "safety_goals",
                Json::Array(
                    self.safety_goals
                        .iter()
                        .map(|sg| {
                            Json::obj(vec![
                                ("id", Json::from(sg.id.as_str())),
                                ("title", Json::from(sg.title.as_str())),
                                ("asil", Json::from(sg.asil.as_str())),
                                ("dal", Json::from(sg.dal.as_str())),
                                ("violation_substr", Json::from(sg.violation_substr.as_str())),
                                (
                                    "spfm_target_pct",
                                    Json::Float(sg.spfm_target_pct.unwrap_or(self.spfm_target_pct)),
                                ),
                                (
                                    "lfm_target_pct",
                                    Json::Float(sg.lfm_target_pct.unwrap_or(self.lfm_target_pct)),
                                ),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "requirements",
                Json::Array(
                    self.requirements
                        .iter()
                        .map(|r| {
                            Json::obj(vec![
                                ("id", Json::from(r.id.as_str())),
                                ("safety_goal", Json::from(r.safety_goal.as_str())),
                                ("title", Json::from(r.title.as_str())),
                                (
                                    "verification_method",
                                    Json::from(r.verification_method.as_str()),
                                ),
                                (
                                    "scopes",
                                    Json::Array(
                                        r.scopes.iter().map(|s| Json::from(s.as_str())).collect(),
                                    ),
                                ),
                                ("role", Json::from(r.role.as_str())),
                                ("safety_mechanism", Json::from(r.safety_mechanism.as_str())),
                                ("fit_weight", Json::Float(r.fit_weight)),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "safety_mechanisms",
                Json::Array(
                    self.safety_mechanisms
                        .iter()
                        .map(|sm| {
                            Json::obj(vec![
                                ("id", Json::from(sm.id.as_str())),
                                ("title", Json::from(sm.title.as_str())),
                                ("detect_substr", Json::from(sm.detect_substr.as_str())),
                                ("diagnostic_interval_ns", Json::UInt(sm.diagnostic_interval_ns)),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "waivers",
                Json::Array(
                    self.waivers
                        .iter()
                        .map(|w| {
                            Json::obj(vec![
                                ("id", Json::from(w.id.as_str())),
                                ("fault_pattern", Json::from(w.fault_pattern.as_str())),
                                ("model", Json::from(w.model.as_str())),
                                ("justification", Json::from(w.justification.as_str())),
                                ("approver", Json::from(w.approver.as_str())),
                                ("ticket", Json::from(w.ticket.as_str())),
                            ])
                        })
                        .collect(),
                ),
            ),
        ])
    }
}

/// A single topologically ordered VHDL compilation unit recorded in `manifest.json`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompileUnit {
    pub library: String,
    pub path: String,
    pub sha256: String,
}

/// Optional metadata passed when writing an evidence bundle (compile order, generics, data files).
#[derive(Clone, Debug, Default)]
pub struct BundleOptions {
    pub compile_units: Vec<CompileUnit>,
    pub top_generics: Vec<(String, String)>,
    /// Relative stimulus/ROM data files `(rel_path, abs_path, sha256)` required by `textio` TBs.
    pub data_files: Vec<(String, String, String)>,
}

/// Delta-aligned IEEE 1076-2008 `release` plan for SEU / MBU replay wrappers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SeuReleasePlan {
    /// Wait `n_edges` matching clock edges on `clk_sig_path` before issuing `release`.
    ClockEdges {
        clk_sig_path: String,
        falling: bool,
        n_edges: usize,
    },
    /// Target signal is never overwritten before `stop_ns`: keep `force` active to end.
    HoldToEnd,
    /// Target signal is overwritten asynchronously/combinationally after `delay_fs`.
    DelayFs(u64),
}

/// Secondary functional probe used to test & reproduce ISO 26262 MPF-L safety-mechanism blinding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DualFaultProbe {
    pub sig_id: SigId,
    pub path: String,
    pub leaf_suffix: String,
    pub leaf_byte_offset: usize,
    pub leaf_kind: FaultLeafKind,
    pub bit: usize,
    pub vhdl_index: Option<i64>,
    pub time_ns: u64,
}

/// Per-safety-goal FIT-weighted ISO 26262-5 SPFM / LFM rollup (raw and waived).
#[derive(Clone, Debug)]
pub struct SafetyGoalMetrics {
    pub id: String,
    pub title: String,
    pub asil: String,
    pub dal: String,
    pub spfm_target_pct: f64,
    pub lfm_target_pct: f64,
    pub total_faults: usize,
    pub detected: usize,
    pub residual: usize,
    pub latent: usize,
    pub masked: usize,
    pub pruned_coi: usize,
    pub waived_residual: usize,
    pub waived_latent: usize,
    pub spfm_pct: f64,
    pub lfm_pct: f64,
    pub spfm_waived_pct: f64,
    pub lfm_waived_pct: f64,
    pub meets_targets: bool,
    pub meets_targets_waived: bool,
}

#[derive(Clone, Debug)]
pub struct CertFaultRecord {
    pub fault_id: String,
    pub row: FaultRow,
    pub safety_goal_id: Option<String>,
    pub requirement_id: Option<String>,
    pub safety_mechanism_id: Option<String>,
    pub effective_detect_substr: String,
    pub effective_out_substr: String,
    pub role: ScopeRole,
    pub fit_weight: f64,
    pub waiver_id: Option<String>,
    pub waiver_justification: Option<String>,
    pub latent_dual_confirmed: bool,
    pub dual_probe: Option<DualFaultProbe>,
    pub dual_questa_do_file: Option<String>,
    pub causal_chain: Vec<SliceHop>,
    pub causal_origin_matched: bool,
    pub replay_selected: bool,
    pub is_coi_spot_check: bool,
    pub questa_do_file: Option<String>,
    pub vhdl2008_tb_file: Option<String>,
    pub vhdl2008_skip_reason: Option<String>,
    pub seu_release_plan: Option<SeuReleasePlan>,
}

#[derive(Clone, Debug)]
pub struct CertMetrics {
    pub total_faults: usize,
    pub detected: usize,
    pub residual: usize,
    pub latent: usize,
    pub masked: usize,
    pub pruned_coi: usize,
    pub skipped: usize,
    pub waived_residual: usize,
    pub waived_latent: usize,
    pub fit_total: f64,
    pub fit_detected: f64,
    pub fit_residual: f64,
    pub fit_latent: f64,
    pub fit_safe: f64,
    pub spfm_pct: f64,
    pub spfm_total_fit_pct: f64,
    pub lfm_pct: f64,
    pub spfm_waived_pct: f64,
    pub lfm_waived_pct: f64,
    pub meets_targets: bool,
    pub meets_targets_waived: bool,
    pub golden_ms: f64,
    pub campaign_ms: f64,
}

#[derive(Clone, Debug)]
pub struct CertEvidenceBundle {
    pub plan: SafetyPlan,
    pub raw_plan_toml: String,
    pub top_entity: String,
    pub metrics: CertMetrics,
    pub safety_goal_metrics: Vec<SafetyGoalMetrics>,
    pub faults: Vec<CertFaultRecord>,
    pub unmapped_signals: Vec<String>,
    pub replay_selected_indices: Vec<usize>,
    pub coi_spot_check_count: usize,
    pub golden_coverage: Option<CoverageSummary>,
    pub golden_coverage_json: Option<String>,
}

/// Exact Clopper-Pearson one-sided lower confidence bound for binomial agreement
/// `k_matched / n` at confidence level `confidence` (e.g., `0.95` or `0.99`).
///
/// For `k_matched == n` (0 mismatches), reduces exactly to `(1 - confidence)^(1 / n)`.
pub fn clopper_pearson_lower(n: u64, k_matched: u64, confidence: f64) -> f64 {
    if n == 0 || k_matched == 0 || !(0.0..1.0).contains(&confidence) {
        return 0.0;
    }
    let alpha = 1.0 - confidence;
    let k = k_matched.min(n);
    if k == n {
        return alpha.powf(1.0 / (n as f64));
    }
    // Find p in (0, 1) such that P(X >= k | n, p) = alpha via monotone binary search.
    let mut lo = 0.0f64;
    let mut hi = (k as f64) / (n as f64);
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        let tail = binomial_upper_tail(n, k, mid);
        if tail < alpha {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

fn lgamma_lanczos(x: f64) -> f64 {
    const COEFFS: [f64; 9] = [
        0.999_999_999_999_809_9,
        676.520_368_121_885_1,
        -1_259.139_216_722_402_8,
        771.323_428_777_653_1,
        -176.615_029_162_140_6,
        12.507_343_278_686_905,
        -0.138_571_095_265_720_12,
        9.984_369_578_019_572e-6,
        1.505_632_735_149_311_6e-7,
    ];
    let z = x - 1.0;
    let mut sum = COEFFS[0];
    for (i, &c) in COEFFS.iter().enumerate().skip(1) {
        sum += c / (z + i as f64);
    }
    let t = z + 7.5;
    0.5 * (2.0 * std::f64::consts::PI).ln() + (z + 0.5) * t.ln() - t + sum.ln()
}

fn binomial_upper_tail(n: u64, k: u64, p: f64) -> f64 {
    if p <= 0.0 {
        return 0.0;
    }
    if p >= 1.0 {
        return 1.0;
    }
    let ln_n_fact = lgamma_lanczos(n as f64 + 1.0);
    let ln_p = p.ln();
    let ln_q = (1.0 - p).ln();
    let mut sum = 0.0f64;
    for i in k..=n {
        let ln_c =
            ln_n_fact - lgamma_lanczos(i as f64 + 1.0) - lgamma_lanczos((n - i) as f64 + 1.0);
        let term = (ln_c + (i as f64) * ln_p + ((n - i) as f64) * ln_q).exp();
        sum += term;
        if sum >= 1.0 {
            return 1.0;
        }
    }
    sum
}

fn pattern_matches_path(pattern: &str, sig_path: &str) -> bool {
    let low = sig_path.to_ascii_lowercase();
    let p_low = pattern.trim().to_ascii_lowercase();
    if p_low.is_empty() {
        return false;
    }
    if p_low == "*" {
        return true;
    }
    if let Some(prefix) = p_low.strip_suffix('*') {
        low.starts_with(prefix)
    } else {
        low == p_low
            || low
                .strip_prefix(&p_low)
                .is_some_and(|rest| rest.starts_with('.') || rest.starts_with('('))
    }
}

fn match_waiver<'a>(plan: &'a SafetyPlan, sig_path: &str, model: FaultModel) -> Option<&'a WaiverSpec> {
    let m_str = model.as_str();
    plan.waivers.iter().find(|w| {
        let model_ok = w.model.trim().is_empty()
            || w.model.trim() == "*"
            || w.model.trim().eq_ignore_ascii_case(&m_str);
        model_ok && pattern_matches_path(&w.fault_pattern, sig_path)
    })
}

fn effective_predicates_for_req(plan: &SafetyPlan, req: Option<&RequirementSpec>) -> (String, String) {
    let detect = req
        .and_then(|r| {
            if r.safety_mechanism.is_empty() || r.safety_mechanism.eq_ignore_ascii_case("none") {
                None
            } else {
                plan.safety_mechanisms
                    .iter()
                    .find(|sm| sm.id == r.safety_mechanism)
                    .and_then(|sm| (!sm.detect_substr.is_empty()).then(|| sm.detect_substr.clone()))
            }
        })
        .unwrap_or_else(|| plan.detect_substr.clone());

    let out = req
        .and_then(|r| {
            if r.safety_goal.is_empty() {
                None
            } else {
                plan.safety_goals
                    .iter()
                    .find(|sg| sg.id == r.safety_goal)
                    .and_then(|sg| {
                        (!sg.violation_substr.is_empty()).then(|| sg.violation_substr.clone())
                    })
            }
        })
        .unwrap_or_else(|| plan.out_substr.clone());
    (detect, out)
}

fn match_requirement<'a>(plan: &'a SafetyPlan, sig_path: &str) -> Option<&'a RequirementSpec> {
    let mut best: Option<(&RequirementSpec, usize)> = None;
    for req in &plan.requirements {
        for sc in &req.scopes {
            let sc_low = sc.trim();
            if pattern_matches_path(sc_low, sig_path)
                && best.is_none_or(|(_, blen)| sc_low.len() > blen)
            {
                best = Some((req, sc_low.len()));
            }
        }
    }
    best.map(|(r, _)| r)
}

/// Build the full ISO 26262 + DO-254 certification evidence model in memory.
pub fn build_cert_evidence(
    design: &ElaboratedDesign,
    db: Option<&SourceDb>,
    plan_spec: &SafetyPlan,
    raw_plan_toml: String,
) -> CertEvidenceBundle {
    let sim_plan = SimPlan::build(design);
    let effective_scope = if plan_spec.scope.is_empty() {
        format!(".{}.u_dut", design.top_name)
    } else {
        plan_spec.scope.clone()
    };

    // Collect distinct `(detect_substr, out_substr)` predicate pairs across requirements
    // so multi-SM / multi-SG plans attribute alarms and violations accurately per requirement.
    let default_pair = (plan_spec.detect_substr.clone(), plan_spec.out_substr.clone());
    let mut pred_pairs: Vec<(String, String)> = vec![default_pair.clone()];
    for req in &plan_spec.requirements {
        let pair = effective_predicates_for_req(plan_spec, Some(req));
        if !pred_pairs.contains(&pair) {
            pred_pairs.push(pair);
        }
    }

    let mut all_rows: Vec<FaultRow> = Vec::new();
    let mut total_golden_ms = 0.0;
    let mut total_campaign_ms = 0.0;

    for &model in &plan_spec.models {
        if pred_pairs.len() == 1 {
            let cfg = FaultConfig {
                scope: effective_scope.clone(),
                include_prefix: plan_spec.include_prefix.clone(),
                exclude_substrings: plan_spec.exclude.clone(),
                inject_times_ns: plan_spec.inject_times_ns.clone(),
                stop_ns: plan_spec.stop_ns,
                detect_substr: default_pair.0.clone(),
                out_substr: default_pair.1.clone(),
                force_mode: false,
                early_stop: true,
                threads: plan_spec.threads,
                provenance: false,
                model,
                coi_prune: plan_spec.coi_prune,
                include_enums: true,
                include_integers: true,
                target_mode: plan_spec.target_mode,
                max_array_elems: plan_spec.max_array_elems,
                seed: plan_spec.seed,
            };
            let rep = run_cow_fault_campaign_with_plan(design, sim_plan.clone(), &cfg);
            total_golden_ms += rep.golden_ms;
            total_campaign_ms += rep.campaign_ms;
            all_rows.extend(rep.rows);
        } else {
            let mut by_pair: BTreeMap<(String, String), Vec<FaultRow>> = BTreeMap::new();
            for pair in &pred_pairs {
                let cfg = FaultConfig {
                    scope: effective_scope.clone(),
                    include_prefix: plan_spec.include_prefix.clone(),
                    exclude_substrings: plan_spec.exclude.clone(),
                    inject_times_ns: plan_spec.inject_times_ns.clone(),
                    stop_ns: plan_spec.stop_ns,
                    detect_substr: pair.0.clone(),
                    out_substr: pair.1.clone(),
                    force_mode: false,
                    early_stop: true,
                    threads: plan_spec.threads,
                    provenance: false,
                    model,
                    coi_prune: plan_spec.coi_prune,
                    include_enums: true,
                    include_integers: true,
                    target_mode: plan_spec.target_mode,
                    max_array_elems: plan_spec.max_array_elems,
                    seed: plan_spec.seed,
                };
                let rep = run_cow_fault_campaign_with_plan(design, sim_plan.clone(), &cfg);
                total_golden_ms += rep.golden_ms;
                total_campaign_ms += rep.campaign_ms;
                by_pair.insert(pair.clone(), rep.rows);
            }
            for (pair, rows) in by_pair {
                for row in rows {
                    let req = match_requirement(plan_spec, &row.path);
                    if effective_predicates_for_req(plan_spec, req) == pair {
                        all_rows.push(row);
                    }
                }
            }
        }
    }

    // Deterministic canonical ordering across all models/times/signals/bits.
    all_rows.sort_by(|a, b| {
        a.model
            .cmp(&b.model)
            .then_with(|| a.time_ns.cmp(&b.time_ns))
            .then_with(|| a.path.cmp(&b.path))
            .then_with(|| a.bit.cmp(&b.bit))
    });

    // Collect proven-detected functional probes (and fallback functional sites) per safety mechanism
    // for smart ISO 26262 dual-fault latent confirmation.
    let mut sm_detected_probes: BTreeMap<String, Vec<DualFaultProbe>> = BTreeMap::new();
    let mut sm_func_sites: BTreeMap<String, Vec<DualFaultProbe>> = BTreeMap::new();
    let mut unmapped_set: BTreeSet<String> = BTreeSet::new();

    for row in &all_rows {
        if let Some(req) = match_requirement(plan_spec, &row.path) {
            if req.role == ScopeRole::Functional
                && !req.safety_mechanism.is_empty()
                && !req.safety_mechanism.eq_ignore_ascii_case("none")
            {
                let probe = DualFaultProbe {
                    sig_id: row.sig_id,
                    path: row.path.clone(),
                    leaf_suffix: row.leaf_suffix.clone(),
                    leaf_byte_offset: row.leaf_byte_offset,
                    leaf_kind: row.leaf_kind.clone(),
                    bit: row.bit,
                    vhdl_index: row.vhdl_index,
                    time_ns: row.time_ns,
                };
                if row.class == FaultClass::Detected {
                    let entry = sm_detected_probes
                        .entry(req.safety_mechanism.clone())
                        .or_default();
                    if !entry.contains(&probe) {
                        entry.push(probe.clone());
                    }
                }
                let fallback_entry = sm_func_sites
                    .entry(req.safety_mechanism.clone())
                    .or_default();
                if !fallback_entry.iter().any(|p| p.sig_id == probe.sig_id) {
                    fallback_entry.push(probe);
                }
            }
        } else {
            unmapped_set.insert(row.path.clone());
        }
    }

    // Build CertFaultRecord entries with ISO 26262 Latent classification & structured waivers.
    let mut faults: Vec<CertFaultRecord> = Vec::with_capacity(all_rows.len());
    for (idx, mut row) in all_rows.into_iter().enumerate() {
        let fault_id = format!("F{:04}", idx + 1);
        let req = match_requirement(plan_spec, &row.path);
        let (eff_detect, eff_out) = effective_predicates_for_req(plan_spec, req);
        let role = req.map(|r| r.role).unwrap_or(ScopeRole::Functional);
        let fit_weight = req.map(|r| r.fit_weight).unwrap_or(1.0);
        let sm_id = req.and_then(|r| {
            if r.safety_mechanism.is_empty() || r.safety_mechanism.eq_ignore_ascii_case("none") {
                None
            } else {
                Some(r.safety_mechanism.clone())
            }
        });
        let mut latent_dual_confirmed = false;
        let mut dual_probe: Option<DualFaultProbe> = None;
        let mut dual_questa_do_file: Option<String> = None;

        // ISO 26262 Part 5 Latent Fault classification for silent faults in safety-mechanism logic.
        if row.class == FaultClass::Masked && role == ScopeRole::SafetyMechanism {
            if plan_spec.latent_dual_check {
                let chosen_probe = sm_id.as_deref().and_then(|id| {
                    sm_detected_probes
                        .get(id)
                        .and_then(|ps| {
                            ps.iter()
                                .find(|p| p.time_ns >= row.time_ns)
                                .or_else(|| ps.first())
                                .cloned()
                        })
                        .or_else(|| {
                            sm_func_sites.get(id).and_then(|ps| ps.first()).map(|p| {
                                DualFaultProbe {
                                    time_ns: row.time_ns,
                                    ..p.clone()
                                }
                            })
                        })
                });
                if let Some(probe) = chosen_probe {
                    let sm_still_detects = confirm_sm_alive_under_dual_fault(
                        design,
                        sim_plan.clone(),
                        plan_spec.stop_ns,
                        &eff_detect,
                        &row,
                        &probe,
                    );
                    if sm_still_detects {
                        row.reason = format!(
                            "dual-fault probe ({} bit {} @ {}ns) confirmed safety mechanism remained effective",
                            probe.path, probe.bit, probe.time_ns
                        );
                    } else {
                        row.class = FaultClass::Latent;
                        row.reason = format!(
                            "dual-fault probe ({} bit {} @ {}ns) confirmed safety mechanism blinding (MPF-L)",
                            probe.path, probe.bit, probe.time_ns
                        );
                        latent_dual_confirmed = true;
                        dual_probe = Some(probe);
                        if plan_spec.replay_targets.iter().any(|t| t == "questa_do") {
                            dual_questa_do_file = Some(format!("replays/{fault_id}_dual_questa.do"));
                        }
                    }
                } else {
                    row.class = FaultClass::Latent;
                    row.reason =
                        "silent fault in safety mechanism (no functional probe available for dual-fault check)"
                            .to_owned();
                }
            } else {
                row.class = FaultClass::Latent;
                row.reason =
                    "silent fault in safety mechanism (MPF-L conservative classification)".to_owned();
            }
        }

        let waiver = match_waiver(plan_spec, &row.path, row.model);
        faults.push(CertFaultRecord {
            fault_id,
            row,
            safety_goal_id: req.and_then(|r| {
                if r.safety_goal.is_empty() {
                    None
                } else {
                    Some(r.safety_goal.clone())
                }
            }),
            requirement_id: req.map(|r| r.id.clone()),
            safety_mechanism_id: sm_id,
            effective_detect_substr: eff_detect,
            effective_out_substr: eff_out,
            role,
            fit_weight,
            waiver_id: waiver.map(|w| w.id.clone()),
            waiver_justification: waiver.map(|w| w.justification.clone()),
            latent_dual_confirmed,
            dual_probe,
            dual_questa_do_file,
            causal_chain: Vec::new(),
            causal_origin_matched: false,
            replay_selected: false,
            is_coi_spot_check: false,
            questa_do_file: None,
            vhdl2008_tb_file: None,
            vhdl2008_skip_reason: None,
            seu_release_plan: None,
        });
    }

    // Pass 2: Selective provenance causal-chain extraction.
    if plan_spec.causal_chains != CausalChainMode::None {
        let mut needed_times: Vec<u64> = Vec::new();
        for f in &faults {
            if should_extract_chain(plan_spec.causal_chains, f.row.class)
                && !needed_times.contains(&f.row.time_ns)
            {
                needed_times.push(f.row.time_ns);
            }
        }
        needed_times.sort_unstable();
        if !needed_times.is_empty() {
            let mut g_sim = Simulator::with_plan(design, sim_plan.clone());
            g_sim.set_quiet(true);
            g_sim.enable_provenance();
            let mut prov_cps: BTreeMap<u64, crate::state::SimState> = BTreeMap::new();
            for &t_ns in &needed_times {
                g_sim.run_until(t_ns * 1_000_000);
                prov_cps.insert(t_ns, g_sim.snapshot());
            }
            for f in &mut faults {
                if !should_extract_chain(plan_spec.causal_chains, f.row.class) {
                    continue;
                }
                if let Some(cp) = prov_cps.get(&f.row.time_ns) {
                    let (chain, matched) = extract_causal_chain(
                        design,
                        db,
                        sim_plan.clone(),
                        cp,
                        &effective_scope,
                        plan_spec,
                        &f.row,
                    );
                    f.causal_chain = chain;
                    f.causal_origin_matched = matched;
                }
            }
        }
    }

    // Select faults for independent external-simulator replay (including optional COI spot-checks).
    let eff_coi_spot = if plan_spec.coi_prune {
        plan_spec.coi_spot_check
    } else {
        0
    };
    let (replay_selected_indices, coi_spot_indices) = select_replays_with_coi(
        &faults,
        plan_spec.replay_policy,
        plan_spec.replay_sample_size,
        eff_coi_spot,
        plan_spec.seed,
    );
    let coi_spot_set: BTreeSet<usize> = coi_spot_indices.iter().copied().collect();
    let want_questa = plan_spec.replay_targets.iter().any(|t| t == "questa_do");
    let want_vhdl2008 = plan_spec.replay_targets.iter().any(|t| t == "vhdl2008");
    for &idx in &replay_selected_indices {
        let f = &mut faults[idx];
        f.replay_selected = true;
        f.is_coi_spot_check = coi_spot_set.contains(&idx);
        if want_questa {
            f.questa_do_file = Some(format!("replays/{}_questa.do", f.fault_id));
        }
        if want_vhdl2008 {
            match vhdl_root_external_type(design, f.row.sig_id) {
                Some(_) => {
                    f.vhdl2008_tb_file = Some(format!("replays/{}_vhdl2008_tb.vhd", f.fault_id));
                }
                None => {
                    f.vhdl2008_skip_reason =
                        Some("unsupported_private_type_use_questa_do".to_owned());
                }
            }
        }
    }

    // Pass 3: Exact active-write edge counting for VHDL-2008 SEU / MBU release alignment.
    if want_vhdl2008 {
        populate_seu_release_plans(
            design,
            sim_plan.clone(),
            plan_spec.stop_ns,
            &replay_selected_indices,
            &mut faults,
        );
    }

    // Pass 4 (optional): Golden TB structural coverage (`--cov`) attachment.
    let (golden_coverage, golden_coverage_json) = if plan_spec.attach_coverage {
        let mut csim = Simulator::with_plan(design, sim_plan.clone());
        csim.set_quiet(true);
        let cplan = csim.enable_coverage(db);
        csim.run_until(plan_spec.stop_ns.saturating_mul(1_000_000));
        if let Some(cstate) = csim.state.coverage.as_ref() {
            let mut buf = Vec::with_capacity(8192);
            match write_coverage_json(&mut buf, design, db, &cplan, cstate) {
                Ok(summary) => (Some(summary), String::from_utf8(buf).ok()),
                Err(_) => (None, None),
            }
        } else {
            (None, None)
        }
    } else {
        (None, None)
    };

    // Compute overall FIT-weighted ISO 26262-5 metrics (both raw and waived).
    let (metrics, safety_goal_metrics) = compute_cert_metrics(
        &faults,
        plan_spec,
        total_golden_ms,
        total_campaign_ms,
    );

    CertEvidenceBundle {
        plan: plan_spec.clone(),
        raw_plan_toml,
        top_entity: design.top_name.clone(),
        metrics,
        safety_goal_metrics,
        faults,
        unmapped_signals: unmapped_set.into_iter().collect(),
        replay_selected_indices,
        coi_spot_check_count: coi_spot_indices.len(),
        golden_coverage,
        golden_coverage_json,
    }
}

pub fn compute_cert_metrics(
    faults: &[CertFaultRecord],
    plan_spec: &SafetyPlan,
    golden_ms: f64,
    campaign_ms: f64,
) -> (CertMetrics, Vec<SafetyGoalMetrics>) {
    let mut detected = 0usize;
    let mut residual = 0usize;
    let mut latent = 0usize;
    let mut masked = 0usize;
    let mut pruned_coi = 0usize;
    let mut skipped = 0usize;
    let mut waived_residual = 0usize;
    let mut waived_latent = 0usize;
    let mut fit_detected = 0.0f64;
    let mut fit_residual = 0.0f64;
    let mut fit_latent = 0.0f64;
    let mut fit_safe = 0.0f64;
    let mut fit_waived_res = 0.0f64;
    let mut fit_waived_lat = 0.0f64;

    for f in faults {
        let is_waived = f.waiver_id.is_some();
        match f.row.class {
            FaultClass::Detected => {
                detected += 1;
                fit_detected += f.fit_weight;
            }
            FaultClass::Undetected => {
                residual += 1;
                fit_residual += f.fit_weight;
                if is_waived {
                    waived_residual += 1;
                    fit_waived_res += f.fit_weight;
                }
            }
            FaultClass::Latent => {
                latent += 1;
                fit_latent += f.fit_weight;
                if is_waived {
                    waived_latent += 1;
                    fit_waived_lat += f.fit_weight;
                }
            }
            FaultClass::Masked => {
                masked += 1;
                fit_safe += f.fit_weight;
            }
            FaultClass::PrunedCoi => {
                pruned_coi += 1;
                fit_safe += f.fit_weight;
            }
            FaultClass::Skipped => {
                skipped += 1;
            }
        }
    }

    let fit_total = fit_detected + fit_residual + fit_latent + fit_safe;
    let spfm_denom = fit_detected + fit_residual + fit_latent;
    let spfm_pct = if spfm_denom > 0.0 {
        ((fit_detected + fit_latent) / spfm_denom) * 100.0
    } else {
        0.0
    };
    let spfm_total_fit_pct = if fit_total > 0.0 {
        (1.0 - (fit_residual / fit_total)) * 100.0
    } else {
        0.0
    };
    let lfm_denom = fit_detected + fit_latent;
    let lfm_pct = if lfm_denom > 0.0 {
        (fit_detected / lfm_denom) * 100.0
    } else {
        0.0
    };

    let eff_res = (fit_residual - fit_waived_res).max(0.0);
    let eff_lat = (fit_latent - fit_waived_lat).max(0.0);
    let spfm_w_denom = fit_detected + eff_res + eff_lat;
    let spfm_waived_pct = if spfm_denom == 0.0 {
        0.0
    } else if spfm_w_denom > 0.0 {
        ((fit_detected + eff_lat) / spfm_w_denom) * 100.0
    } else {
        100.0
    };
    let lfm_w_denom = fit_detected + eff_lat;
    let lfm_waived_pct = if lfm_denom == 0.0 {
        0.0
    } else if lfm_w_denom > 0.0 {
        (fit_detected / lfm_w_denom) * 100.0
    } else {
        100.0
    };

    let meets_targets = fit_total > 0.0
        && spfm_denom > 0.0
        && spfm_pct >= plan_spec.spfm_target_pct
        && lfm_pct >= plan_spec.lfm_target_pct;
    let meets_targets_waived = fit_total > 0.0
        && spfm_denom > 0.0
        && spfm_waived_pct >= plan_spec.spfm_target_pct
        && lfm_waived_pct >= plan_spec.lfm_target_pct;

    let metrics = CertMetrics {
        total_faults: faults.len(),
        detected,
        residual,
        latent,
        masked,
        pruned_coi,
        skipped,
        waived_residual,
        waived_latent,
        fit_total,
        fit_detected,
        fit_residual,
        fit_latent,
        fit_safe,
        spfm_pct,
        spfm_total_fit_pct,
        lfm_pct,
        spfm_waived_pct,
        lfm_waived_pct,
        meets_targets,
        meets_targets_waived,
        golden_ms,
        campaign_ms,
    };

    let mut sg_rollups = Vec::with_capacity(plan_spec.safety_goals.len());
    for sg in &plan_spec.safety_goals {
        let mut sg_tot = 0usize;
        let mut sg_det = 0usize;
        let mut sg_res = 0usize;
        let mut sg_lat = 0usize;
        let mut sg_msk = 0usize;
        let mut sg_coi = 0usize;
        let mut sg_w_res = 0usize;
        let mut sg_w_lat = 0usize;
        let mut f_det = 0.0f64;
        let mut f_res = 0.0f64;
        let mut f_lat = 0.0f64;
        let mut f_w_res = 0.0f64;
        let mut f_w_lat = 0.0f64;

        for f in faults {
            if f.safety_goal_id.as_deref() != Some(sg.id.as_str()) {
                continue;
            }
            sg_tot += 1;
            let is_w = f.waiver_id.is_some();
            match f.row.class {
                FaultClass::Detected => {
                    sg_det += 1;
                    f_det += f.fit_weight;
                }
                FaultClass::Undetected => {
                    sg_res += 1;
                    f_res += f.fit_weight;
                    if is_w {
                        sg_w_res += 1;
                        f_w_res += f.fit_weight;
                    }
                }
                FaultClass::Latent => {
                    sg_lat += 1;
                    f_lat += f.fit_weight;
                    if is_w {
                        sg_w_lat += 1;
                        f_w_lat += f.fit_weight;
                    }
                }
                FaultClass::Masked => sg_msk += 1,
                FaultClass::PrunedCoi => sg_coi += 1,
                FaultClass::Skipped => {}
            }
        }
        let spfm_tgt = sg.spfm_target_pct.unwrap_or(plan_spec.spfm_target_pct);
        let lfm_tgt = sg.lfm_target_pct.unwrap_or(plan_spec.lfm_target_pct);
        let s_den = f_det + f_res + f_lat;
        let s_pct = if s_den > 0.0 {
            ((f_det + f_lat) / s_den) * 100.0
        } else {
            0.0
        };
        let l_den = f_det + f_lat;
        let l_pct = if l_den > 0.0 {
            (f_det / l_den) * 100.0
        } else {
            0.0
        };
        let er = (f_res - f_w_res).max(0.0);
        let el = (f_lat - f_w_lat).max(0.0);
        let sw_den = f_det + er + el;
        let sw_pct = if s_den == 0.0 {
            0.0
        } else if sw_den > 0.0 {
            ((f_det + el) / sw_den) * 100.0
        } else {
            100.0
        };
        let lw_den = f_det + el;
        let lw_pct = if l_den == 0.0 {
            0.0
        } else if lw_den > 0.0 {
            (f_det / lw_den) * 100.0
        } else {
            100.0
        };
        sg_rollups.push(SafetyGoalMetrics {
            id: sg.id.clone(),
            title: sg.title.clone(),
            asil: sg.asil.clone(),
            dal: sg.dal.clone(),
            spfm_target_pct: spfm_tgt,
            lfm_target_pct: lfm_tgt,
            total_faults: sg_tot,
            detected: sg_det,
            residual: sg_res,
            latent: sg_lat,
            masked: sg_msk,
            pruned_coi: sg_coi,
            waived_residual: sg_w_res,
            waived_latent: sg_w_lat,
            spfm_pct: s_pct,
            lfm_pct: l_pct,
            spfm_waived_pct: sw_pct,
            lfm_waived_pct: lw_pct,
            meets_targets: sg_tot > 0 && s_den > 0.0 && s_pct >= spfm_tgt && l_pct >= lfm_tgt,
            meets_targets_waived: sg_tot > 0
                && s_den > 0.0
                && sw_pct >= spfm_tgt
                && lw_pct >= lfm_tgt,
        });
    }

    (metrics, sg_rollups)
}

fn should_extract_chain(mode: CausalChainMode, class: FaultClass) -> bool {
    match mode {
        CausalChainMode::None => false,
        CausalChainMode::Critical => matches!(
            class,
            FaultClass::Detected | FaultClass::Undetected | FaultClass::Latent
        ),
        CausalChainMode::All => !matches!(class, FaultClass::PrunedCoi | FaultClass::Skipped),
    }
}

/// Smart ISO 26262 MPF dual-fault probe: keep the SM fault active at `sm_row.time_ns` and
/// inject a proven-detected secondary functional SEU at `probe.time_ns`; return `true` if
/// the safety mechanism still raises `detect_substr`.
fn confirm_sm_alive_under_dual_fault(
    design: &ElaboratedDesign,
    sim_plan: Arc<SimPlan>,
    stop_ns: u64,
    detect_substr: &str,
    sm_row: &FaultRow,
    probe: &DualFaultProbe,
) -> bool {
    if detect_substr.is_empty() {
        return false;
    }
    let mut sim = Simulator::with_plan(design, sim_plan);
    sim.set_quiet(true);
    let t_sm_fs = sm_row.time_ns.saturating_mul(1_000_000);
    let t_probe_fs = probe.time_ns.saturating_mul(1_000_000);
    if t_probe_fs >= t_sm_fs {
        sim.run_until(t_sm_fs);
        if sim
            .inject_leaf_fault_model(
                sm_row.sig_id,
                sm_row.leaf_byte_offset,
                &sm_row.leaf_kind,
                sm_row.bit,
                sm_row.model,
            )
            .is_none()
        {
            return false;
        }
        if t_probe_fs > t_sm_fs {
            sim.run_until(t_probe_fs);
        }
        let _ = sim.inject_leaf_fault_model(
            probe.sig_id,
            probe.leaf_byte_offset,
            &probe.leaf_kind,
            probe.bit,
            FaultModel::Seu,
        );
    } else {
        sim.run_until(t_probe_fs);
        let _ = sim.inject_leaf_fault_model(
            probe.sig_id,
            probe.leaf_byte_offset,
            &probe.leaf_kind,
            probe.bit,
            FaultModel::Seu,
        );
        sim.run_until(t_sm_fs);
        if sim
            .inject_leaf_fault_model(
                sm_row.sig_id,
                sm_row.leaf_byte_offset,
                &sm_row.leaf_kind,
                sm_row.bit,
                sm_row.model,
            )
            .is_none()
        {
            return false;
        }
    }
    sim.set_stop_on_output(Some(detect_substr.to_owned()));
    sim.run_until(stop_ns.saturating_mul(1_000_000));
    sim.state
        .output_lines
        .iter()
        .any(|l| l.contains(detect_substr))
}

fn extract_causal_chain(
    design: &ElaboratedDesign,
    db: Option<&SourceDb>,
    sim_plan: Arc<SimPlan>,
    cp: &crate::state::SimState,
    scope: &str,
    plan_spec: &SafetyPlan,
    row: &FaultRow,
) -> (Vec<SliceHop>, bool) {
    let mut golden = Simulator::from_snapshot_with_plan(design, sim_plan.clone(), cp.clone());
    golden.set_quiet(true);
    let mut faulty = Simulator::from_snapshot_with_plan(design, sim_plan, cp.clone());
    faulty.set_quiet(true);

    if faulty
        .inject_leaf_fault_model(
            row.sig_id,
            row.leaf_byte_offset,
            &row.leaf_kind,
            row.bit,
            row.model,
        )
        .is_none()
    {
        return (Vec::new(), false);
    }

    let stop_fs = row
        .detect_time_fs
        .unwrap_or(plan_spec.stop_ns * 1_000_000)
        .min(plan_spec.stop_ns * 1_000_000);
    let scope_low = scope.to_ascii_lowercase();

    // Advance faulty and golden in lockstep to find diverged observer/output signals.
    let mut sink_sig: Option<SigId> = None;
    let first_div = lockstep_until_diverge(&mut golden, &mut faulty, stop_fs);
    if let Some(ref div) = first_div {
        for &s in &div.sigs {
            if is_observer_signal(design, s, &scope_low) {
                sink_sig = Some(s);
                break;
            }
        }
    }

    // Continue both to stop_fs so we observe the output/alarm port divergence if later than first_div.
    if faulty.state.now_fs < stop_fs {
        faulty.run_until(stop_fs);
    }
    if golden.state.now_fs < stop_fs {
        golden.run_until(stop_fs);
    }
    golden.state.sync_dirty_bytes(design);
    faulty.state.sync_dirty_bytes(design);

    if sink_sig.is_none() {
        for (idx, sig) in design.signals.iter().enumerate() {
            let sid = SigId(idx as u32);
            if is_observer_signal(design, sid, &scope_low)
                && golden.state.sig_bytes(design, sid) != faulty.state.sig_bytes(design, sid)
            {
                // Prefer alarm/fault-named outputs first.
                let low = sig.path.to_ascii_lowercase();
                if low.contains("fault") || low.contains("err") || low.contains("alarm") {
                    sink_sig = Some(sid);
                    break;
                }
                if sink_sig.is_none() {
                    sink_sig = Some(sid);
                }
            }
        }
    }

    let target_sig = sink_sig
        .or_else(|| first_div.and_then(|d| d.sigs.first().copied()))
        .unwrap_or(row.sig_id);

    let hops = backward_slice(design, db, &faulty, target_sig, Some(stop_fs), 32).unwrap_or_default();
    let root_path = &design.signal(row.sig_id).path;
    let origin_matched = hops.iter().any(|h| {
        (h.path == row.path || h.path == *root_path)
            && matches!(h.kind, WriteKind::Deposit | WriteKind::Force)
    }) || hops
        .iter()
        .any(|h| h.path == row.path || h.path == *root_path);
    (hops, origin_matched)
}

fn is_observer_signal(design: &ElaboratedDesign, sig: SigId, scope_low: &str) -> bool {
    let info = design.signal(sig);
    if scope_low.is_empty() {
        return info.is_port
            && matches!(
                info.port_mode,
                Some(PortMode::Out | PortMode::Buffer | PortMode::InOut)
            );
    }
    let in_scope = info.path.starts_with(scope_low);
    if !in_scope {
        return true;
    }
    info.is_port
        && matches!(
            info.port_mode,
            Some(PortMode::Out | PortMode::Buffer | PortMode::InOut)
        )
        && design.instance(info.inst).path == scope_low
}

/// Deterministic fault replay selection supporting `all`, `critical-plus-sample`,
/// and `cluster-representatives`.
pub fn select_replays(
    faults: &[CertFaultRecord],
    policy: ReplayPolicy,
    sample_size: usize,
    seed: u64,
) -> Vec<usize> {
    select_replays_with_coi(faults, policy, sample_size, 0, seed).0
}

/// Deterministic fault replay selection with optional COI spot-check sampling (`coi_spot_check`
/// pruned faults added so the independent oracle confirms they remain silent).
pub fn select_replays_with_coi(
    faults: &[CertFaultRecord],
    policy: ReplayPolicy,
    sample_size: usize,
    coi_spot_check: usize,
    seed: u64,
) -> (Vec<usize>, Vec<usize>) {
    let mut selected: BTreeSet<usize> = BTreeSet::new();
    let mut non_critical: Vec<usize> = Vec::new();
    let mut coi_candidates: Vec<usize> = Vec::new();

    for (idx, f) in faults.iter().enumerate() {
        if f.row.class == FaultClass::Skipped {
            continue;
        }
        if f.row.class == FaultClass::PrunedCoi {
            coi_candidates.push(idx);
            continue;
        }
        match policy {
            ReplayPolicy::All => {
                selected.insert(idx);
            }
            ReplayPolicy::CriticalPlusSample | ReplayPolicy::ClusterRepresentatives => {
                if matches!(f.row.class, FaultClass::Undetected | FaultClass::Latent) {
                    selected.insert(idx);
                } else {
                    non_critical.push(idx);
                }
            }
        }
    }

    match policy {
        ReplayPolicy::All => {}
        ReplayPolicy::CriticalPlusSample => {
            // Deterministic Fisher-Yates shuffle via xorshift64 seeded by plan.seed.
            let mut rng = if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed };
            let mut next_u64 = || {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                rng
            };
            for i in (1..non_critical.len()).rev() {
                let j = (next_u64() as usize) % (i + 1);
                non_critical.swap(i, j);
            }
            for &idx in non_critical.iter().take(sample_size) {
                selected.insert(idx);
            }
        }
        ReplayPolicy::ClusterRepresentatives => {
            let mut seen: BTreeSet<(&str, String, FaultClass)> = BTreeSet::new();
            for &idx in &non_critical {
                let f = &faults[idx];
                if seen.insert((f.row.path.as_str(), f.row.model.as_str(), f.row.class)) {
                    selected.insert(idx);
                }
            }
        }
    }

    let mut coi_chosen: Vec<usize> = Vec::new();
    if coi_spot_check > 0 && !coi_candidates.is_empty() {
        let mut rng = seed ^ 0x0C01_5B07_5A5A_A5A5;
        if rng == 0 {
            rng = 0x517C_C1B7_2722_0A95;
        }
        let mut next_u64 = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        for i in (1..coi_candidates.len()).rev() {
            let j = (next_u64() as usize) % (i + 1);
            coi_candidates.swap(i, j);
        }
        for &idx in coi_candidates.iter().take(coi_spot_check) {
            selected.insert(idx);
            coi_chosen.push(idx);
        }
        coi_chosen.sort_unstable();
    }

    (selected.into_iter().collect(), coi_chosen)
}

/// Convert a Forkline hierarchical path (`.tb.u_dut.gen(0).r_reg`) to a Questa Tcl path (`/tb/u_dut/gen(0)/r_reg`).
pub fn to_questa_path(forkline_path: &str) -> String {
    let trimmed = forkline_path.strip_prefix('.').unwrap_or(forkline_path);
    format!("/{}", trimmed.replace('.', "/"))
}

/// Format a Questa Tcl value literal for a `FaultLeafKind` under a `FaultModel`.
fn questa_leaf_value_literal(
    kind: &FaultLeafKind,
    new_bit: char,
    new_literal: Option<&str>,
    model: FaultModel,
) -> String {
    match kind {
        FaultLeafKind::Logic9
        | FaultLeafKind::Logic9Vec { .. }
        | FaultLeafKind::Bit
        | FaultLeafKind::BitVec { .. } => match model {
            FaultModel::StuckAt0 => "0".to_owned(),
            FaultModel::StuckAt1 => "1".to_owned(),
            _ => new_bit.to_string(),
        },
        FaultLeafKind::Boolean => match model {
            FaultModel::StuckAt0 => "false".to_owned(),
            FaultModel::StuckAt1 => "true".to_owned(),
            _ => new_literal
                .map(str::to_owned)
                .unwrap_or_else(|| if new_bit == '1' { "true" } else { "false" }.to_owned()),
        },
        FaultLeafKind::Enum { .. } | FaultLeafKind::Integer { .. } => {
            new_literal.unwrap_or("0").to_owned()
        }
    }
}

/// Emit a standalone Questa/ModelSim Tcl `.do` replay script for one fault.
pub fn emit_questa_do(
    fault: &CertFaultRecord,
    design: &ElaboratedDesign,
    plan: &SafetyPlan,
) -> String {
    let root_path = &design.signal(fault.row.sig_id).path;
    let q_base = format!("{}{}", to_questa_path(root_path), fault.row.leaf_suffix);
    let rem_ns = plan.stop_ns.saturating_sub(fault.row.time_ns);
    let mut s = String::with_capacity(512);
    let _ = writeln!(s, "# Forkline Evidence Pack Replay — Fault {}", fault.fault_id);
    let _ = writeln!(
        s,
        "# Requirement: {} | Safety Mechanism: {} | Role: {} | Expected Class: {}",
        fault.requirement_id.as_deref().unwrap_or("UNMAPPED"),
        fault.safety_mechanism_id.as_deref().unwrap_or("NONE"),
        fault.role.as_str(),
        fault.row.class.iso26262_str()
    );
    let _ = writeln!(
        s,
        "# Target: {} bit_lsb={} (vhdl_index={:?}) @ {} ns [model={}: {}->{}]",
        fault.row.path,
        fault.row.bit,
        fault.row.vhdl_index,
        fault.row.time_ns,
        fault.row.model.as_str(),
        fault.row.old_bit,
        fault.row.new_bit
    );
    let _ = writeln!(s, "onerror {{ quit -code 2 }}");
    let _ = writeln!(s, "run {} ns", fault.row.time_ns);

    let val_lit = questa_leaf_value_literal(
        &fault.row.leaf_kind,
        fault.row.new_bit,
        fault.row.new_literal.as_deref(),
        fault.row.model,
    );
    let target_expr = match fault.row.vhdl_index {
        Some(vi) => format!("{q_base}({vi})"),
        None => q_base.clone(),
    };

    match fault.row.model {
        FaultModel::Seu => {
            let _ = writeln!(s, "force -deposit {{{target_expr}}} {val_lit}");
            let _ = writeln!(s, "run {rem_ns} ns");
        }
        FaultModel::Mbu { width } => {
            let nbits = fault.row.leaf_kind.flippable_bits();
            for off in 0..width {
                let b_idx = vhdl_leaf_bit_index(
                    fault.row.leaf_vec_bounds,
                    nbits,
                    fault.row.bit + off,
                );
                let tgt = match b_idx {
                    Some(vi) => format!("{q_base}({vi})"),
                    None => q_base.clone(),
                };
                // Examine live value via Tcl `examine` and flip 0<->1 identically to Forkline MBU!
                let _ = writeln!(
                    s,
                    "set _cur_{off} [string trim [examine -binary {{{tgt}}}]]"
                );
                let _ = writeln!(
                    s,
                    "if {{$_cur_{off} eq \"1\"}} {{ force -deposit {{{tgt}}} 0 }} else {{ force -deposit {{{tgt}}} 1 }}"
                );
            }
            let _ = writeln!(s, "run {rem_ns} ns");
        }
        FaultModel::Set { duration_ns } => {
            let dur = duration_ns.min(rem_ns);
            let after = rem_ns.saturating_sub(dur);
            let _ = writeln!(s, "force -freeze {{{target_expr}}} {val_lit}");
            let _ = writeln!(s, "run {dur} ns");
            let _ = writeln!(s, "noforce {{{target_expr}}}");
            if after > 0 {
                let _ = writeln!(s, "run {after} ns");
            }
        }
        FaultModel::StuckAt0 | FaultModel::StuckAt1 => {
            let _ = writeln!(s, "force -freeze {{{target_expr}}} {val_lit}");
            let _ = writeln!(s, "run {rem_ns} ns");
        }
    }
    let _ = writeln!(s, "quit -f");
    s
}

/// Emit a standalone 2-fault Questa `.do` replay script demonstrating ISO 26262 MPF-L
/// safety-mechanism blinding (SM fault + secondary functional probe SEU -> alarm suppressed).
pub fn emit_dual_questa_do(
    fault: &CertFaultRecord,
    probe: &DualFaultProbe,
    design: &ElaboratedDesign,
    plan: &SafetyPlan,
) -> String {
    let sm_root = &design.signal(fault.row.sig_id).path;
    let q_sm = format!("{}{}", to_questa_path(sm_root), fault.row.leaf_suffix);
    let val_lit = questa_leaf_value_literal(
        &fault.row.leaf_kind,
        fault.row.new_bit,
        fault.row.new_literal.as_deref(),
        fault.row.model,
    );
    let sm_expr = match fault.row.vhdl_index {
        Some(vi) => format!("{q_sm}({vi})"),
        None => q_sm,
    };

    let probe_root = &design.signal(probe.sig_id).path;
    let q_probe = format!("{}{}", to_questa_path(probe_root), probe.leaf_suffix);
    let probe_expr = match probe.vhdl_index {
        Some(vi) => format!("{q_probe}({vi})"),
        None => q_probe,
    };

    let mut s = String::with_capacity(640);
    let _ = writeln!(
        s,
        "# Forkline Evidence Pack Dual-Fault Latent (MPF-L) Replay — Fault {}",
        fault.fault_id
    );
    let _ = writeln!(
        s,
        "# SM Fault: {} bit={} @ {} ns [{}] | Functional Probe: {} bit={} @ {} ns [seu]",
        fault.row.path,
        fault.row.bit,
        fault.row.time_ns,
        fault.row.model.as_str(),
        probe.path,
        probe.bit,
        probe.time_ns
    );
    let _ = writeln!(
        s,
        "# Expected: safety mechanism `{}` alarm `{}` is BLINDED under this dual-fault combination.",
        fault.safety_mechanism_id.as_deref().unwrap_or("SM"),
        fault.effective_detect_substr
    );
    let _ = writeln!(s, "onerror {{ quit -code 2 }}");

    let emit_sm_inject = |out: &mut String| match fault.row.model {
        FaultModel::Seu | FaultModel::Mbu { .. } => {
            let _ = writeln!(out, "force -deposit {{{sm_expr}}} {val_lit}");
        }
        FaultModel::Set { .. } | FaultModel::StuckAt0 | FaultModel::StuckAt1 => {
            let _ = writeln!(out, "force -freeze {{{sm_expr}}} {val_lit}");
        }
    };
    let emit_probe_inject = |out: &mut String| match &probe.leaf_kind {
        FaultLeafKind::Boolean => {
            let _ = writeln!(
                out,
                "set _probe_cur [string tolower [string trim [examine {{{probe_expr}}}]]]"
            );
            let _ = writeln!(
                out,
                "if {{$_probe_cur eq \"true\"}} {{ force -deposit {{{probe_expr}}} false }} else {{ force -deposit {{{probe_expr}}} true }}"
            );
        }
        FaultLeafKind::Enum { variants } if variants.len() >= 2 => {
            let l0 = &variants[0];
            let l1 = &variants[1];
            let _ = writeln!(
                out,
                "set _probe_cur [string tolower [string trim [examine {{{probe_expr}}}]]]"
            );
            let _ = writeln!(
                out,
                "if {{$_probe_cur eq \"{}\"}} {{ force -deposit {{{probe_expr}}} {l1} }} else {{ force -deposit {{{probe_expr}}} {l0} }}",
                l0.to_ascii_lowercase()
            );
        }
        FaultLeafKind::Integer { lo, hi } => {
            let _ = writeln!(
                out,
                "set _probe_cur [string trim [examine -decimal {{{probe_expr}}}]]"
            );
            let _ = writeln!(
                out,
                "if {{$_probe_cur == {lo}}} {{ force -deposit {{{probe_expr}}} {hi} }} else {{ force -deposit {{{probe_expr}}} {lo} }}"
            );
        }
        _ => {
            let _ = writeln!(
                out,
                "set _probe_cur [string trim [examine -binary {{{probe_expr}}}]]"
            );
            let _ = writeln!(
                out,
                "if {{$_probe_cur eq \"1\"}} {{ force -deposit {{{probe_expr}}} 0 }} else {{ force -deposit {{{probe_expr}}} 1 }}"
            );
        }
    };

    let now = if probe.time_ns >= fault.row.time_ns {
        let _ = writeln!(s, "run {} ns", fault.row.time_ns);
        let mut cur = fault.row.time_ns;
        emit_sm_inject(&mut s);
        if probe.time_ns > cur {
            let _ = writeln!(s, "run {} ns", probe.time_ns - cur);
            cur = probe.time_ns;
        }
        emit_probe_inject(&mut s);
        cur
    } else {
        let _ = writeln!(s, "run {} ns", probe.time_ns);
        let mut cur = probe.time_ns;
        emit_probe_inject(&mut s);
        if fault.row.time_ns > cur {
            let _ = writeln!(s, "run {} ns", fault.row.time_ns - cur);
            cur = fault.row.time_ns;
        }
        emit_sm_inject(&mut s);
        cur
    };
    let rem = plan.stop_ns.saturating_sub(now);
    if rem > 0 {
        let _ = writeln!(s, "run {rem} ns");
    }
    let _ = writeln!(s, "quit -f");
    s
}

fn resolve_driver_clock(design: &ElaboratedDesign, sig_path: &str) -> Option<(SigId, String, bool)> {
    design.drivers_for(sig_path).into_iter().find_map(|d| {
        let cname = d.clk.as_deref()?.to_ascii_lowercase();
        let mut clk_sig = None;
        let mut cur = Some(d.inst);
        while let Some(iid) = cur {
            let inst = design.instance(iid);
            let cand = format!("{}.{cname}", inst.path);
            if let Some(&sid) = design.path_to_sig.get(&cand) {
                clk_sig = Some(sid);
                break;
            }
            cur = inst.parent;
        }
        let clk_sig = clk_sig.or_else(|| design.path_to_sig.get(&cname).copied())?;
        let cinfo = design.signal(clk_sig);
        if matches!(cinfo.layout, ValueLayout::Logic9) {
            let falling = d
                .edge
                .as_deref()
                .is_some_and(|e| e.eq_ignore_ascii_case("falling"));
            Some((clk_sig, cinfo.path.clone(), falling))
        } else {
            None
        }
    })
}

fn populate_seu_release_plans(
    design: &ElaboratedDesign,
    sim_plan: Arc<SimPlan>,
    stop_ns: u64,
    replay_selected_indices: &[usize],
    faults: &mut [CertFaultRecord],
) {
    let mut target_sigs: BTreeSet<SigId> = BTreeSet::new();
    let mut sig_clk_map: BTreeMap<SigId, (SigId, String, bool)> = BTreeMap::new();
    let mut clk_sigs: BTreeSet<SigId> = BTreeSet::new();

    for &idx in replay_selected_indices {
        let f = &faults[idx];
        if f.vhdl2008_tb_file.is_none()
            || !matches!(f.row.model, FaultModel::Seu | FaultModel::Mbu { .. })
        {
            continue;
        }
        target_sigs.insert(f.row.sig_id);
        let root_path = &design.signal(f.row.sig_id).path;
        if !sig_clk_map.contains_key(&f.row.sig_id)
            && let Some(clk_info) = resolve_driver_clock(design, root_path)
        {
            clk_sigs.insert(clk_info.0);
            sig_clk_map.insert(f.row.sig_id, clk_info);
        }
    }
    if target_sigs.is_empty() {
        return;
    }

    let stop_fs = stop_ns.saturating_mul(1_000_000);
    let mut sim = Simulator::with_plan(design, sim_plan);
    sim.set_quiet(true);

    let mut sig_active_fs: BTreeMap<SigId, Vec<u64>> = BTreeMap::new();
    let mut clk_rising_fs: BTreeMap<SigId, Vec<u64>> = BTreeMap::new();
    let mut clk_falling_fs: BTreeMap<SigId, Vec<u64>> = BTreeMap::new();
    let mut prev_clk_val: BTreeMap<SigId, u8> = BTreeMap::new();
    for &csig in &clk_sigs {
        let b = sim.state.sig_bytes(design, csig).first().copied().unwrap_or(0);
        prev_clk_val.insert(csig, b);
    }

    // Record t=0 activity and advance slot-by-slot through `stop_fs`.
    while !sim.state.stopped && sim.state.now_fs < stop_fs {
        let prev_t = sim.state.now_fs;
        let (now_fs, _changed) = sim.step_one_time_slot(stop_fs);
        for &tsig in &target_sigs {
            if sim.state.last_active_fs[tsig.0 as usize] == now_fs {
                let v = sig_active_fs.entry(tsig).or_default();
                if v.last().copied() != Some(now_fs) {
                    v.push(now_fs);
                }
            }
        }
        for &csig in &clk_sigs {
            let cur = sim.state.sig_bytes(design, csig).first().copied().unwrap_or(0);
            let prev = prev_clk_val.get(&csig).copied().unwrap_or(cur);
            if cur != prev {
                // Logic9: Zero=2, One=3, Low=6, High=7
                let was_low = prev == 2 || prev == 6;
                let was_high = prev == 3 || prev == 7;
                let is_low = cur == 2 || cur == 6;
                let is_high = cur == 3 || cur == 7;
                if was_low && is_high {
                    let v = clk_rising_fs.entry(csig).or_default();
                    if v.last().copied() != Some(now_fs) {
                        v.push(now_fs);
                    }
                } else if was_high && is_low {
                    let v = clk_falling_fs.entry(csig).or_default();
                    if v.last().copied() != Some(now_fs) {
                        v.push(now_fs);
                    }
                }
                prev_clk_val.insert(csig, cur);
            }
        }
        if now_fs == prev_t && sim.state.queue.is_empty() {
            break;
        }
    }

    for &idx in replay_selected_indices {
        let f = &mut faults[idx];
        if f.vhdl2008_tb_file.is_none()
            || !matches!(f.row.model, FaultModel::Seu | FaultModel::Mbu { .. })
        {
            continue;
        }
        let t_inj_fs = f.row.time_ns.saturating_mul(1_000_000);
        let first_active_fs = sig_active_fs
            .get(&f.row.sig_id)
            .and_then(|times| times.iter().copied().find(|&t| t > t_inj_fs));

        let plan = match first_active_fs {
            None => SeuReleasePlan::HoldToEnd,
            Some(t_act) => {
                if let Some((csig, cpath, falling)) = sig_clk_map.get(&f.row.sig_id) {
                    let edges = if *falling {
                        clk_falling_fs.get(csig)
                    } else {
                        clk_rising_fs.get(csig)
                    };
                    let n_edges = edges
                        .map(|es| es.iter().filter(|&&t| t > t_inj_fs && t <= t_act).count())
                        .unwrap_or(0);
                    let aligned_to_clk = edges
                        .is_some_and(|es| es.binary_search(&t_act).is_ok());
                    if n_edges > 0 && aligned_to_clk {
                        SeuReleasePlan::ClockEdges {
                            clk_sig_path: cpath.clone(),
                            falling: *falling,
                            n_edges,
                        }
                    } else {
                        SeuReleasePlan::DelayFs(t_act.saturating_sub(t_inj_fs))
                    }
                } else {
                    SeuReleasePlan::DelayFs(t_act.saturating_sub(t_inj_fs))
                }
            }
        };
        f.seu_release_plan = Some(plan);
    }
}

/// Emit a standalone IEEE 1076-2008 external-name VHDL replay wrapper entity for Questa / NVC.
pub fn emit_vhdl2008_replay_tb(
    fault: &CertFaultRecord,
    design: &ElaboratedDesign,
    plan: &SafetyPlan,
) -> Result<String, String> {
    emit_vhdl2008_replay_tb_with_generics(fault, design, plan, &[])
}

fn collect_vhdl_pkg_imports(node: &VhdlTypeNode, out: &mut Vec<(String, String)>) {
    let mut push_pkg = |lib: &str, pkg: &str| {
        if !out
            .iter()
            .any(|(l, p)| l.eq_ignore_ascii_case(lib) && p.eq_ignore_ascii_case(pkg))
        {
            out.push((lib.to_owned(), pkg.to_owned()));
        }
    };
    match node {
        VhdlTypeNode::Enum {
            pkg_origin: Some((lib, pkg, _)),
            ..
        } => push_pkg(lib, pkg),
        VhdlTypeNode::Array {
            pkg_origin, elem, ..
        } => {
            if let Some((lib, pkg, _)) = pkg_origin {
                push_pkg(lib, pkg);
            }
            collect_vhdl_pkg_imports(elem, out);
        }
        VhdlTypeNode::Record {
            pkg_origin, fields, ..
        } => {
            if let Some((lib, pkg, _)) = pkg_origin {
                push_pkg(lib, pkg);
            }
            for (_, _, fty) in fields {
                collect_vhdl_pkg_imports(fty, out);
            }
        }
        _ => {}
    }
}

fn format_vhdl_generic_literal(raw: &str) -> String {
    let t = raw.trim();
    if t.is_empty() {
        return "\"\"".to_owned();
    }
    if (t.starts_with('"') && t.ends_with('"') && t.len() >= 2)
        || (t.starts_with('\'') && t.ends_with('\'') && t.len() >= 2)
    {
        return t.to_owned();
    }
    if t.eq_ignore_ascii_case("true")
        || t.eq_ignore_ascii_case("false")
        || t.parse::<i64>().is_ok()
        || t.parse::<f64>().is_ok()
    {
        return t.to_owned();
    }
    // VHDL time literal: `<number> <unit>` (fs, ps, ns, us, ms, sec, min, hr)
    let mut parts = t.split_whitespace();
    if let (Some(num), Some(unit), None) = (parts.next(), parts.next(), parts.next())
        && (num.parse::<i64>().is_ok() || num.parse::<f64>().is_ok())
        && matches!(
            unit.to_ascii_lowercase().as_str(),
            "fs" | "ps" | "ns" | "us" | "ms" | "sec" | "min" | "hr"
        )
    {
        return t.to_owned();
    }
    // Bare string / bit-vector literal -> quote for VHDL generic map.
    format!("\"{}\"", t.replace('"', "\"\""))
}

/// Emit a standalone IEEE 1076-2008 external-name VHDL replay wrapper entity with optional top generics.
pub fn emit_vhdl2008_replay_tb_with_generics(
    fault: &CertFaultRecord,
    design: &ElaboratedDesign,
    plan: &SafetyPlan,
    top_generics: &[(String, String)],
) -> Result<String, String> {
    let (pkg_import, type_expr) = vhdl_root_external_type(design, fault.row.sig_id)
        .ok_or_else(|| "unsupported_private_type_use_questa_do".to_owned())?;
    let root_path = &design.signal(fault.row.sig_id).path;
    let top_prefix = format!(".{}", design.top_name);
    let rel_suffix = root_path.strip_prefix(&top_prefix).unwrap_or(root_path);
    let ent_name = format!("fl_replay_{}", fault.fault_id.to_ascii_lowercase());
    let ext_path = format!(".{ent_name}.u_tb{rel_suffix}");

    let base_lhs = format!("a_sig{}", fault.row.leaf_suffix);
    let target_lhs = match fault.row.vhdl_index {
        Some(vi) => format!("{base_lhs}({vi})"),
        None => base_lhs.clone(),
    };
    let vhdl_lit = match &fault.row.leaf_kind {
        FaultLeafKind::Logic9
        | FaultLeafKind::Logic9Vec { .. }
        | FaultLeafKind::Bit
        | FaultLeafKind::BitVec { .. } => format!("'{}'", fault.row.new_bit),
        FaultLeafKind::Boolean => fault.row.new_literal.clone().unwrap_or_else(|| {
            if fault.row.new_bit == '1' {
                "true"
            } else {
                "false"
            }
            .to_owned()
        }),
        FaultLeafKind::Enum { .. } | FaultLeafKind::Integer { .. } => fault
            .row
            .new_literal
            .clone()
            .unwrap_or_else(|| "0".to_owned()),
    };

    // Collect every referenced `(library, package)` from the root signal and any nested leaf enums.
    let mut pkg_imports: Vec<(String, String)> = Vec::new();
    if let Some((lib, pkg)) = pkg_import {
        pkg_imports.push((lib, pkg));
    }
    collect_vhdl_pkg_imports(design.signal_type_node(fault.row.sig_id), &mut pkg_imports);

    // Resolve release plan for SEU / MBU: prefer exact golden active-write plan,
    // falling back to 1 matching clock edge from driver metadata if unset.
    let eff_plan: Option<SeuReleasePlan> =
        if matches!(fault.row.model, FaultModel::Seu | FaultModel::Mbu { .. }) {
            fault.seu_release_plan.clone().or_else(|| {
                resolve_driver_clock(design, root_path).map(|(_, cpath, falling)| {
                    SeuReleasePlan::ClockEdges {
                        clk_sig_path: cpath,
                        falling,
                        n_edges: 1,
                    }
                })
            })
        } else {
            None
        };

    let clk_ext_path: Option<String> = match &eff_plan {
        Some(SeuReleasePlan::ClockEdges { clk_sig_path, .. }) => {
            let csuf = clk_sig_path.strip_prefix(&top_prefix).unwrap_or(clk_sig_path);
            Some(format!(".{ent_name}.u_tb{csuf}"))
        }
        _ => None,
    };

    let mut s = String::with_capacity(768);
    let _ = writeln!(
        s,
        "-- Forkline Evidence Pack Replay (IEEE 1076-2008) — Fault {}",
        fault.fault_id
    );
    let _ = writeln!(
        s,
        "-- Requirement: {} | Safety Mechanism: {} | Role: {} | Expected Class: {}",
        fault.requirement_id.as_deref().unwrap_or("UNMAPPED"),
        fault.safety_mechanism_id.as_deref().unwrap_or("NONE"),
        fault.role.as_str(),
        fault.row.class.iso26262_str()
    );
    let _ = writeln!(s, "library ieee;");
    let _ = writeln!(s, "use ieee.std_logic_1164.all;");
    let _ = writeln!(s, "use ieee.numeric_std.all;");
    let mut emitted_libs: BTreeSet<String> = BTreeSet::new();
    for (lib, pkg) in &pkg_imports {
        let lib_low = lib.to_ascii_lowercase();
        if !matches!(lib_low.as_str(), "work" | "ieee" | "std") && emitted_libs.insert(lib_low) {
            let _ = writeln!(s, "library {lib};");
        }
        let _ = writeln!(s, "use {lib}.{pkg}.all;");
    }
    let _ = writeln!(s);
    let _ = writeln!(s, "entity {ent_name} is");
    let _ = writeln!(s, "end entity {ent_name};\n");
    let _ = writeln!(s, "architecture replay of {ent_name} is");
    let _ = writeln!(s, "begin");
    if top_generics.is_empty() {
        let _ = writeln!(s, "  u_tb : entity work.{};\n", plan.top);
    } else {
        let _ = writeln!(s, "  u_tb : entity work.{}", plan.top);
        let _ = writeln!(s, "    generic map (");
        for (idx, (gname, gval)) in top_generics.iter().enumerate() {
            let comma = if idx + 1 < top_generics.len() { "," } else { "" };
            let lit = format_vhdl_generic_literal(gval);
            let _ = writeln!(s, "      {gname} => {lit}{comma}");
        }
        let _ = writeln!(s, "    );\n");
    }
    let _ = writeln!(s, "  p_inject : process");
    let _ = writeln!(
        s,
        "    alias a_sig is << signal {ext_path} : {type_expr} >>;"
    );
    if let Some(ref cpath) = clk_ext_path {
        let _ = writeln!(s, "    alias a_clk is << signal {cpath} : std_logic >>;");
    }
    let _ = writeln!(s, "  begin");
    let _ = writeln!(s, "    wait for {} ns;", fault.row.time_ns);

    let emit_seu_release_wait = |out: &mut String, plan_opt: &Option<SeuReleasePlan>| -> bool {
        match plan_opt {
            Some(SeuReleasePlan::HoldToEnd) => false,
            Some(SeuReleasePlan::ClockEdges {
                falling, n_edges, ..
            }) => {
                let edge_fn = if *falling {
                    "falling_edge"
                } else {
                    "rising_edge"
                };
                if *n_edges <= 1 {
                    let _ = writeln!(out, "    wait until {edge_fn}(a_clk);");
                } else {
                    let _ = writeln!(out, "    for fl_e in 1 to {n_edges} loop");
                    let _ = writeln!(out, "      wait until {edge_fn}(a_clk);");
                    let _ = writeln!(out, "    end loop;");
                }
                true
            }
            Some(SeuReleasePlan::DelayFs(dfs)) => {
                if *dfs > 0 {
                    if dfs % 1_000_000 == 0 {
                        let _ = writeln!(out, "    wait for {} ns;", dfs / 1_000_000);
                    } else if dfs % 1_000 == 0 {
                        let _ = writeln!(out, "    wait for {} ps;", dfs / 1_000);
                    } else {
                        let _ = writeln!(out, "    wait for {dfs} fs;");
                    }
                }
                true
            }
            None => {
                let _ = writeln!(out, "    wait for 1 ns;");
                true
            }
        }
    };

    match fault.row.model {
        FaultModel::Seu => {
            let _ = writeln!(s, "    {target_lhs} <= force {vhdl_lit};");
            if emit_seu_release_wait(&mut s, &eff_plan) {
                let _ = writeln!(s, "    {target_lhs} <= release;");
            }
        }
        FaultModel::Mbu { width } => {
            let nbits = fault.row.leaf_kind.flippable_bits();
            for off in 0..width {
                let lhs = match vhdl_leaf_bit_index(
                    fault.row.leaf_vec_bounds,
                    nbits,
                    fault.row.bit + off,
                ) {
                    Some(vi) => format!("{base_lhs}({vi})"),
                    None => base_lhs.clone(),
                };
                let _ = writeln!(s, "    if {lhs} = '1' then");
                let _ = writeln!(s, "      {lhs} <= force '0';");
                let _ = writeln!(s, "    else");
                let _ = writeln!(s, "      {lhs} <= force '1';");
                let _ = writeln!(s, "    end if;");
            }
            if emit_seu_release_wait(&mut s, &eff_plan) {
                for off in 0..width {
                    let lhs = match vhdl_leaf_bit_index(
                        fault.row.leaf_vec_bounds,
                        nbits,
                        fault.row.bit + off,
                    ) {
                        Some(vi) => format!("{base_lhs}({vi})"),
                        None => base_lhs.clone(),
                    };
                    let _ = writeln!(s, "    {lhs} <= release;");
                }
            }
        }
        FaultModel::Set { duration_ns } => {
            let _ = writeln!(s, "    {target_lhs} <= force {vhdl_lit};");
            let _ = writeln!(s, "    wait for {duration_ns} ns;");
            let _ = writeln!(s, "    {target_lhs} <= release;");
        }
        FaultModel::StuckAt0 => {
            let lit = match &fault.row.leaf_kind {
                FaultLeafKind::Logic9
                | FaultLeafKind::Logic9Vec { .. }
                | FaultLeafKind::Bit
                | FaultLeafKind::BitVec { .. } => "'0'",
                FaultLeafKind::Boolean => "false",
                FaultLeafKind::Enum { .. } | FaultLeafKind::Integer { .. } => vhdl_lit.as_str(),
            };
            let _ = writeln!(s, "    {target_lhs} <= force {lit};");
        }
        FaultModel::StuckAt1 => {
            let lit = match &fault.row.leaf_kind {
                FaultLeafKind::Logic9
                | FaultLeafKind::Logic9Vec { .. }
                | FaultLeafKind::Bit
                | FaultLeafKind::BitVec { .. } => "'1'",
                FaultLeafKind::Boolean => "true",
                FaultLeafKind::Enum { .. } | FaultLeafKind::Integer { .. } => vhdl_lit.as_str(),
            };
            let _ = writeln!(s, "    {target_lhs} <= force {lit};");
        }
    }
    let _ = writeln!(s, "    wait;");
    let _ = writeln!(s, "  end process;");
    let _ = writeln!(s, "end architecture replay;");
    Ok(s)
}

/// Write the complete tamper-evident `evidence_pack/` directory and return the parsed `manifest.json`.
pub fn write_evidence_bundle(
    out_dir: &Path,
    bundle: &CertEvidenceBundle,
    design: &ElaboratedDesign,
    db: Option<&SourceDb>,
    git_sha: &str,
    oracle_verdicts_summary: Option<Json>,
) -> Result<Json, String> {
    write_evidence_bundle_with_opts(
        out_dir,
        bundle,
        design,
        db,
        git_sha,
        oracle_verdicts_summary,
        &BundleOptions::default(),
    )
}

/// Write the complete tamper-evident `evidence_pack/` directory with explicit topological
/// compile units and top-level generics, writing `manifest.json` and `manifest.sha256`.
pub fn write_evidence_bundle_with_opts(
    out_dir: &Path,
    bundle: &CertEvidenceBundle,
    design: &ElaboratedDesign,
    db: Option<&SourceDb>,
    git_sha: &str,
    oracle_verdicts_summary: Option<Json>,
    opts: &BundleOptions,
) -> Result<Json, String> {
    let replays_dir = out_dir.join("replays");
    std::fs::create_dir_all(&replays_dir)
        .map_err(|e| format!("failed to create `{}`: {e}", replays_dir.display()))?;

    let mut bundle_files: Vec<(String, PathBuf)> = Vec::new();
    let mut write_tracked = |rel: &str, content: &str| -> Result<(), String> {
        let p = out_dir.join(rel);
        std::fs::write(&p, content).map_err(|e| format!("failed to write `{}`: {e}", p.display()))?;
        bundle_files.push((rel.replace('\\', "/"), p));
        Ok(())
    };

    // 1. Verbatim + normalized safety plan
    write_tracked("safety_plan.toml", &bundle.raw_plan_toml)?;
    write_tracked("safety_plan.json", &bundle.plan.to_json().to_string_pretty())?;

    // 2. Per-fault replay scripts + directly executable single-session master Questa runner
    let mut replay_entries: Vec<Json> = Vec::new();
    let mut questa_batch = String::with_capacity(bundle.replay_selected_indices.len() * 256 + 512);
    let _ = writeln!(
        questa_batch,
        "# Standalone Executable Questa Replay Batch — {}",
        bundle.plan.project
    );
    let _ = writeln!(
        questa_batch,
        "# Zero Forkline dependency: compile RTL/TB into work, then execute:"
    );
    let _ = writeln!(
        questa_batch,
        "#   vsim -batch -quiet -voptargs=+acc -do replays/run_all_questa.do work.{}",
        bundle.plan.top
    );
    let _ = writeln!(questa_batch, "onerror {{ resume }}");
    let _ = writeln!(questa_batch, "puts \"===FL_FAULT_BEGIN GOLDEN===\"");
    let _ = writeln!(questa_batch, "run {} ns", bundle.plan.stop_ns);
    let _ = writeln!(questa_batch, "puts \"===FL_FAULT_END GOLDEN===\"");

    for &idx in &bundle.replay_selected_indices {
        let f = &bundle.faults[idx];
        let mut q_rel_json = Json::Null;
        if let Some(ref qrel) = f.questa_do_file {
            let qcode = emit_questa_do(f, design, &bundle.plan);
            write_tracked(qrel, &qcode)?;
            q_rel_json = Json::from(qrel.as_str());
            let _ = writeln!(questa_batch, "restart -f");
            let _ = writeln!(questa_batch, "puts \"===FL_FAULT_BEGIN {}===\"", f.fault_id);
            for line in qcode.lines() {
                let trimmed = line.trim();
                if trimmed.is_empty()
                    || trimmed.starts_with('#')
                    || trimmed.starts_with("onerror")
                    || trimmed.starts_with("quit")
                {
                    continue;
                }
                let _ = writeln!(questa_batch, "{line}");
            }
            let _ = writeln!(questa_batch, "puts \"===FL_FAULT_END {}===\"", f.fault_id);
        }
        let mut dual_q_json = Json::Null;
        if let (Some(drel), Some(probe)) = (&f.dual_questa_do_file, &f.dual_probe) {
            let dqcode = emit_dual_questa_do(f, probe, design, &bundle.plan);
            write_tracked(drel, &dqcode)?;
            dual_q_json = Json::from(drel.as_str());
        }
        let mut v_rel_json = Json::Null;
        if let Some(ref vrel) = f.vhdl2008_tb_file
            && let Ok(vcode) =
                emit_vhdl2008_replay_tb_with_generics(f, design, &bundle.plan, &opts.top_generics)
        {
            write_tracked(vrel, &vcode)?;
            v_rel_json = Json::from(vrel.as_str());
        }
        replay_entries.push(Json::obj(vec![
            ("fault_id", Json::from(f.fault_id.as_str())),
            ("path", Json::from(f.row.path.as_str())),
            ("bit", Json::from(f.row.bit)),
            (
                "vhdl_index",
                f.row.vhdl_index.map(Json::from).unwrap_or(Json::Null),
            ),
            ("time_ns", Json::UInt(f.row.time_ns)),
            ("model", Json::from(f.row.model.as_str())),
            ("expected_class", Json::from(f.row.class.iso26262_str())),
            ("role", Json::from(f.role.as_str())),
            ("is_coi_spot_check", Json::from(f.is_coi_spot_check)),
            (
                "effective_detect_substr",
                Json::from(f.effective_detect_substr.as_str()),
            ),
            (
                "effective_out_substr",
                Json::from(f.effective_out_substr.as_str()),
            ),
            (
                "requirement_id",
                f.requirement_id
                    .as_deref()
                    .map(Json::from)
                    .unwrap_or(Json::Null),
            ),
            ("questa_do", q_rel_json),
            ("dual_questa_do", dual_q_json),
            ("vhdl2008_tb", v_rel_json),
            (
                "vhdl2008_skip_reason",
                f.vhdl2008_skip_reason
                    .as_deref()
                    .map(Json::from)
                    .unwrap_or(Json::Null),
            ),
        ]));
    }
    let _ = writeln!(questa_batch, "quit -f");
    write_tracked("replays/run_all_questa.do", &questa_batch)?;

    // Also emit dual-fault replay scripts for any confirmed latent faults not in replay_selected_indices.
    for f in &bundle.faults {
        if !f.replay_selected
            && let (Some(drel), Some(probe)) = (&f.dual_questa_do_file, &f.dual_probe)
        {
            let dqcode = emit_dual_questa_do(f, probe, design, &bundle.plan);
            write_tracked(drel, &dqcode)?;
        }
    }

    let n_sel = replay_entries.len() as u64;
    let cp95_target = clopper_pearson_lower(n_sel, n_sel, 0.95) * 100.0;
    let cp99_target = clopper_pearson_lower(n_sel, n_sel, 0.99) * 100.0;
    write_tracked(
        "replays/replay_index.json",
        &Json::obj(vec![
            ("policy", Json::from(bundle.plan.replay_policy.as_str())),
            ("seed", Json::UInt(bundle.plan.seed)),
            ("sample_size", Json::from(bundle.plan.replay_sample_size)),
            ("coi_spot_checks", Json::from(bundle.coi_spot_check_count)),
            ("selected_count", Json::from(replay_entries.len())),
            ("total_faults", Json::from(bundle.faults.len())),
            (
                "confidence_bounds_at_zero_mismatches",
                Json::obj(vec![
                    ("confidence_95_lower_pct", Json::Float(cp95_target)),
                    ("confidence_99_lower_pct", Json::Float(cp99_target)),
                ]),
            ),
            ("entries", Json::Array(replay_entries)),
        ])
        .to_string_pretty(),
    )?;

    // Optional Golden TB structural coverage attachment (`--cov`).
    if let Some(ref cov_json) = bundle.golden_coverage_json {
        write_tracked("golden_coverage.json", cov_json)?;
    }

    // 3. faults.json
    let faults_json = build_faults_json(bundle);
    write_tracked("faults.json", &faults_json.to_string_pretty())?;

    // 4. traceability.json
    let trace_json = build_traceability_json(bundle);
    write_tracked("traceability.json", &trace_json.to_string_pretty())?;

    // 5. fmeda.csv
    let fmeda_csv = build_fmeda_csv(bundle);
    write_tracked("fmeda.csv", &fmeda_csv)?;

    // 6. checklist.json (ISO 26262-5/8 + DO-254 DAL A-D artifact mapping)
    let checklist_json = build_checklist_json(bundle, oracle_verdicts_summary.is_some());
    write_tracked("checklist.json", &checklist_json.to_string_pretty())?;

    // 7. dossier.html
    let dossier_html = build_dossier_html(bundle, db, git_sha, oracle_verdicts_summary.as_ref());
    write_tracked("dossier.html", &dossier_html)?;

    // 8. Compute FIPS 180-4 SHA-256 digests for all source files and all bundle files.
    let (binary_path, binary_sha256) = match std::env::current_exe() {
        Ok(exe) => (
            exe.display().to_string(),
            sha256_file(&exe).unwrap_or_else(|_| "unavailable".to_owned()),
        ),
        Err(_) => ("unknown".to_owned(), "unavailable".to_owned()),
    };

    let mut source_entries: Vec<(String, String)> = Vec::new();
    if let Some(sdb) = db {
        for f in sdb.files() {
            source_entries.push((
                f.path.display().to_string(),
                sha256_file(&f.path).unwrap_or_else(|_| sha256_hex(f.text.as_bytes())),
            ));
        }
        source_entries.sort();
    }

    let compile_units_json: Vec<Json> = if !opts.compile_units.is_empty() {
        opts.compile_units
            .iter()
            .map(|u| {
                Json::obj(vec![
                    ("library", Json::from(u.library.as_str())),
                    ("path", Json::from(u.path.as_str())),
                    ("sha256", Json::from(u.sha256.as_str())),
                ])
            })
            .collect()
    } else {
        source_entries
            .iter()
            .map(|(p, h)| {
                Json::obj(vec![
                    ("library", Json::from("work")),
                    ("path", Json::from(p.as_str())),
                    ("sha256", Json::from(h.as_str())),
                ])
            })
            .collect()
    };

    let top_generics_json: Vec<Json> = opts
        .top_generics
        .iter()
        .map(|(k, v)| Json::obj(vec![("name", Json::from(k.as_str())), ("value", Json::from(v.as_str()))]))
        .collect();

    let data_files_json: Vec<Json> = opts
        .data_files
        .iter()
        .map(|(rel, abs, sha)| {
            Json::obj(vec![
                ("rel", Json::from(rel.as_str())),
                ("path", Json::from(abs.as_str())),
                ("sha256", Json::from(sha.as_str())),
            ])
        })
        .collect();

    bundle_files.sort_by(|a, b| a.0.cmp(&b.0));
    let mut hashed_bundle_files: Vec<Json> = Vec::with_capacity(bundle_files.len());
    for (rel, abs) in &bundle_files {
        let h = sha256_file(abs)
            .map_err(|e| format!("failed to hash `{}`: {e}", abs.display()))?;
        hashed_bundle_files.push(Json::obj(vec![
            ("path", Json::from(rel.as_str())),
            ("sha256", Json::from(h)),
        ]));
    }

    let oracle_block = oracle_verdicts_summary.unwrap_or_else(|| {
        Json::obj(vec![
            ("status", Json::from("pending_oracle_replay")),
            ("replayed", Json::UInt(0)),
            ("matched", Json::UInt(0)),
            ("mismatched", Json::UInt(0)),
        ])
    });

    let m = &bundle.metrics;
    let sg_metrics_json: Vec<Json> = bundle
        .safety_goal_metrics
        .iter()
        .map(safety_goal_metrics_to_json)
        .collect();
    let cov_summary_json = match bundle.golden_coverage {
        Some(cs) => coverage_summary_to_json(cs),
        None => Json::Null,
    };
    let manifest = Json::obj(vec![
        ("bundle_schema_version", Json::UInt(1)),
        (
            "project",
            Json::from(if bundle.plan.project.is_empty() {
                bundle.top_entity.as_str()
            } else {
                bundle.plan.project.as_str()
            }),
        ),
        ("top_entity", Json::from(bundle.top_entity.as_str())),
        ("top_generics", Json::Array(top_generics_json)),
        (
            "tool",
            Json::obj(vec![
                ("name", Json::from("forkline")),
                ("version", Json::from(env!("CARGO_PKG_VERSION"))),
                ("git_sha", Json::from(git_sha)),
                ("binary_path", Json::from(binary_path)),
                ("binary_sha256", Json::from(binary_sha256)),
                ("zero_external_crates", Json::from(true)),
                ("host_os", Json::from(std::env::consts::OS)),
                ("host_arch", Json::from(std::env::consts::ARCH)),
            ]),
        ),
        (
            "standards",
            Json::obj(vec![
                ("mode", Json::from(bundle.plan.standard.as_str())),
                ("iso26262_asil", Json::from(bundle.plan.asil.as_str())),
                ("do254_dal", Json::from(bundle.plan.dal.as_str())),
                (
                    "tcl_argument",
                    Json::from("TCL1 via TD1 independent accepted-simulator replay verification"),
                ),
                (
                    "disclaimer",
                    Json::from("Assessor-verifiable verification evidence; independent tool replay required for certification credit."),
                ),
            ]),
        ),
        (
            "metrics",
            Json::obj(vec![
                ("total_faults", Json::from(m.total_faults)),
                ("detected", Json::from(m.detected)),
                ("residual", Json::from(m.residual)),
                ("latent", Json::from(m.latent)),
                ("masked", Json::from(m.masked)),
                ("pruned_coi", Json::from(m.pruned_coi)),
                ("skipped", Json::from(m.skipped)),
                ("waived_residual", Json::from(m.waived_residual)),
                ("waived_latent", Json::from(m.waived_latent)),
                ("coi_spot_checks", Json::from(bundle.coi_spot_check_count)),
                ("fit_total", Json::Float(m.fit_total)),
                ("fit_detected", Json::Float(m.fit_detected)),
                ("fit_residual", Json::Float(m.fit_residual)),
                ("fit_latent", Json::Float(m.fit_latent)),
                ("fit_safe", Json::Float(m.fit_safe)),
                ("spfm_pct", Json::Float(m.spfm_pct)),
                ("spfm_total_fit_pct", Json::Float(m.spfm_total_fit_pct)),
                ("spfm_waived_pct", Json::Float(m.spfm_waived_pct)),
                ("spfm_target_pct", Json::Float(bundle.plan.spfm_target_pct)),
                ("lfm_pct", Json::Float(m.lfm_pct)),
                ("lfm_waived_pct", Json::Float(m.lfm_waived_pct)),
                ("lfm_target_pct", Json::Float(bundle.plan.lfm_target_pct)),
                ("meets_targets", Json::from(m.meets_targets)),
                ("meets_targets_waived", Json::from(m.meets_targets_waived)),
                ("unmapped_signal_count", Json::from(bundle.unmapped_signals.len())),
                ("golden_ms", Json::Float(m.golden_ms)),
                ("campaign_ms", Json::Float(m.campaign_ms)),
            ]),
        ),
        ("safety_goal_metrics", Json::Array(sg_metrics_json)),
        ("golden_coverage", cov_summary_json),
        ("oracle_verification", oracle_block),
        (
            "source_files",
            Json::Array(
                source_entries
                    .into_iter()
                    .map(|(p, h)| Json::obj(vec![("path", Json::from(p)), ("sha256", Json::from(h))]))
                    .collect(),
            ),
        ),
        ("compile_units", Json::Array(compile_units_json)),
        ("data_files", Json::Array(data_files_json)),
        ("bundle_files", Json::Array(hashed_bundle_files)),
    ]);

    write_manifest_and_digest(out_dir, &manifest)?;
    Ok(manifest)
}

fn write_manifest_and_digest(out_dir: &Path, manifest: &Json) -> Result<(), String> {
    let manifest_path = out_dir.join("manifest.json");
    let text = manifest.to_string_pretty();
    std::fs::write(&manifest_path, &text)
        .map_err(|e| format!("failed to write `{}`: {e}", manifest_path.display()))?;
    let digest = sha256_hex(text.as_bytes());
    let sha_path = out_dir.join("manifest.sha256");
    std::fs::write(&sha_path, format!("{digest}  manifest.json\n"))
        .map_err(|e| format!("failed to write `{}`: {e}", sha_path.display()))?;
    Ok(())
}

/// Regenerate `checklist.json`, `dossier.html`, `manifest.json`, and `manifest.sha256`
/// after `forkline cert verify` so every human- and machine-readable artifact reflects the
/// verified external oracle verdict with updated SHA-256 chain of custody.
pub fn refresh_bundle_reports_after_verify(
    bundle_dir: &Path,
    oracle_summary: &Json,
) -> Result<(), String> {
    let manifest_path = bundle_dir.join("manifest.json");
    let raw_manifest = std::fs::read_to_string(&manifest_path)
        .map_err(|e| format!("failed to read `{}`: {e}", manifest_path.display()))?;
    let mut manifest = Json::parse(&raw_manifest)
        .map_err(|e| format!("invalid manifest.json: {e}"))?;

    let status = oracle_summary
        .get("status")
        .and_then(Json::as_str)
        .unwrap_or("unknown");
    let oracle_name = oracle_summary
        .get("oracle")
        .and_then(Json::as_str)
        .unwrap_or("-");
    let replayed = oracle_summary
        .get("replayed")
        .and_then(Json::as_u64)
        .unwrap_or(0);
    let matched = oracle_summary
        .get("matched")
        .and_then(Json::as_u64)
        .unwrap_or(0);
    let mismatched = oracle_summary
        .get("mismatched")
        .and_then(Json::as_u64)
        .unwrap_or(0);

    let mut updated_hashes: BTreeMap<String, String> = BTreeMap::new();

    // 1. Refresh checklist.json (flip ISO 26262-8 TCL1/TD1 objective status + evidence).
    let checklist_path = bundle_dir.join("checklist.json");
    if checklist_path.is_file() {
        let raw_cl = std::fs::read_to_string(&checklist_path)
            .map_err(|e| format!("failed to read checklist.json: {e}"))?;
        let mut cl = Json::parse(&raw_cl)
            .map_err(|e| format!("invalid checklist.json: {e}"))?;
        if let Json::Object(ref mut top_pairs) = cl {
            for (k, v) in top_pairs.iter_mut() {
                if k == "objectives"
                    && let Json::Array(ref mut items) = *v
                {
                    for item in items.iter_mut() {
                        let is_tcl = item
                            .get("standard")
                            .and_then(Json::as_str)
                            .is_some_and(|s| s.contains("TCL1") || s.contains("26262-8 Clause 11"));
                        if is_tcl && let Json::Object(ref mut fields) = *item {
                            for (fk, fv) in fields.iter_mut() {
                                if fk == "status" {
                                    *fv = Json::from(status);
                                } else if fk == "evidence" {
                                    *fv = Json::from(format!(
                                        "{replayed} replayed, {matched} matched, {mismatched} mismatched on {oracle_name}"
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
        let cl_text = cl.to_string_pretty();
        std::fs::write(&checklist_path, &cl_text)
            .map_err(|e| format!("failed to write checklist.json: {e}"))?;
        updated_hashes.insert("checklist.json".to_owned(), sha256_hex(cl_text.as_bytes()));
    }

    // 2. Refresh dossier.html (inject verified oracle banner between sentinel markers).
    let dossier_path = bundle_dir.join("dossier.html");
    if dossier_path.is_file() {
        let html = std::fs::read_to_string(&dossier_path)
            .map_err(|e| format!("failed to read dossier.html: {e}"))?;
        let banner = render_dossier_oracle_banner(Some(oracle_summary));
        let new_html = if let (Some(s_idx), Some(e_idx)) = (
            html.find(ORACLE_BANNER_START),
            html.find(ORACLE_BANNER_END),
        ) && e_idx >= s_idx
        {
            let after_end = e_idx + ORACLE_BANNER_END.len();
            format!("{}{banner}{}", &html[..s_idx], &html[after_end..])
        } else if let Some(idx) = html.find("<h2>Bidirectional Requirements Traceability</h2>") {
            format!("{}{banner}\n{}", &html[..idx], &html[idx..])
        } else {
            html
        };
        std::fs::write(&dossier_path, &new_html)
            .map_err(|e| format!("failed to write dossier.html: {e}"))?;
        updated_hashes.insert("dossier.html".to_owned(), sha256_hex(new_html.as_bytes()));
    }

    // 3. Patch manifest.json (`oracle_verification` + updated digests in `bundle_files`) & rewrite manifest.sha256.
    if let Json::Object(ref mut pairs) = manifest {
        let mut replaced_oracle = false;
        for (k, v) in pairs.iter_mut() {
            if k == "oracle_verification" {
                *v = oracle_summary.clone();
                replaced_oracle = true;
            } else if k == "bundle_files"
                && let Json::Array(ref mut entries) = *v
            {
                for entry in entries.iter_mut() {
                    let rel = entry
                        .get("path")
                        .and_then(Json::as_str)
                        .map(str::to_owned);
                    if let Some(rel) = rel
                        && let Some(new_sha) = updated_hashes.get(&rel)
                        && let Json::Object(ref mut efields) = *entry
                    {
                        for (ek, ev) in efields.iter_mut() {
                            if ek == "sha256" {
                                *ev = Json::from(new_sha.as_str());
                            }
                        }
                    }
                }
            }
        }
        if !replaced_oracle {
            pairs.push(("oracle_verification".to_owned(), oracle_summary.clone()));
        }
    }

    write_manifest_and_digest(bundle_dir, &manifest)
}

#[derive(Clone, Debug)]
pub struct BundleIntegrityReport {
    pub ok: bool,
    pub files_checked: usize,
    pub manifest_tampered: bool,
    pub tampered_files: Vec<String>,
    pub missing_files: Vec<String>,
    pub extra_files: Vec<String>,
    pub consistency_errors: Vec<String>,
    pub tampered_sources: Vec<String>,
    pub oracle_status: String,
    pub oracle_mismatched: u64,
}

/// Offline cryptographic chain-of-custody verification for an evidence pack directory.
pub fn verify_bundle_integrity(bundle_dir: &Path) -> Result<BundleIntegrityReport, String> {
    verify_bundle_integrity_with_opts(bundle_dir, false)
}

/// Offline cryptographic chain-of-custody verification with optional RTL source re-hashing
/// (`check_sources`), detached `manifest.sha256` verification, tamper-by-addition detection,
/// and cross-file semantic consistency checks against `faults.json` and `oracle_verdicts.json`.
pub fn verify_bundle_integrity_with_opts(
    bundle_dir: &Path,
    check_sources: bool,
) -> Result<BundleIntegrityReport, String> {
    let manifest_path = bundle_dir.join("manifest.json");
    let raw = std::fs::read_to_string(&manifest_path)
        .map_err(|e| format!("failed to read `{}`: {e}", manifest_path.display()))?;
    let manifest = Json::parse(&raw)
        .map_err(|e| format!("invalid manifest.json in `{}`: {e}", bundle_dir.display()))?;

    // 1. Detached manifest.sha256 check (catches direct edits to manifest.json!)
    let mut manifest_tampered = false;
    let manifest_sha_path = bundle_dir.join("manifest.sha256");
    if manifest_sha_path.is_file() {
        let actual_m_sha = sha256_file(&manifest_path)
            .map_err(|e| format!("failed to hash manifest.json: {e}"))?;
        let recorded = std::fs::read_to_string(&manifest_sha_path)
            .ok()
            .and_then(|s| s.split_whitespace().next().map(str::to_owned));
        if recorded.as_deref() != Some(actual_m_sha.as_str()) {
            manifest_tampered = true;
        }
    } else {
        manifest_tampered = true;
    }

    let files = manifest
        .get("bundle_files")
        .and_then(|v| match v {
            Json::Array(arr) => Some(arr),
            _ => None,
        })
        .ok_or_else(|| "manifest.json missing `bundle_files` array".to_owned())?;

    let mut files_checked = 0usize;
    let mut tampered_files = Vec::new();
    let mut missing_files = Vec::new();
    let mut expected_rel_files: BTreeSet<String> = BTreeSet::new();
    expected_rel_files.insert("manifest.json".to_owned());
    expected_rel_files.insert("manifest.sha256".to_owned());

    for entry in files {
        let Some(rel) = entry.get("path").and_then(Json::as_str) else {
            continue;
        };
        let Some(expected) = entry.get("sha256").and_then(Json::as_str) else {
            continue;
        };
        let norm_rel = rel.replace('\\', "/");
        expected_rel_files.insert(norm_rel.clone());
        files_checked += 1;
        let full = bundle_dir.join(&norm_rel);
        if !full.is_file() {
            missing_files.push(norm_rel);
            continue;
        }
        match sha256_file(&full) {
            Ok(actual) if actual == expected => {}
            _ => tampered_files.push(norm_rel),
        }
    }

    let oracle_status = manifest
        .get("oracle_verification")
        .and_then(|o| o.get("status"))
        .and_then(Json::as_str)
        .unwrap_or("unknown")
        .to_owned();
    let oracle_mismatched = manifest
        .get("oracle_verification")
        .and_then(|o| o.get("mismatched"))
        .and_then(Json::as_u64)
        .unwrap_or(0);

    // If oracle_verdicts.json digest is stamped in oracle_verification, verify it too.
    let verdicts_sha = manifest
        .get("oracle_verification")
        .and_then(|o| o.get("verdicts_sha256"))
        .and_then(Json::as_str);
    if let Some(v_sha) = verdicts_sha {
        expected_rel_files.insert("oracle_verdicts.json".to_owned());
        files_checked += 1;
        let vp = bundle_dir.join("oracle_verdicts.json");
        if !vp.is_file() {
            missing_files.push("oracle_verdicts.json".to_owned());
        } else if sha256_file(&vp).ok().as_deref() != Some(v_sha) {
            tampered_files.push("oracle_verdicts.json".to_owned());
        }
    }

    // 2. Tamper-by-addition detection: walk bundle_dir recursively and flag unexpected files.
    let mut extra_files = Vec::new();
    collect_extra_bundle_files(bundle_dir, bundle_dir, &expected_rel_files, &mut extra_files);
    extra_files.sort();

    // 3. Cross-file semantic consistency checks against faults.json and oracle_verdicts.json.
    let mut consistency_errors = Vec::new();
    let faults_path = bundle_dir.join("faults.json");
    if faults_path.is_file() {
        match std::fs::read_to_string(&faults_path)
            .ok()
            .and_then(|s| Json::parse(&s).ok())
        {
            Some(fdoc) => {
                let f_arr_len = fdoc
                    .get("faults")
                    .and_then(|v| match v {
                        Json::Array(a) => Some(a.len() as u64),
                        _ => None,
                    });
                let f_total = fdoc.get("total_faults").and_then(Json::as_u64);
                let m_total = manifest
                    .get("metrics")
                    .and_then(|m| m.get("total_faults"))
                    .and_then(Json::as_u64);
                if let (Some(arr_n), Some(m_n)) = (f_arr_len, m_total)
                    && arr_n != m_n
                {
                    consistency_errors.push(format!(
                        "manifest.metrics.total_faults ({m_n}) != faults.json array length ({arr_n})"
                    ));
                }
                if let (Some(ft), Some(arr_n)) = (f_total, f_arr_len)
                    && ft != arr_n
                {
                    consistency_errors.push(format!(
                        "faults.json total_faults ({ft}) != faults array length ({arr_n})"
                    ));
                }
            }
            None => {
                consistency_errors.push("failed to parse faults.json for consistency check".to_owned());
            }
        }
    }
    if verdicts_sha.is_some() {
        let vp = bundle_dir.join("oracle_verdicts.json");
        if vp.is_file() {
            match std::fs::read_to_string(&vp)
                .ok()
                .and_then(|s| Json::parse(&s).ok())
            {
                Some(vdoc) => {
                    let m_ov = manifest.get("oracle_verification");
                    for key in ["status", "replayed", "matched", "mismatched"] {
                        let mv = m_ov.and_then(|o| o.get(key));
                        let vv = vdoc.get(key);
                        if mv != vv {
                            consistency_errors.push(format!(
                                "manifest.oracle_verification.{key} mismatches oracle_verdicts.json"
                            ));
                        }
                    }
                }
                None => {
                    consistency_errors.push(
                        "failed to parse oracle_verdicts.json for consistency check".to_owned(),
                    );
                }
            }
        }
    }

    // 4. Optional RTL source + TB data-file integrity check (`--check-sources`).
    let mut tampered_sources = Vec::new();
    if check_sources {
        if let Some(Json::Array(s_arr)) = manifest.get("source_files") {
            for item in s_arr {
                let Some(sp) = item.get("path").and_then(Json::as_str) else {
                    continue;
                };
                let Some(expected) = item.get("sha256").and_then(Json::as_str) else {
                    continue;
                };
                let pb = Path::new(sp);
                if !pb.is_file() || sha256_file(pb).ok().as_deref() != Some(expected) {
                    tampered_sources.push(sp.to_owned());
                }
            }
        }
        if let Some(Json::Array(d_arr)) = manifest.get("data_files") {
            for item in d_arr {
                let Some(dp) = item.get("path").and_then(Json::as_str) else {
                    continue;
                };
                let Some(expected) = item.get("sha256").and_then(Json::as_str) else {
                    continue;
                };
                let pb = Path::new(dp);
                if !pb.is_file() || sha256_file(pb).ok().as_deref() != Some(expected) {
                    tampered_sources.push(dp.to_owned());
                }
            }
        }
    }

    let ok = !manifest_tampered
        && tampered_files.is_empty()
        && missing_files.is_empty()
        && extra_files.is_empty()
        && consistency_errors.is_empty()
        && tampered_sources.is_empty()
        && files_checked > 0;
    Ok(BundleIntegrityReport {
        ok,
        files_checked,
        manifest_tampered,
        tampered_files,
        missing_files,
        extra_files,
        consistency_errors,
        tampered_sources,
        oracle_status,
        oracle_mismatched,
    })
}

fn collect_extra_bundle_files(
    root: &Path,
    dir: &Path,
    expected: &BTreeSet<String>,
    out: &mut Vec<String>,
) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in rd.flatten() {
        let p = entry.path();
        if p.is_dir() {
            collect_extra_bundle_files(root, &p, expected, out);
        } else if p.is_file()
            && let Ok(rel) = p.strip_prefix(root)
        {
            let norm = rel.display().to_string().replace('\\', "/");
            if !expected.contains(&norm) {
                out.push(norm);
            }
        }
    }
}

fn safety_goal_metrics_to_json(sg: &SafetyGoalMetrics) -> Json {
    Json::obj(vec![
        ("id", Json::from(sg.id.as_str())),
        ("title", Json::from(sg.title.as_str())),
        ("asil", Json::from(sg.asil.as_str())),
        ("dal", Json::from(sg.dal.as_str())),
        ("spfm_target_pct", Json::Float(sg.spfm_target_pct)),
        ("lfm_target_pct", Json::Float(sg.lfm_target_pct)),
        ("total_faults", Json::from(sg.total_faults)),
        ("detected", Json::from(sg.detected)),
        ("residual", Json::from(sg.residual)),
        ("latent", Json::from(sg.latent)),
        ("masked", Json::from(sg.masked)),
        ("pruned_coi", Json::from(sg.pruned_coi)),
        ("waived_residual", Json::from(sg.waived_residual)),
        ("waived_latent", Json::from(sg.waived_latent)),
        ("spfm_pct", Json::Float(sg.spfm_pct)),
        ("lfm_pct", Json::Float(sg.lfm_pct)),
        ("spfm_waived_pct", Json::Float(sg.spfm_waived_pct)),
        ("lfm_waived_pct", Json::Float(sg.lfm_waived_pct)),
        ("meets_targets", Json::from(sg.meets_targets)),
        ("meets_targets_waived", Json::from(sg.meets_targets_waived)),
    ])
}

fn cov_pct(hit: usize, total: usize) -> f64 {
    if total == 0 {
        100.0
    } else {
        (hit as f64 / total as f64) * 100.0
    }
}

fn coverage_summary_to_json(cs: CoverageSummary) -> Json {
    Json::obj(vec![
        ("artifact", Json::from("golden_coverage.json")),
        ("stmt_hit", Json::from(cs.stmt_hit)),
        ("stmt_total", Json::from(cs.stmt_total)),
        ("stmt_pct", Json::Float(cov_pct(cs.stmt_hit, cs.stmt_total))),
        ("branch_hit", Json::from(cs.br_hit)),
        ("branch_total", Json::from(cs.br_total)),
        ("branch_pct", Json::Float(cov_pct(cs.br_hit, cs.br_total))),
        ("toggle_hit", Json::from(cs.tog_hit)),
        ("toggle_total", Json::from(cs.tog_total)),
        ("toggle_pct", Json::Float(cov_pct(cs.tog_hit, cs.tog_total))),
        ("fsm_hit", Json::from(cs.fsm_hit)),
        ("fsm_total", Json::from(cs.fsm_total)),
        ("fsm_pct", Json::Float(cov_pct(cs.fsm_hit, cs.fsm_total))),
    ])
}

fn build_faults_json(bundle: &CertEvidenceBundle) -> Json {
    let arr: Vec<Json> = bundle
        .faults
        .iter()
        .map(|f| {
            let hops: Vec<Json> = f
                .causal_chain
                .iter()
                .map(|h| {
                    Json::obj(vec![
                        ("time_fs", Json::UInt(h.time_fs)),
                        ("delta", Json::UInt(h.delta as u64)),
                        ("path", Json::from(h.path.as_str())),
                        ("kind", Json::from(write_kind_str(h.kind))),
                        (
                            "file",
                            h.file.as_deref().map(Json::from).unwrap_or(Json::Null),
                        ),
                        ("line", h.line.map(|v| Json::UInt(v as u64)).unwrap_or(Json::Null)),
                        ("col", h.col.map(|v| Json::UInt(v as u64)).unwrap_or(Json::Null)),
                        (
                            "snippet",
                            h.snippet.as_deref().map(Json::from).unwrap_or(Json::Null),
                        ),
                    ])
                })
                .collect();
            Json::obj(vec![
                ("fault_id", Json::from(f.fault_id.as_str())),
                ("path", Json::from(f.row.path.as_str())),
                ("bit", Json::from(f.row.bit)),
                (
                    "vhdl_index",
                    f.row.vhdl_index.map(Json::from).unwrap_or(Json::Null),
                ),
                ("time_ns", Json::UInt(f.row.time_ns)),
                ("model", Json::from(f.row.model.as_str())),
                ("class", Json::from(f.row.class.iso26262_str())),
                ("legacy_class", Json::from(f.row.class.as_str())),
                ("old_bit", Json::from(f.row.old_bit.to_string())),
                ("new_bit", Json::from(f.row.new_bit.to_string())),
                (
                    "old_literal",
                    f.row
                        .old_literal
                        .as_deref()
                        .map(Json::from)
                        .unwrap_or(Json::Null),
                ),
                (
                    "new_literal",
                    f.row
                        .new_literal
                        .as_deref()
                        .map(Json::from)
                        .unwrap_or(Json::Null),
                ),
                ("role", Json::from(f.role.as_str())),
                ("fit_weight", Json::Float(f.fit_weight)),
                (
                    "waiver_id",
                    f.waiver_id
                        .as_deref()
                        .map(Json::from)
                        .unwrap_or(Json::Null),
                ),
                (
                    "waiver_justification",
                    f.waiver_justification
                        .as_deref()
                        .map(Json::from)
                        .unwrap_or(Json::Null),
                ),
                ("latent_dual_confirmed", Json::from(f.latent_dual_confirmed)),
                (
                    "dual_questa_do",
                    f.dual_questa_do_file
                        .as_deref()
                        .map(Json::from)
                        .unwrap_or(Json::Null),
                ),
                ("is_coi_spot_check", Json::from(f.is_coi_spot_check)),
                (
                    "safety_goal_id",
                    f.safety_goal_id
                        .as_deref()
                        .map(Json::from)
                        .unwrap_or(Json::Null),
                ),
                (
                    "requirement_id",
                    f.requirement_id
                        .as_deref()
                        .map(Json::from)
                        .unwrap_or(Json::Null),
                ),
                (
                    "safety_mechanism_id",
                    f.safety_mechanism_id
                        .as_deref()
                        .map(Json::from)
                        .unwrap_or(Json::Null),
                ),
                ("reason", Json::from(f.row.reason.as_str())),
                ("causal_origin_matched", Json::from(f.causal_origin_matched)),
                ("causal_chain", Json::Array(hops)),
                ("replay_selected", Json::from(f.replay_selected)),
                (
                    "questa_do",
                    f.questa_do_file
                        .as_deref()
                        .map(Json::from)
                        .unwrap_or(Json::Null),
                ),
                (
                    "vhdl2008_tb",
                    f.vhdl2008_tb_file
                        .as_deref()
                        .map(Json::from)
                        .unwrap_or(Json::Null),
                ),
                (
                    "vhdl2008_skip_reason",
                    f.vhdl2008_skip_reason
                        .as_deref()
                        .map(Json::from)
                        .unwrap_or(Json::Null),
                ),
            ])
        })
        .collect();
    Json::obj(vec![
        ("total_faults", Json::from(bundle.faults.len())),
        ("faults", Json::Array(arr)),
    ])
}

fn build_traceability_json(bundle: &CertEvidenceBundle) -> Json {
    let mut req_rows: Vec<Json> = Vec::new();
    for req in &bundle.plan.requirements {
        let mut f_ids = Vec::new();
        let mut sigs = BTreeSet::new();
        let mut det = 0usize;
        let mut res = 0usize;
        let mut lat = 0usize;
        let mut msk = 0usize;
        let mut coi = 0usize;
        let mut replays = 0usize;
        for f in &bundle.faults {
            if f.requirement_id.as_deref() == Some(req.id.as_str()) {
                f_ids.push(Json::from(f.fault_id.as_str()));
                sigs.insert(f.row.path.clone());
                if f.replay_selected {
                    replays += 1;
                }
                match f.row.class {
                    FaultClass::Detected => det += 1,
                    FaultClass::Undetected => res += 1,
                    FaultClass::Latent => lat += 1,
                    FaultClass::Masked => msk += 1,
                    FaultClass::PrunedCoi => coi += 1,
                    FaultClass::Skipped => {}
                }
            }
        }
        let status = if f_ids.is_empty() {
            "untested"
        } else if res > 0 {
            "residual_exposure"
        } else if lat > 0 {
            "latent_exposure"
        } else {
            "pass"
        };
        req_rows.push(Json::obj(vec![
            ("requirement_id", Json::from(req.id.as_str())),
            ("safety_goal_id", Json::from(req.safety_goal.as_str())),
            ("title", Json::from(req.title.as_str())),
            ("role", Json::from(req.role.as_str())),
            ("safety_mechanism", Json::from(req.safety_mechanism.as_str())),
            (
                "verification_method",
                Json::from(req.verification_method.as_str()),
            ),
            ("fit_weight", Json::Float(req.fit_weight)),
            (
                "signals",
                Json::Array(sigs.into_iter().map(Json::from).collect()),
            ),
            ("fault_count", Json::from(f_ids.len())),
            ("detected", Json::from(det)),
            ("residual", Json::from(res)),
            ("latent", Json::from(lat)),
            ("masked", Json::from(msk)),
            ("pruned_coi", Json::from(coi)),
            ("replays_generated", Json::from(replays)),
            ("status", Json::from(status)),
            ("fault_ids", Json::Array(f_ids)),
        ]));
    }
    Json::obj(vec![
        (
            "safety_goals",
            Json::Array(
                bundle
                    .safety_goal_metrics
                    .iter()
                    .map(safety_goal_metrics_to_json)
                    .collect(),
            ),
        ),
        ("requirements", Json::Array(req_rows)),
        (
            "unmapped_signals",
            Json::Array(
                bundle
                    .unmapped_signals
                    .iter()
                    .map(|s| Json::from(s.as_str()))
                    .collect(),
            ),
        ),
    ])
}

fn build_fmeda_csv(bundle: &CertEvidenceBundle) -> String {
    let mut out = String::from(
        "fault_id,requirement_id,safety_goal_id,safety_mechanism_id,role,signal_path,bit_lsb,vhdl_index,time_ns,model,transition,class,waiver_id,fit_weight,causal_hops,replay_questa_do,replay_dual_questa_do,replay_vhdl2008,reason\n",
    );
    for f in &bundle.faults {
        let req = f.requirement_id.as_deref().unwrap_or("UNMAPPED");
        let sg = f.safety_goal_id.as_deref().unwrap_or("");
        let sm = f.safety_mechanism_id.as_deref().unwrap_or("NONE");
        let wav = f.waiver_id.as_deref().unwrap_or("");
        let vidx = f
            .row
            .vhdl_index
            .map(|v| v.to_string())
            .unwrap_or_default();
        let qdo = f.questa_do_file.as_deref().unwrap_or("");
        let dqdo = f.dual_questa_do_file.as_deref().unwrap_or("");
        let vtb = f.vhdl2008_tb_file.as_deref().unwrap_or("");
        let reason = f.row.reason.replace('"', "\"\"");
        let _ = writeln!(
            out,
            "{},{},{},{},{},{},{},{},{},{},{}->{},{},{},{:.3},{},{},{},{},\"{}\"",
            f.fault_id,
            req,
            sg,
            sm,
            f.role.as_str(),
            f.row.path,
            f.row.bit,
            vidx,
            f.row.time_ns,
            f.row.model.as_str(),
            f.row.old_bit,
            f.row.new_bit,
            f.row.class.iso26262_str(),
            wav,
            f.fit_weight,
            f.causal_chain.len(),
            qdo,
            dqdo,
            vtb,
            reason
        );
    }
    out
}

fn build_checklist_json(bundle: &CertEvidenceBundle, oracle_verified: bool) -> Json {
    let m = &bundle.metrics;
    let mut items = vec![
        Json::obj(vec![
            ("standard", Json::from("ISO 26262-5 Clause 8 / Annex C")),
            ("objective", Json::from("Hardware Architectural Metrics (SPFM & LFM) quantified from FMEDA / fault injection")),
            ("artifact", Json::from("manifest.json, fmeda.csv, faults.json")),
            ("status", Json::from(if m.meets_targets { "met" } else if m.meets_targets_waived { "met_with_waivers" } else { "attention_required" })),
            ("evidence", Json::from(format!("Raw SPFM={:.2}% / LFM={:.2}% | Waived SPFM={:.2}% / LFM={:.2}% (targets {:.2}% / {:.2}%)", m.spfm_pct, m.lfm_pct, m.spfm_waived_pct, m.lfm_waived_pct, bundle.plan.spfm_target_pct, bundle.plan.lfm_target_pct))),
        ]),
        Json::obj(vec![
            ("standard", Json::from("ISO 26262-8 Clause 11.4.5 (TCL1 via TD1)")),
            ("objective", Json::from("Independent verification of fault verdicts on assessor-accepted simulator")),
            ("artifact", Json::from("replays/run_all_questa.do, replays/*_questa.do, replays/*_vhdl2008_tb.vhd, oracle_verdicts.json")),
            ("status", Json::from(if oracle_verified { "verified" } else { "pending_oracle_verify" })),
            ("evidence", Json::from(format!("{} replay scripts generated (policy={}, coi_spot_checks={})", bundle.replay_selected_indices.len(), bundle.plan.replay_policy.as_str(), bundle.coi_spot_check_count))),
        ]),
        Json::obj(vec![
            ("standard", Json::from("DO-254 Section 6.2 & Appendix B (DAL A/B)")),
            ("objective", Json::from("Bidirectional requirements-to-verification traceability & causal defect evidence")),
            ("artifact", Json::from("traceability.json, faults.json (causal_chain), safety_plan.toml")),
            ("status", Json::from(if bundle.unmapped_signals.is_empty() { "complete" } else { "unmapped_registers_present" })),
            ("evidence", Json::from(format!("{} safety goals, {} requirements mapped, {} unmapped registers", bundle.plan.safety_goals.len(), bundle.plan.requirements.len(), bundle.unmapped_signals.len()))),
        ]),
        Json::obj(vec![
            ("standard", Json::from("DO-254 Section 7 / ISO 26262-8 Clause 7 (Configuration Management)")),
            ("objective", Json::from("Tamper-evident cryptographic integrity of RTL sources, plan, and verification outputs")),
            ("artifact", Json::from("manifest.json, manifest.sha256 (FIPS 180-4 SHA-256 tree)")),
            ("status", Json::from("complete")),
            ("evidence", Json::from("All inputs and generated artifacts hashed; verifiable offline via `forkline cert check --check-sources`")),
        ]),
    ];
    if let Some(cs) = bundle.golden_coverage {
        items.push(Json::obj(vec![
            ("standard", Json::from("DO-254 Appendix B / ISO 26262-6 (Structural Coverage)")),
            ("objective", Json::from("Golden testbench RTL structural coverage (statement, branch, toggle, FSM)")),
            ("artifact", Json::from("golden_coverage.json")),
            ("status", Json::from("complete")),
            ("evidence", Json::from(format!(
                "Stmt {:.1}% ({}/{}), Branch {:.1}% ({}/{}), Toggle {:.1}% ({}/{}), FSM {:.1}% ({}/{})",
                cov_pct(cs.stmt_hit, cs.stmt_total), cs.stmt_hit, cs.stmt_total,
                cov_pct(cs.br_hit, cs.br_total), cs.br_hit, cs.br_total,
                cov_pct(cs.tog_hit, cs.tog_total), cs.tog_hit, cs.tog_total,
                cov_pct(cs.fsm_hit, cs.fsm_total), cs.fsm_hit, cs.fsm_total,
            ))),
        ]));
    }
    Json::obj(vec![
        ("standard_mode", Json::from(bundle.plan.standard.as_str())),
        ("iso26262_asil", Json::from(bundle.plan.asil.as_str())),
        ("do254_dal", Json::from(bundle.plan.dal.as_str())),
        ("objectives", Json::Array(items)),
    ])
}

const ORACLE_BANNER_START: &str = "<!-- FORKLINE_ORACLE_BANNER_START -->";
const ORACLE_BANNER_END: &str = "<!-- FORKLINE_ORACLE_BANNER_END -->";

fn render_dossier_oracle_banner(oracle: Option<&Json>) -> String {
    let mut s = String::with_capacity(512);
    let _ = writeln!(s, "{ORACLE_BANNER_START}");
    if let Some(ov) = oracle {
        let st = ov.get("status").and_then(Json::as_str).unwrap_or("unknown");
        let rep = ov.get("replayed").and_then(Json::as_u64).unwrap_or(0);
        let mat = ov.get("matched").and_then(Json::as_u64).unwrap_or(0);
        let mis = ov.get("mismatched").and_then(Json::as_u64).unwrap_or(0);
        let or_name = ov.get("oracle").and_then(Json::as_str).unwrap_or("-");
        let cp95 = clopper_pearson_lower(rep, mat, 0.95) * 100.0;
        let cp99 = clopper_pearson_lower(rep, mat, 0.99) * 100.0;
        let cls = if st == "verified" && mis == 0 {
            "ok"
        } else {
            "bad"
        };
        let _ = writeln!(
            s,
            "<h2>Independent Oracle Verification (TCL1 / TD1)</h2>\
             <div class=\"banner\">Status: <strong class=\"{cls}\">{}</strong> | Oracle: <code>{}</code> | Replayed: <strong>{}</strong> | Matched: <strong class=\"ok\">{}</strong> | Mismatched: <strong class=\"{cls}\">{}</strong><br>\
             Clopper-Pearson Lower Confidence Bounds: <strong>95% &ge; {:.2}%</strong> | <strong>99% &ge; {:.2}%</strong></div>",
            html_escape(st),
            html_escape(or_name),
            rep,
            mat,
            mis,
            cp95,
            cp99
        );
    } else {
        let _ = writeln!(
            s,
            "<h2>Independent Oracle Verification (TCL1 / TD1)</h2>\
             <p class=\"muted\">Status: <strong>pending_oracle_replay</strong> — run <code>forkline cert verify &lt;bundle_dir&gt; --oracle questa|nvc|both</code> to verify on an accepted simulator.</p>"
        );
    }
    let _ = write!(s, "{ORACLE_BANNER_END}");
    s
}

fn build_dossier_html(
    bundle: &CertEvidenceBundle,
    db: Option<&SourceDb>,
    git_sha: &str,
    oracle: Option<&Json>,
) -> String {
    let m = &bundle.metrics;
    let mut s = String::with_capacity(8192);
    let _ = writeln!(
        s,
        "<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\
         <title>Forkline Safety-Certification Evidence Dossier — {}</title>\
         <style>body{{font-family:system-ui,-apple-system,sans-serif;margin:2rem;color:#111;line-height:1.45}}\
         .banner{{background:#f4f7fb;border-left:4px solid #1565c0;padding:.8rem 1rem;margin:1rem 0}}\
         .cards{{display:flex;gap:.8rem;flex-wrap:wrap;margin:1rem 0}}\
         .card{{border:1px solid #d9dee5;border-radius:8px;padding:.7rem 1.1rem;min-width:130px}}\
         .val{{font-size:1.4rem;font-weight:700}}.ok{{color:#0a7d2c}}.bad{{color:#c62828}}.warn{{color:#b26a00}}.muted{{color:#616161}}\
         table{{border-collapse:collapse;width:100%;margin:1rem 0;font-size:.88rem}}\
         th,td{{border:1px solid #d9dee5;padding:.4rem .55rem;text-align:left;vertical-align:top}}\
         th{{background:#f5f7fa}}code{{font-size:.83rem;background:#f4f5f7;padding:1px 4px;border-radius:3px}}</style></head><body>",
        html_escape(&bundle.plan.project)
    );
    let _ = writeln!(
        s,
        "<h1>Safety-Certification Evidence Dossier — {}</h1>\
         <div class=\"banner\"><strong>Standards:</strong> {} (ISO 26262 <code>{}</code> / DO-254 <code>{}</code>) | \
         <strong>Top:</strong> <code>{}</code> | <strong>Tool:</strong> <code>forkline {} ({})</code><br>\
         <em>Assessor-verifiable verification evidence (ISO 26262-8 TCL1 via TD1 independent simulator replay; DO-254 verification credit).</em></div>",
        html_escape(&bundle.plan.project),
        bundle.plan.standard.as_str(),
        html_escape(&bundle.plan.asil),
        html_escape(&bundle.plan.dal),
        html_escape(&bundle.top_entity),
        env!("CARGO_PKG_VERSION"),
        html_escape(git_sha)
    );
    let spfm_cls = if m.spfm_pct >= bundle.plan.spfm_target_pct {
        "ok"
    } else {
        "bad"
    };
    let lfm_cls = if m.lfm_pct >= bundle.plan.lfm_target_pct {
        "ok"
    } else {
        "bad"
    };
    let _ = writeln!(
        s,
        "<div class=\"cards\">\
         <div class=\"card\"><div>SPFM (target {:.1}%)</div><div class=\"val {spfm_cls}\">{:.2}%</div></div>\
         <div class=\"card\"><div>LFM (target {:.1}%)</div><div class=\"val {lfm_cls}\">{:.2}%</div></div>\
         <div class=\"card\"><div>Total Faults</div><div class=\"val\">{}</div></div>\
         <div class=\"card\"><div>Detected</div><div class=\"val ok\">{}</div></div>\
         <div class=\"card\"><div>Residual (SPF/RF)</div><div class=\"val bad\">{}</div></div>\
         <div class=\"card\"><div>Latent (MPF-L)</div><div class=\"val warn\">{}</div></div>\
         <div class=\"card\"><div>Masked / COI</div><div class=\"val muted\">{} / {}</div></div>\
         <div class=\"card\"><div>Replays</div><div class=\"val\">{}</div></div>\
         </div>",
        bundle.plan.spfm_target_pct,
        m.spfm_pct,
        bundle.plan.lfm_target_pct,
        m.lfm_pct,
        m.total_faults,
        m.detected,
        m.residual,
        m.latent,
        m.masked,
        m.pruned_coi,
        bundle.replay_selected_indices.len()
    );

    s.push_str(&render_dossier_oracle_banner(oracle));
    s.push('\n');

    if !bundle.safety_goal_metrics.is_empty() {
        s.push_str("<h2>Per-Safety-Goal Rollup (ISO 26262-5 / DO-254)</h2><table><tr><th>SG ID</th><th>ASIL / DAL</th><th>Title</th><th>Faults</th><th>Det / Res / Lat / Msk</th><th>Raw SPFM / LFM</th><th>Waived SPFM / LFM</th><th>Target</th></tr>");
        for sg in &bundle.safety_goal_metrics {
            let st_cls = if sg.meets_targets {
                "ok"
            } else if sg.meets_targets_waived {
                "warn"
            } else {
                "bad"
            };
            let st_lbl = if sg.meets_targets {
                "MET"
            } else if sg.meets_targets_waived {
                "MET (WAIVED)"
            } else {
                "GAP"
            };
            let _ = writeln!(
                s,
                "<tr><td><code>{}</code></td><td><code>{}</code> / <code>{}</code></td><td>{}</td><td>{}</td><td>{} / {} / {} / {}</td><td>{:.2}% / {:.2}%</td><td>{:.2}% / {:.2}%</td><td class=\"{st_cls}\"><strong>{st_lbl}</strong> ({:.1}% / {:.1}%)</td></tr>",
                html_escape(&sg.id),
                html_escape(&sg.asil),
                html_escape(&sg.dal),
                html_escape(&sg.title),
                sg.total_faults,
                sg.detected,
                sg.residual,
                sg.latent,
                sg.masked + sg.pruned_coi,
                sg.spfm_pct,
                sg.lfm_pct,
                sg.spfm_waived_pct,
                sg.lfm_waived_pct,
                sg.spfm_target_pct,
                sg.lfm_target_pct,
            );
        }
        s.push_str("</table>");
    }

    if let Some(cs) = bundle.golden_coverage {
        let _ = writeln!(
            s,
            "<h2>Golden Testbench Structural Coverage (<code>golden_coverage.json</code>)</h2>\
             <div class=\"cards\">\
             <div class=\"card\"><div>Statement</div><div class=\"val\">{:.1}%</div><div class=\"muted\">{} / {}</div></div>\
             <div class=\"card\"><div>Branch</div><div class=\"val\">{:.1}%</div><div class=\"muted\">{} / {}</div></div>\
             <div class=\"card\"><div>Toggle</div><div class=\"val\">{:.1}%</div><div class=\"muted\">{} / {}</div></div>\
             <div class=\"card\"><div>FSM Edge</div><div class=\"val\">{:.1}%</div><div class=\"muted\">{} / {}</div></div>\
             </div>",
            cov_pct(cs.stmt_hit, cs.stmt_total), cs.stmt_hit, cs.stmt_total,
            cov_pct(cs.br_hit, cs.br_total), cs.br_hit, cs.br_total,
            cov_pct(cs.tog_hit, cs.tog_total), cs.tog_hit, cs.tog_total,
            cov_pct(cs.fsm_hit, cs.fsm_total), cs.fsm_hit, cs.fsm_total,
        );
    }

    if !bundle.plan.waivers.is_empty() {
        s.push_str("<h2>Structured Waivers &amp; Dispositions</h2><table><tr><th>Waiver ID</th><th>Pattern</th><th>Model</th><th>Approver</th><th>Ticket</th><th>Justification</th></tr>");
        for w in &bundle.plan.waivers {
            let _ = writeln!(
                s,
                "<tr><td><code>{}</code></td><td><code>{}</code></td><td><code>{}</code></td><td>{}</td><td><code>{}</code></td><td>{}</td></tr>",
                html_escape(&w.id),
                html_escape(&w.fault_pattern),
                html_escape(if w.model.is_empty() { "*" } else { &w.model }),
                html_escape(&w.approver),
                html_escape(&w.ticket),
                html_escape(&w.justification),
            );
        }
        s.push_str("</table>");
    }

    s.push_str("<h2>Bidirectional Requirements Traceability</h2><table><tr><th>Req ID</th><th>Safety Goal</th><th>Role</th><th>Safety Mechanism</th><th>Title</th><th>Faults</th><th>Det / Res / Lat / Msk</th></tr>");
    for req in &bundle.plan.requirements {
        let mut tot = 0usize;
        let mut det = 0usize;
        let mut res = 0usize;
        let mut lat = 0usize;
        let mut msk = 0usize;
        for f in &bundle.faults {
            if f.requirement_id.as_deref() == Some(req.id.as_str()) {
                tot += 1;
                match f.row.class {
                    FaultClass::Detected => det += 1,
                    FaultClass::Undetected => res += 1,
                    FaultClass::Latent => lat += 1,
                    FaultClass::Masked | FaultClass::PrunedCoi => msk += 1,
                    FaultClass::Skipped => {}
                }
            }
        }
        let _ = writeln!(
            s,
            "<tr><td><code>{}</code></td><td><code>{}</code></td><td>{}</td><td><code>{}</code></td><td>{}</td><td>{}</td><td>{} / {} / {} / {}</td></tr>",
            html_escape(&req.id),
            html_escape(&req.safety_goal),
            req.role.as_str(),
            html_escape(&req.safety_mechanism),
            html_escape(&req.title),
            tot,
            det,
            res,
            lat,
            msk
        );
    }
    s.push_str("</table>");

    if !bundle.unmapped_signals.is_empty() {
        s.push_str("<h3 class=\"bad\">Unmapped Registers (Audit Warning)</h3><ul>");
        for u in &bundle.unmapped_signals {
            let _ = writeln!(s, "<li><code>{}</code></li>", html_escape(u));
        }
        s.push_str("</ul>");
    }

    s.push_str("<h2>Fault Evidence &amp; Causal Chains</h2><table><tr><th>ID</th><th>Req</th><th>Time</th><th>Signal</th><th>Bit</th><th>Model</th><th>Class</th><th>Causal Chain (Hops)</th><th>Replay</th></tr>");
    for f in &bundle.faults {
        let cls = match f.row.class {
            FaultClass::Detected => "ok",
            FaultClass::Undetected => "bad",
            FaultClass::Latent => "warn",
            _ => "muted",
        };
        let chain_str = if f.causal_chain.is_empty() {
            "—".to_owned()
        } else {
            f.causal_chain
                .iter()
                .take(4)
                .map(|h| {
                    let loc = match (&h.file, h.line) {
                        (Some(fi), Some(ln)) => {
                            let base = Path::new(fi)
                                .file_name()
                                .and_then(|n| n.to_str())
                                .unwrap_or(fi);
                            format!(" ({base}:{ln})")
                        }
                        _ => String::new(),
                    };
                    format!("<code>{}</code>{loc}", html_escape(&h.path))
                })
                .collect::<Vec<_>>()
                .join(" &larr; ")
        };
        let replay_str = match (&f.questa_do_file, &f.vhdl2008_tb_file) {
            (Some(q), Some(v)) => format!("<code>{}</code>, <code>{}</code>", html_escape(q), html_escape(v)),
            (Some(q), None) => format!("<code>{}</code>", html_escape(q)),
            (None, Some(v)) => format!("<code>{}</code>", html_escape(v)),
            (None, None) => "—".to_owned(),
        };
        let _ = writeln!(
            s,
            "<tr><td><code>{}</code></td><td><code>{}</code></td><td>{} ns</td><td><code>{}</code></td><td>{}</td><td>{}</td><td class=\"{cls}\"><strong>{}</strong></td><td>{}</td><td>{}</td></tr>",
            f.fault_id,
            html_escape(f.requirement_id.as_deref().unwrap_or("UNMAPPED")),
            f.row.time_ns,
            html_escape(&f.row.path),
            f.row.bit,
            html_escape(&f.row.model.as_str()),
            f.row.class.iso26262_str(),
            chain_str,
            replay_str
        );
    }
    s.push_str("</table>");

    if let Some(sdb) = db {
        s.push_str("<h2>Source Integrity (FIPS 180-4 SHA-256)</h2><table><tr><th>File</th><th>SHA-256</th></tr>");
        let mut files: Vec<(String, String)> = sdb
            .files()
            .iter()
            .map(|f| (f.path.display().to_string(), sha256_hex(f.text.as_bytes())))
            .collect();
        files.sort();
        for (p, h) in files {
            let _ = writeln!(
                s,
                "<tr><td><code>{}</code></td><td><code>{}</code></td></tr>",
                html_escape(&p),
                h
            );
        }
        s.push_str("</table>");
    }

    s.push_str("</body></html>\n");
    s
}

fn write_kind_str(k: WriteKind) -> &'static str {
    match k {
        WriteKind::Normal => "normal",
        WriteKind::Force => "force",
        WriteKind::Deposit => "deposit",
        WriteKind::PortLink => "port_link",
    }
}

fn html_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            _ => out.push(c),
        }
    }
    out
}

fn strip_toml_comment(line: &str) -> &str {
    let mut in_dq = false;
    let mut in_sq = false;
    let mut esc = false;
    for (i, ch) in line.char_indices() {
        if esc {
            esc = false;
            continue;
        }
        match ch {
            '\\' if in_dq => esc = true,
            '"' if !in_sq => in_dq = !in_dq,
            '\'' if !in_dq => in_sq = !in_sq,
            '#' if !in_dq && !in_sq => return &line[..i],
            _ => {}
        }
    }
    line
}

fn brackets_balanced(s: &str) -> bool {
    let mut depth = 0i32;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut esc = false;
    for ch in s.chars() {
        if esc {
            esc = false;
            continue;
        }
        match ch {
            '\\' if in_dq => esc = true,
            '"' if !in_sq => in_dq = !in_dq,
            '\'' if !in_dq => in_sq = !in_sq,
            '[' if !in_dq && !in_sq => depth += 1,
            ']' if !in_dq && !in_sq => depth -= 1,
            _ => {}
        }
    }
    depth <= 0
}

fn unquote(raw: &str) -> String {
    let t = raw.trim();
    if t.len() >= 2 && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\''))) {
        t[1..t.len() - 1].to_owned()
    } else {
        t.to_owned()
    }
}

fn parse_bool(raw: &str, lineno: usize) -> Result<bool, String> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "true" => Ok(true),
        "false" => Ok(false),
        other => Err(format!("safety_plan.toml:{lineno}: invalid bool `{other}`")),
    }
}

fn parse_string_array(raw: &str, lineno: usize) -> Result<Vec<String>, String> {
    let t = raw.trim();
    if !(t.starts_with('[') && t.ends_with(']')) {
        return Err(format!("safety_plan.toml:{lineno}: expected array `[...]`"));
    }
    let inner = t[1..t.len() - 1].trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_dq = false;
    let mut in_sq = false;
    let mut esc = false;
    for ch in inner.chars() {
        if esc {
            cur.push(ch);
            esc = false;
            continue;
        }
        match ch {
            '\\' if in_dq => esc = true,
            '"' if !in_sq => {
                in_dq = !in_dq;
                cur.push(ch);
            }
            '\'' if !in_dq => {
                in_sq = !in_sq;
                cur.push(ch);
            }
            ',' if !in_dq && !in_sq => {
                let item = unquote(&cur);
                if !item.is_empty() {
                    out.push(item);
                }
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    let item = unquote(&cur);
    if !item.is_empty() {
        out.push(item);
    }
    Ok(out)
}

fn parse_u64_array(raw: &str, lineno: usize) -> Result<Vec<u64>, String> {
    let strs = parse_string_array(raw, lineno)?;
    let mut out = Vec::with_capacity(strs.len());
    for s in strs {
        let v = s
            .trim()
            .parse::<u64>()
            .map_err(|_| format!("safety_plan.toml:{lineno}: invalid integer `{s}`"))?;
        out.push(v);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_elab::{ElabOptions, elaborate};
    use forkline_sema::SemaWorkspace;

    #[test]
    fn safety_plan_toml_roundtrip_and_negative_validation() {
        let valid = r#"
[plan]
schema_version = 1
project = "demo"
standard = "both"
asil = "ASIL-D"
dal = "DAL-A"
spfm_target_pct = 99.0
lfm_target_pct = 90.0

[campaign]
top = "tb_demo"
scope = ".tb_demo.u_dut"
models = ["seu", "sa0", "sa1"]
inject_times_ns = [25, 45]
stop_ns = 150
detect_substr = "FAULT_DETECTED"
out_substr = "OUT_MISMATCH"
coi_prune = true
causal_chains = "critical"

[replay]
policy = "all"
targets = ["questa_do", "vhdl2008"]

[[safety_goal]]
id = "SG-01"
title = "No silent corruption"

[[safety_mechanism]]
id = "SM-01"
title = "Parity checker"
detect_substr = "FAULT_DETECTED"

[[requirement]]
id = "REQ-01"
safety_goal = "SG-01"
title = "Protect data register"
scopes = [".tb_demo.u_dut.r_data"]
role = "functional"
safety_mechanism = "SM-01"
fit_weight = 2.0
"#;
        let plan = SafetyPlan::parse_toml(valid).expect("valid plan should parse");
        assert_eq!(plan.project, "demo");
        assert_eq!(plan.models.len(), 3);
        assert_eq!(plan.inject_times_ns, vec![25, 45]);
        assert_eq!(plan.requirements.len(), 1);
        assert_eq!(plan.requirements[0].fit_weight, 2.0);
        assert!(plan.to_json().to_string_compact().contains("\"REQ-01\""));

        // Dangling safety_goal must fail loudly
        let bad = valid.replace("safety_goal = \"SG-01\"", "safety_goal = \"SG-999\"");
        let err = SafetyPlan::parse_toml(&bad).unwrap_err();
        assert!(err.contains("SG-999"), "unexpected err: {err}");
    }

    #[test]
    fn bit_mask_force_allows_sibling_bits_to_update_on_clock_edge() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_mask_force is end entity;

architecture sim of tb_mask_force is
  signal clk : std_logic := '0';
  signal r_cnt : unsigned(3 downto 0) := (others => '0');
begin
  clk <= not clk after 5 ns;
  process(clk)
  begin
    if rising_edge(clk) then
      r_cnt <= r_cnt + 1;
    end if;
  end process;
end architecture;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("tb_mask.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_mask_force", &ElabOptions::new()).unwrap();
        let sig = *design.path_to_sig.get(".tb_mask_force.r_cnt").unwrap();
        let mut sim = Simulator::new(&design);
        sim.run_until(12_000_000); // after 1st rising edge -> r_cnt = "0001"
        // Inject SA1 on bit 3 (MSB) -> r_cnt becomes "1001" while bits 2..0 keep incrementing!
        let pair = sim.inject_fault_model(sig, 3, FaultModel::StuckAt1);
        assert_eq!(pair, Some(('0', '1')));
        sim.run_until(22_000_000); // after 2nd rising edge -> live counter advances, bit 3 stays '1'!
        let val = sim.read_signal_str(sig);
        assert_eq!(
            val, "1010",
            "bit 3 must remain stuck-at-1 while sibling bits 2..0 advance on clock edge (got {val})"
        );
    }

    #[test]
    fn spfm_lfm_causal_chains_and_tamper_detection_end_to_end() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dut_cert is
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_data  : in  std_logic_vector(3 downto 0);
    o_data  : out std_logic_vector(3 downto 0);
    o_fault : out std_logic
  );
end entity;

architecture rtl of dut_cert is
  signal r_stage1 : std_logic_vector(3 downto 0) := "0000";
  signal r_par1   : std_logic := '0';
  signal r_stage2 : std_logic_vector(3 downto 0) := "0000";
  signal r_fault  : std_logic := '0';
begin
  o_data  <= r_stage2;
  o_fault <= r_fault;
  process(i_clk)
    variable p : std_logic;
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_stage1 <= "0000";
        r_par1   <= '0';
        r_stage2 <= "0000";
        r_fault  <= '0';
      else
        r_stage1 <= i_data;
        r_par1   <= i_data(0) xor i_data(1) xor i_data(2) xor i_data(3);
        r_stage2 <= r_stage1;
        p := r_stage1(0) xor r_stage1(1) xor r_stage1(2) xor r_stage1(3);
        if p /= r_par1 then
          r_fault <= '1';
        else
          r_fault <= '0';
        end if;
      end if;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity tb_cert is end entity;

architecture sim of tb_cert is
  signal clk   : std_logic := '0';
  signal rst   : std_logic := '1';
  signal din   : std_logic_vector(3 downto 0) := "1010";
  signal dout  : std_logic_vector(3 downto 0);
  signal fault : std_logic;
  signal done  : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut_cert
    port map (i_clk => clk, i_rst => rst, i_data => din, o_data => dout, o_fault => fault);
  process
  begin
    wait until rising_edge(clk);
    rst <= '0';
    for i in 1 to 6 loop
      wait until rising_edge(clk);
      if fault = '1' then
        report "FAULT_DETECTED";
      end if;
    end loop;
    assert dout = "1010" report "OUT_MISMATCH" severity error;
    done <= true;
    wait;
  end process;
end architecture;
"#;
        let plan_toml = r#"
[plan]
schema_version = 1
project = "dut_cert"
standard = "both"
asil = "ASIL-D"
dal = "DAL-A"
spfm_target_pct = 90.0
lfm_target_pct = 80.0

[campaign]
top = "tb_cert"
scope = ".tb_cert.u_dut"
include_prefix = "r_"
models = ["seu", "sa0"]
inject_times_ns = [22]
stop_ns = 90
detect_substr = "FAULT_DETECTED"
out_substr = "OUT_MISMATCH"
coi_prune = true
causal_chains = "critical"
latent_dual_check = true

[replay]
policy = "all"
targets = ["questa_do", "vhdl2008"]

[[safety_goal]]
id = "SG-01"
title = "No silent data corruption"

[[safety_mechanism]]
id = "SM-PAR"
title = "XOR parity checker"
detect_substr = "FAULT_DETECTED"

[[requirement]]
id = "REQ-1"
safety_goal = "SG-01"
title = "Stage 1 protected"
scopes = [".tb_cert.u_dut.r_stage1"]
role = "functional"
safety_mechanism = "SM-PAR"

[[requirement]]
id = "REQ-2"
safety_goal = "SG-01"
title = "Parity checker registers"
scopes = [".tb_cert.u_dut.r_par1", ".tb_cert.u_dut.r_fault"]
role = "safety_mechanism"
safety_mechanism = "SM-PAR"

[[requirement]]
id = "REQ-3"
safety_goal = "SG-01"
title = "Stage 2 output register"
scopes = [".tb_cert.u_dut.r_stage2"]
role = "functional"
safety_mechanism = "NONE"
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("tb_cert.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_cert", &ElabOptions::new()).unwrap();
        let plan = SafetyPlan::parse_toml(plan_toml).unwrap();
        let bundle = build_cert_evidence(&design, Some(&db), &plan, plan_toml.to_owned());

        assert!(bundle.unmapped_signals.is_empty(), "unmapped: {:?}", bundle.unmapped_signals);
        assert!(bundle.metrics.detected >= 4, "stage1 SEUs must be detected");
        assert!(
            bundle.faults.iter().any(|f| f.row.class == FaultClass::Detected && !f.causal_chain.is_empty()),
            "detected faults must include causal chains"
        );
        // Write bundle to temp dir & verify integrity + tamper detection!
        let tmp = std::env::temp_dir().join(format!("forkline_cert_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        write_evidence_bundle(&tmp, &bundle, &design, Some(&db), "testsha", None).unwrap();

        let ok_rep = verify_bundle_integrity(&tmp).unwrap();
        assert!(ok_rep.ok, "fresh bundle must pass integrity check: {ok_rep:?}");

        // Tamper 1 byte in fmeda.csv and assert verify_bundle_integrity catches it!
        let csv_p = tmp.join("fmeda.csv");
        let mut csv = std::fs::read_to_string(&csv_p).unwrap();
        csv.push(' ');
        std::fs::write(&csv_p, csv).unwrap();
        let bad_rep = verify_bundle_integrity(&tmp).unwrap();
        assert!(!bad_rep.ok);
        assert!(bad_rep.tampered_files.iter().any(|f| f == "fmeda.csv"));

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn manifest_tamper_extra_file_source_edit_and_metric_mismatch_detected() {
        let tmp = std::env::temp_dir().join(format!(
            "forkline_cert_t1_audit_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let rtl_path = tmp.join("dut_audit.vhd");
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dut_audit is
  port (i_clk : in std_logic; i_d : in std_logic_vector(1 downto 0); o_q : out std_logic_vector(1 downto 0));
end entity;

architecture rtl of dut_audit is
  signal r_q : std_logic_vector(1 downto 0) := "00";
begin
  o_q <= r_q;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_q <= i_d;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity tb_audit is end entity;

architecture sim of tb_audit is
  signal clk : std_logic := '0';
  signal d   : std_logic_vector(1 downto 0) := "10";
  signal q   : std_logic_vector(1 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut_audit port map (i_clk => clk, i_d => d, o_q => q);
  process
  begin
    wait until rising_edge(clk);
    wait until rising_edge(clk);
    assert q = "10" report "OUT_MISMATCH" severity error;
    done <= true;
    wait;
  end process;
end architecture;
"#;
        std::fs::write(&rtl_path, src).unwrap();
        let plan_toml = r#"
[plan]
schema_version = 1
project = "audit_demo"
standard = "both"

[campaign]
top = "tb_audit"
scope = ".tb_audit.u_dut"
include_prefix = "r_"
models = ["seu"]
inject_times_ns = [7]
stop_ns = 30
detect_substr = "FAULT_DETECTED"
out_substr = "OUT_MISMATCH"

[replay]
policy = "all"
targets = ["questa_do", "vhdl2008"]

[[safety_goal]]
id = "SG-01"
title = "Demo"

[[requirement]]
id = "REQ-1"
safety_goal = "SG-01"
title = "Reg"
scopes = [".tb_audit.u_dut.r_q"]
role = "functional"
"#;
        let mut db = SourceDb::new();
        let fid = db.load_file(&rtl_path).unwrap();
        let parsed = forkline_syntax::parse(fid, src);
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_audit", &ElabOptions::new()).unwrap();
        let plan = SafetyPlan::parse_toml(plan_toml).unwrap();
        let bundle = build_cert_evidence(&design, Some(&db), &plan, plan_toml.to_owned());

        let bdir = tmp.join("bundle");
        write_evidence_bundle(&bdir, &bundle, &design, Some(&db), "sha_audit", None).unwrap();
        assert!(bdir.join("manifest.sha256").is_file());
        assert!(verify_bundle_integrity_with_opts(&bdir, true).unwrap().ok);

        // 1. Refresh after verify must update checklist.json + dossier.html + manifest.sha256 cleanly!
        let verdicts_doc = Json::obj(vec![
            ("status", Json::from("verified")),
            ("oracle", Json::from("QuestaSim 2025.2")),
            ("replayed", Json::UInt(2)),
            ("matched", Json::UInt(2)),
            ("mismatched", Json::UInt(0)),
            ("verdicts", Json::Array(Vec::new())),
        ]);
        let vp = bdir.join("oracle_verdicts.json");
        std::fs::write(&vp, verdicts_doc.to_string_pretty()).unwrap();
        let vsha = sha256_file(&vp).unwrap();
        let summary = Json::obj(vec![
            ("status", Json::from("verified")),
            ("oracle", Json::from("QuestaSim 2025.2")),
            ("replayed", Json::UInt(2)),
            ("matched", Json::UInt(2)),
            ("mismatched", Json::UInt(0)),
            ("verdicts_sha256", Json::from(vsha)),
        ]);
        refresh_bundle_reports_after_verify(&bdir, &summary).unwrap();
        assert!(std::fs::read_to_string(bdir.join("checklist.json")).unwrap().contains("\"verified\""));
        assert!(std::fs::read_to_string(bdir.join("dossier.html")).unwrap().contains("QuestaSim 2025.2"));
        let post_rep = verify_bundle_integrity_with_opts(&bdir, true).unwrap();
        assert!(post_rep.ok, "post-verify bundle must stay SHA-256 clean: {post_rep:?}");
        assert_eq!(post_rep.oracle_status, "verified");

        // 2. Tamper-by-addition: drop an untracked file into replays/
        let rogue = bdir.join("replays").join("rogue.txt");
        std::fs::write(&rogue, "injected").unwrap();
        let r_extra = verify_bundle_integrity(&bdir).unwrap();
        assert!(!r_extra.ok);
        assert!(r_extra.extra_files.iter().any(|f| f == "replays/rogue.txt"));
        std::fs::remove_file(&rogue).unwrap();

        // 3. Direct manifest.json edit caught by manifest.sha256 AND consistency check!
        let mpath = bdir.join("manifest.json");
        let orig_manifest = std::fs::read_to_string(&mpath).unwrap();
        let tampered_manifest = orig_manifest.replace("\"total_faults\": 2", "\"total_faults\": 999");
        std::fs::write(&mpath, &tampered_manifest).unwrap();
        let r_man = verify_bundle_integrity(&bdir).unwrap();
        assert!(!r_man.ok);
        assert!(r_man.manifest_tampered, "manifest.sha256 must catch manifest edit");
        assert!(
            !r_man.consistency_errors.is_empty(),
            "cross-file consistency check must catch total_faults mismatch"
        );
        std::fs::write(&mpath, &orig_manifest).unwrap();

        // 4. --check-sources catches modified RTL source on disk!
        std::fs::write(&rtl_path, format!("{src}\n-- edited\n")).unwrap();
        let r_src = verify_bundle_integrity_with_opts(&bdir, true).unwrap();
        assert!(!r_src.ok);
        assert!(!r_src.tampered_sources.is_empty());

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn gated_and_falling_edge_vhdl2008_seu_emit_exact_wait_cycles() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dut_edge_gate is
  port (
    i_clk : in  std_logic;
    i_en  : in  std_logic;
    i_d   : in  std_logic_vector(1 downto 0);
    o_g   : out std_logic_vector(1 downto 0);
    o_f   : out std_logic_vector(1 downto 0);
    o_o   : out std_logic_vector(1 downto 0)
  );
end entity;

architecture rtl of dut_edge_gate is
  signal r_gated : std_logic_vector(1 downto 0) := "00";
  signal r_fall  : std_logic_vector(1 downto 0) := "00";
  signal r_once  : std_logic_vector(1 downto 0) := "00";
  signal r_init  : std_logic := '0';
begin
  o_g <= r_gated;
  o_f <= r_fall;
  o_o <= r_once;

  p_gated : process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_en = '1' then
        r_gated <= i_d;
      end if;
      if r_init = '0' then
        r_once <= i_d;
        r_init <= '1';
      end if;
    end if;
  end process;

  p_fall : process(i_clk)
  begin
    if falling_edge(i_clk) then
      r_fall <= i_d;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity tb_edge_gate is end entity;

architecture sim of tb_edge_gate is
  signal clk  : std_logic := '0';
  signal en   : std_logic := '1';
  signal d    : std_logic_vector(1 downto 0) := "10";
  signal og, ofall, oonce : std_logic_vector(1 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut_edge_gate
    port map (i_clk => clk, i_en => en, i_d => d, o_g => og, o_f => ofall, o_o => oonce);
  process
  begin
    -- Rising edges at 5, 15, 25, 35, 45, 55 ns; falling edges at 10, 20, 30, 40, 50 ns.
    wait until rising_edge(clk); -- 5 ns (en=1 -> r_gated & r_once written)
    wait until rising_edge(clk); -- 15 ns (en=1 -> r_gated written)
    en <= '0';                   -- idle across 25 ns and 35 ns!
    wait until rising_edge(clk); -- 25 ns (r_gated NOT written)
    wait until rising_edge(clk); -- 35 ns (r_gated NOT written)
    en <= '1';                   -- re-enabled for 45 ns!
    wait until rising_edge(clk); -- 45 ns (r_gated written!)
    wait until rising_edge(clk); -- 55 ns
    assert og = "10" and ofall = "10" and oonce = "10" report "OUT_MISMATCH" severity error;
    done <= true;
    wait;
  end process;
end architecture;
"#;
        let plan_toml = r#"
[plan]
schema_version = 1
project = "edge_gate"
standard = "both"

[campaign]
top = "tb_edge_gate"
scope = ".tb_edge_gate.u_dut"
include_prefix = "r_"
exclude = ["r_init"]
models = ["seu"]
inject_times_ns = [22]
stop_ns = 70
detect_substr = "FAULT_DETECTED"
out_substr = "OUT_MISMATCH"
coi_prune = false

[replay]
policy = "all"
targets = ["vhdl2008"]

[[safety_goal]]
id = "SG-01"
title = "Edge and gate"

[[requirement]]
id = "REQ-1"
safety_goal = "SG-01"
title = "All"
scopes = [".tb_edge_gate.u_dut.*"]
role = "functional"
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("edge_gate.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_edge_gate", &ElabOptions::new()).unwrap();
        let plan = SafetyPlan::parse_toml(plan_toml).unwrap();
        let bundle = build_cert_evidence(&design, Some(&db), &plan, plan_toml.to_owned());

        let f_gated = bundle
            .faults
            .iter()
            .find(|f| f.row.path.ends_with(".r_gated"))
            .expect("r_gated fault");
        assert!(
            matches!(
                f_gated.seu_release_plan,
                Some(SeuReleasePlan::ClockEdges {
                    falling: false,
                    n_edges: 3,
                    ..
                })
            ),
            "r_gated at 22ns should wait 3 rising edges (25,35,45ns), got {:?}",
            f_gated.seu_release_plan
        );
        let v_gated = emit_vhdl2008_replay_tb(f_gated, &design, &plan).unwrap();
        assert!(v_gated.contains("for fl_e in 1 to 3 loop"), "got:\n{v_gated}");
        assert!(v_gated.contains("wait until rising_edge(a_clk);"), "got:\n{v_gated}");

        let f_fall = bundle
            .faults
            .iter()
            .find(|f| f.row.path.ends_with(".r_fall"))
            .expect("r_fall fault");
        assert!(
            matches!(
                f_fall.seu_release_plan,
                Some(SeuReleasePlan::ClockEdges {
                    falling: true,
                    n_edges: 1,
                    ..
                })
            ),
            "r_fall at 22ns should wait 1 falling edge (30ns), got {:?}",
            f_fall.seu_release_plan
        );
        let v_fall = emit_vhdl2008_replay_tb(f_fall, &design, &plan).unwrap();
        assert!(v_fall.contains("wait until falling_edge(a_clk);"), "got:\n{v_fall}");

        let f_once = bundle
            .faults
            .iter()
            .find(|f| f.row.path.ends_with(".r_once"))
            .expect("r_once fault");
        assert_eq!(
            f_once.seu_release_plan,
            Some(SeuReleasePlan::HoldToEnd),
            "r_once is never overwritten after 22ns -> must HoldToEnd"
        );
        let v_once = emit_vhdl2008_replay_tb(f_once, &design, &plan).unwrap();
        assert!(!v_once.contains("<= release;"), "HoldToEnd must not emit release:\n{v_once}");
    }

    #[test]
    fn masked_force_merges_across_port_links() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity child_cnt is
  port (
    i_clk : in  std_logic;
    o_bus : out unsigned(3 downto 0)
  );
end entity;

architecture rtl of child_cnt is
  signal r_c : unsigned(3 downto 0) := (others => '0');
begin
  o_bus <= r_c;
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_c <= r_c + 1;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_port_mask is end entity;

architecture sim of tb_port_mask is
  signal clk   : std_logic := '0';
  signal s_bus : unsigned(3 downto 0);
begin
  clk <= not clk after 5 ns;
  u_c : entity work.child_cnt port map (i_clk => clk, o_bus => s_bus);
end architecture;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("port_mask.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_port_mask", &ElabOptions::new()).unwrap();
        let sig = *design.path_to_sig.get(".tb_port_mask.s_bus").unwrap();
        let mut sim = Simulator::new(&design);
        sim.run_until(12_000_000); // r_c = 0001 -> s_bus = 0001
        assert_eq!(sim.read_signal_str(sig), "0001");
        // Force bit 3 of s_bus (port_link destination!) to SA1 -> s_bus = 1001
        assert_eq!(
            sim.inject_fault_model(sig, 3, FaultModel::StuckAt1),
            Some(('0', '1'))
        );
        sim.run_until(22_000_000); // child advances r_c to 0010 -> s_bus MUST merge to 1010!
        assert_eq!(
            sim.read_signal_str(sig),
            "1010",
            "sibling bits must propagate across port_links while forced bit stays frozen"
        );
        sim.run_until(32_000_000); // child advances r_c to 0011 -> s_bus MUST merge to 1011!
        assert_eq!(sim.read_signal_str(sig), "1011");
    }

    #[test]
    fn generate_per_element_multi_driver_resolves_without_u_poisoning() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_gen_elem_drv is end entity;

architecture sim of tb_gen_elem_drv is
  signal s_in  : std_logic_vector(0 to 1) := "10";
  signal s_alm : std_logic_vector(0 to 1);
  signal o_or  : std_logic;
begin
  gen_g : for g in 0 to 1 generate
  begin
    s_alm(g) <= s_in(g);
  end generate;
  o_or <= s_alm(0) or s_alm(1);
end architecture;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("gen_elem_drv.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_gen_elem_drv", &ElabOptions::new()).unwrap();
        let mut sim = Simulator::new(&design);
        sim.run_until(10_000_000);
        let alm = *design.path_to_sig.get(".tb_gen_elem_drv.s_alm").unwrap();
        let or_sig = *design.path_to_sig.get(".tb_gen_elem_drv.o_or").unwrap();
        assert_eq!(sim.read_signal_str(alm), "10");
        assert_eq!(sim.read_signal_str(or_sig), "1");
    }

    #[test]
    fn clopper_pearson_bounds_match_exact_binomial_reference() {
        let p95_100 = clopper_pearson_lower(100, 100, 0.95);
        assert!((p95_100 - 0.05_f64.powf(0.01)).abs() < 1e-9, "got {p95_100}");
        let p99_100 = clopper_pearson_lower(100, 100, 0.99);
        assert!((p99_100 - 0.01_f64.powf(0.01)).abs() < 1e-9, "got {p99_100}");

        // General k < n case: verify P(X >= 95 | n=100, p_lower) == 0.05 to 1e-6!
        let p95_95 = clopper_pearson_lower(100, 95, 0.95);
        let tail = binomial_upper_tail(100, 95, p95_95);
        assert!(
            (tail - 0.05).abs() < 1e-6,
            "expected tail=0.05 for p={p95_95}, got {tail}"
        );
        assert_eq!(clopper_pearson_lower(0, 0, 0.95), 0.0);
        assert_eq!(clopper_pearson_lower(50, 0, 0.95), 0.0);
    }

    #[test]
    fn tier3_per_sg_rollups_waivers_coi_spot_check_dual_replay_and_coverage() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dut_t3 is
  port (
    i_clk   : in  std_logic;
    i_d     : in  std_logic_vector(1 downto 0);
    o_q1    : out std_logic_vector(1 downto 0);
    o_q2    : out std_logic_vector(1 downto 0);
    o_alm1  : out std_logic;
    o_alm2  : out std_logic
  );
end entity;

architecture rtl of dut_t3 is
  signal r_sg1_data : std_logic_vector(1 downto 0) := "00";
  signal r_sg1_par  : std_logic := '0';
  signal r_sg1_en   : std_logic := '1';
  signal r_sg2_data : std_logic_vector(1 downto 0) := "00";
  signal r_dead     : std_logic_vector(1 downto 0) := "00";
begin
  o_q1   <= r_sg1_data;
  o_q2   <= r_sg2_data;
  o_alm1 <= ((r_sg1_data(0) xor r_sg1_data(1)) xor r_sg1_par) and r_sg1_en;
  o_alm2 <= '0';

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_sg1_data <= i_d;
      r_sg1_par  <= i_d(0) xor i_d(1);
      r_sg1_en   <= '1';
      r_sg2_data <= i_d;
      r_dead     <= i_d;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity tb_t3 is end entity;

architecture sim of tb_t3 is
  signal clk  : std_logic := '0';
  signal d    : std_logic_vector(1 downto 0) := "10";
  signal q1, q2 : std_logic_vector(1 downto 0);
  signal a1, a2 : std_logic;
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut_t3
    port map (i_clk => clk, i_d => d, o_q1 => q1, o_q2 => q2, o_alm1 => a1, o_alm2 => a2);
  process
  begin
    wait until rising_edge(clk); -- 5 ns
    wait until rising_edge(clk); -- 15 ns
    wait for 3 ns;               -- 18 ns (injection at 17 ns)
    if a1 = '1' then report "PAR_ALARM"; end if;
    if a2 = '1' then report "DUP_ALARM"; end if;
    report "SG1_OUT=" & to_string(q1);
    report "SG2_OUT=" & to_string(q2);
    done <= true;
    wait;
  end process;
end architecture;
"#;
        let plan_toml = r#"
[plan]
schema_version = 1
project = "t3_multi_sg"
standard = "both"
asil = "ASIL-D"
dal = "DAL-A"
spfm_target_pct = 90.0
lfm_target_pct = 80.0

[campaign]
top = "tb_t3"
scope = ".tb_t3.u_dut"
include_prefix = "r_"
models = ["seu", "sa0"]
inject_times_ns = [17]
stop_ns = 30
detect_substr = "PAR_ALARM"
out_substr = "SG1_OUT"
coi_prune = true
causal_chains = "critical"
latent_dual_check = true
attach_coverage = true

[replay]
policy = "all"
coi_spot_check = 2
targets = ["questa_do", "vhdl2008"]

[[safety_goal]]
id = "SG-01"
title = "Protected parity channel"
asil = "ASIL-D"
dal = "DAL-A"
violation_substr = "SG1_OUT"
spfm_target_pct = 95.0
lfm_target_pct = 80.0

[[safety_goal]]
id = "SG-02"
title = "Secondary channel with formal waiver"
asil = "ASIL-B"
dal = "DAL-C"
violation_substr = "SG2_OUT"
spfm_target_pct = 90.0
lfm_target_pct = 60.0

[[safety_mechanism]]
id = "SM-PAR"
title = "Parity checker with enable"
detect_substr = "PAR_ALARM"

[[requirement]]
id = "REQ-SG1-DATA"
safety_goal = "SG-01"
title = "SG1 data reg"
scopes = [".tb_t3.u_dut.r_sg1_data"]
role = "functional"
safety_mechanism = "SM-PAR"

[[requirement]]
id = "REQ-SG1-SM"
safety_goal = "SG-01"
title = "SG1 parity SM regs"
scopes = [".tb_t3.u_dut.r_sg1_par", ".tb_t3.u_dut.r_sg1_en"]
role = "safety_mechanism"
safety_mechanism = "SM-PAR"

[[requirement]]
id = "REQ-SG2-DATA"
safety_goal = "SG-02"
title = "SG2 data reg"
scopes = [".tb_t3.u_dut.r_sg2_data", ".tb_t3.u_dut.r_dead"]
role = "functional"
safety_mechanism = "NONE"

[[waiver]]
id = "W-001"
fault_pattern = ".tb_t3.u_dut.r_sg2_data"
model = "*"
justification = "Mitigated at system level by external watchdog"
approver = "Chief Safety Engineer"
ticket = "SAFE-42"
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("dut_t3.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_t3", &ElabOptions::new()).unwrap();
        let plan = SafetyPlan::parse_toml(plan_toml).unwrap();
        let bundle = build_cert_evidence(&design, Some(&db), &plan, plan_toml.to_owned());

        // 1. Per-SG rollups: 2 safety goals with distinct targets
        assert_eq!(bundle.safety_goal_metrics.len(), 2);
        let sg1 = &bundle.safety_goal_metrics[0];
        let sg2 = &bundle.safety_goal_metrics[1];
        assert_eq!(sg1.id, "SG-01");
        assert!(sg1.detected >= 2, "SG-01 data flips must be detected by PAR_ALARM");
        assert_eq!(sg2.id, "SG-02");
        assert!(sg2.residual >= 2, "SG-02 must detect SG2_OUT violation as residual");
        assert_eq!(sg2.waived_residual, sg2.residual, "W-001 must waive SG-02 residuals");
        assert!(
            sg2.spfm_waived_pct > sg2.spfm_pct,
            "waived SPFM ({}) must exceed raw SPFM ({})",
            sg2.spfm_waived_pct,
            sg2.spfm_pct
        );

        // 2. Smart dual-fault latent confirmation on r_sg1_en (SA0 blinds PAR_ALARM!)
        let en_sa0 = bundle
            .faults
            .iter()
            .find(|f| f.row.path.ends_with(".r_sg1_en") && f.row.model == FaultModel::StuckAt0)
            .expect("r_sg1_en SA0 fault");
        assert_eq!(en_sa0.row.class, FaultClass::Latent);
        assert!(en_sa0.latent_dual_confirmed);
        assert!(en_sa0.dual_questa_do_file.is_some());

        // 3. COI spot-checks sampled into replay selection
        assert_eq!(bundle.coi_spot_check_count, 2);
        assert!(bundle.faults.iter().any(|f| f.is_coi_spot_check && f.replay_selected));

        // 4. Golden TB coverage attached
        assert!(bundle.golden_coverage.is_some());
        assert!(bundle.golden_coverage_json.is_some());

        // 5. Write bundle and verify executable run_all_questa.do, dual .do, coverage, and SHA-256!
        let tmp = std::env::temp_dir().join(format!("forkline_cert_t34_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        write_evidence_bundle(&tmp, &bundle, &design, Some(&db), "t34sha", None).unwrap();

        let run_all = std::fs::read_to_string(tmp.join("replays").join("run_all_questa.do")).unwrap();
        assert!(run_all.contains("onerror { resume }"));
        assert!(run_all.contains("===FL_FAULT_BEGIN GOLDEN==="));
        assert!(run_all.contains("restart -f"));
        assert!(run_all.contains("quit -f"));

        let dual_path = tmp.join(en_sa0.dual_questa_do_file.as_deref().unwrap());
        assert!(dual_path.is_file());
        let dual_txt = std::fs::read_to_string(&dual_path).unwrap();
        assert!(dual_txt.contains("Dual-Fault Latent (MPF-L)"));

        assert!(tmp.join("golden_coverage.json").is_file());
        let html = std::fs::read_to_string(tmp.join("dossier.html")).unwrap();
        assert!(html.contains("Per-Safety-Goal Rollup"));
        assert!(html.contains("Structured Waivers"));
        assert!(html.contains("Golden Testbench Structural Coverage"));
        assert!(html.contains("W-001"));

        let rep = verify_bundle_integrity(&tmp).unwrap();
        assert!(rep.ok, "Tier 3+4 bundle must pass integrity check: {rep:?}");

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn nested_record_array_integer_bitvec_and_wide128_injection() {
        let pkg_src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package pkg_t5 is
  type t_mode is (m_idle, m_run, m_err);
  type t_hdr is record
    valid : std_logic;
    flag  : boolean;
    mode  : t_mode;
  end record;
  type t_lane is record
    hdr  : t_hdr;
    cnt  : natural range 0 to 15;
    data : unsigned(11 downto 8);
    bv   : bit_vector(0 to 3);
  end record;
  type t_lane_arr is array (0 to 1) of t_lane;
  type t_rf is array (0 to 5) of std_logic_vector(1 downto 0);
  type t_soc_regs is record
    lanes : t_lane_arr;
    wide  : std_logic_vector(127 downto 0);
    rf    : t_rf;
  end record;
end package pkg_t5;
"#;
        let dut_src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
library soc_lib;
use soc_lib.pkg_t5.all;

entity dut_t5 is
  port (
    i_clk  : in  std_logic;
    i_val  : in  unsigned(3 downto 0);
    o_sum  : out unsigned(3 downto 0);
    o_hi   : out std_logic;
    o_priv : out std_logic
  );
end entity;

architecture rtl of dut_t5 is
  type t_priv is record
    x : std_logic;
  end record;
  signal r : t_soc_regs := (
    lanes => (others => (
      hdr  => (valid => '1', flag => false, mode => m_idle),
      cnt  => 2,
      data => "0101",
      bv   => "1010"
    )),
    wide => (127 => '1', others => '0'),
    rf   => (others => "01")
  );
  signal priv_r : t_priv := (x => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r.lanes(0).hdr.valid <= '1';
      r.lanes(0).hdr.flag  <= true;
      r.lanes(0).hdr.mode  <= m_run;
      r.lanes(0).cnt       <= to_integer(i_val);
      r.lanes(0).data      <= i_val;
      r.lanes(0).bv        <= "0110";
      r.lanes(1).data      <= i_val + 1;
      r.wide(127)          <= i_val(0);
      r.rf(0)              <= std_logic_vector(i_val(1 downto 0));
      priv_r.x             <= i_val(0);
    end if;
  end process;

  o_sum  <= r.lanes(0).data xor r.lanes(1).data xor to_unsigned(r.lanes(0).cnt, 4)
            when (r.lanes(0).hdr.valid = '1' and r.lanes(0).hdr.mode = m_run and r.lanes(0).bv(0) = '0' and r.lanes(0).hdr.flag)
            else (others => '1');
  o_hi   <= r.wide(127) xor r.rf(0)(0);
  o_priv <= priv_r.x;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_t5 is end entity;

architecture sim of tb_t5 is
  signal clk  : std_logic := '0';
  signal val  : unsigned(3 downto 0) := "0011";
  signal sum  : unsigned(3 downto 0);
  signal hi   : std_logic;
  signal priv : std_logic;
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut_t5
    port map (i_clk => clk, i_val => val, o_sum => sum, o_hi => hi, o_priv => priv);
  process
  begin
    wait until rising_edge(clk); -- 5 ns
    wait until rising_edge(clk); -- 15 ns
    wait for 3 ns;               -- 18 ns
    report "OUT=" & to_string(sum) & ":" & to_string(hi) & ":" & to_string(priv);
    done <= true;
    wait;
  end process;
end architecture;
"#;
        let plan_toml = r#"
[plan]
schema_version = 1
project = "t5_nested_types"
standard = "both"
asil = "ASIL-D"
dal = "DAL-A"

[campaign]
top = "tb_t5"
scope = ".tb_t5.u_dut"
target_mode = "registers"
max_array_elems = 3
models = ["seu", "sa0"]
inject_times_ns = [17]
stop_ns = 30
detect_substr = "NEVER_ALARM"
out_substr = "OUT="
coi_prune = false
causal_chains = "none"

[replay]
policy = "all"
targets = ["questa_do", "vhdl2008"]
"#;
        let mut db = SourceDb::new();
        let fid_p = db.add_file("pkg_t5.vhd", pkg_src.to_owned());
        let fid_d = db.add_file("dut_t5.vhd", dut_src.to_owned());
        let p_p = forkline_syntax::parse(fid_p, pkg_src);
        let p_d = forkline_syntax::parse(fid_d, dut_src);
        assert!(!p_p.diags.has_errors(), "{:?}", p_p.diags.items());
        assert!(!p_d.diags.has_errors(), "{:?}", p_d.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("soc_lib", &p_p.tree, pkg_src);
        ws.add_parsed_file("work", &p_d.tree, dut_src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_t5", &ElabOptions::new()).unwrap();
        let plan = SafetyPlan::parse_toml(plan_toml).unwrap();
        let bundle = build_cert_evidence(&design, Some(&db), &plan, plan_toml.to_owned());

        // 1. Verify nested leaves across all type kinds were discovered & injected!
        let has_path = |suf: &str| bundle.faults.iter().any(|f| f.row.path.ends_with(suf));
        assert!(has_path(".r.lanes(0).hdr.valid"), "missing nested std_logic");
        assert!(has_path(".r.lanes(0).hdr.flag"), "missing nested boolean");
        assert!(has_path(".r.lanes(0).hdr.mode"), "missing nested package enum");
        assert!(has_path(".r.lanes(0).cnt"), "missing nested natural/integer");
        assert!(has_path(".r.lanes(0).data"), "missing nested unsigned(11 downto 8)");
        assert!(has_path(".r.lanes(0).bv"), "missing nested bit_vector(0 to 3)");
        assert!(has_path(".r.wide"), "missing 128-bit std_logic_vector");
        assert!(has_path(".priv_r.x"), "missing architecture-private record leaf");

        // 2. Verify 128-bit vector bit 127 fault is observable (Residual)!
        let wide127 = bundle
            .faults
            .iter()
            .find(|f| f.row.path.ends_with(".r.wide") && f.row.bit == 127 && f.row.model == FaultModel::Seu)
            .expect("wide(127) SEU");
        assert_eq!(wide127.row.vhdl_index, Some(127));
        assert_eq!(wide127.row.class, FaultClass::Undetected);

        // 3. Verify max_array_elems = 3 capped r.rf (6 rows -> 3 distinct rf indices)
        let rf_paths: BTreeSet<&str> = bundle
            .faults
            .iter()
            .filter(|f| f.row.path.contains(".r.rf("))
            .map(|f| f.row.path.as_str())
            .collect();
        assert_eq!(rf_paths.len(), 3, "expected max_array_elems=3, got {rf_paths:?}");

        // 4. Verify Questa .do keeps record dots & VHDL-2008 imports soc_lib.pkg_t5!
        let mode_f = bundle
            .faults
            .iter()
            .find(|f| f.row.path.ends_with(".r.lanes(0).hdr.mode") && f.row.model == FaultModel::Seu)
            .expect("nested enum SEU");
        let qdo = emit_questa_do(mode_f, &design, &plan);
        assert!(
            qdo.contains("{/tb_t5/u_dut/r.lanes(0).hdr.mode}"),
            "Questa path must keep record dots: {qdo}"
        );
        let vtb = emit_vhdl2008_replay_tb(mode_f, &design, &plan).expect("package record vhdl2008");
        assert!(vtb.contains("library soc_lib;"), "{vtb}");
        assert!(vtb.contains("use soc_lib.pkg_t5.all;"), "{vtb}");
        assert!(
            vtb.contains("alias a_sig is << signal .fl_replay_") && vtb.contains(".u_tb.u_dut.r : t_soc_regs >>;"),
            "{vtb}"
        );
        assert!(vtb.contains("a_sig.lanes(0).hdr.mode <= force "), "{vtb}");

        // 5. Verify non-zero-based unsigned(11 downto 8) bit 0 maps to index 8!
        let data_f = bundle
            .faults
            .iter()
            .find(|f| f.row.path.ends_with(".r.lanes(0).data") && f.row.bit == 0 && f.row.model == FaultModel::Seu)
            .expect("nested unsigned(11 downto 8) bit 0");
        assert_eq!(data_f.row.vhdl_index, Some(8));
        let data_qdo = emit_questa_do(data_f, &design, &plan);
        assert!(data_qdo.contains("{/tb_t5/u_dut/r.lanes(0).data(8)}"), "{data_qdo}");

        // 6. Verify architecture-private record replays on Questa .do and skips VHDL-2008 cleanly
        let priv_f = bundle
            .faults
            .iter()
            .find(|f| f.row.path.ends_with(".priv_r.x") && f.row.model == FaultModel::Seu)
            .expect("priv_r.x SEU");
        assert!(priv_f.questa_do_file.is_some());
        assert!(priv_f.vhdl2008_tb_file.is_none());
        assert_eq!(
            priv_f.vhdl2008_skip_reason.as_deref(),
            Some("unsupported_private_type_use_questa_do")
        );

        // 7. Verify masked force sibling preservation: SA0 on r.lanes(0).data(8) lets r.lanes(1).data update!
        let mut sim = Simulator::new(&design);
        sim.set_quiet(true);
        sim.run_until(10_000_000); // 10 ns
        let res = sim.inject_leaf_fault_model(
            data_f.row.sig_id,
            data_f.row.leaf_byte_offset,
            &data_f.row.leaf_kind,
            0,
            FaultModel::StuckAt0,
        );
        assert!(res.is_some());
        sim.run_until(20_000_000); // after 15 ns clock edge updates r.lanes(1).data <= 4 ("0100")
        let lane1_f = bundle
            .faults
            .iter()
            .find(|f| f.row.path.ends_with(".r.lanes(1).data") && f.row.bit == 2)
            .expect("lane 1 data");
        let lane1_bytes = &sim.state.sig_bytes(&design, lane1_f.row.sig_id)
            [lane1_f.row.leaf_byte_offset..lane1_f.row.leaf_byte_offset + 4];
        // "0100" in Logic9: Zero=2, One=3 -> [2, 3, 2, 2]
        assert_eq!(lane1_bytes, &[2, 3, 2, 2], "sibling record field must still update on clock edge!");
    }

    #[test]
    fn target_mode_registers_discovers_non_r_prefixed_flip_flops() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

package pkg_grlib is
  type t_regs is record
    q : std_logic_vector(1 downto 0);
  end record;
end package;

library ieee;
use ieee.std_logic_1164.all;
use work.pkg_grlib.all;

entity dut_grlib is
  port (
    clk : in  std_logic;
    d   : in  std_logic_vector(1 downto 0);
    y   : out std_logic_vector(1 downto 0)
  );
end entity;

architecture rtl of dut_grlib is
  signal r, rin    : t_regs := (q => "00");
  signal state_q   : std_logic := '0';
  signal tx_cnt    : natural range 0 to 3 := 0;
  signal comb_wire : std_logic_vector(1 downto 0);
begin
  comb : process(d, r)
    variable v : t_regs;
  begin
    v := r;
    v.q := d;
    rin <= v;
  end process;

  comb_wire <= r.q xor d;

  regs : process(clk)
  begin
    if rising_edge(clk) then
      r       <= rin;
      state_q <= d(0);
      tx_cnt  <= 1;
    end if;
  end process;

  y <= comb_wire when (state_q = '1' and tx_cnt = 1) else r.q;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity tb_grlib is end entity;

architecture sim of tb_grlib is
  signal clk : std_logic := '0';
  signal d   : std_logic_vector(1 downto 0) := "11";
  signal y   : std_logic_vector(1 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut_grlib port map (clk => clk, d => d, y => y);
  process
  begin
    wait until rising_edge(clk);
    wait for 3 ns;
    report "Y=" & to_string(y);
    done <= true;
    wait;
  end process;
end architecture;
"#;
        let plan_toml = r#"
[plan]
schema_version = 1
project = "t5_reg_discovery"
standard = "iso26262"

[campaign]
top = "tb_grlib"
scope = ".tb_grlib.u_dut"
target_mode = "registers"
models = ["seu"]
inject_times_ns = [7]
stop_ns = 20
detect_substr = "NONE"
out_substr = "Y="
coi_prune = false
causal_chains = "none"
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("dut_grlib.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_grlib", &ElabOptions::new()).unwrap();
        let plan = SafetyPlan::parse_toml(plan_toml).unwrap();
        let bundle = build_cert_evidence(&design, Some(&db), &plan, plan_toml.to_owned());

        let paths: BTreeSet<&str> = bundle.faults.iter().map(|f| f.row.path.as_str()).collect();
        assert!(paths.contains(".tb_grlib.u_dut.r.q"), "missing GRLIB r.q: {paths:?}");
        assert!(paths.contains(".tb_grlib.u_dut.state_q"), "missing state_q: {paths:?}");
        assert!(paths.contains(".tb_grlib.u_dut.tx_cnt"), "missing tx_cnt: {paths:?}");
        assert!(!paths.iter().any(|p| p.contains(".rin")), "combinational rin must be excluded: {paths:?}");
        assert!(!paths.iter().any(|p| p.contains("comb_wire")), "combinational comb_wire must be excluded: {paths:?}");
    }

    #[test]
    fn coi_prune_sound_across_nested_generate_and_internal_asserts() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dut_coi_t5 is
  port (
    i_clk : in  std_logic;
    i_d   : in  std_logic_vector(1 downto 0);
    o_q   : out std_logic_vector(1 downto 0)
  );
end entity;

architecture rtl of dut_coi_t5 is
  signal r_mon  : std_logic := '0';
  signal r_dead : std_logic := '0';
begin
  g_lanes : for g in 0 to 1 generate
    signal r_lane : std_logic := '0';
  begin
    process(i_clk)
    begin
      if rising_edge(i_clk) then
        r_lane <= i_d(g);
      end if;
    end process;
    o_q(g) <= r_lane;
  end generate;

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      r_mon  <= '0';
      r_dead <= i_d(0);
    end if;
  end process;

  -- Internal VHDL assert observes r_mon even though it drives no output port!
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      assert r_mon = '0' report "MON_ASSERT_ALARM" severity warning;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity tb_coi_t5 is end entity;

architecture sim of tb_coi_t5 is
  signal clk  : std_logic := '0';
  signal d    : std_logic_vector(1 downto 0) := "10";
  signal q    : std_logic_vector(1 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut_coi_t5 port map (i_clk => clk, i_d => d, o_q => q);
  process
  begin
    wait until rising_edge(clk); -- 5 ns
    wait until rising_edge(clk); -- 15 ns
    wait for 3 ns;               -- 18 ns
    report "Q=" & to_string(q);
    done <= true;
    wait;
  end process;
end architecture;
"#;
        let plan_toml = r#"
[plan]
schema_version = 1
project = "t5_sound_coi"
standard = "iso26262"

[campaign]
top = "tb_coi_t5"
scope = ".tb_coi_t5.u_dut"
target_mode = "registers"
models = ["seu"]
inject_times_ns = [7]
stop_ns = 25
detect_substr = "MON_ASSERT_ALARM"
out_substr = "Q="
coi_prune = true
causal_chains = "none"
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("dut_coi_t5.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "tb_coi_t5", &ElabOptions::new()).unwrap();
        let plan = SafetyPlan::parse_toml(plan_toml).unwrap();
        let bundle = build_cert_evidence(&design, Some(&db), &plan, plan_toml.to_owned());

        let lane0 = bundle
            .faults
            .iter()
            .find(|f| f.row.path.contains("g_lanes(0)") && f.row.path.ends_with(".r_lane"))
            .expect("g_lanes(0).r_lane must be discovered");
        assert_ne!(
            lane0.row.class,
            FaultClass::PrunedCoi,
            "live register inside for-generate must NOT be pruned by COI"
        );

        let mon = bundle
            .faults
            .iter()
            .find(|f| f.row.path.ends_with(".r_mon"))
            .expect("r_mon must be discovered");
        assert_eq!(
            mon.row.class,
            FaultClass::Detected,
            "register observed by internal VHDL assert must NOT be pruned and must trigger MON_ASSERT_ALARM"
        );

        let dead = bundle
            .faults
            .iter()
            .find(|f| f.row.path.ends_with(".r_dead"))
            .expect("r_dead must be discovered");
        assert_eq!(
            dead.row.class,
            FaultClass::PrunedCoi,
            "genuinely dead register must still be pruned by COI"
        );
    }
}
