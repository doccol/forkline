//! Static Clock-Domain-Crossing (CDC) & Reset Analyzer over [`ElaboratedDesign`].
//!
//! Pure static analysis (no simulation required, zero external dependencies).
//! Matches `probe cdc`'s domain taxonomy so both `forkline cdc` and `probe --sim forkline`
//! share one consistent crossing & finding schema.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use forkline_base::Json;
use forkline_hir::PortMode;

use crate::model::{DriverEdge, ElaboratedDesign, InstId, ValueLayout};

/// Configuration for [`analyze_cdc`].
#[derive(Clone, Debug, Default)]
pub struct CdcConfig {
    /// Glob patterns (`*`, `?`) of destination paths or finding targets to waive/ignore.
    pub ignore_globs: Vec<String>,
    /// Also flag top-level non-clock/non-reset input ports sampled without a 2-FF synchronizer.
    pub check_async_inputs: bool,
    /// Groups of synchronous / integer-ratio related clocks (e.g. `[["sclk", "eclk"]]`).
    /// Crossings between clocks in the same group are classified as `OkRelatedClock`.
    pub related_clock_groups: Vec<Vec<String>>,
    /// Source-file line waivers extracted from `-- forkline cdc_waive` RTL comments: `(file_suffix, line)`.
    pub line_waives: Vec<(String, u32)>,
}

impl CdcConfig {
    /// Parse a colon- or comma-separated related clock spec (`"sclk:eclk"` or `"a,b,c"`)
    /// and add it to `self.related_clock_groups`.
    pub fn add_related_clock_spec(&mut self, spec: &str) {
        let sep = if spec.contains(':') { ':' } else { ',' };
        let grp: Vec<String> = spec
            .split(sep)
            .map(|s| s.trim().to_ascii_lowercase())
            .filter(|s| !s.is_empty())
            .collect();
        if grp.len() >= 2 {
            self.related_clock_groups.push(grp);
        }
    }

    /// Ingest a practical `.sdc` / `.pdc` subset (`create_clock`, `create_generated_clock`,
    /// `set_clock_groups`, `set_false_path`) into `related_clock_groups` and `ignore_globs`.
    pub fn apply_sdc_text(&mut self, text: &str) {
        parse_sdc_into_cdc(text, self);
    }

    /// Scan VHDL source text for `-- forkline cdc_waive` / `-- forkline: cdc_waive` comments
    /// and register line waivers for both the comment line and the immediately following code line.
    pub fn collect_inline_waives(&mut self, file_name: &str, text: &str) {
        let norm_file = file_name.replace('\\', "/").to_ascii_lowercase();
        let lines: Vec<&str> = text.lines().collect();
        for (idx, line) in lines.iter().enumerate() {
            if let Some(pos) = line.find("--") {
                let comment = line[pos + 2..].trim().to_ascii_lowercase();
                if comment.starts_with("forkline cdc_waive")
                    || comment.starts_with("forkline: cdc_waive")
                    || comment.starts_with("forkline:cdc_waive")
                {
                    let lno = (idx + 1) as u32;
                    self.line_waives.push((norm_file.clone(), lno));
                    // If the pragma is on a standalone comment line, also waive the next non-blank line.
                    if line[..pos].trim().is_empty() {
                        for (j, nxt) in lines.iter().enumerate().skip(idx + 1) {
                            let nt = nxt.trim();
                            if !nt.is_empty() && !nt.starts_with("--") {
                                self.line_waives.push((norm_file.clone(), (j + 1) as u32));
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Classification of a cross-domain crossing or reset/async finding.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum CdcClass {
    OkSync,
    OkGray,
    OkQualified,
    OkMemory,
    OkRelatedClock,
    Unsynchronized,
    Multibit,
    GlitchSync,
    Reconvergence,
    GlitchReset,
    AsyncInput,
}

impl CdcClass {
    pub fn as_str(self) -> &'static str {
        match self {
            CdcClass::OkSync => "ok_sync",
            CdcClass::OkGray => "ok_gray",
            CdcClass::OkQualified => "ok_qualified",
            CdcClass::OkMemory => "ok_memory",
            CdcClass::OkRelatedClock => "ok_related_clock",
            CdcClass::Unsynchronized => "unsynchronized",
            CdcClass::Multibit => "multibit",
            CdcClass::GlitchSync => "glitch_sync",
            CdcClass::Reconvergence => "reconvergence",
            CdcClass::GlitchReset => "glitch_reset",
            CdcClass::AsyncInput => "async_input",
        }
    }

    pub fn is_finding(self) -> bool {
        matches!(
            self,
            CdcClass::Unsynchronized
                | CdcClass::Multibit
                | CdcClass::GlitchSync
                | CdcClass::Reconvergence
                | CdcClass::GlitchReset
                | CdcClass::AsyncInput
        )
    }

    pub fn severity(self) -> &'static str {
        match self {
            CdcClass::OkSync
            | CdcClass::OkGray
            | CdcClass::OkQualified
            | CdcClass::OkMemory
            | CdcClass::OkRelatedClock => "ok",
            CdcClass::AsyncInput => "warning",
            _ => "error",
        }
    }
}

/// Summary of one discovered clock domain.
#[derive(Clone, Debug)]
pub struct CdcDomain {
    pub root_clock: String,
    pub register_count: usize,
}

/// One analyzed crossing (either safe or a finding).
#[derive(Clone, Debug)]
pub struct CdcCrossing {
    pub class: CdcClass,
    pub src_path: String,
    pub src_domain: String,
    pub dst_path: String,
    pub dst_domain: String,
    pub width: usize,
    pub file: String,
    pub line: u32,
    pub detail: String,
}

/// Complete static CDC analysis report.
#[derive(Clone, Debug)]
pub struct CdcReport {
    pub top: String,
    pub domains: Vec<CdcDomain>,
    pub register_count: usize,
    pub crossings: Vec<CdcCrossing>,
    pub findings: Vec<CdcCrossing>,
    pub waived: usize,
    pub ok: bool,
}

impl CdcReport {
    pub fn to_json(&self) -> Json {
        let domains_json = self
            .domains
            .iter()
            .map(|d| {
                Json::obj(vec![
                    ("clock", Json::from(d.root_clock.as_str())),
                    ("registers", Json::from(d.register_count)),
                ])
            })
            .collect();
        let crossing_to_json = |c: &CdcCrossing| {
            Json::obj(vec![
                ("class", Json::from(c.class.as_str())),
                ("severity", Json::from(c.class.severity())),
                ("src", Json::from(c.src_path.as_str())),
                ("src_domain", Json::from(c.src_domain.as_str())),
                ("dst", Json::from(c.dst_path.as_str())),
                ("dst_domain", Json::from(c.dst_domain.as_str())),
                ("width", Json::from(c.width)),
                ("file", Json::from(c.file.as_str())),
                ("line", Json::from(c.line)),
                ("detail", Json::from(c.detail.as_str())),
            ])
        };
        let crossings_json = self.crossings.iter().map(crossing_to_json).collect();
        let findings_json = self.findings.iter().map(crossing_to_json).collect();

        let mut counts: BTreeMap<&'static str, usize> = BTreeMap::new();
        for c in &self.crossings {
            *counts.entry(c.class.as_str()).or_insert(0) += 1;
        }
        let summary_counts = Json::obj(
            counts
                .into_iter()
                .map(|(k, v)| (k, Json::from(v)))
                .collect(),
        );

        Json::obj(vec![
            ("ok", Json::Bool(self.ok)),
            ("top", Json::from(self.top.as_str())),
            ("registers", Json::from(self.register_count)),
            ("domains", Json::Array(domains_json)),
            ("crossings_total", Json::from(self.crossings.len())),
            ("findings_total", Json::from(self.findings.len())),
            ("waived", Json::from(self.waived)),
            ("counts", summary_counts),
            ("findings", Json::Array(findings_json)),
            ("crossings", Json::Array(crossings_json)),
        ])
    }

    pub fn format_human(&self) -> String {
        use std::fmt::Write as _;
        let mut s = String::new();
        let status = if self.ok { "PASS" } else { "FAIL" };
        let _ = writeln!(
            s,
            "forkline cdc `{}` [{}]: {} domains, {} registers, {} crossings, {} findings ({} waived)",
            self.top,
            status,
            self.domains.len(),
            self.register_count,
            self.crossings.len(),
            self.findings.len(),
            self.waived
        );
        for d in &self.domains {
            let _ = writeln!(s, "  domain {:<36} ({} regs)", d.root_clock, d.register_count);
        }
        for f in &self.findings {
            let loc = if f.file.is_empty() {
                String::new()
            } else {
                format!(" [{}:{}]", f.file, f.line)
            };
            let _ = writeln!(
                s,
                "  [{}] {:<15} {} ({}) -> {} ({}) w={}{}: {}",
                f.class.severity().to_ascii_uppercase(),
                f.class.as_str(),
                f.src_path,
                f.src_domain,
                f.dst_path,
                f.dst_domain,
                f.width,
                loc,
                f.detail
            );
        }
        s
    }
}

#[derive(Clone, Debug)]
struct RegInfo<'a> {
    path: String,
    inst: InstId,
    domain: String,
    aresets: BTreeSet<String>,
    assigns: Vec<&'a DriverEdge>,
    width: usize,
    is_memory: bool,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
enum SourceNode {
    Reg { path: String, domain: String },
    Mem { path: String, domain: String },
    Input { path: String },
}

struct Analyzer<'a> {
    design: &'a ElaboratedDesign,
    top_prefix: String,
    top_is_tb: bool,
    drivers_by_target: HashMap<String, Vec<&'a DriverEdge>>,
    regs: BTreeMap<String, RegInfo<'a>>,
    up_cache: HashMap<String, String>,
    src_cache: HashMap<String, (BTreeSet<SourceNode>, bool)>,
    /// Destination path -> source domains synchronized cleanly by this register (stage-2+ only).
    synced_regs: HashMap<String, BTreeSet<String>>,
    /// Synchronized stage-2+ register -> canonical synchronizer root (stage-1 or shift-reg path).
    sync_root: HashMap<String, String>,
    /// Groups of synchronous / related clocks (from CLI, manifest, SDC, and auto-detected dividers).
    related_groups: Vec<Vec<String>>,
    /// Signals tagged with `attribute forkline_cdc_waive` or `async_reg` in VHDL RTL.
    attr_waived_sigs: HashSet<String>,
}

/// Run static Clock-Domain-Crossing analysis over `design`.
pub fn analyze_cdc(design: &ElaboratedDesign, cfg: &CdcConfig) -> CdcReport {
    let top_inst = &design.instances[design.top.0 as usize];
    let top_has_inputs = top_inst
        .ports
        .iter()
        .any(|p| matches!(p.mode, PortMode::In | PortMode::InOut));
    let top_prefix = top_inst.path.to_ascii_lowercase();

    let mut drivers_by_target: HashMap<String, Vec<&DriverEdge>> = HashMap::new();
    for d in &design.drivers {
        drivers_by_target
            .entry(d.target_path.to_ascii_lowercase())
            .or_default()
            .push(d);
    }

    let mut analyzer = Analyzer {
        design,
        top_prefix,
        top_is_tb: !top_has_inputs,
        drivers_by_target,
        regs: BTreeMap::new(),
        up_cache: HashMap::new(),
        src_cache: HashMap::new(),
        synced_regs: HashMap::new(),
        sync_root: HashMap::new(),
        related_groups: cfg.related_clock_groups.clone(),
        attr_waived_sigs: HashSet::new(),
    };
    analyzer.collect_divider_clock_groups();
    analyzer.collect_rtl_attr_waives();
    analyzer.collect_regs();

    // Pre-identify single-stage and 2-FF synchronizers for qualification & reconvergence checks.
    let mut raw_crossings: Vec<CdcCrossing> = Vec::new();
    let mut seen_keys: HashSet<(String, String, String)> = HashSet::new();

    // First pass: classify all cross-domain register-to-register / memory-to-register crossings.
    let reg_paths: Vec<String> = analyzer.regs.keys().cloned().collect();
    // Identify 2-FF sync stages so we know which registers act as synchronizer outputs.
    let mut sync_stage1_to_stage2: HashMap<String, Vec<String>> = HashMap::new();
    for dst_path in &reg_paths {
        if let Some(copy_src) = analyzer.simple_copy_source(dst_path) {
            let dst_dom = analyzer.regs[dst_path].domain.clone();
            if let Some(src_reg) = analyzer.regs.get(&copy_src)
                && src_reg.domain == dst_dom && copy_src != *dst_path {
                    sync_stage1_to_stage2
                        .entry(copy_src)
                        .or_default()
                        .push(dst_path.clone());
                }
        }
    }

    // Track which signals are synchronized outputs from which source domain.
    // Note: ONLY stage-2+ FFs (and shift-register synchronizers) enter `synced_regs`;
    // the metastable stage-1 FF of a 2-FF chain is recorded in `stage1_unsynced` so any
    // downstream tap of stage-1 (logic, FF, qualifier, or output port) is flagged!
    let mut stage1_unsynced: HashMap<String, (String, String)> = HashMap::new();
    for dst_path in &reg_paths {
        let reg = analyzer.regs[dst_path].clone();
        let mut cross_srcs: BTreeSet<(String, String, bool, bool)> = BTreeSet::new();
        for a in &reg.assigns {
            if analyzer.is_const_or_literal_reset_branch(&reg, a) {
                continue;
            }
            for rhs_local in &a.rhs {
                let net = analyzer.qualify_in_inst(reg.inst, rhs_local);
                let (srcs, comb) = analyzer.trace_sources(&net, &mut HashSet::new());
                for sn in srcs {
                    if let SourceNode::Reg { path, domain } = sn {
                        if domain != reg.domain && !analyzer.domains_are_related(&domain, &reg.domain) {
                            cross_srcs.insert((path, domain, comb, false));
                        }
                    } else if let SourceNode::Mem { path, domain } = sn
                        && domain != reg.domain
                        && !analyzer.domains_are_related(&domain, &reg.domain)
                    {
                        cross_srcs.insert((path, domain, comb, true));
                    }
                }
            }
        }

        if cross_srcs.len() == 1 {
            let (src_path, src_dom, comb, is_mem) = cross_srcs.iter().next().unwrap().clone();
            if !is_mem && !comb {
                let is_2ff_chain = sync_stage1_to_stage2.contains_key(dst_path)
                    && analyzer.simple_copy_source(dst_path).is_some();
                let is_shift_2ff = analyzer.is_shift_reg_synchronizer(&reg, &src_path);
                if is_2ff_chain {
                    stage1_unsynced.insert(dst_path.clone(), (src_path, src_dom.clone()));
                    let mut work: Vec<String> = sync_stage1_to_stage2[dst_path].clone();
                    let mut visited_stages: HashSet<String> = HashSet::new();
                    while let Some(sn_path) = work.pop() {
                        if !visited_stages.insert(sn_path.clone()) {
                            continue;
                        }
                        analyzer
                            .synced_regs
                            .entry(sn_path.clone())
                            .or_default()
                            .insert(src_dom.clone());
                        analyzer
                            .sync_root
                            .entry(sn_path.clone())
                            .or_insert_with(|| dst_path.clone());
                        if let Some(next_stages) = sync_stage1_to_stage2.get(&sn_path) {
                            work.extend(next_stages.iter().cloned());
                        }
                    }
                } else if is_shift_2ff {
                    analyzer
                        .synced_regs
                        .entry(dst_path.clone())
                        .or_default()
                        .insert(src_dom.clone());
                    analyzer
                        .sync_root
                        .entry(dst_path.clone())
                        .or_insert_with(|| dst_path.clone());
                }
            }
        }
    }

    // Propagate single-root derived synchronizer registers (e.g. io_sync r_Rise / r_Fall
    // edge detectors driven exclusively by stage-2+ flops of a single synchronizer root).
    for _ in 0..4 {
        let mut changed = false;
        for dst_path in &reg_paths {
            if analyzer.synced_regs.contains_key(dst_path)
                || stage1_unsynced.contains_key(dst_path)
            {
                continue;
            }
            let reg = analyzer.regs[dst_path].clone();
            if reg.width > 1 {
                continue;
            }
            let mut valid = true;
            let mut roots: BTreeSet<String> = BTreeSet::new();
            let mut doms: BTreeSet<String> = BTreeSet::new();
            for a in &reg.assigns {
                if analyzer.is_const_or_literal_reset_branch(&reg, a) {
                    continue;
                }
                let mut nets: Vec<String> = Vec::new();
                for rhs_local in &a.rhs {
                    nets.push(analyzer.qualify_in_inst(reg.inst, rhs_local));
                }
                for cond_local in &a.cond {
                    if !is_reset_name(cond_local, &reg.aresets) {
                        nets.push(analyzer.qualify_in_inst(reg.inst, cond_local));
                    }
                }
                for net in &nets {
                    let (srcs, _) = analyzer.trace_sources(net, &mut HashSet::new());
                    for sn in srcs {
                        match sn {
                            SourceNode::Reg { path, domain } => {
                                if path == *dst_path {
                                    continue;
                                }
                                if domain != reg.domain || stage1_unsynced.contains_key(&path) {
                                    valid = false;
                                    break;
                                }
                                if let Some(src_doms) = analyzer.synced_regs.get(&path).cloned() {
                                    let root = analyzer
                                        .sync_root
                                        .get(&path)
                                        .cloned()
                                        .unwrap_or_else(|| path.clone());
                                    roots.insert(root);
                                    doms.extend(src_doms);
                                } else {
                                    valid = false;
                                    break;
                                }
                            }
                            SourceNode::Mem { .. } => {
                                valid = false;
                                break;
                            }
                            SourceNode::Input { path } => {
                                if !is_clock_or_reset(&path) {
                                    valid = false;
                                    break;
                                }
                            }
                        }
                    }
                    if !valid {
                        break;
                    }
                }
                if !valid {
                    break;
                }
            }
            if valid && roots.len() == 1 && !doms.is_empty() {
                let single_root = roots.into_iter().next().unwrap();
                analyzer.synced_regs.insert(dst_path.clone(), doms);
                analyzer.sync_root.insert(dst_path.clone(), single_root);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Second pass: full classification of register crossings.
    for dst_path in &reg_paths {
        let reg = analyzer.regs[dst_path].clone();
        for a in &reg.assigns {
            if analyzer.is_const_or_literal_reset_branch(&reg, a) {
                continue;
            }
            let assign_has_comb_ops = driver_has_logic_ops(a);
            let mut local_inputs: Vec<(String, bool)> = Vec::new();
            for rhs_local in &a.rhs {
                local_inputs.push((analyzer.qualify_in_inst(reg.inst, rhs_local), false));
            }
            for cond_local in &a.cond {
                if !is_reset_name(cond_local, &reg.aresets) {
                    local_inputs.push((analyzer.qualify_in_inst(reg.inst, cond_local), true));
                }
            }

            // Collect synchronized origins feeding this register (for reconvergence check).
            let mut sync_origins_by_domain: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

            for (net, is_cond) in &local_inputs {
                let (srcs, via_comb) = analyzer.trace_sources(net, &mut HashSet::new());
                let comb_before_dst = via_comb || (!is_cond && a.rhs.len() > 1 && assign_has_comb_ops);

                for sn in srcs {
                    match sn {
                        SourceNode::Mem { path, domain } if domain != reg.domain => {
                            let key = (path.clone(), dst_path.clone(), "mem".to_owned());
                            if seen_keys.insert(key) {
                                raw_crossings.push(CdcCrossing {
                                    class: CdcClass::OkMemory,
                                    src_path: path.clone(),
                                    src_domain: domain,
                                    dst_path: dst_path.clone(),
                                    dst_domain: reg.domain.clone(),
                                    width: analyzer.signal_width(&path),
                                    file: a.file.clone(),
                                    line: a.line,
                                    detail: "dual-clock memory array read (pointer protocol assumed)".to_owned(),
                                });
                            }
                        }
                        SourceNode::Reg { path, domain } if domain != reg.domain => {
                            let key = (path.clone(), dst_path.clone(), "reg".to_owned());
                            if !seen_keys.insert(key) {
                                continue;
                            }
                            let src_width = analyzer.signal_width(&path);
                            if analyzer.domains_are_related(&domain, &reg.domain) {
                                raw_crossings.push(CdcCrossing {
                                    class: CdcClass::OkRelatedClock,
                                    src_path: path.clone(),
                                    src_domain: domain,
                                    dst_path: dst_path.clone(),
                                    dst_domain: reg.domain.clone(),
                                    width: src_width,
                                    file: a.file.clone(),
                                    line: a.line,
                                    detail: "synchronous / integer-ratio related clock domains".to_owned(),
                                });
                                continue;
                            }
                            let src_is_metastable_s1 = stage1_unsynced.contains_key(&path);
                            let is_2ff_chain = !src_is_metastable_s1
                                && sync_stage1_to_stage2.contains_key(dst_path)
                                && analyzer.simple_copy_source(dst_path).is_some();
                            let is_shift_2ff = !src_is_metastable_s1
                                && analyzer.is_shift_reg_synchronizer(&reg, &path);
                            let has_2ff = is_2ff_chain || is_shift_2ff;
                            let qualified = !src_is_metastable_s1
                                && analyzer.is_qualified_by_sync(a, &reg, &domain);

                            let (class, detail) = if comb_before_dst && has_2ff {
                                (
                                    CdcClass::GlitchSync,
                                    "combinational logic in source domain feeds synchronizer input".to_owned(),
                                )
                            } else if has_2ff && src_width <= 1 {
                                (
                                    CdcClass::OkSync,
                                    "1-bit signal synchronized via 2-FF chain".to_owned(),
                                )
                            } else if has_2ff && analyzer.is_gray_encoded(&path) {
                                (
                                    CdcClass::OkGray,
                                    "multi-bit Gray-coded bus synchronized via 2-FF chain".to_owned(),
                                )
                            } else if qualified {
                                (
                                    CdcClass::OkQualified,
                                    "captured under synchronized qualifier/enable in destination domain".to_owned(),
                                )
                            } else if src_width > 1 {
                                (
                                    CdcClass::Multibit,
                                    format!(
                                        "{src_width}-bit bus crosses clock domains without Gray encoding or synchronized qualifier"
                                    ),
                                )
                            } else if comb_before_dst {
                                (
                                    CdcClass::GlitchSync,
                                    "combinational source-domain logic crosses directly into destination register".to_owned(),
                                )
                            } else {
                                (
                                    CdcClass::Unsynchronized,
                                    "1-bit signal crosses clock domains without a 2-FF synchronizer".to_owned(),
                                )
                            };

                            raw_crossings.push(CdcCrossing {
                                class,
                                src_path: path,
                                src_domain: domain,
                                dst_path: dst_path.clone(),
                                dst_domain: reg.domain.clone(),
                                width: src_width,
                                file: a.file.clone(),
                                line: a.line,
                                detail,
                            });
                        }
                        SourceNode::Reg { path, domain } if domain == reg.domain => {
                            if let Some((_orig_src, orig_dom)) = stage1_unsynced.get(&path) {
                                let is_legit_stage2 = !via_comb
                                    && !*is_cond
                                    && !assign_has_comb_ops
                                    && a.rhs.len() == 1
                                    && sync_stage1_to_stage2
                                        .get(&path)
                                        .is_some_and(|v| v.contains(dst_path));
                                if !is_legit_stage2 {
                                    let key =
                                        (path.clone(), dst_path.clone(), "s1_tap".to_owned());
                                    if seen_keys.insert(key) {
                                        raw_crossings.push(CdcCrossing {
                                            class: CdcClass::Unsynchronized,
                                            src_path: path.clone(),
                                            src_domain: orig_dom.clone(),
                                            dst_path: dst_path.clone(),
                                            dst_domain: reg.domain.clone(),
                                            width: analyzer.signal_width(&path),
                                            file: a.file.clone(),
                                            line: a.line,
                                            detail: "metastable first-stage synchronizer register tapped before stage-2 synchronization".to_owned(),
                                        });
                                    }
                                }
                            }
                            if let Some(orig_doms) = analyzer.synced_regs.get(&path) {
                                let origin_id = analyzer
                                    .sync_root
                                    .get(&path)
                                    .cloned()
                                    .unwrap_or_else(|| path.clone());
                                for orig_dom in orig_doms {
                                    if orig_dom != &reg.domain {
                                        sync_origins_by_domain
                                            .entry(orig_dom.clone())
                                            .or_default()
                                            .insert(origin_id.clone());
                                    }
                                }
                            }
                        }
                        SourceNode::Input { path }
                            if cfg.check_async_inputs
                                && analyzer.is_top_input_port(&path)
                                && !is_clock_or_reset(&path) =>
                        {
                            let is_2ff_chain = sync_stage1_to_stage2.contains_key(dst_path)
                                && analyzer.simple_copy_source(dst_path).is_some();
                            let is_shift_2ff = analyzer.is_shift_reg_synchronizer(&reg, &path);
                            if !is_2ff_chain && !is_shift_2ff {
                                let key = (path.clone(), dst_path.clone(), "async_in".to_owned());
                                if seen_keys.insert(key) {
                                    raw_crossings.push(CdcCrossing {
                                        class: CdcClass::AsyncInput,
                                        src_path: path.clone(),
                                        src_domain: "async_input".to_owned(),
                                        dst_path: dst_path.clone(),
                                        dst_domain: reg.domain.clone(),
                                        width: analyzer.signal_width(&path),
                                        file: a.file.clone(),
                                        line: a.line,
                                        detail: "top-level input sampled in clocked process without 2-FF synchronizer".to_owned(),
                                    });
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }

            // Reconvergence check: >=2 distinct synchronized bits from same source domain combined in one register.
            for (orig_dom, sync_sigs) in sync_origins_by_domain {
                if sync_sigs.len() >= 2 && !analyzer.synced_regs.contains_key(dst_path) {
                    let joined: Vec<String> = sync_sigs.into_iter().collect();
                    let src_desc = joined.join(", ");
                    let key = (src_desc.clone(), dst_path.clone(), "reconv".to_owned());
                    if seen_keys.insert(key) {
                        raw_crossings.push(CdcCrossing {
                            class: CdcClass::Reconvergence,
                            src_path: src_desc,
                            src_domain: orig_dom,
                            dst_path: dst_path.clone(),
                            dst_domain: reg.domain.clone(),
                            width: reg.width,
                            file: a.file.clone(),
                            line: a.line,
                            detail: "multiple independently synchronized signals from the same source domain recombine".to_owned(),
                        });
                    }
                }
            }
        }

        // Glitch-reset check: async reset driven by combinational logic.
        for rst_local in &reg.aresets {
            let rst_net = analyzer.qualify_in_inst(reg.inst, rst_local);
            let (rst_srcs, rst_comb) = analyzer.trace_sources(&rst_net, &mut HashSet::new());
            if rst_comb || rst_srcs.len() > 1 {
                let key = (rst_net.clone(), dst_path.clone(), "glitch_rst".to_owned());
                if seen_keys.insert(key) {
                    let (file, line) = reg
                        .assigns
                        .iter()
                        .find(|a| a.areset.as_deref() == Some(rst_local.as_str()))
                        .map(|a| (a.file.clone(), a.line))
                        .unwrap_or_default();
                    raw_crossings.push(CdcCrossing {
                        class: CdcClass::GlitchReset,
                        src_path: rst_net,
                        src_domain: "async_reset".to_owned(),
                        dst_path: dst_path.clone(),
                        dst_domain: reg.domain.clone(),
                        width: 1,
                        file,
                        line,
                        detail: "asynchronous reset is driven by combinational logic (glitch risk)".to_owned(),
                    });
                }
            }
        }
    }

    // Check top-level output ports for direct/combinational taps of metastable stage-1 FFs.
    if !stage1_unsynced.is_empty() {
        let top_ports: Vec<(String, u32)> = design.instances[design.top.0 as usize]
            .ports
            .iter()
            .filter(|p| matches!(p.mode, PortMode::Out | PortMode::InOut | PortMode::Buffer))
            .map(|p| {
                (
                    format!("{}.{}", analyzer.top_prefix, p.name.to_ascii_lowercase()),
                    p.line,
                )
            })
            .collect();
        for (port_net, port_line) in top_ports {
            let (srcs, _) = analyzer.trace_sources(&port_net, &mut HashSet::new());
            for sn in srcs {
                if let SourceNode::Reg { path, domain } = sn
                    && let Some((_orig_src, orig_dom)) = stage1_unsynced.get(&path)
                {
                    let key = (path.clone(), port_net.clone(), "s1_out_tap".to_owned());
                    if seen_keys.insert(key) {
                        let file = analyzer
                            .drivers_by_target
                            .get(&port_net)
                            .and_then(|v| v.first())
                            .map(|d| d.file.clone())
                            .unwrap_or_default();
                        let line = analyzer
                            .drivers_by_target
                            .get(&port_net)
                            .and_then(|v| v.first())
                            .map(|d| d.line)
                            .unwrap_or(port_line);
                        raw_crossings.push(CdcCrossing {
                            class: CdcClass::Unsynchronized,
                            src_path: path.clone(),
                            src_domain: orig_dom.clone(),
                            dst_path: port_net.clone(),
                            dst_domain: domain,
                            width: analyzer.signal_width(&path),
                            file,
                            line,
                            detail: "metastable first-stage synchronizer register tapped to output port before stage-2 synchronization".to_owned(),
                        });
                    }
                }
            }
        }
    }

    // Apply ignore/waiver globs, inline RTL comment pragmas, and VHDL attribute waivers.
    let mut crossings = Vec::new();
    let mut findings = Vec::new();
    let mut waived = 0usize;
    for c in raw_crossings {
        let norm_file = c.file.replace('\\', "/").to_ascii_lowercase();
        let line_waived = !norm_file.is_empty()
            && cfg.line_waives.iter().any(|(wf, wl)| {
                *wl == c.line
                    && (norm_file == *wf
                        || norm_file.ends_with(&format!("/{wf}"))
                        || wf.ends_with(&format!("/{norm_file}")))
            });
        let dst_leaf = c.dst_path.rsplit('.').next().unwrap_or(&c.dst_path);
        let src_leaf = c.src_path.rsplit('.').next().unwrap_or(&c.src_path);
        let attr_waived = analyzer.attr_waived_sigs.contains(dst_leaf)
            || analyzer.attr_waived_sigs.contains(src_leaf);
        let is_waived = c.class.is_finding()
            && (line_waived
                || attr_waived
                || cfg.ignore_globs.iter().any(|g| {
                    glob_match(g, &c.dst_path)
                        || glob_match(g, &c.src_path)
                        || glob_match(g, c.class.as_str())
                }));
        if is_waived {
            waived += 1;
            continue;
        }
        if c.class.is_finding() {
            findings.push(c.clone());
        }
        crossings.push(c);
    }

    // Aggregate domains.
    let mut dom_counts: BTreeMap<String, usize> = BTreeMap::new();
    for r in analyzer.regs.values() {
        *dom_counts.entry(r.domain.clone()).or_insert(0) += 1;
    }
    let domains: Vec<CdcDomain> = dom_counts
        .into_iter()
        .map(|(root_clock, register_count)| CdcDomain {
            root_clock,
            register_count,
        })
        .collect();

    let ok = !findings.iter().any(|f| f.class.severity() == "error");

    CdcReport {
        top: design.top_name.clone(),
        domains,
        register_count: analyzer.regs.len(),
        crossings,
        findings,
        waived,
        ok,
    }
}

impl<'a> Analyzer<'a> {
    fn is_top_input_port(&self, path: &str) -> bool {
        let Some(&sid) = self.design.path_to_sig.get(&path.to_ascii_lowercase()) else {
            return false;
        };
        let sig = self.design.signal(sid);
        sig.inst == self.design.top
            && sig.is_port
            && matches!(sig.port_mode, Some(PortMode::In | PortMode::InOut))
    }

    fn is_tb_net(&self, path: &str) -> bool {
        if !self.top_is_tb {
            return false;
        }
        match path.rsplit_once('.') {
            Some((parent, _)) => parent.is_empty() || parent == self.top_prefix,
            None => true,
        }
    }

    fn signal_width(&self, path: &str) -> usize {
        if let Some(&sid) = self.design.path_to_sig.get(path) {
            let s = self.design.signal(sid);
            if let Some(w) = s.width {
                return w.max(1);
            }
            return match &s.layout {
                ValueLayout::Logic9 => 1,
                ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9) => {
                    s.state_bytes.max(1)
                }
                _ => 1,
            };
        }
        1
    }

    fn is_memory_signal(&self, path: &str) -> bool {
        if let Some(&sid) = self.design.path_to_sig.get(path) {
            let s = self.design.signal(sid);
            if let ValueLayout::Array { elem, .. } = &s.layout {
                return matches!(**elem, ValueLayout::Array { .. });
            }
        }
        false
    }

    /// Qualify a local identifier inside `inst`, walking enclosing `if/for ... generate`
    /// scopes so parent-architecture clocks/resets/signals collapse to their canonical path!
    fn qualify_in_inst(&self, inst: InstId, local: &str) -> String {
        let low = local.to_ascii_lowercase();
        if low.starts_with('.') {
            return low;
        }
        if let Some(sym) = self.design.interner.lookup_vhdl(&low)
            && let Some(sid) = self.design.resolve_signal(inst, sym)
        {
            return self.design.signal(sid).path.to_ascii_lowercase();
        }
        let mut cur = inst;
        loop {
            let inst_obj = &self.design.instances[cur.0 as usize];
            let cand = format!("{}.{low}", inst_obj.path.to_ascii_lowercase());
            if self.is_non_const_net(&cand) {
                return cand;
            }
            if !inst_obj.is_generate_scope {
                break;
            }
            let Some(p) = inst_obj.parent else {
                break;
            };
            cur = p;
        }
        format!(
            "{}.{low}",
            self.design.instances[inst.0 as usize]
                .path
                .to_ascii_lowercase()
        )
    }

    /// Auto-detect synchronous clock-divider primitives (`ECLKDIV`, `CLKDIVF`, `BUFR`, etc.)
    /// and add their input/output clock root nets as a synchronous related-clock group.
    fn collect_divider_clock_groups(&mut self) {
        let div_pairs: Vec<(String, String)> = self
            .design
            .instances
            .iter()
            .filter(|inst| {
                matches!(
                    inst.entity_name.to_ascii_lowercase().as_str(),
                    "eclkdiv" | "clkdivf" | "clkdiv" | "bufr" | "bufgce_div"
                )
            })
            .filter_map(|inst| {
                let ip = inst.path.to_ascii_lowercase();
                let mut in_clk = None;
                let mut out_clk = None;
                for p in &inst.ports {
                    let pn = p.name.to_ascii_lowercase();
                    if matches!(p.mode, PortMode::In)
                        && (pn == "eclki" || pn == "clki" || pn == "i" || pn.contains("clk"))
                    {
                        in_clk = Some(format!("{ip}.{pn}"));
                    } else if matches!(p.mode, PortMode::Out)
                        && (pn == "cdivx" || pn == "clko" || pn == "o" || pn.contains("clk"))
                    {
                        out_clk = Some(format!("{ip}.{pn}"));
                    }
                }
                in_clk.zip(out_clk)
            })
            .collect();
        for (in_p, out_p) in div_pairs {
            let in_root = self.resolve_root_net(&in_p, 0);
            let out_root = self.resolve_root_net(&out_p, 0);
            if in_root != out_root {
                self.related_groups.push(vec![in_root, out_root]);
            }
        }
    }

    /// Extract inline VHDL attribute waivers (`attribute forkline_cdc_waive of sig : signal is ...;`).
    fn collect_rtl_attr_waives(&mut self) {
        for hir in &self.design.hir_files {
            for u in &hir.units {
                let decls: &[forkline_hir::Decl] = match &u.unit {
                    forkline_hir::UnitKind::Arch(a) => &a.decls,
                    forkline_hir::UnitKind::Entity(e) => &e.decls,
                    _ => &[],
                };
                for d in decls {
                    if let forkline_hir::Decl::AttributeSpec { attr, targets, .. } = d {
                        let aname = self.design.interner.resolve(*attr);
                        if aname.eq_ignore_ascii_case("forkline_cdc_waive") {
                            for ent_sym in targets {
                                self.attr_waived_sigs
                                    .insert(self.design.interner.resolve(*ent_sym).to_ascii_lowercase());
                            }
                        }
                    }
                }
            }
        }
    }

    fn domains_are_related(&self, dom_a: &str, dom_b: &str) -> bool {
        if dom_a == dom_b {
            return true;
        }
        let matches_tok = |dom: &str, tok: &str| -> bool {
            let t = tok.trim().to_ascii_lowercase();
            let d = dom.to_ascii_lowercase();
            if d == t || d.ends_with(&format!(".{t}")) {
                return true;
            }
            let leaf = d.rsplit('.').next().unwrap_or(&d);
            leaf == t || glob_match(&t, &d) || glob_match(&t, leaf)
        };
        self.related_groups.iter().any(|grp| {
            grp.iter().any(|tok| matches_tok(dom_a, tok))
                && grp.iter().any(|tok| matches_tok(dom_b, tok))
        })
    }

    fn resolve_root_net(&mut self, net: &str, depth: usize) -> String {
        let key = net.to_ascii_lowercase();
        if let Some(hit) = self.up_cache.get(&key) {
            return hit.clone();
        }
        let mut root = key.clone();
        if depth < 64 {
            if let Some(parents) = self.design.connections.get(&key) {
                if parents.len() == 1 && parents[0] != key {
                    root = self.resolve_root_net(&parents[0], depth + 1);
                }
            } else if let Some(drvs) = self.drivers_by_target.get(&key) {
                let comb_drvs: Vec<&&DriverEdge> = drvs.iter().filter(|d| !d.seq).collect();
                if comb_drvs.len() == 1 {
                    let d = comb_drvs[0];
                    if d.rhs.len() == 1 && d.cond.is_empty() && d.ops.is_empty() {
                        let nxt = self.qualify_in_inst(d.inst, &d.rhs[0]);
                        if nxt != key {
                            root = self.resolve_root_net(&nxt, depth + 1);
                        }
                    }
                }
            }
        }
        self.up_cache.insert(key, root.clone());
        root
    }

    fn collect_regs(&mut self) {
        type RegDriverAccum<'b> = (
            InstId,
            String,
            BTreeSet<String>,
            BTreeSet<String>,
            Vec<&'b DriverEdge>,
        );
        let mut by_path: BTreeMap<String, RegDriverAccum<'a>> = BTreeMap::new();

        for d in &self.design.drivers {
            if !d.seq || d.kind == "var" {
                continue;
            }
            let Some(ref clk_local) = d.clk else {
                continue;
            };
            let inst_path = self.design.instances[d.inst.0 as usize]
                .path
                .to_ascii_lowercase();
            if self.top_is_tb && inst_path == self.top_prefix {
                continue;
            }
            let target_path = d.target_path.to_ascii_lowercase();
            let clk_net = self.qualify_in_inst(d.inst, clk_local);
            let clk_root = self.resolve_root_net(&clk_net, 0);

            let entry = by_path.entry(target_path).or_insert_with(|| {
                (d.inst, inst_path.clone(), BTreeSet::new(), BTreeSet::new(), Vec::new())
            });
            entry.2.insert(clk_root);
            if let Some(ref ar) = d.areset {
                entry.3.insert(ar.to_ascii_lowercase());
            }
            entry.4.push(d);
        }

        // Attach async-reset branches (`if rst = '1' then ... elsif rising_edge(clk)`),
        // whose DriverEdge has `seq=true`, `areset=Some(...)`, and `clk=None`.
        for d in &self.design.drivers {
            if !d.seq || d.kind == "var" || d.clk.is_some() {
                continue;
            }
            if let Some(ref ar) = d.areset {
                let target_path = d.target_path.to_ascii_lowercase();
                if let Some(entry) = by_path.get_mut(&target_path) {
                    entry.3.insert(ar.to_ascii_lowercase());
                    entry.4.push(d);
                }
            }
        }

        for (path, (inst, _inst_path, doms, aresets, assigns)) in by_path {
            let domain = if doms.len() == 1 {
                doms.into_iter().next().unwrap()
            } else {
                doms.into_iter().collect::<Vec<_>>().join("|")
            };
            let width = self.signal_width(&path);
            let is_memory = self.is_memory_signal(&path)
                || assigns.iter().any(|a| a.indexed && width > 1);
            self.regs.insert(
                path.clone(),
                RegInfo {
                    path,
                    inst,
                    domain,
                    aresets,
                    assigns,
                    width,
                    is_memory,
                },
            );
        }
    }

    fn trace_sources(
        &mut self,
        net: &str,
        visiting: &mut HashSet<String>,
    ) -> (BTreeSet<SourceNode>, bool) {
        let (out, comb, _hit_cycle) = self.trace_sources_inner(net, visiting);
        (out, comb)
    }

    fn trace_sources_inner(
        &mut self,
        net: &str,
        visiting: &mut HashSet<String>,
    ) -> (BTreeSet<SourceNode>, bool, bool) {
        let key = net.to_ascii_lowercase();
        if let Some(hit) = self.src_cache.get(&key) {
            return (hit.0.clone(), hit.1, false);
        }
        if !visiting.insert(key.clone()) || visiting.len() > 48 {
            return (BTreeSet::new(), false, true);
        }

        if let Some(reg) = self.regs.get(&key) {
            let node = if reg.is_memory {
                SourceNode::Mem {
                    path: key.clone(),
                    domain: reg.domain.clone(),
                }
            } else {
                SourceNode::Reg {
                    path: key.clone(),
                    domain: reg.domain.clone(),
                }
            };
            let mut s = BTreeSet::new();
            s.insert(node);
            visiting.remove(&key);
            self.src_cache.insert(key, (s.clone(), false));
            return (s, false, false);
        }
        if self.is_tb_net(&key) {
            let mut s = BTreeSet::new();
            s.insert(SourceNode::Input { path: key.clone() });
            visiting.remove(&key);
            self.src_cache.insert(key, (s.clone(), false));
            return (s, false, false);
        }

        let mut out = BTreeSet::new();
        let mut comb = false;
        let mut hit_cycle = false;

        let comb_drvs: Vec<&DriverEdge> = self
            .drivers_by_target
            .get(&key)
            .map(|v| v.iter().copied().filter(|d| !d.seq).collect())
            .unwrap_or_default();

        for d in &comb_drvs {
            let rhs_nets: Vec<String> = d
                .rhs
                .iter()
                .map(|r| self.qualify_in_inst(d.inst, r))
                .collect();
            let cond_nets: Vec<String> = d
                .cond
                .iter()
                .map(|c| self.qualify_in_inst(d.inst, c))
                .collect();
            if driver_is_comb_logic(d) {
                comb = true;
            }
            for n in rhs_nets.into_iter().chain(cond_nets) {
                let (s, c, cyc) = self.trace_sources_inner(&n, visiting);
                out.extend(s);
                comb |= c;
                hit_cycle |= cyc;
            }
        }

        let conns: Vec<String> = self
            .design
            .connections
            .get(&key)
            .cloned()
            .unwrap_or_default();
        for parent in &conns {
            let (s, c, cyc) = self.trace_sources_inner(parent, visiting);
            out.extend(s);
            comb |= c;
            hit_cycle |= cyc;
        }

        if comb_drvs.is_empty() && conns.is_empty() && self.design.path_to_sig.contains_key(&key) {
            out.insert(SourceNode::Input { path: key.clone() });
        }

        visiting.remove(&key);
        if !hit_cycle {
            self.src_cache.insert(key, (out.clone(), comb));
        }
        (out, comb, hit_cycle)
    }

    fn is_non_const_net(&self, q: &str) -> bool {
        self.design.path_to_sig.contains_key(q)
            || self.design.connections.contains_key(q)
            || self.drivers_by_target.contains_key(q)
    }

    fn is_const_or_literal_reset_branch(&self, reg: &RegInfo<'_>, a: &DriverEdge) -> bool {
        let has_rst =
            a.areset.is_some() || a.cond.iter().any(|c| is_reset_name(c, &reg.aresets));
        has_rst
            && !a
                .rhs
                .iter()
                .any(|r| self.is_non_const_net(&self.qualify_in_inst(reg.inst, r)))
    }

    /// Returns `Some(src_path)` if `reg_path` is a pure single-input D-FF synchronizer stage.
    fn simple_copy_source(&self, reg_path: &str) -> Option<String> {
        let reg = self.regs.get(reg_path)?;
        let mut srcs = BTreeSet::new();
        for a in &reg.assigns {
            if self.is_const_or_literal_reset_branch(reg, a) {
                continue;
            }
            let non_rst_conds: Vec<&String> = a
                .cond
                .iter()
                .filter(|c| !is_reset_name(c, &reg.aresets))
                .collect();
            let non_const_rhs: Vec<String> = a
                .rhs
                .iter()
                .map(|r| self.qualify_in_inst(reg.inst, r))
                .filter(|q| self.is_non_const_net(q))
                .collect();
            if !non_rst_conds.is_empty() || !a.ops.is_empty() || non_const_rhs.len() > 1 {
                return None;
            }
            if let Some(q) = non_const_rhs.into_iter().next() {
                srcs.insert(q);
            }
        }
        if srcs.len() == 1 {
            Some(srcs.into_iter().next().unwrap())
        } else {
            None
        }
    }

    /// Detects VHDL shift-register synchronizer idiom: `r_sync <= r_sync(0) & i_sig;`
    /// or element-wise `r_sync(0) <= i_sig; r_sync(1) <= r_sync(0);` (width >= 2).
    fn is_shift_reg_synchronizer(&self, reg: &RegInfo<'_>, src_path: &str) -> bool {
        if reg.width < 2 {
            return false;
        }
        let leaf = reg.path.rsplit('.').next().unwrap_or("");
        let matches_src = |q: &str| -> bool {
            q == src_path
                || self
                    .design
                    .connections
                    .get(q)
                    .is_some_and(|v| v.contains(&src_path.to_owned()))
                || self.src_cache.get(q).is_some_and(|(srcs, via_comb)| {
                    !*via_comb
                        && srcs.len() == 1
                        && srcs.iter().any(|sn| {
                            matches!(
                                sn,
                                SourceNode::Reg { path, .. } | SourceNode::Input { path }
                                    if path == src_path
                            )
                        })
                })
        };

        let mut non_rst_assigns = Vec::new();
        for a in &reg.assigns {
            if self.is_const_or_literal_reset_branch(reg, a) {
                continue;
            }
            let non_rst_conds = a
                .cond
                .iter()
                .filter(|c| !is_reset_name(c, &reg.aresets))
                .count();
            if non_rst_conds > 0 {
                return false;
            }
            non_rst_assigns.push(*a);
            let non_const_rhs: Vec<&String> = a
                .rhs
                .iter()
                .filter(|r| {
                    r.eq_ignore_ascii_case(leaf)
                        || self.is_non_const_net(&self.qualify_in_inst(reg.inst, r))
                })
                .collect();
            let has_self = non_const_rhs.iter().any(|r| r.eq_ignore_ascii_case(leaf));
            let has_concat = a.ops.iter().any(|o| o == "&" || o == "concat");
            let has_only_shift_ops = a
                .ops
                .iter()
                .all(|o| matches!(o.as_str(), "&" | "concat" | "+" | "-" | "add" | "sub"));
            if has_self && has_concat && has_only_shift_ops && non_const_rhs.len() == 2 {
                // Verify the non-self operand actually traces to `src_path`.
                for r in non_const_rhs {
                    if !r.eq_ignore_ascii_case(leaf) {
                        let q = self.qualify_in_inst(reg.inst, r);
                        if matches_src(&q) {
                            return true;
                        }
                    }
                }
            }
        }

        // Also recognize element-wise shift registers: `r_sync(0) <= src; r_sync(1) <= r_sync(0);`
        if non_rst_assigns.len() >= 2 {
            let mut has_self_shift = false;
            let mut has_src_feed = false;
            let mut all_elem_ok = true;
            for a in &non_rst_assigns {
                let nc: Vec<&String> = a
                    .rhs
                    .iter()
                    .filter(|r| {
                        r.eq_ignore_ascii_case(leaf)
                            || self.is_non_const_net(&self.qualify_in_inst(reg.inst, r))
                    })
                    .collect();
                if !a.ops.is_empty() || nc.len() != 1 {
                    all_elem_ok = false;
                    break;
                }
                let r = nc[0];
                if r.eq_ignore_ascii_case(leaf) {
                    has_self_shift = true;
                } else {
                    let q = self.qualify_in_inst(reg.inst, r);
                    if matches_src(&q) {
                        has_src_feed = true;
                    } else {
                        all_elem_ok = false;
                        break;
                    }
                }
            }
            if all_elem_ok && has_self_shift && has_src_feed {
                return true;
            }
        }

        false
    }

    /// True if `src_path` is structurally Gray-encoded (`bin xor (bin >> 1)` or explicit gray conversion) or 1-bit.
    fn is_gray_encoded(&self, src_path: &str) -> bool {
        if self.signal_width(src_path) <= 1 {
            return true;
        }
        let Some(reg) = self.regs.get(src_path) else {
            return false;
        };
        let mut saw_data_assign = false;
        for a in &reg.assigns {
            if a.rhs.is_empty() {
                continue;
            }
            saw_data_assign = true;
            let has_gray_fn = a
                .ops
                .iter()
                .any(|o| o.to_ascii_lowercase().contains("gray"));
            let has_xor = a.ops.iter().any(|o| o.eq_ignore_ascii_case("xor"));
            let has_shift = a.ops.iter().any(|o| {
                o.eq_ignore_ascii_case("shift_right")
                    || o.eq_ignore_ascii_case("srl")
                    || o == "&"
            });
            let distinct_non_self_rhs = a
                .rhs
                .iter()
                .filter(|r| r.as_str() != src_path)
                .count();
            if has_gray_fn || (has_xor && has_shift && distinct_non_self_rhs <= 1) {
                continue;
            }
            return false;
        }
        saw_data_assign
    }

    /// True if the crossing assignment `a` is gated by a condition derived from an already-synchronized register.
    fn is_qualified_by_sync(&mut self, a: &DriverEdge, reg: &RegInfo<'_>, src_dom: &str) -> bool {
        for c in &a.cond {
            if is_reset_name(c, &reg.aresets) {
                continue;
            }
            let net = self.qualify_in_inst(reg.inst, c);
            let (srcs, _) = self.trace_sources(&net, &mut HashSet::new());
            for sn in srcs {
                if let SourceNode::Reg { path, .. } = sn
                    && let Some(doms) = self.synced_regs.get(&path)
                        && doms.contains(src_dom) {
                            return true;
                        }
            }
        }
        false
    }
}

/// Parse a practical `.sdc` / `.pdc` timing constraint subset (`create_clock`,
/// `create_generated_clock`, `set_clock_groups`, `set_false_path`) into `cfg`.
pub fn parse_sdc_into_cdc(text: &str, cfg: &mut CdcConfig) {
    let mut clock_map: HashMap<String, String> = HashMap::new();
    let mut joined = String::with_capacity(text.len());
    for line in text.lines() {
        let code = line.split('#').next().unwrap_or("").trim();
        if code.is_empty() {
            continue;
        }
        if let Some(stripped) = code.strip_suffix('\\') {
            joined.push_str(stripped);
            joined.push(' ');
        } else {
            joined.push_str(code);
            joined.push('\n');
        }
    }
    for stmt in joined.split(['\n', ';']) {
        let tokens = tokenize_sdc_stmt(stmt);
        if tokens.is_empty() {
            continue;
        }
        match tokens[0].to_ascii_lowercase().as_str() {
            "create_clock" => {
                let mut name: Option<String> = None;
                let mut target: Option<String> = None;
                let mut i = 1;
                while i < tokens.len() {
                    match tokens[i].as_str() {
                        "-name" => {
                            i += 1;
                            name = tokens.get(i).map(|s| s.to_ascii_lowercase());
                        }
                        "-period" | "-waveform" => {
                            i += 1;
                        }
                        t if t.starts_with('-') => {}
                        t => target = extract_sdc_target(t),
                    }
                    i += 1;
                }
                if let (Some(n), Some(t)) = (name, target) {
                    clock_map.insert(n, t);
                }
            }
            "create_generated_clock" => {
                let mut name: Option<String> = None;
                let mut src: Option<String> = None;
                let mut target: Option<String> = None;
                let mut i = 1;
                while i < tokens.len() {
                    match tokens[i].as_str() {
                        "-name" => {
                            i += 1;
                            name = tokens.get(i).map(|s| s.to_ascii_lowercase());
                        }
                        "-source" | "-master_clock" => {
                            i += 1;
                            if let Some(s) = tokens.get(i).and_then(|v| extract_sdc_target(v)) {
                                src = Some(clock_map.get(&s).cloned().unwrap_or(s));
                            }
                        }
                        "-divide_by" | "-multiply_by" | "-edges" | "-phase" => {
                            i += 1;
                        }
                        t if t.starts_with('-') => {}
                        t => target = extract_sdc_target(t),
                    }
                    i += 1;
                }
                if let (Some(n), Some(t)) = (&name, &target) {
                    clock_map.insert(n.clone(), t.clone());
                }
                if let (Some(s), Some(t)) = (src, target) {
                    cfg.related_clock_groups.push(vec![s, t]);
                }
            }
            "set_false_path" => {
                let mut i = 1;
                while i < tokens.len() {
                    if tokens[i] == "-from" || tokens[i] == "-to" {
                        i += 1;
                        if let Some(v) = tokens.get(i) {
                            for t in extract_sdc_targets(v) {
                                cfg.ignore_globs.push(format!("*{t}*"));
                            }
                        }
                    }
                    i += 1;
                }
            }
            _ => {}
        }
    }
}

fn tokenize_sdc_stmt(stmt: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    let mut in_quotes = false;
    for ch in stmt.chars() {
        match ch {
            '"' => {
                in_quotes = !in_quotes;
                cur.push(ch);
            }
            '[' if !in_quotes => {
                bracket_depth += 1;
                cur.push(ch);
            }
            ']' if !in_quotes => {
                bracket_depth = bracket_depth.saturating_sub(1);
                cur.push(ch);
            }
            '{' if !in_quotes => {
                brace_depth += 1;
                cur.push(ch);
            }
            '}' if !in_quotes => {
                brace_depth = brace_depth.saturating_sub(1);
                cur.push(ch);
            }
            c if c.is_whitespace() && !in_quotes && bracket_depth == 0 && brace_depth == 0 => {
                if !cur.is_empty() {
                    out.push(std::mem::take(&mut cur));
                }
            }
            _ => cur.push(ch),
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn extract_sdc_targets(raw: &str) -> Vec<String> {
    let mut s = raw.trim();
    if s.starts_with('[') && s.ends_with(']') {
        s = s[1..s.len() - 1].trim();
    }
    let body = if let (Some(lbrace), Some(rbrace)) = (s.find('{'), s.rfind('}'))
        && rbrace > lbrace
    {
        &s[lbrace + 1..rbrace]
    } else {
        s
    };
    let mut out = Vec::new();
    for tok in body.split_whitespace() {
        let low = tok.trim_matches(|c| matches!(c, '{' | '}' | '"' | '\''));
        if low.is_empty() || low.starts_with('-') || low.starts_with("get_") {
            continue;
        }
        out.push(low.replace('/', ".").to_ascii_lowercase());
    }
    out
}

fn extract_sdc_target(raw: &str) -> Option<String> {
    extract_sdc_targets(raw).into_iter().next()
}

fn is_reset_name(name: &str, aresets: &BTreeSet<String>) -> bool {
    let low = name.to_ascii_lowercase();
    aresets.contains(&low) || low.contains("rst") || low.contains("reset")
}

fn is_clock_or_reset(path: &str) -> bool {
    let leaf = path.rsplit('.').next().unwrap_or(path).to_ascii_lowercase();
    leaf.contains("clk") || leaf.contains("clock") || leaf.contains("rst") || leaf.contains("reset")
}

fn driver_has_logic_ops(d: &DriverEdge) -> bool {
    d.ops.iter().any(|o| {
        let lo = o.to_ascii_lowercase();
        !matches!(
            lo.as_str(),
            "not" | "and" | "or" | "nand" | "nor" | "&" | "concat"
        )
    })
}

fn driver_is_comb_logic(d: &DriverEdge) -> bool {
    if !d.cond.is_empty() || d.rhs.len() > 1 {
        return true;
    }
    d.ops.iter().any(|o| {
        let lo = o.to_ascii_lowercase();
        !matches!(
            lo.as_str(),
            "not" | "and" | "or" | "nand" | "nor" | "&" | "concat"
        )
    })
}

fn glob_match(pattern: &str, text: &str) -> bool {
    let p: Vec<char> = pattern.to_ascii_lowercase().chars().collect();
    let t: Vec<char> = text.to_ascii_lowercase().chars().collect();
    let (mut pi, mut ti) = (0, 0);
    let (mut star_p, mut star_t) = (None, 0);
    while ti < t.len() {
        if pi < p.len() && (p[pi] == '?' || p[pi] == t[ti]) {
            pi += 1;
            ti += 1;
        } else if pi < p.len() && p[pi] == '*' {
            star_p = Some(pi);
            pi += 1;
            star_t = ti;
        } else if let Some(sp) = star_p {
            pi = sp + 1;
            star_t += 1;
            ti = star_t;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == '*' {
        pi += 1;
    }
    pi == p.len()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ElabOptions, elaborate};
    use forkline_base::SourceDb;
    use forkline_sema::SemaWorkspace;

    fn elab(src: &str, top: &str) -> ElaboratedDesign {
        let mut db = SourceDb::new();
        let fid = db.add_file("cdc_test.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        elaborate(&mut ws, &db, top, &ElabOptions::new()).expect("elab succeeds")
    }

    #[test]
    fn clean_2ff_sync_and_gray_crossing_has_zero_findings() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cdc_clean is
  port (
    i_clk_a : in  std_logic;
    i_clk_b : in  std_logic;
    i_rst   : in  std_logic;
    i_trig  : in  std_logic;
    o_pulse : out std_logic;
    o_gray  : out unsigned(3 downto 0)
  );
end entity cdc_clean;

architecture rtl of cdc_clean is
  signal r_flag_a : std_logic := '0';
  signal r_s1_b   : std_logic := '0';
  signal r_s2_b   : std_logic := '0';
  signal r_bin_a  : unsigned(3 downto 0) := (others => '0');
  signal r_gray_a : unsigned(3 downto 0) := (others => '0');
  signal r_g1_b   : unsigned(3 downto 0) := (others => '0');
  signal r_g2_b   : unsigned(3 downto 0) := (others => '0');
begin
  p_a : process(i_clk_a, i_rst)
  begin
    if i_rst = '1' then
      r_flag_a <= '0';
      r_bin_a  <= (others => '0');
      r_gray_a <= (others => '0');
    elsif rising_edge(i_clk_a) then
      r_flag_a <= i_trig;
      r_bin_a  <= r_bin_a + 1;
      r_gray_a <= r_bin_a xor shift_right(r_bin_a, 1);
    end if;
  end process;

  p_b : process(i_clk_b, i_rst)
  begin
    if i_rst = '1' then
      r_s1_b <= '0';
      r_s2_b <= '0';
      r_g1_b <= (others => '0');
      r_g2_b <= (others => '0');
    elsif rising_edge(i_clk_b) then
      r_s1_b <= r_flag_a;
      r_s2_b <= r_s1_b;
      r_g1_b <= r_gray_a;
      r_g2_b <= r_g1_b;
    end if;
  end process;

  o_pulse <= r_s2_b;
  o_gray  <= r_g2_b;
end architecture rtl;
"#;
        let design = elab(src, "cdc_clean");
        let rep = analyze_cdc(&design, &CdcConfig::default());
        assert!(rep.ok, "expected clean CDC, got:\n{}", rep.format_human());
        assert_eq!(rep.domains.len(), 2);
        assert!(rep.crossings.iter().any(|c| c.class == CdcClass::OkSync));
        assert!(rep.crossings.iter().any(|c| c.class == CdcClass::OkGray));
    }

    #[test]
    fn detects_unsync_multibit_glitch_sync_reconvergence_and_glitch_reset() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cdc_bugs is
  port (
    i_clk_a : in  std_logic;
    i_clk_b : in  std_logic;
    i_rst_a : in  std_logic;
    i_rst_b : in  std_logic;
    i_d     : in  unsigned(7 downto 0);
    o_out   : out unsigned(7 downto 0)
  );
end entity cdc_bugs;

architecture rtl of cdc_bugs is
  signal s_bad_rst : std_logic;
  signal r_a1      : std_logic := '0';
  signal r_a2      : std_logic := '0';
  signal r_raw_a   : std_logic := '0';
  signal r_bus_a   : unsigned(7 downto 0) := (others => '0');
  signal s_comb_a  : std_logic;
  signal r_gs1_b   : std_logic := '0';
  signal r_gs2_b   : std_logic := '0';
  signal r_s1_1    : std_logic := '0';
  signal r_s2_1    : std_logic := '0';
  signal r_s1_2    : std_logic := '0';
  signal r_s2_2    : std_logic := '0';
  signal r_reconv  : std_logic := '0';
  signal r_raw_b   : std_logic := '0';
  signal r_bus_b   : unsigned(7 downto 0) := (others => '0');
begin
  s_bad_rst <= i_rst_a or i_rst_b;
  s_comb_a  <= r_a1 and r_a2;

  p_a : process(i_clk_a)
  begin
    if rising_edge(i_clk_a) then
      r_a1    <= i_d(0);
      r_a2    <= i_d(1);
      r_raw_a <= i_d(2);
      r_bus_a <= i_d;
    end if;
  end process;

  p_b : process(i_clk_b, s_bad_rst)
  begin
    if s_bad_rst = '1' then
      r_raw_b <= '0';
      r_bus_b <= (others => '0');
    elsif rising_edge(i_clk_b) then
      -- 1. raw 1-bit unsynchronized crossing
      r_raw_b  <= r_raw_a;
      -- 2. raw multi-bit crossing
      r_bus_b  <= r_bus_a;
      -- 3. glitch_sync: combinational source logic feeding 2-FF sync
      r_gs1_b  <= s_comb_a;
      r_gs2_b  <= r_gs1_b;
      -- 4. reconvergence: two separately synchronized bits combined
      r_s1_1   <= r_a1;
      r_s2_1   <= r_s1_1;
      r_s1_2   <= r_a2;
      r_s2_2   <= r_s1_2;
      r_reconv <= r_s2_1 xor r_s2_2;
    end if;
  end process;

  o_out <= r_bus_b;
end architecture rtl;
"#;
        let design = elab(src, "cdc_bugs");
        let rep = analyze_cdc(&design, &CdcConfig::default());
        assert!(!rep.ok);
        let classes: HashSet<CdcClass> = rep.findings.iter().map(|f| f.class).collect();
        assert!(classes.contains(&CdcClass::Unsynchronized), "missing Unsynchronized: {classes:?}");
        assert!(classes.contains(&CdcClass::Multibit), "missing Multibit: {classes:?}");
        assert!(classes.contains(&CdcClass::GlitchSync), "missing GlitchSync: {classes:?}");
        assert!(classes.contains(&CdcClass::Reconvergence), "missing Reconvergence: {classes:?}");
        assert!(classes.contains(&CdcClass::GlitchReset), "missing GlitchReset: {classes:?}");
    }

    #[test]
    fn shift_register_2ff_synchronizers_pass_cleanly_and_reject_mismatched_source() {
        let src_ok = r#"
library ieee;
use ieee.std_logic_1164.all;

entity cdc_shift_ok is
  port (
    i_clk_a : in  std_logic;
    i_clk_b : in  std_logic;
    i_rst   : in  std_logic;
    i_in1   : in  std_logic;
    i_in2   : in  std_logic;
    o_sync1 : out std_logic;
    o_sync2 : out std_logic
  );
end entity cdc_shift_ok;

architecture rtl of cdc_shift_ok is
  signal r_src1_a : std_logic := '0';
  signal r_src2_a : std_logic := '0';
  signal r_sr_cat : std_logic_vector(1 downto 0) := (others => '0');
  signal r_sr_idx : std_logic_vector(1 downto 0) := (others => '0');
begin
  p_a : process(i_clk_a)
  begin
    if rising_edge(i_clk_a) then
      r_src1_a <= i_in1;
      r_src2_a <= i_in2;
    end if;
  end process;

  p_b : process(i_clk_b, i_rst)
  begin
    if i_rst = '1' then
      r_sr_cat <= (others => '0');
      r_sr_idx <= (others => '0');
    elsif rising_edge(i_clk_b) then
      r_sr_cat <= r_sr_cat(0) & r_src1_a;
      r_sr_idx(0) <= r_src2_a;
      r_sr_idx(1) <= r_sr_idx(0);
    end if;
  end process;

  o_sync1 <= r_sr_cat(1);
  o_sync2 <= r_sr_idx(1);
end architecture rtl;
"#;
        let design_ok = elab(src_ok, "cdc_shift_ok");
        let rep_ok = analyze_cdc(&design_ok, &CdcConfig::default());
        assert!(
            rep_ok.ok && rep_ok.findings.is_empty(),
            "expected shift-reg 2-FF syncs to pass cleanly, got:\n{}",
            rep_ok.format_human()
        );
        let ok_sync_cnt = rep_ok
            .crossings
            .iter()
            .filter(|c| c.class == CdcClass::OkSync)
            .count();
        assert_eq!(ok_sync_cnt, 2, "expected 2 OkSync crossings, got {:?}", rep_ok.crossings);

        // Verify a shift register shifting a local signal does NOT mask an unrelated cross-domain assignment
        let src_bad = r#"
library ieee;
use ieee.std_logic_1164.all;

entity cdc_shift_bad is
  port (
    i_clk_a : in  std_logic;
    i_clk_b : in  std_logic;
    i_in    : in  std_logic;
    o_y     : out std_logic
  );
end entity cdc_shift_bad;

architecture rtl of cdc_shift_bad is
  signal r_src_a  : std_logic := '0';
  signal r_loc_b  : std_logic := '0';
  signal r_sr_b   : std_logic_vector(1 downto 0) := (others => '0');
begin
  p_a : process(i_clk_a)
  begin
    if rising_edge(i_clk_a) then
      r_src_a <= i_in;
    end if;
  end process;

  p_b : process(i_clk_b)
  begin
    if rising_edge(i_clk_b) then
      r_loc_b <= '1';
      r_sr_b <= r_sr_b(0) & r_loc_b;
      r_sr_b(0) <= r_src_a;
    end if;
  end process;

  o_y <= r_sr_b(1);
end architecture rtl;
"#;
        let design_bad = elab(src_bad, "cdc_shift_bad");
        let rep_bad = analyze_cdc(&design_bad, &CdcConfig::default());
        assert!(
            !rep_bad.ok,
            "mismatched shift-reg operand must NOT disguise unsynchronized r_src_a crossing"
        );
        assert!(
            rep_bad
                .findings
                .iter()
                .any(|f| f.class == CdcClass::Unsynchronized)
        );
    }

    #[test]
    fn flags_metastable_stage1_ff_taps_and_handles_comb_cycles() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cdc_stage1_tap is
  port (
    i_clk_a : in  std_logic;
    i_clk_b : in  std_logic;
    i_flag  : in  std_logic;
    i_bus   : in  unsigned(7 downto 0);
    o_bad   : out std_logic;
    o_bus   : out unsigned(7 downto 0)
  );
end entity cdc_stage1_tap;

architecture rtl of cdc_stage1_tap is
  signal r_flag_a : std_logic := '0';
  signal r_bus_a  : unsigned(7 downto 0) := (others => '0');
  signal r_s1_b   : std_logic := '0';
  signal r_s2_b   : std_logic := '0';
  signal r_tap_b  : std_logic := '0';
  signal r_bus_b  : unsigned(7 downto 0) := (others => '0');
  signal w_cyc1   : std_logic;
  signal w_cyc2   : std_logic;
  signal r_cyc_b  : std_logic := '0';
begin
  p_a : process(i_clk_a)
  begin
    if rising_edge(i_clk_a) then
      r_flag_a <= i_flag;
      r_bus_a  <= i_bus;
    end if;
  end process;

  -- Combinational loop feeding r_cyc_b to ensure cycle traversal never caches incomplete sources
  w_cyc1 <= w_cyc2 or r_flag_a;
  w_cyc2 <= w_cyc1;

  p_b : process(i_clk_b)
  begin
    if rising_edge(i_clk_b) then
      r_s1_b <= r_flag_a;
      r_s2_b <= r_s1_b;
      -- Bug 1: tapping metastable stage-1 FF into destination logic
      r_tap_b <= r_s1_b and r_s2_b;
      -- Bug 2: using metastable stage-1 FF as a multi-bit bus qualifier
      if r_s1_b = '1' then
        r_bus_b <= r_bus_a;
      end if;
      r_cyc_b <= w_cyc2;
    end if;
  end process;

  -- Bug 3: tapping metastable stage-1 FF directly to top-level output port
  o_bad <= r_s1_b;
  o_bus <= r_bus_b;
end architecture rtl;
"#;
        let design = elab(src, "cdc_stage1_tap");
        let rep = analyze_cdc(&design, &CdcConfig::default());
        assert!(!rep.ok, "expected metastable stage-1 taps to fail CDC");

        // 1. r_tap_b tapping r_s1_b must be flagged as Unsynchronized
        assert!(
            rep.findings.iter().any(|f| {
                f.class == CdcClass::Unsynchronized && f.dst_path.ends_with(".r_tap_b")
            }),
            "expected r_tap_b stage-1 tap finding, got {:?}",
            rep.findings
        );
        // 2. r_bus_b qualified by metastable r_s1_b must be flagged as Multibit
        assert!(
            rep.findings
                .iter()
                .any(|f| f.class == CdcClass::Multibit && f.dst_path.ends_with(".r_bus_b")),
            "expected r_bus_b Multibit finding when gated by stage-1 FF, got {:?}",
            rep.findings
        );
        // 3. o_bad driven by r_s1_b must be flagged as Unsynchronized
        assert!(
            rep.findings.iter().any(|f| {
                f.class == CdcClass::Unsynchronized && f.dst_path.ends_with(".o_bad")
            }),
            "expected o_bad output port stage-1 tap finding, got {:?}",
            rep.findings
        );
        // 4. Combinational cycle w_cyc2 must still discover r_flag_a -> r_cyc_b crossing
        assert!(
            rep.findings
                .iter()
                .any(|f| f.dst_path.ends_with(".r_cyc_b")),
            "expected r_cyc_b crossing through combinational cycle to be found, got {:?}",
            rep.findings
        );
    }

    #[test]
    fn allows_generic_reset_2ff_sync_without_false_positive() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity io_sync_gen is
  generic (g_RESET : std_logic := '0');
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_async : in  std_logic;
    o_sync  : out std_logic
  );
end entity io_sync_gen;

architecture rtl of io_sync_gen is
  signal r_ff0 : std_logic := g_RESET;
  signal r_ff1 : std_logic := g_RESET;
begin
  o_sync <= r_ff1;
  process (i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_ff0 <= g_RESET;
        r_ff1 <= g_RESET;
      else
        r_ff0 <= to_x01(i_async);
        r_ff1 <= r_ff0;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity top_gen_sync is
  port (
    i_clk_a : in  std_logic;
    i_clk_b : in  std_logic;
    i_rst   : in  std_logic;
    i_d     : in  std_logic;
    o_q     : out std_logic
  );
end entity top_gen_sync;

architecture rtl of top_gen_sync is
  signal r_tog_a : std_logic := '0';
begin
  process (i_clk_a)
  begin
    if rising_edge(i_clk_a) then
      r_tog_a <= i_d;
    end if;
  end process;

  u_sync : entity work.io_sync_gen
    port map (
      i_clk   => i_clk_b,
      i_rst   => i_rst,
      i_async => r_tog_a,
      o_sync  => o_q
    );
end architecture rtl;
"#;
        let design = elab(src, "top_gen_sync");
        let rep = analyze_cdc(&design, &CdcConfig::default());
        assert!(
            rep.ok && rep.findings.is_empty(),
            "expected generic-reset 2-FF sync to pass CDC, got {:?}",
            rep.findings
        );
    }

    #[test]
    fn allows_generic_and_sync_reset_shift_reg_and_inverted_reset() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity shift_sync_gen is
  generic (
    g_STAGES : positive := 3;
    g_RST    : std_logic := '0'
  );
  port (
    i_clk   : in  std_logic;
    i_arst  : in  std_logic;
    i_async : in  std_logic;
    o_sync  : out std_logic
  );
end entity shift_sync_gen;

architecture rtl of shift_sync_gen is
  signal r_sync : std_logic_vector(g_STAGES - 1 downto 0) := (others => g_RST);
begin
  o_sync <= r_sync(g_STAGES - 1);
  process (i_clk, i_arst)
  begin
    if i_arst = '1' then
      r_sync <= (others => g_RST);
    elsif rising_edge(i_clk) then
      r_sync <= r_sync(g_STAGES - 2 downto 0) & i_async;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity top_hardened_cdc is
  port (
    i_clk_a : in  std_logic;
    i_clk_b : in  std_logic;
    i_rst_n : in  std_logic;
    i_srst  : in  std_logic;
    i_din   : in  std_logic;
    o_q1    : out std_logic;
    o_q2    : out std_logic
  );
end entity top_hardened_cdc;

architecture rtl of top_hardened_cdc is
  constant c_RST : std_logic := '0';
  signal w_arst  : std_logic;
  signal r_src   : std_logic := '0';
  signal r_sh    : std_logic_vector(1 downto 0) := (others => '0');
begin
  w_arst <= not i_rst_n;

  process (i_clk_a, w_arst)
  begin
    if w_arst = '1' then
      r_src <= '0';
    elsif rising_edge(i_clk_a) then
      r_src <= i_din;
    end if;
  end process;

  u_sh_async : entity work.shift_sync_gen
    port map (
      i_clk   => i_clk_b,
      i_arst  => w_arst,
      i_async => r_src,
      o_sync  => o_q1
    );

  process (i_clk_b)
  begin
    if rising_edge(i_clk_b) then
      if i_srst = '1' then
        r_sh <= (others => c_RST);
      else
        r_sh(0) <= r_src;
        r_sh(1) <= r_sh(0);
      end if;
    end if;
  end process;
  o_q2 <= r_sh(1);
end architecture rtl;
"#;
        let design = elab(src, "top_hardened_cdc");
        let rep = analyze_cdc(&design, &CdcConfig::default());
        assert!(
            rep.ok && rep.findings.is_empty(),
            "expected generic/sync-reset shift-reg syncs and inverted reset to pass CDC, got {:?}",
            rep.findings
        );
    }

    #[test]
    fn collapses_generate_scope_clocks_and_handles_sdc_related_clocks_and_waivers() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity top_gen_cdc is
  generic (g_SIM : boolean := true);
  port (
    i_pix_clk : in  std_logic;
    i_eclk    : in  std_logic;
    i_sclk    : in  std_logic;
    i_din     : in  std_logic;
    o_dout    : out std_logic
  );
end entity top_gen_cdc;

architecture rtl of top_gen_cdc is
  signal r_pix_a   : std_logic := '0';
  signal r_ser_src : std_logic_vector(9 downto 0) := (others => '0');
  signal r_ser_dst : std_logic_vector(9 downto 0) := (others => '0');
  signal r_waived  : std_logic := '0';
  attribute forkline_cdc_waive : string;
  attribute forkline_cdc_waive of r_waived : signal is "static_cfg";
begin
  process (i_pix_clk)
  begin
    if rising_edge(i_pix_clk) then
      r_pix_a <= i_din;
    end if;
  end process;

  gen_sim : if g_SIM generate
    signal r_pix_b : std_logic := '0';
  begin
    process (i_pix_clk)
    begin
      if rising_edge(i_pix_clk) then
        r_pix_b <= r_pix_a;
      end if;
    end process;
    o_dout <= r_pix_b xor r_ser_dst(0) xor r_waived;
  end generate;

  -- Synchronous 5:1 SERDES crossing between i_sclk and i_eclk
  process (i_sclk)
  begin
    if rising_edge(i_sclk) then
      r_ser_src <= (others => i_din);
    end if;
  end process;

  process (i_eclk)
  begin
    if rising_edge(i_eclk) then
      r_ser_dst <= r_ser_src;
      r_waived  <= r_pix_a;
    end if;
  end process;
end architecture rtl;
"#;
        let design = elab(src, "top_gen_cdc");
        // Without SDC, i_pix_clk inside gen_sim must STILL collapse to 1 domain (3 total: pix, sclk, eclk)
        let rep_raw = analyze_cdc(&design, &CdcConfig::default());
        assert_eq!(
            rep_raw.domains.len(),
            3,
            "expected 3 collapsed domains (no .gen_sim.i_pix_clk split), got {:?}",
            rep_raw.domains
        );
        assert_eq!(
            rep_raw.waived, 1,
            "expected attribute forkline_cdc_waive to waive r_waived, got {:?}",
            rep_raw.findings
        );

        // With SDC `create_generated_clock`, i_sclk <-> i_eclk becomes OkRelatedClock (0 findings!)
        let mut cfg = CdcConfig::default();
        cfg.apply_sdc_text(
            r#"
            create_clock -name eclk -period 2.0 [get_ports i_eclk]
            create_generated_clock -name sclk -source [get_clocks eclk] -divide_by 5 [get_ports i_sclk]
            "#,
        );
        let rep_sdc = analyze_cdc(&design, &cfg);
        assert!(
            rep_sdc.ok && rep_sdc.findings.is_empty(),
            "expected SDC related clocks + attribute waiver to pass cleanly, got {:?}",
            rep_sdc.findings
        );
        assert!(
            rep_sdc
                .crossings
                .iter()
                .any(|c| c.class == CdcClass::OkRelatedClock),
            "expected OkRelatedClock crossing in report"
        );
    }

    #[test]
    fn gen_scope_child_entity_collapses_domain_and_async_inputs_ignore_non_ports() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity child_ff is
  port (
    i_clk : in  std_logic;
    i_d   : in  std_logic;
    o_q   : out std_logic
  );
end entity child_ff;

architecture rtl of child_ff is
  signal r_q : std_logic := '0';
begin
  process (i_clk)
  begin
    if rising_edge(i_clk) then
      r_q <= i_d;
    end if;
  end process;
  o_q <= r_q;
end architecture rtl;

entity top_wrap is
  generic (g_VAL : std_logic := '1');
  port (
    i_clk      : in  std_logic;
    i_async_in : in  std_logic;
    i_false_in : in  std_logic;
    o_out      : out std_logic
  );
end entity top_wrap;

architecture rtl of top_wrap is
  type t_st is (ST_IDLE, ST_RUN);
  signal r_main  : std_logic := '0';
  signal r_st    : t_st := ST_IDLE;
  signal w_child : std_logic;
begin
  gen_sub : if true generate
    u_child : entity work.child_ff
      port map (
        i_clk => i_clk,
        i_d   => r_main,
        o_q   => w_child
      );
  end generate;

  process (i_clk)
    variable v_tmp : std_logic := '0';
  begin
    if rising_edge(i_clk) then
      v_tmp := i_async_in xor g_VAL;
      if r_st = ST_IDLE then
        r_main <= (i_async_in xor g_VAL) and (v_tmp and i_false_in);
        r_st   <= ST_RUN;
      else
        r_st   <= ST_IDLE;
      end if;
    end if;
  end process;
  o_out <= w_child;
end architecture rtl;
"#;
        let design = elab(src, "top_wrap");
        let mut cfg = CdcConfig {
            check_async_inputs: true,
            ..Default::default()
        };
        cfg.apply_sdc_text("set_false_path -from [get_ports {i_false_in}]");
        let rep = analyze_cdc(&design, &cfg);
        assert_eq!(
            rep.domains.len(),
            1,
            "expected gen_sub child_ff clock to collapse into top i_clk, got {:?}",
            rep.domains
        );
        // Only i_async_in should be flagged as async_input (not g_VAL, v_tmp, ST_IDLE, or waived i_false_in).
        assert_eq!(
            rep.findings.len(),
            1,
            "expected exactly 1 async_input finding for i_async_in, got {:?}",
            rep.findings
        );
        assert_eq!(rep.findings[0].class, CdcClass::AsyncInput);
        assert!(
            rep.findings[0].src_path.ends_with(".i_async_in"),
            "unexpected async_input src: {}",
            rep.findings[0].src_path
        );
    }

    #[test]
    fn cdc_recognizes_sync_edge_detector_qualifier() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity io_sync_ed is
  port (
    i_clk   : in  std_logic;
    i_rst   : in  std_logic;
    i_async : in  std_logic;
    o_rise  : out std_logic;
    o_fall  : out std_logic
  );
end entity;

architecture rtl of io_sync_ed is
  signal r_ff0, r_ff1, r_ff2 : std_logic := '0';
  signal r_rise, r_fall      : std_logic := '0';
begin
  o_rise <= r_rise;
  o_fall <= r_fall;
  process (i_clk)
  begin
    if rising_edge(i_clk) then
      r_rise <= '0';
      r_fall <= '0';
      if i_rst = '1' then
        r_ff0 <= '0';
        r_ff1 <= '0';
        r_ff2 <= '0';
      else
        r_ff0 <= i_async;
        r_ff1 <= r_ff0;
        r_ff2 <= r_ff1;
        if r_ff2 = '0' and r_ff1 = '1' then
          r_rise <= '1';
        end if;
        if r_ff2 = '1' and r_ff1 = '0' then
          r_fall <= '1';
        end if;
      end if;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity edge_qual_top is
  port (
    clk_a  : in  std_logic;
    clk_b  : in  std_logic;
    rst_b  : in  std_logic;
    in_bus : in  std_logic_vector(15 downto 0);
    in_tog : in  std_logic;
    o_bus  : out std_logic_vector(15 downto 0)
  );
end entity;

architecture rtl of edge_qual_top is
  signal r_src_bus : std_logic_vector(15 downto 0) := (others => '0');
  signal r_src_tog : std_logic := '0';
  signal r_dst_bus : std_logic_vector(15 downto 0) := (others => '0');
  signal w_rise, w_fall : std_logic;
begin
  process (clk_a)
  begin
    if rising_edge(clk_a) then
      r_src_bus <= in_bus;
      r_src_tog <= in_tog;
    end if;
  end process;

  u_sync : entity work.io_sync_ed
    port map (
      i_clk   => clk_b,
      i_rst   => rst_b,
      i_async => r_src_tog,
      o_rise  => w_rise,
      o_fall  => w_fall
    );

  process (clk_b)
  begin
    if rising_edge(clk_b) then
      if w_rise = '1' or w_fall = '1' then
        r_dst_bus <= r_src_bus;
      end if;
    end if;
  end process;

  o_bus <= r_dst_bus;
end architecture;
"#;
        let design = elab(src, "edge_qual_top");
        let rep = analyze_cdc(&design, &CdcConfig::default());
        assert!(
            rep.findings.is_empty(),
            "expected 0 findings for io_sync o_Rise/o_Fall qualifier, got {:?}",
            rep.findings
        );
        assert!(
            rep.crossings
                .iter()
                .any(|c| c.class == CdcClass::OkQualified && c.width == 16),
            "expected OkQualified 16-bit crossing, got {:?}",
            rep.crossings
        );
    }

    #[test]
    fn cdc_rejects_reconvergent_and_stage1_edge_detectors() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity bad_edge_top is
  port (
    clk_a   : in  std_logic;
    clk_b   : in  std_logic;
    in_a    : in  std_logic;
    in_b    : in  std_logic;
    o_bad1  : out std_logic;
    o_bad2  : out std_logic
  );
end entity;

architecture rtl of bad_edge_top is
  signal r_a, r_b : std_logic := '0';
  signal r_a_f0, r_a_f1, r_a_f2, r_a_rise : std_logic := '0';
  signal r_b_f0, r_b_f1, r_b_f2, r_b_rise : std_logic := '0';
  signal r_comb_reconv : std_logic := '0';
  signal r_s1_edge     : std_logic := '0';
begin
  process (clk_a)
  begin
    if rising_edge(clk_a) then
      r_a <= in_a;
      r_b <= in_b;
    end if;
  end process;

  process (clk_b)
  begin
    if rising_edge(clk_b) then
      r_a_f0 <= r_a;
      r_a_f1 <= r_a_f0;
      r_a_f2 <= r_a_f1;
      if r_a_f2 = '0' and r_a_f1 = '1' then
        r_a_rise <= '1';
      else
        r_a_rise <= '0';
      end if;

      r_b_f0 <= r_b;
      r_b_f1 <= r_b_f0;
      r_b_f2 <= r_b_f1;
      if r_b_f2 = '0' and r_b_f1 = '1' then
        r_b_rise <= '1';
      else
        r_b_rise <= '0';
      end if;

      -- Combines two distinct sync roots -> must still trigger Reconvergence
      r_comb_reconv <= r_a_rise xor r_b_rise;

      -- Taps metastable stage-1 flop r_a_f0 -> must still trigger Unsynchronized
      if r_a_f0 = '1' then
        r_s1_edge <= '1';
      else
        r_s1_edge <= '0';
      end if;
    end if;
  end process;

  o_bad1 <= r_comb_reconv;
  o_bad2 <= r_s1_edge;
end architecture;
"#;
        let design = elab(src, "bad_edge_top");
        let rep = analyze_cdc(&design, &CdcConfig::default());
        assert!(
            rep.findings
                .iter()
                .any(|f| f.class == CdcClass::Reconvergence),
            "expected Reconvergence finding, got {:?}",
            rep.findings
        );
        assert!(
            rep.findings
                .iter()
                .any(|f| f.class == CdcClass::Unsynchronized && f.src_path.ends_with(".r_a_f0")),
            "expected stage-1 Unsynchronized finding on r_a_f0, got {:?}",
            rep.findings
        );
    }
}
