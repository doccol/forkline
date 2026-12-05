//! Zero-dependency `forkline.toml` project manifest parser.
//!
//! Supported schema:
//! ```toml
//! [project]
//! name = "my-fpga"
//! top = "tb_top"
//! strict_entities = true
//! sources = ["rtl", "tb"]
//!
//! [libraries]
//! tbf = "lib/tbf"
//!
//! [generics]
//! G_WIDTH = 16
//! G_BUG = false
//!
//! [sim]
//! stop = "1ms"
//! wave_scope = "u_dut"
//!
//! [formal]
//! solver = "z3"
//! cycles = 10
//! ```

use std::path::{Path, PathBuf};

use forkline_sema::ConstVal;

#[derive(Clone, Debug, Default)]
pub(crate) struct LibrarySpec {
    pub name: String,
    pub sources: Vec<PathBuf>,
    pub excludes: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ProjectManifest {
    pub name: Option<String>,
    pub top: Option<String>,
    pub arch: Option<String>,
    pub strict_entities: bool,
    pub sources: Vec<PathBuf>,
    pub excludes: Vec<String>,
    pub libraries: Vec<LibrarySpec>,
    pub generics: Vec<(String, ConstVal)>,
    pub sim_stop: Option<String>,
    pub wave_scope: Option<String>,
    pub sim_fail_on_timeout: bool,
    pub sim_require_finish: bool,
    pub test_filter: Option<String>,
    pub formal_solver: Option<String>,
    pub formal_cycles: Option<usize>,
    pub formal_clock: Option<String>,
    pub cdc_waives: Vec<String>,
    pub cdc_related_clocks: Vec<String>,
    pub cdc_sdc: Option<PathBuf>,
    pub cdc_async_inputs: bool,
}

impl ProjectManifest {
    pub(crate) fn load(path: &Path) -> Result<Self, String> {
        let text = std::fs::read_to_string(path)
            .map_err(|e| format!("failed to read manifest `{}`: {e}", path.display()))?;
        let base_dir = path.parent().unwrap_or_else(|| Path::new("."));
        Self::parse(&text, base_dir)
    }

    pub(crate) fn parse(text: &str, base_dir: &Path) -> Result<Self, String> {
        let mut out = Self::default();
        let mut section = String::new();
        let mut pending_key: Option<String> = None;
        let mut pending_buf = String::new();

        for (lineno, raw_line) in text.lines().enumerate() {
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
                    out.apply_kv(&section, &key, &val, base_dir, lineno + 1)?;
                }
                continue;
            }
            if line.starts_with('[') && line.ends_with(']') {
                section = line[1..line.len() - 1].trim().to_ascii_lowercase();
                continue;
            }
            let Some((k_raw, v_raw)) = line.split_once('=') else {
                return Err(format!("forkline.toml:{}: expected `key = value`", lineno + 1));
            };
            let key = k_raw.trim().to_owned();
            let val = v_raw.trim();
            if val.starts_with('[') && !brackets_balanced(val) {
                pending_key = Some(key);
                pending_buf = val.to_owned();
                continue;
            }
            out.apply_kv(&section, &key, val, base_dir, lineno + 1)?;
        }
        if let Some(k) = pending_key {
            return Err(format!("forkline.toml: unterminated array for `{k}`"));
        }
        Ok(out)
    }

    fn apply_kv(
        &mut self,
        section: &str,
        key: &str,
        val: &str,
        base_dir: &Path,
        lineno: usize,
    ) -> Result<(), String> {
        match section {
            "" | "project" => match key.to_ascii_lowercase().as_str() {
                "name" => self.name = Some(unquote(val)),
                "top" => self.top = Some(unquote(val)),
                "arch" => self.arch = Some(unquote(val)),
                "strict_entities" => self.strict_entities = parse_bool(val, lineno)?,
                "sources" => {
                    for item in parse_string_array(val)? {
                        self.sources.push(resolve_rel(base_dir, &item));
                    }
                }
                "exclude" | "excludes" => {
                    for item in parse_string_array(val)? {
                        self.excludes.push(item);
                    }
                }
                _ => {}
            },
            "libraries" => {
                let lname = key.to_ascii_lowercase();
                let mut paths = Vec::new();
                for item in parse_string_array(val)? {
                    paths.push(resolve_rel(base_dir, &item));
                }
                if let Some(existing) = self.libraries.iter_mut().find(|l| l.name == lname) {
                    existing.sources.extend(paths);
                } else {
                    self.libraries.push(LibrarySpec {
                        name: lname,
                        sources: paths,
                        excludes: Vec::new(),
                    });
                }
            }
            s if s.starts_with("libraries.") => {
                let lname = s["libraries.".len()..].trim().to_ascii_lowercase();
                if !lname.is_empty() {
                    let entry = if let Some(pos) = self.libraries.iter().position(|l| l.name == lname)
                    {
                        &mut self.libraries[pos]
                    } else {
                        self.libraries.push(LibrarySpec {
                            name: lname,
                            sources: Vec::new(),
                            excludes: Vec::new(),
                        });
                        self.libraries.last_mut().unwrap()
                    };
                    match key.to_ascii_lowercase().as_str() {
                        "sources" | "path" | "paths" => {
                            for item in parse_string_array(val)? {
                                entry.sources.push(resolve_rel(base_dir, &item));
                            }
                        }
                        "exclude" | "excludes" => {
                            for item in parse_string_array(val)? {
                                entry.excludes.push(item);
                            }
                        }
                        _ => {}
                    }
                }
            }
            "generics" => {
                self.generics
                    .push((key.to_ascii_lowercase(), parse_const_val(val)));
            }
            "sim" => match key.to_ascii_lowercase().as_str() {
                "stop" => self.sim_stop = Some(unquote(val)),
                "wave_scope" => self.wave_scope = Some(unquote(val)),
                "fail_on_timeout" => self.sim_fail_on_timeout = parse_bool(val, lineno)?,
                "require_finish" => self.sim_require_finish = parse_bool(val, lineno)?,
                _ => {}
            },
            "test" => match key.to_ascii_lowercase().as_str() {
                "stop" if self.sim_stop.is_none() => self.sim_stop = Some(unquote(val)),
                "fail_on_timeout" => self.sim_fail_on_timeout = parse_bool(val, lineno)?,
                "require_finish" => self.sim_require_finish = parse_bool(val, lineno)?,
                "filter" | "pattern" => self.test_filter = Some(unquote(val)),
                _ => {}
            },
            "formal" => match key.to_ascii_lowercase().as_str() {
                "solver" => self.formal_solver = Some(unquote(val)),
                "clock" => self.formal_clock = Some(unquote(val)),
                "cycles" => {
                    self.formal_cycles = Some(
                        val.trim()
                            .parse::<usize>()
                            .map_err(|_| format!("forkline.toml:{lineno}: invalid integer `{val}`"))?,
                    );
                }
                _ => {}
            },
            "cdc" => match key.to_ascii_lowercase().as_str() {
                "waive" | "ignore" => {
                    for item in parse_string_array(val)? {
                        self.cdc_waives.push(item);
                    }
                }
                "related_clocks" | "sync_groups" => {
                    for item in parse_string_array(val)? {
                        self.cdc_related_clocks.push(item);
                    }
                }
                "sdc" | "pdc" => {
                    self.cdc_sdc = Some(resolve_rel(base_dir, &unquote(val)));
                }
                "async_inputs" => self.cdc_async_inputs = parse_bool(val, lineno)?,
                _ => {}
            },
            _ => {}
        }
        Ok(())
    }
}

fn resolve_rel(base: &Path, raw: &str) -> PathBuf {
    let p = PathBuf::from(raw);
    if p.is_absolute() || base.as_os_str().is_empty() || base == Path::new(".") {
        p
    } else {
        base.join(p)
    }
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
    let s = raw.trim();
    if (s.starts_with('"') && s.ends_with('"') && s.len() >= 2)
        || (s.starts_with('\'') && s.ends_with('\'') && s.len() >= 2)
    {
        s[1..s.len() - 1].to_owned()
    } else {
        s.to_owned()
    }
}

fn parse_bool(raw: &str, lineno: usize) -> Result<bool, String> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(format!("forkline.toml:{lineno}: expected true/false, got `{raw}`")),
    }
}

fn parse_const_val(raw: &str) -> ConstVal {
    let s = raw.trim();
    if s.eq_ignore_ascii_case("true") {
        ConstVal::Bool(true)
    } else if s.eq_ignore_ascii_case("false") {
        ConstVal::Bool(false)
    } else if let Ok(n) = s.replace('_', "").parse::<i64>() {
        ConstVal::Int(n)
    } else if let Ok(f) = s.replace('_', "").parse::<f64>() {
        ConstVal::Real(f)
    } else {
        ConstVal::Str(unquote(s))
    }
}

fn parse_string_array(raw: &str) -> Result<Vec<String>, String> {
    let s = raw.trim();
    if !s.starts_with('[') || !s.ends_with(']') {
        return Ok(vec![unquote(s)]);
    }
    let inner = &s[1..s.len() - 1];
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_dq = false;
    let mut in_sq = false;
    for ch in inner.chars() {
        match ch {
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

/// Match a file path against an `exclude` glob pattern (`**`, `*`, `?`, case-insensitive,
/// slash-normalized). Matches against the full normalized path, any trailing suffix segment
/// boundary, or the file basename when the pattern contains no `/`.
pub(crate) fn path_matches_exclude(path: &Path, raw_pattern: &str) -> bool {
    let pat = raw_pattern
        .trim()
        .replace('\\', "/")
        .trim_start_matches("./")
        .to_ascii_lowercase();
    if pat.is_empty() {
        return false;
    }
    let norm = path
        .to_string_lossy()
        .replace('\\', "/")
        .trim_start_matches("./")
        .to_ascii_lowercase();
    if !pat.contains('/') {
        let fname = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_ascii_lowercase();
        if glob_path_match(&pat, &fname) {
            return true;
        }
    }
    if glob_path_match(&pat, &norm) {
        return true;
    }
    // Also match suffix at `/` boundaries so `"synth/**"` matches `"proj/synth/foo.vhd"`.
    for (idx, ch) in norm.char_indices() {
        if ch == '/' && idx + 1 < norm.len() && glob_path_match(&pat, &norm[idx + 1..]) {
            return true;
        }
    }
    false
}

fn glob_path_match(pat: &str, text: &str) -> bool {
    let pb = pat.as_bytes();
    let tb = text.as_bytes();
    glob_rec(pb, tb)
}

fn glob_rec(pb: &[u8], tb: &[u8]) -> bool {
    if pb.is_empty() {
        return tb.is_empty();
    }
    if pb.starts_with(b"**/") {
        if glob_rec(&pb[3..], tb) {
            return true;
        }
        for i in 0..tb.len() {
            if tb[i] == b'/' && glob_rec(&pb[3..], &tb[i + 1..]) {
                return true;
            }
        }
        return false;
    }
    if pb == b"**" {
        return true;
    }
    if pb[0] == b'*' {
        if glob_rec(&pb[1..], tb) {
            return true;
        }
        if !tb.is_empty() && tb[0] != b'/' {
            return glob_rec(pb, &tb[1..]);
        }
        return false;
    }
    if tb.is_empty() {
        return false;
    }
    if pb[0] == b'?' {
        return tb[0] != b'/' && glob_rec(&pb[1..], &tb[1..]);
    }
    pb[0] == tb[0] && glob_rec(&pb[1..], &tb[1..])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_project_manifest_with_multiline_sources_libs_and_generics() {
        let toml = r#"
# Example Forkline project manifest
[project]
name = "demo-soc"
top = "tb_uart"
strict_entities = true
sources = [
  "rtl/uart.vhd",
  "tb/tb_uart.vhd", # inline comment
]

[libraries]
tbf = "lib/tbf"

[generics]
G_BAUD = 115_200
G_BUG = false
G_LABEL = "fast"

[sim]
stop = "500us"
wave_scope = "u_dut"

[formal]
solver = "z3"
cycles = 12
"#;
        let m = ProjectManifest::parse(toml, Path::new("proj")).unwrap();
        assert_eq!(m.name.as_deref(), Some("demo-soc"));
        assert_eq!(m.top.as_deref(), Some("tb_uart"));
        assert!(m.strict_entities);
        assert_eq!(m.sources.len(), 2);
        assert_eq!(m.sources[0], PathBuf::from("proj").join("rtl/uart.vhd"));
        assert_eq!(m.libraries.len(), 1);
        assert_eq!(m.libraries[0].name, "tbf");
        assert_eq!(m.libraries[0].sources, vec![PathBuf::from("proj").join("lib/tbf")]);
        assert_eq!(m.generics.len(), 3);
        assert_eq!(m.sim_stop.as_deref(), Some("500us"));
        assert_eq!(m.wave_scope.as_deref(), Some("u_dut"));
        assert_eq!(m.formal_solver.as_deref(), Some("z3"));
        assert_eq!(m.formal_cycles, Some(12));
    }

    #[test]
    fn parses_excludes_library_tables_cdc_and_timeout_flags() {
        let toml = r#"
[project]
sources = ["rtl", "tb"]
exclude = ["synth/**", "*_synth.vhd"]

[libraries]
lifcl = ["rtl/lattice/lifcl40_prims.vhd", "ip/clocks"]

[libraries.vendor]
sources = ["vendor/sim"]
exclude = ["vendor/sim/*_enc.vhd"]

[sim]
fail_on_timeout = true
require_finish = true

[cdc]
related_clocks = ["sclk:eclk"]
waive = ["*u_dbg*"]
sdc = "constraints/top.sdc"
"#;
        let m = ProjectManifest::parse(toml, Path::new("proj")).unwrap();
        assert_eq!(m.excludes, vec!["synth/**", "*_synth.vhd"]);
        assert_eq!(m.libraries.len(), 2);
        assert_eq!(m.libraries[0].name, "lifcl");
        assert_eq!(m.libraries[0].sources.len(), 2);
        assert_eq!(m.libraries[1].name, "vendor");
        assert_eq!(m.libraries[1].excludes, vec!["vendor/sim/*_enc.vhd"]);
        assert!(m.sim_fail_on_timeout);
        assert!(m.sim_require_finish);
        assert_eq!(m.cdc_related_clocks, vec!["sclk:eclk"]);
        assert_eq!(m.cdc_waives, vec!["*u_dbg*"]);
        assert_eq!(m.cdc_sdc, Some(PathBuf::from("proj").join("constraints/top.sdc")));

        assert!(path_matches_exclude(
            Path::new("proj/synth/lifcl40_prim_synth.vhd"),
            "synth/**"
        ));
        assert!(path_matches_exclude(
            Path::new("rtl/lattice/foo_synth.vhd"),
            "*_synth.vhd"
        ));
        assert!(!path_matches_exclude(
            Path::new("rtl/lattice/lifcl40_prims.vhd"),
            "*_synth.vhd"
        ));
    }

    #[test]
    fn fuzz_manifest_parser_never_panics_on_malformed_toml() {
        let base = Path::new(".");
        let adversarial = [
            "",
            "[",
            "[]",
            "[[[[",
            "=",
            "a = [",
            "sources = [\"unterminated",
            "sources = [\"a\", \"b\"",
            "[formal]\ncycles = -1",
            "[formal]\ncycles = 999999999999999999999999999999",
            "[project]\nstrict_entities = maybe",
            "key = \"\\\"\0\r\n[section]\n=bad",
        ];
        for case in adversarial {
            let _ = ProjectManifest::parse(case, base);
        }
        let mut rng: u64 = 0x70A1_F022_1234_5678;
        let alpha = b"abcdefghijklmnopqrstuvwxyz0123456789[]=\"#, \t\r\n\0\\";
        for _ in 0..300 {
            let mut s = String::new();
            for _ in 0..80 {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                s.push(alpha[(rng as usize) % alpha.len()] as char);
            }
            let _ = ProjectManifest::parse(&s, base);
        }
    }
}
