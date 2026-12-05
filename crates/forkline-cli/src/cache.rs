//! Zero-dependency content-addressed on-disk compilation cache (`.forkline/cache`, M13).
//!
//! Caches per-file parse verification, lossless roundtrip status, and declared design-unit
//! metadata keyed by `(tool_version, FIPS 180-4 SHA-256(source))` so repeated `forkline parse`
//! and dependency scans over multi-hundred-file RTL repos hit near-instant warm speeds.

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicU64, Ordering};

use forkline_base::{Json, sha256_hex};

const CACHE_SCHEMA_VERSION: u64 = 1;
const CACHE_GIT_SHA: &str = env!("FORKLINE_GIT_SHA");
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Debug)]
pub(crate) struct CachedFileEntry {
    pub sha256: String,
    pub ok: bool,
    pub errors: usize,
    pub roundtrip_ok: bool,
    pub units: Vec<String>,
}

#[derive(Clone, Debug)]
pub(crate) struct CachedCheckEntry {
    pub workspace_sha256: String,
    pub files: usize,
    pub entities: usize,
    pub packages: usize,
}

pub(crate) struct DiskCache {
    dir: PathBuf,
    enabled: bool,
}

/// Cache-key tag for this build: the git sha plus, for dirty or unknown trees, a fingerprint of the
/// running executable (size + mtime), so two different builds of one commit never share entries.
pub(crate) fn build_tag() -> String {
    let fp = std::env::current_exe()
        .and_then(std::fs::metadata)
        .ok()
        .map(|md| {
            let mt = md
                .modified()
                .ok()
                .and_then(|m| m.duration_since(std::time::UNIX_EPOCH).ok())
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            (md.len(), mt)
        });
    tag_for(CACHE_GIT_SHA, fp)
}

fn tag_for(sha: &str, fp: Option<(u64, u128)>) -> String {
    let mut t: String = sha
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    if (sha.contains("dirty") || sha.contains("unknown"))
        && let Some((len, mt)) = fp
    {
        t.push_str(&format!("_x{len}_{mt}"));
    }
    t
}

#[cfg(test)]
mod build_tag_tests {
    use super::tag_for;

    #[test]
    fn dirty_builds_with_different_binaries_do_not_share_cache_keys() {
        assert_ne!(tag_for("abc-dirty", Some((10, 1))), tag_for("abc-dirty", Some((10, 2))));
        assert_ne!(tag_for("unknown", Some((10, 1))), tag_for("unknown", Some((11, 1))));
    }

    #[test]
    fn clean_builds_keep_a_stable_key() {
        assert_eq!(tag_for("abc123", Some((10, 1))), tag_for("abc123", Some((99, 7))));
    }
}

impl DiskCache {
    pub(crate) fn open(explicit_dir: Option<&Path>, enabled: bool) -> Self {
        let env_disable = std::env::var("FORKLINE_NO_CACHE")
            .ok()
            .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
        let dir = explicit_dir
            .map(PathBuf::from)
            .or_else(|| std::env::var("FORKLINE_CACHE_DIR").ok().map(PathBuf::from))
            .unwrap_or_else(default_project_cache_dir);
        Self {
            dir,
            enabled: enabled && !env_disable,
        }
    }

    pub(crate) fn is_enabled(&self) -> bool {
        self.enabled
    }

    pub(crate) fn dir(&self) -> &Path {
        &self.dir
    }

    pub(crate) fn cache_path(&self, sha256: &str) -> PathBuf {
        let git_tag: String = build_tag();
        let key = format!(
            "{}_{}_v{}_{}",
            env!("CARGO_PKG_VERSION").replace('.', "_"),
            git_tag,
            CACHE_SCHEMA_VERSION,
            sha256
        );
        self.dir.join(format!("{key}.json"))
    }

    pub(crate) fn hash_source(src: &str) -> String {
        sha256_hex(src.as_bytes())
    }

    pub(crate) fn check_cache_path(&self, ws_sha256: &str) -> PathBuf {
        let git_tag: String = build_tag();
        let key = format!(
            "check_{}_{}_v{}_{}",
            env!("CARGO_PKG_VERSION").replace('.', "_"),
            git_tag,
            CACHE_SCHEMA_VERSION,
            ws_sha256
        );
        self.dir.join(format!("{key}.json"))
    }

    pub(crate) fn get_check(&self, ws_sha256: &str) -> Option<CachedCheckEntry> {
        if !self.enabled {
            return None;
        }
        let path = self.check_cache_path(ws_sha256);
        let text = std::fs::read_to_string(&path).ok()?;
        let j = Json::parse(&text).ok()?;
        if j.get("schema").and_then(Json::as_u64) != Some(CACHE_SCHEMA_VERSION) {
            return None;
        }
        if j.get("git_sha").and_then(Json::as_str) != Some(CACHE_GIT_SHA) {
            return None;
        }
        if j.get("workspace_sha256").and_then(Json::as_str) != Some(ws_sha256) {
            return None;
        }
        Some(CachedCheckEntry {
            workspace_sha256: ws_sha256.to_owned(),
            files: j.get("files").and_then(Json::as_u64)? as usize,
            entities: j.get("entities").and_then(Json::as_u64)? as usize,
            packages: j.get("packages").and_then(Json::as_u64)? as usize,
        })
    }

    pub(crate) fn put_check(&self, entry: &CachedCheckEntry) {
        if !self.enabled {
            return;
        }
        if std::fs::create_dir_all(&self.dir).is_err() {
            return;
        }
        let j = Json::obj(vec![
            ("schema", Json::UInt(CACHE_SCHEMA_VERSION)),
            ("tool_version", Json::from(env!("CARGO_PKG_VERSION"))),
            ("git_sha", Json::from(CACHE_GIT_SHA)),
            (
                "workspace_sha256",
                Json::from(entry.workspace_sha256.as_str()),
            ),
            ("files", Json::from(entry.files)),
            ("entities", Json::from(entry.entities)),
            ("packages", Json::from(entry.packages)),
        ]);
        let path = self.check_cache_path(&entry.workspace_sha256);
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = path.with_extension(format!("json.{}.{}.tmp", std::process::id(), seq));
        if std::fs::write(&tmp, j.to_string_compact()).is_ok()
            && std::fs::rename(&tmp, &path).is_err()
        {
            let _ = std::fs::remove_file(&tmp);
        }
    }

    pub(crate) fn get(&self, sha256: &str) -> Option<CachedFileEntry> {
        if !self.enabled {
            return None;
        }
        let path = self.cache_path(sha256);
        let text = std::fs::read_to_string(&path).ok()?;
        let j = Json::parse(&text).ok()?;
        if j.get("schema").and_then(Json::as_u64) != Some(CACHE_SCHEMA_VERSION) {
            return None;
        }
        if j.get("git_sha").and_then(Json::as_str) != Some(CACHE_GIT_SHA) {
            return None;
        }
        if j.get("sha256").and_then(Json::as_str) != Some(sha256) {
            return None;
        }
        let ok = j.get("ok").and_then(Json::as_bool)?;
        let errors = j.get("errors").and_then(Json::as_u64).unwrap_or(0) as usize;
        let roundtrip_ok = j.get("roundtrip_ok").and_then(Json::as_bool).unwrap_or(ok);
        let units = j
            .get("units")
            .and_then(Json::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(Json::as_str)
                    .map(str::to_owned)
                    .collect()
            })
            .unwrap_or_default();
        Some(CachedFileEntry {
            sha256: sha256.to_owned(),
            ok,
            errors,
            roundtrip_ok,
            units,
        })
    }

    pub(crate) fn put(&self, entry: &CachedFileEntry) {
        if !self.enabled || !entry.ok {
            // Only cache clean, error-free files so diagnostics are always rendered verbatim!
            return;
        }
        if std::fs::create_dir_all(&self.dir).is_err() {
            return;
        }
        let j = Json::obj(vec![
            ("schema", Json::UInt(CACHE_SCHEMA_VERSION)),
            ("tool_version", Json::from(env!("CARGO_PKG_VERSION"))),
            ("git_sha", Json::from(CACHE_GIT_SHA)),
            ("sha256", Json::from(entry.sha256.as_str())),
            ("ok", Json::Bool(entry.ok)),
            ("errors", Json::from(entry.errors)),
            ("roundtrip_ok", Json::Bool(entry.roundtrip_ok)),
            (
                "units",
                Json::Array(entry.units.iter().map(|u| Json::from(u.as_str())).collect()),
            ),
        ]);
        let path = self.cache_path(&entry.sha256);
        // Atomic write via PID + sequence-counter temp file rename so concurrent threads/processes
        // never collide or observe half-written JSON.
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = path.with_extension(format!("json.{}.{}.tmp", std::process::id(), seq));
        if std::fs::write(&tmp, j.to_string_compact()).is_ok()
            && std::fs::rename(&tmp, &path).is_err()
        {
            let _ = std::fs::remove_file(&tmp);
        }
    }

    pub(crate) fn stats(&self) -> (usize, u64) {
        let Ok(rd) = std::fs::read_dir(&self.dir) else {
            return (0, 0);
        };
        let mut count = 0usize;
        let mut bytes = 0u64;
        for entry in rd.flatten() {
            let p = entry.path();
            let is_json_entry = p
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("json"))
                && !p
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with(".tmp") || n.contains(".tmp."));
            if !is_json_entry {
                continue;
            }
            if let Ok(meta) = entry.metadata()
                && meta.is_file()
            {
                count += 1;
                bytes += meta.len();
            }
        }
        (count, bytes)
    }

    pub(crate) fn clean(&self) -> std::io::Result<usize> {
        let Ok(rd) = std::fs::read_dir(&self.dir) else {
            return Ok(0);
        };
        let mut removed = 0usize;
        for entry in rd.flatten() {
            let path = entry.path();
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if path.is_file()
                && (name.ends_with(".json") || name.contains(".json."))
                && std::fs::remove_file(&path).is_ok()
            {
                removed += 1;
            }
        }
        Ok(removed)
    }

    pub(crate) fn gc(&self) -> std::io::Result<usize> {
        let Ok(rd) = std::fs::read_dir(&self.dir) else {
            return Ok(0);
        };
        let git_tag: String = build_tag();
        let ver = env!("CARGO_PKG_VERSION").replace('.', "_");
        let cur_parse = format!("{ver}_{git_tag}_v{CACHE_SCHEMA_VERSION}_");
        let cur_check = format!("check_{ver}_{git_tag}_v{CACHE_SCHEMA_VERSION}_");
        let mut removed = 0usize;
        for entry in rd.flatten() {
            let path = entry.path();
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if path.is_file()
                && name.ends_with(".json")
                && !name.starts_with(&cur_parse)
                && !name.starts_with(&cur_check)
                && std::fs::remove_file(&path).is_ok()
            {
                removed += 1;
            }
        }
        Ok(removed)
    }
}

fn default_project_cache_dir() -> PathBuf {
    if let Ok(cwd) = std::env::current_dir() {
        for anc in cwd.ancestors() {
            if anc.join("forkline.toml").is_file() || anc.join(".git").exists() {
                return anc.join(".forkline").join("cache");
            }
        }
    }
    PathBuf::from(".forkline").join("cache")
}

pub(crate) fn cmd_cache(args: &[String]) -> ExitCode {
    let mut sub = "status";
    let mut json_out = false;
    for a in args {
        if a == "--json" {
            json_out = true;
        } else if !a.starts_with('-') {
            sub = a.as_str();
        }
    }
    let cache = DiskCache::open(None, true);
    match sub {
        "status" => {
            let (entries, bytes) = cache.stats();
            if json_out {
                println!(
                    "{}",
                    Json::obj(vec![
                        ("ok", Json::Bool(true)),
                        ("dir", Json::from(cache.dir().display().to_string())),
                        ("entries", Json::from(entries)),
                        ("bytes", Json::UInt(bytes)),
                    ])
                    .to_string_compact()
                );
            } else {
                println!(
                    "forkline cache `{}`: {} cached entries ({:.1} KiB)",
                    cache.dir().display(),
                    entries,
                    bytes as f64 / 1024.0
                );
            }
            ExitCode::SUCCESS
        }
        "gc" => match cache.gc() {
            Ok(n) => {
                if json_out {
                    println!(
                        "{}",
                        Json::obj(vec![
                            ("ok", Json::Bool(true)),
                            ("dir", Json::from(cache.dir().display().to_string())),
                            ("pruned", Json::from(n)),
                        ])
                        .to_string_compact()
                    );
                } else {
                    println!("forkline cache gc: pruned {n} stale entries");
                }
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("forkline cache gc: {e}");
                ExitCode::FAILURE
            }
        },
        "clean" => match cache.clean() {
            Ok(n) => {
                if json_out {
                    println!(
                        "{}",
                        Json::obj(vec![
                            ("ok", Json::Bool(true)),
                            ("dir", Json::from(cache.dir().display().to_string())),
                            ("removed", Json::from(n)),
                        ])
                        .to_string_compact()
                    );
                } else {
                    println!(
                        "forkline cache clean: removed {} entries from `{}`",
                        n,
                        cache.dir().display()
                    );
                }
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("forkline cache clean failed: {e}");
                ExitCode::FAILURE
            }
        },
        other => {
            eprintln!("forkline cache: unknown subcommand `{other}` (expected: status | clean)");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn content_addressed_disk_cache_roundtrips_and_invalidates_on_edit() {
        // The NVC gate (and other callers) export FORKLINE_NO_CACHE=1 in the
        // process environment. DiskCache::open honours that even when `enabled`
        // is true, so override it here and restore afterwards. This test must
        // pass with or without the variable in the parent environment.
        let prev_no_cache = std::env::var_os("FORKLINE_NO_CACHE");
        // SAFETY: this test is serial with respect to DiskCache::open's env
        // read; we restore the previous value in the Drop of `_env`.
        unsafe { std::env::set_var("FORKLINE_NO_CACHE", "0") };
        struct RestoreEnv(Option<std::ffi::OsString>);
        impl Drop for RestoreEnv {
            fn drop(&mut self) {
                unsafe {
                    match &self.0 {
                        Some(v) => std::env::set_var("FORKLINE_NO_CACHE", v),
                        None => std::env::remove_var("FORKLINE_NO_CACHE"),
                    }
                }
            }
        }
        let _env = RestoreEnv(prev_no_cache);

        let dir = std::env::temp_dir().join(format!("forkline_cache_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = DiskCache::open(Some(&dir), true);
        assert!(cache.is_enabled(), "cache must be enabled regardless of inherited FORKLINE_NO_CACHE");

        let src_v1 = "entity e is end entity e;";
        let h1 = DiskCache::hash_source(src_v1);
        assert!(cache.get(&h1).is_none());

        cache.put(&CachedFileEntry {
            sha256: h1.clone(),
            ok: true,
            errors: 0,
            roundtrip_ok: true,
            units: vec!["entity:e".to_owned()],
        });
        let hit = cache.get(&h1).expect("warm cache hit");
        assert!(hit.ok && hit.roundtrip_ok);
        assert_eq!(hit.units, vec!["entity:e".to_owned()]);

        // Content edit changes SHA-256 -> automatic cache miss!
        let h2 = DiskCache::hash_source("entity e is port (a : in bit); end entity e;");
        assert!(cache.get(&h2).is_none());

        // Filename prefix embeds `FORKLINE_GIT_SHA`, and `.tmp` files are ignored by `stats()`.
        let p1 = cache.cache_path(&h1);
        assert!(
            p1.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.contains(
                    &env!("FORKLINE_GIT_SHA")
                        .chars()
                        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                        .collect::<String>()
                ))
        );
        std::fs::write(dir.join("stray.json.123.0.tmp"), "{}").unwrap();

        let (cnt, bytes) = cache.stats();
        assert_eq!(cnt, 1);
        assert!(bytes > 0);
        assert!(cache.clean().unwrap() >= 1);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
