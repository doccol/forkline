//! Confine filesystem paths to a canonical project root.
//!
//! Mirrors `probe_mcp.py` `confine`: reject raw strings that start with `-`,
//! resolve like `realpath` (symlinks followed, `..` collapsed), then require
//! the result to stay inside the root by path components (`strip_prefix`).

use std::collections::{HashSet, VecDeque};
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Component, Path, PathBuf};

/// Owned path piece so symlink targets can be queued after `read_link` returns.
#[derive(Clone)]
enum Part {
    Prefix(OsString),
    Root,
    Cur,
    Parent,
    Normal(OsString),
}

#[derive(Debug, Clone)]
pub struct PathJail {
    root: PathBuf,
}

#[derive(Debug)]
pub struct JailError {
    pub message: String,
}

impl std::fmt::Display for JailError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for JailError {}

impl PathJail {
    /// Canonicalize `root`. It must exist and be a directory.
    pub fn new(root: impl AsRef<Path>) -> Result<Self, JailError> {
        let root = root.as_ref();
        let canon = fs::canonicalize(root).map_err(|e| JailError {
            message: format!("cannot canonicalize root {}: {e}", root.display()),
        })?;
        if !canon.is_dir() {
            return Err(JailError {
                message: format!("root {} is not a directory", canon.display()),
            });
        }
        Ok(Self { root: canon })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Resolve `raw` against the jail root.
    ///
    /// `must_exist` requires the resolved path to exist after symlinks are followed.
    /// Missing leaves are still resolved through the longest existing ancestor so
    /// `..` and symlink escapes are rejected before the path is created.
    pub fn confine(&self, raw: &str, must_exist: bool) -> Result<PathBuf, JailError> {
        validate_raw_path(raw)?;

        let raw_path = Path::new(raw);
        let resolved = if raw_path.is_absolute() {
            realpath_from_parts(parts_of(raw_path))?
        } else {
            let mut parts = parts_of(&self.root);
            parts.extend(parts_of_relative(raw)?);
            realpath_from_parts(parts)?
        };

        if resolved != self.root && resolved.strip_prefix(&self.root).is_err() {
            return Err(JailError {
                message: format!("path {raw:?} resolves outside the project root"),
            });
        }
        if must_exist && !resolved.exists() {
            return Err(JailError {
                message: format!("path {raw:?} does not exist"),
            });
        }
        Ok(resolved)
    }
}

fn validate_raw_path(raw: &str) -> Result<(), JailError> {
    if raw.is_empty() {
        return Err(JailError {
            message: "path must not be empty".to_string(),
        });
    }
    if raw.contains('\0') {
        return Err(JailError {
            message: "path must not contain NUL bytes".to_string(),
        });
    }
    if raw.starts_with('-') {
        return Err(JailError {
            message: "path must not start with '-'".to_string(),
        });
    }

    let raw_path = Path::new(raw);
    if !raw_path.is_absolute() {
        // Reject Windows drive-relative paths ("C:foo") both via Path::components() on Windows
        // and cross-platform lexical inspection.
        if raw_path
            .components()
            .any(|c| matches!(c, Component::Prefix(_)))
        {
            return Err(JailError {
                message: format!("drive-relative path {raw:?} is not allowed"),
            });
        }
        let bytes = raw.as_bytes();
        if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
            return Err(JailError {
                message: format!("drive-relative path {raw:?} is not allowed"),
            });
        }
        for seg in raw.split(['/', '\\']) {
            if seg.contains(':') {
                return Err(JailError {
                    message: format!(
                        "colon in path segment {raw:?} is not allowed (NTFS ADS / drive-relative)"
                    ),
                });
            }
        }
    } else if cfg!(windows) {
        for comp in raw_path.components() {
            if let Component::Normal(name) = comp
                && name.to_string_lossy().contains(':')
            {
                return Err(JailError {
                    message: format!(
                        "colon in path component {raw:?} is not allowed (NTFS ADS)"
                    ),
                });
            }
        }
    }
    Ok(())
}

fn parts_of_relative(raw: &str) -> Result<VecDeque<Part>, JailError> {
    let mut out = VecDeque::new();
    for seg in raw.split(['/', '\\']) {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            out.push_back(Part::Parent);
            continue;
        }
        if seg.contains(':') {
            return Err(JailError {
                message: format!("invalid colon in path component {seg:?}"),
            });
        }
        out.push_back(Part::Normal(OsString::from(seg)));
    }
    Ok(out)
}

/// `os.path.realpath` equivalent: follow symlinks, collapse `.` and `..`, and
/// keep a lexical tail when a component is missing.
fn parts_of(path: &Path) -> VecDeque<Part> {
    let mut out = VecDeque::new();
    for comp in path.components() {
        match comp {
            Component::Prefix(prefix) => {
                out.push_back(Part::Prefix(prefix.as_os_str().to_os_string()));
            }
            Component::RootDir => out.push_back(Part::Root),
            Component::CurDir => out.push_back(Part::Cur),
            Component::ParentDir => out.push_back(Part::Parent),
            Component::Normal(name) => {
                // Note: On Windows verbatim paths (`\\?\...`), `Path::components` does not
                // normalize `/` separators or `.` / `..` segments; normalize them explicitly.
                if cfg!(windows)
                    && let Some(s) = name.to_str()
                    && (s.contains('/') || s.contains('\\') || s == "." || s == "..")
                {
                    for sub in s.split(['/', '\\']) {
                        match sub {
                            "" | "." => {}
                            ".." => out.push_back(Part::Parent),
                            other => out.push_back(Part::Normal(OsString::from(other))),
                        }
                    }
                    continue;
                }
                if name == OsStr::new(".") {
                    out.push_back(Part::Cur);
                } else if name == OsStr::new("..") {
                    out.push_back(Part::Parent);
                } else {
                    out.push_back(Part::Normal(name.to_os_string()));
                }
            }
        }
    }
    out
}

fn realpath_from_parts(mut rest: VecDeque<Part>) -> Result<PathBuf, JailError> {
    let mut stack: Vec<OsString> = Vec::new();
    let mut root_len: usize = 0;
    let mut seen_links: HashSet<PathBuf> = HashSet::new();

    while let Some(comp) = rest.pop_front() {
        match comp {
            Part::Prefix(prefix) => {
                stack.clear();
                stack.push(prefix);
                root_len = 1;
            }
            Part::Root => {
                if root_len == 1
                    && stack.len() == 1
                    && !stack[0].is_empty()
                    && stack[0] != "/"
                    && stack[0] != "\\"
                {
                    // Windows drive/UNC prefix followed by RootDir: keep prefix!
                    stack.push(OsString::from(OsStr::new(std::path::MAIN_SEPARATOR_STR)));
                    root_len = 2;
                } else {
                    stack.clear();
                    stack.push(OsString::from(OsStr::new(std::path::MAIN_SEPARATOR_STR)));
                    root_len = 1;
                }
            }
            Part::Cur => {}
            Part::Parent => {
                if stack.len() > root_len {
                    stack.pop();
                }
            }
            Part::Normal(name) => {
                if cfg!(windows) && name.to_string_lossy().contains(':') {
                    return Err(JailError {
                        message: format!("invalid colon in path component {name:?}"),
                    });
                }
                stack.push(name);
                let cur = stack_to_path(&stack);
                match fs::symlink_metadata(&cur) {
                    Ok(meta) if meta.file_type().is_symlink() => {
                        if !seen_links.insert(cur.clone()) {
                            return Err(JailError {
                                message: format!("symlink loop at {}", cur.display()),
                            });
                        }
                        let target = fs::read_link(&cur).map_err(|e| JailError {
                            message: format!("cannot read symlink {}: {e}", cur.display()),
                        })?;
                        stack.pop();
                        if target.is_absolute() {
                            stack.clear();
                            root_len = 0;
                        }
                        let target_parts = parts_of(&target);
                        for c in target_parts.into_iter().rev() {
                            rest.push_front(c);
                        }
                    }
                    Ok(_) => {
                        // Canonicalize existing ancestors so Windows drive/case/verbatim
                        // prefixes always match `self.root`.
                        if let Ok(canon) = fs::canonicalize(&cur) {
                            stack.clear();
                            root_len = 0;
                            for c in canon.components() {
                                match c {
                                    Component::Prefix(p) => {
                                        stack.push(p.as_os_str().to_os_string());
                                        root_len = 1;
                                    }
                                    Component::RootDir => {
                                        stack.push(OsString::from(OsStr::new(
                                            std::path::MAIN_SEPARATOR_STR,
                                        )));
                                        root_len = stack.len();
                                    }
                                    Component::Normal(n) => stack.push(n.to_os_string()),
                                    _ => {}
                                }
                            }
                        }
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    Err(e) => {
                        return Err(JailError {
                            message: format!("cannot stat {}: {e}", cur.display()),
                        });
                    }
                }
            }
        }
    }

    if stack.is_empty() {
        return Err(JailError {
            message: "cannot resolve empty path".to_owned(),
        });
    }
    Ok(stack_to_path(&stack))
}

fn stack_to_path(stack: &[OsString]) -> PathBuf {
    let mut out = PathBuf::new();
    for part in stack {
        out.push(part);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    fn scratch(name: &str) -> PathBuf {
        static N: AtomicU64 = AtomicU64::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "forkline-mcp-{}-{}-{}",
            std::process::id(),
            name,
            n
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn jail_allows_path_inside_root() {
        let base = scratch("inside");
        let root = base.join("root");
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("ok.txt"), b"ok").unwrap();
        let jail = PathJail::new(&root).unwrap();
        let got = jail.confine("ok.txt", true).unwrap();
        assert!(got.strip_prefix(jail.root()).is_ok());
        assert!(got.ends_with("ok.txt"));
        assert_eq!(got, jail.root().join("ok.txt"));
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn jail_rejects_dash_prefixed_path() {
        let base = scratch("dash");
        let root = base.join("root");
        fs::create_dir_all(&root).unwrap();
        let jail = PathJail::new(&root).unwrap();
        assert!(jail.confine("-secret", false).is_err());
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn jail_rejects_dotdot_escape() {
        let base = scratch("dotdot");
        let root = base.join("root");
        fs::create_dir_all(&root).unwrap();
        fs::write(base.join("outside"), b"no").unwrap();
        let jail = PathJail::new(&root).unwrap();
        assert!(jail.confine("../outside", false).is_err());
        assert!(jail.confine("../outside", true).is_err());
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    #[cfg(unix)]
    fn jail_rejects_symlink_escape() {
        let base = scratch("symlink");
        let root = base.join("root");
        fs::create_dir_all(&root).unwrap();
        let outside = base.join("secret.txt");
        fs::write(&outside, b"secret").unwrap();
        std::os::unix::fs::symlink(&outside, root.join("link")).unwrap();
        let jail = PathJail::new(&root).unwrap();
        assert!(jail.confine("link", true).is_err());
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn jail_handles_nonexistent_leaf_inside_and_outside_root() {
        let base = scratch("missing");
        let root = base.join("root");
        fs::create_dir_all(root.join("sub")).unwrap();
        let jail = PathJail::new(&root).unwrap();
        let inside = jail.confine("sub/new_file.vhd", false).unwrap();
        assert!(inside.strip_prefix(jail.root()).is_ok());
        assert!(jail.confine("sub/../../escape.vhd", false).is_err());
        assert!(jail.confine("../../../../ESCAPED_DIR/x", false).is_err());
        assert!(jail.confine("../../../../ESCAPED_DIR/x", true).is_err());
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn jail_rejects_drive_relative_and_ntfs_ads_paths() {
        let base = scratch("win_ads");
        let root = base.join("root");
        fs::create_dir_all(root.join("sub")).unwrap();
        let jail = PathJail::new(&root).unwrap();
        assert!(jail.confine("C:foo", false).is_err());
        assert!(jail.confine("C:foo", true).is_err());
        assert!(jail.confine("sub/out.vcd:ads", false).is_err());
        assert!(jail.confine("out.vcd:$DATA", false).is_err());
        let _ = fs::remove_dir_all(&base);
    }
}
