//! Native `tbf_abi_v1` (`caps = 0x1FF`, all 9 capabilities) runtime inside `SimState`.
//!
//! Replaces `VHPIDIRECT` C bindings, Linux-only POSIX `fork()` checkpoints, and
//! external `.ncdb` scraping with zero-copy, CoW-cloneable Rust primitives that
//! work identically on Windows, Linux, and macOS.

use std::collections::HashMap;
use std::fs;
use std::path::Path;
use std::sync::Arc;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::OnceLock;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use forkline_base::Json;
use forkline_elab::{ElaboratedDesign, SigId, ValueLayout};

use crate::value::{Logic9, SmallBytes};

pub const TBF_ABI_VERSION: i32 = 1;
pub const TBF_CAP_SHM: u64 = 1 << 0;
pub const TBF_CAP_BLOB: u64 = 1 << 1;
pub const TBF_CAP_WALL: u64 = 1 << 2;
pub const TBF_CAP_CKPT: u64 = 1 << 3;
pub const TBF_CAP_COV_SHM: u64 = 1 << 4;
pub const TBF_CAP_FAULT: u64 = 1 << 5;
pub const TBF_CAP_CONE: u64 = 1 << 6;
pub const TBF_CAP_XGUARD: u64 = 1 << 7;
pub const TBF_CAP_NET: u64 = 1 << 8;

/// All 9 `tbf_abi_v1` capabilities live natively across Windows, Linux, and macOS!
pub const TBF_ABI_CAPS_ALL: u64 = TBF_CAP_SHM
    | TBF_CAP_BLOB
    | TBF_CAP_WALL
    | TBF_CAP_CKPT
    | TBF_CAP_COV_SHM
    | TBF_CAP_FAULT
    | TBF_CAP_CONE
    | TBF_CAP_XGUARD
    | TBF_CAP_NET;

pub fn format_tbf_abi_discovery() -> String {
    format!(
        "tbf_abi_version={TBF_ABI_VERSION}\n\
         tbf_abi_caps=0x{TBF_ABI_CAPS_ALL:x}\n\
         TBF_CAP_SHM=1\n\
         TBF_CAP_BLOB=1\n\
         TBF_CAP_WALL=1\n\
         TBF_CAP_CKPT=1\n\
         TBF_CAP_COV_SHM=1\n\
         TBF_CAP_FAULT=1\n\
         TBF_CAP_CONE=1\n\
         TBF_CAP_XGUARD=1\n\
         TBF_CAP_NET=1"
    )
}

/// Monotonic wall-clock nanoseconds (matches `tbf_abi_wall_ns`).
pub fn monotonic_wall_ns() -> i64 {
    #[cfg(not(target_arch = "wasm32"))]
    {
        static START: OnceLock<Instant> = OnceLock::new();
        let t0 = START.get_or_init(Instant::now);
        (t0.elapsed().as_nanos() % (i32::MAX as u128)) as i64
    }
    #[cfg(target_arch = "wasm32")]
    {
        use std::sync::atomic::{AtomicI64, Ordering};
        static TICK: AtomicI64 = AtomicI64::new(0);
        TICK.fetch_add(1_000, Ordering::Relaxed) % (i32::MAX as i64)
    }
}

/// Cloneable `tbf_abi_v1` runtime state stored inside [`crate::state::SimState`].
#[derive(Clone, Debug, Default)]
pub struct TbfRuntime {
    /// Attached SHM slot names (`slot -> name`). Slot 0 is attached on demand.
    pub slots: HashMap<i32, String>,
    /// CoW byte-blob arena keyed by `(slot, blob_id)` — zero-copy on `SimState::clone()`!
    pub blobs: HashMap<(i32, i32), Arc<Vec<u8>>>,
    /// Checkpoint tags entered via `tbf_ckpt_enter(tag)`.
    pub ckpt_tags: Vec<(String, u64)>,
    /// Previous coverage bin count for `tbf_cov_delta`.
    pub cov_prev_hits: u32,
    /// `TBF_CAP_XGUARD`: armed post-reset `'U'`/`'X'` sentinel + optional glob filter.
    pub xguard_armed: bool,
    pub xguard_filter: String,
    pub xguard_violations: Vec<(u64, SigId)>,
    /// `TBF_CAP_NET`: captured Ethernet/CAN frames `(time_ns, bytes)` for PCAPng export.
    pub net_frames: Vec<(u64, Vec<u8>)>,
}

impl TbfRuntime {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn attach(&mut self, name: &str, slot: i32) -> i32 {
        if !(0..8).contains(&slot) {
            return -3; // c_C_BAD_ARG
        }
        self.slots.insert(slot, name.to_owned());
        0
    }

    pub fn write_blob(&mut self, slot: i32, blob_id: i32, bytes: Vec<u8>) -> i32 {
        if !(0..8).contains(&slot) || blob_id <= 0 {
            return -3;
        }
        self.slots.entry(slot).or_insert_with(|| "default".to_owned());
        let n = bytes.len() as i32;
        self.blobs.insert((slot, blob_id), Arc::new(bytes));
        n
    }

    pub fn read_blob(&self, slot: i32, blob_id: i32) -> Option<&[u8]> {
        self.blobs.get(&(slot, blob_id)).map(|v| v.as_slice())
    }

    pub fn free_blob(&mut self, slot: i32, blob_id: i32) {
        self.blobs.remove(&(slot, blob_id));
    }

    pub fn clear_slot(&mut self, slot: i32) {
        self.blobs.retain(|&(s, _), _| s != slot);
    }

    pub fn set_xguard(&mut self, armed: bool, filter_glob: &str) {
        self.xguard_armed = armed;
        self.xguard_filter = filter_glob.to_ascii_lowercase();
    }

    pub fn xguard_matches(&self, sig_path: &str) -> bool {
        if !self.xguard_armed {
            return false;
        }
        if self.xguard_filter.is_empty() || self.xguard_filter == "*" {
            return true;
        }
        simple_glob_match(&self.xguard_filter, &sig_path.to_ascii_lowercase())
    }

    /// Write all captured frames as a standard PCAPng file (Section Header + IDB + EPB blocks).
    pub fn write_pcapng(&self, path: &Path) -> Result<(), String> {
        let mut buf: Vec<u8> = Vec::new();
        // 1. Section Header Block (SHB, type 0x0A0D0D0A, len 28)
        buf.extend_from_slice(&0x0A0D_0D0Au32.to_le_bytes());
        buf.extend_from_slice(&28u32.to_le_bytes());
        buf.extend_from_slice(&0x1A2B_3C4Du32.to_le_bytes()); // byte-order magic
        buf.extend_from_slice(&1u16.to_le_bytes()); // major
        buf.extend_from_slice(&0u16.to_le_bytes()); // minor
        buf.extend_from_slice(&(-1i64).to_le_bytes()); // section length unspecified
        buf.extend_from_slice(&28u32.to_le_bytes());

        // 2. Interface Description Block (IDB, type 1, LinkType 1 = Ethernet, len 20)
        buf.extend_from_slice(&1u32.to_le_bytes());
        buf.extend_from_slice(&20u32.to_le_bytes());
        buf.extend_from_slice(&1u16.to_le_bytes()); // LINKTYPE_ETHERNET
        buf.extend_from_slice(&0u16.to_le_bytes()); // reserved
        buf.extend_from_slice(&65535u32.to_le_bytes()); // snaplen
        buf.extend_from_slice(&20u32.to_le_bytes());

        // 3. Enhanced Packet Blocks (EPB, type 6)
        for (time_ns, frame) in &self.net_frames {
            let cap_len = frame.len() as u32;
            let padded_len = (cap_len + 3) & !3;
            let block_len = 32 + padded_len;
            let ts_us = *time_ns / 1_000;
            buf.extend_from_slice(&6u32.to_le_bytes());
            buf.extend_from_slice(&block_len.to_le_bytes());
            buf.extend_from_slice(&0u32.to_le_bytes()); // interface_id
            buf.extend_from_slice(&((ts_us >> 32) as u32).to_le_bytes());
            buf.extend_from_slice(&((ts_us & 0xFFFF_FFFF) as u32).to_le_bytes());
            buf.extend_from_slice(&cap_len.to_le_bytes());
            buf.extend_from_slice(&cap_len.to_le_bytes());
            buf.extend_from_slice(frame);
            buf.extend(std::iter::repeat_n(0u8, (padded_len - cap_len) as usize));
            buf.extend_from_slice(&block_len.to_le_bytes());
        }

        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        fs::write(path, &buf).map_err(|e| format!("write pcapng {}: {e}", path.display()))
    }
}

/// Parsed `tbf_fault_load` specification (`{"kind":"sa0"|"sa1"|"flip","signal":"...","bit":0}`).
#[derive(Clone, Debug)]
pub struct TbfFaultSpec {
    pub kind: String,
    pub signal: String,
    pub bit: Option<usize>,
}

pub fn parse_tbf_fault_spec(raw: &str) -> Result<TbfFaultSpec, String> {
    let trimmed = raw.trim();
    let effective = if trimmed.is_empty() || trimmed == "*" {
        std::env::var("TBF_FAULT_SPEC")
            .or_else(|_| std::env::var("TBF_FAULT_CAMPAIGN"))
            .map_err(|_| "TBF_FAULT_SPEC not set".to_owned())?
    } else {
        trimmed.to_owned()
    };
    let j = Json::parse(&effective).map_err(|e| format!("bad fault spec json: {e}"))?;
    let kind = j
        .get("kind")
        .and_then(Json::as_str)
        .unwrap_or("sa0")
        .to_ascii_lowercase();
    let signal = j
        .get("signal")
        .and_then(Json::as_str)
        .ok_or_else(|| "fault spec missing 'signal'".to_owned())?
        .to_owned();
    let bit = j.get("bit").and_then(Json::as_u64).map(|b| b as usize);
    Ok(TbfFaultSpec { kind, signal, bit })
}

/// Resolve a case-insensitive exact or `.`-suffix signal path for `tbf_fault_load`.
pub fn resolve_tbf_signal(design: &ElaboratedDesign, raw: &str) -> Option<SigId> {
    let low = raw.trim().to_ascii_lowercase();
    if let Some(&sid) = design.path_to_sig.get(&low) {
        return Some(sid);
    }
    let dotted = if low.starts_with('.') {
        low.clone()
    } else {
        format!(".{low}")
    };
    if let Some(&sid) = design.path_to_sig.get(&dotted) {
        return Some(sid);
    }
    let mut hits: Vec<(&String, SigId)> = design
        .path_to_sig
        .iter()
        .filter(|(k, _)| k.ends_with(&dotted))
        .map(|(k, &id)| (k, id))
        .collect();
    hits.sort_by(|a, b| a.0.cmp(b.0));
    hits.first().map(|(_, id)| *id)
}

/// Build stuck-at-0 / stuck-at-1 bytes for a logic signal (full signal or single bit).
pub fn build_stuck_at_bytes(
    design: &ElaboratedDesign,
    sig: SigId,
    cur_bytes: &[u8],
    stuck_one: bool,
    bit_lsb: Option<usize>,
) -> Option<SmallBytes> {
    let info = design.signal(sig);
    let is_logic = matches!(&info.layout, ValueLayout::Logic9)
        || matches!(&info.layout, ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9));
    if !is_logic {
        return None;
    }
    let target_l = if stuck_one { Logic9::One } else { Logic9::Zero } as u8;
    let mut bytes = SmallBytes::from_slice(cur_bytes);
    if let Some(b) = bit_lsb {
        let len = bytes.len();
        if b >= len {
            return None;
        }
        bytes[len - 1 - b] = target_l;
    } else {
        bytes.fill(target_l);
    }
    Some(bytes)
}

pub fn has_ux_byte(design: &ElaboratedDesign, sig: SigId, bytes: &[u8]) -> bool {
    let info = design.signal(sig);
    let is_logic = matches!(&info.layout, ValueLayout::Logic9)
        || matches!(&info.layout, ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9));
    if !is_logic {
        return false;
    }
    bytes
        .iter()
        .any(|&b| matches!(Logic9::from_byte(b), Logic9::U | Logic9::X | Logic9::W))
}

fn simple_glob_match(pat: &str, text: &str) -> bool {
    fn rec(p: &[u8], t: &[u8]) -> bool {
        let (mut i, mut j) = (0, 0);
        while i < p.len() {
            match p[i] {
                b'*' => {
                    while i < p.len() && p[i] == b'*' {
                        i += 1;
                    }
                    if i == p.len() {
                        return true;
                    }
                    while j <= t.len() {
                        if rec(&p[i..], &t[j..]) {
                            return true;
                        }
                        if j == t.len() {
                            break;
                        }
                        j += 1;
                    }
                    return false;
                }
                b'?' => {
                    if j >= t.len() {
                        return false;
                    }
                    i += 1;
                    j += 1;
                }
                c => {
                    if j >= t.len() || t[j] != c {
                        return false;
                    }
                    i += 1;
                    j += 1;
                }
            }
        }
        j == t.len()
    }
    rec(pat.as_bytes(), text.as_bytes())
}
