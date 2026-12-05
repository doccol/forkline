//! Clean-room, zero-dependency GTKWave / Surfer FST waveform writer (M8.1).
//!
//! Produces standard FST binary files (`FST_BL_HDR`, `FST_BL_VCDATA_DYN_ALIAS2`,
//! `FST_BL_GEOM`, `FST_BL_HIER`) compressed with a pure-Rust RFC 1950/1951
//! zlib/DEFLATE encoder, plus a low-overhead [`WaveRingBuffer`] for
//! `--wave-on-error <file.fst|file.vcd> --wave-window <N>`.

use std::collections::{BTreeMap, VecDeque};
use std::fs::File;
use std::io::{BufWriter, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use forkline_elab::{ElaboratedDesign, SigId, ValueLayout};

use crate::state::{PackedKind, SimState};
use crate::value::SmallBytes;

/// Direct `Logic9` raw byte (0..=8) -> FST 9-state ASCII byte LUT.
const FST_LOGIC9_LUT: [u8; 9] = *b"ux01zwlh-";

const FST_BL_HDR: u8 = 0;
const FST_BL_GEOM: u8 = 3;
const FST_BL_HIER: u8 = 4;
const FST_BL_VCDATA_DYN_ALIAS2: u8 = 8;

const FST_ST_VCD_SCOPE: u8 = 254;
const FST_ST_VCD_UPSCOPE: u8 = 255;
const FST_ST_VCD_MODULE: u8 = 0;
const FST_ST_VHDL_PACKAGE: u8 = 10;
const FST_ST_VHDL_ARCHITECTURE: u8 = 12;

const FST_VT_VCD_INTEGER: u8 = 1;
const FST_VT_VCD_REAL: u8 = 2;
const FST_VT_VCD_WIRE: u8 = 16;
const FST_VD_IMPLICIT: u8 = 0;
const FST_VD_INPUT: u8 = 1;
const FST_VD_OUTPUT: u8 = 2;
const FST_VD_INOUT: u8 = 3;

const FST_FT_VHDL: u8 = 1;

#[allow(dead_code)]
const _FST_UNUSED_CONSTS: (u8, u8, u8) = (
    FST_ST_VCD_MODULE,
    FST_ST_VHDL_PACKAGE,
    FST_VT_VCD_REAL,
);

// =============================================================================
// Clean-Room RFC 1950 (zlib) + RFC 1951 (Fixed-Huffman LZ77 DEFLATE) Encoder
// =============================================================================

struct BitWriter {
    buf: Vec<u8>,
    bit_buf: u32,
    bit_cnt: u8,
}

impl BitWriter {
    fn new(cap: usize) -> Self {
        Self {
            buf: Vec::with_capacity(cap),
            bit_buf: 0,
            bit_cnt: 0,
        }
    }

    #[inline]
    fn write_bits(&mut self, val: u32, n: u8) {
        self.bit_buf |= val << self.bit_cnt;
        self.bit_cnt += n;
        while self.bit_cnt >= 8 {
            self.buf.push((self.bit_buf & 0xFF) as u8);
            self.bit_buf >>= 8;
            self.bit_cnt -= 8;
        }
    }

    #[inline]
    fn write_rev_bits(&mut self, val: u32, n: u8) {
        let mut rev = 0u32;
        for i in 0..n {
            if ((val >> (n - 1 - i)) & 1) != 0 {
                rev |= 1 << i;
            }
        }
        self.write_bits(rev, n);
    }

    fn finish(mut self) -> Vec<u8> {
        if self.bit_cnt > 0 {
            self.buf.push((self.bit_buf & 0xFF) as u8);
        }
        self.buf
    }
}

#[inline]
fn write_fixed_litlen(bw: &mut BitWriter, sym: u16) {
    if sym <= 143 {
        bw.write_rev_bits(0b0011_0000 + sym as u32, 8);
    } else if sym <= 255 {
        bw.write_rev_bits(0b1_1001_0000 + (sym as u32 - 144), 9);
    } else if sym <= 279 {
        bw.write_rev_bits(sym as u32 - 256, 7);
    } else {
        bw.write_rev_bits(0b1100_0000 + (sym as u32 - 280), 8);
    }
}

const LEN_BASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const LEN_EXTRA: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
const DIST_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
const DIST_EXTRA: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];

fn adler32(data: &[u8]) -> u32 {
    const MOD: u32 = 65521;
    let mut s1: u32 = 1;
    let mut s2: u32 = 0;
    for chunk in data.chunks(5552) {
        for &b in chunk {
            s1 += b as u32;
            s2 += s1;
        }
        s1 %= MOD;
        s2 %= MOD;
    }
    (s2 << 16) | s1
}

fn crc32_ieee(data: &[u8]) -> u32 {
    let mut crc: u32 = 0xFFFF_FFFF;
    for &b in data {
        crc ^= b as u32;
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    !crc
}

fn deflate_body(input: &[u8]) -> Vec<u8> {
    let deflated = deflate_fixed_lz77(input);
    let stored_size = input.len() + ((input.len() / 65535) + 1) * 5;
    if deflated.len() < stored_size {
        deflated
    } else {
        deflate_stored(input)
    }
}

/// Compress `input` into a standard RFC 1950 zlib stream using fixed-Huffman LZ77 DEFLATE
/// (falling back to RFC 1951 stored blocks if expansion occurs).
pub fn zlib_compress(input: &[u8]) -> Vec<u8> {
    let body = deflate_body(input);
    let mut out = Vec::with_capacity(2 + body.len() + 4);
    out.push(0x78); // CMF: DEFLATE, 32K window
    out.push(0x01); // FLG: FCHECK so (0x78*256 + 0x01) % 31 == 0
    out.extend_from_slice(&body);
    out.extend_from_slice(&adler32(input).to_be_bytes());
    out
}

/// Compress `input` into a standard RFC 1952 gzip stream (required by `libfst` `gzdopen`
/// when reading `FST_BL_HIER`).
pub fn gzip_compress(input: &[u8]) -> Vec<u8> {
    let body = deflate_body(input);
    let mut out = Vec::with_capacity(10 + body.len() + 8);
    out.extend_from_slice(&[0x1F, 0x8B, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03]);
    out.extend_from_slice(&body);
    out.extend_from_slice(&crc32_ieee(input).to_le_bytes());
    out.extend_from_slice(&(input.len() as u32).to_le_bytes());
    out
}

fn deflate_stored(input: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len() + 16);
    if input.is_empty() {
        out.extend_from_slice(&[0x01, 0x00, 0x00, 0xFF, 0xFF]);
        return out;
    }
    let mut off = 0;
    while off < input.len() {
        let len = (input.len() - off).min(65535);
        let is_final = off + len >= input.len();
        out.push(if is_final { 0x01 } else { 0x00 });
        let l16 = len as u16;
        out.extend_from_slice(&l16.to_le_bytes());
        out.extend_from_slice(&(!l16).to_le_bytes());
        out.extend_from_slice(&input[off..off + len]);
        off += len;
    }
    out
}

fn deflate_fixed_lz77(input: &[u8]) -> Vec<u8> {
    let mut bw = BitWriter::new(input.len() / 2 + 16);
    bw.write_bits(1, 1); // BFINAL = 1
    bw.write_bits(1, 2); // BTYPE = 01 (fixed Huffman)

    const HASH_BITS: usize = 13;
    const HASH_SIZE: usize = 1 << HASH_BITS;
    let mut head = vec![u32::MAX; HASH_SIZE];

    let mut i = 0usize;
    let n = input.len();
    while i < n {
        let mut best_len = 0usize;
        let mut best_dist = 0usize;
        if i + 3 <= n {
            let h = (((input[i] as usize) << 8)
                ^ ((input[i + 1] as usize) << 4)
                ^ (input[i + 2] as usize))
                & (HASH_SIZE - 1);
            let prev = head[h];
            head[h] = i as u32;
            if prev != u32::MAX {
                let p = prev as usize;
                let dist = i - p;
                if dist <= 32768 {
                    let max_l = (n - i).min(258);
                    let mut l = 0usize;
                    while l < max_l && input[p + l] == input[i + l] {
                        l += 1;
                    }
                    if l >= 3 {
                        best_len = l;
                        best_dist = dist;
                    }
                }
            }
        }
        if best_len >= 3 {
            let mut lidx = 28usize;
            for k in 0..29 {
                let next_b = if k + 1 < 29 { LEN_BASE[k + 1] } else { 259 };
                if (best_len as u16) < next_b {
                    lidx = k;
                    break;
                }
            }
            write_fixed_litlen(&mut bw, 257 + lidx as u16);
            if LEN_EXTRA[lidx] > 0 {
                bw.write_bits((best_len as u16 - LEN_BASE[lidx]) as u32, LEN_EXTRA[lidx]);
            }

            let mut didx = 29usize;
            for k in 0..30 {
                let next_d = if k + 1 < 30 {
                    DIST_BASE[k + 1]
                } else {
                    32769
                };
                if (best_dist as u16) < next_d {
                    didx = k;
                    break;
                }
            }
            bw.write_rev_bits(didx as u32, 5);
            if DIST_EXTRA[didx] > 0 {
                bw.write_bits(
                    (best_dist as u16 - DIST_BASE[didx]) as u32,
                    DIST_EXTRA[didx],
                );
            }
            i += best_len;
        } else {
            write_fixed_litlen(&mut bw, input[i] as u16);
            i += 1;
        }
    }
    write_fixed_litlen(&mut bw, 256); // End-of-block
    bw.finish()
}

// =============================================================================
// LEB128 Helpers for FST
// =============================================================================

#[inline]
fn write_uleb128(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let mut byte = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
}

#[inline]
fn write_sleb128(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let byte = (v & 0x7F) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if done {
            out.push(byte);
            break;
        } else {
            out.push(byte | 0x80);
        }
    }
}

// =============================================================================
// FST Waveform Writer
// =============================================================================

const DEFAULT_FST_CHUNK_BYTES: usize = 4 * 1024 * 1024;

#[derive(Default)]
struct FstScopeNode {
    vars: Vec<usize>,
    children: BTreeMap<String, FstScopeNode>,
}

impl FstScopeNode {
    fn insert(&mut self, parts: &[&str], idx: usize) {
        if let Some((first, rest)) = parts.split_first() {
            self.children
                .entry((*first).to_owned())
                .or_default()
                .insert(rest, idx);
        } else {
            self.vars.push(idx);
        }
    }

    fn collect_dfs(&self, order: &mut Vec<usize>) {
        order.extend_from_slice(&self.vars);
        for child in self.children.values() {
            child.collect_dfs(order);
        }
    }

    fn emit_hier(&self, sigs: &[FstSigMeta], buf: &mut Vec<u8>, num_scopes: &mut u64) {
        for &idx in &self.vars {
            let m = &sigs[idx];
            buf.push(if m.is_integer {
                FST_VT_VCD_INTEGER
            } else {
                FST_VT_VCD_WIRE
            });
            buf.push(m.dir);
            buf.extend_from_slice(m.name.as_bytes());
            buf.push(0);
            write_uleb128(buf, m.width as u64);
            write_uleb128(buf, 0); // non-alias (allocates sequential fstHandle 1..=num_vars)
        }
        for (scope_name, child) in &self.children {
            buf.push(FST_ST_VCD_SCOPE);
            buf.push(FST_ST_VHDL_ARCHITECTURE);
            buf.extend_from_slice(scope_name.as_bytes());
            buf.push(0);
            buf.push(0); // empty component name
            *num_scopes += 1;
            child.emit_hier(sigs, buf, num_scopes);
            buf.push(FST_ST_VCD_UPSCOPE);
        }
    }
}

struct FstSigMeta {
    sig: SigId,
    width: usize,
    is_integer: bool,
    dir: u8,
    scope: String,
    name: String,
    init_bits: Vec<u8>,
    cur_bits: Vec<u8>,
    last_time_idx: usize,
    vc_stream: Vec<u8>,
}

/// Native clean-room streaming chunked FST waveform writer (GTKWave / Surfer compatible, zero external deps).
///
/// Periodically flushes `FST_BL_VCDATA_DYN_ALIAS2` blocks whenever buffered value-change bytes
/// reach `chunk_limit_bytes` (default 4 MiB), keeping memory strictly bounded across long runs.
pub struct FstWriter {
    out: BufWriter<File>,
    start_fs: u64,
    started: bool,
    start_time_ps: u64,
    end_time_ps: u64,
    chunk_start_ps: u64,
    chunk_end_ps: u64,
    chunk_limit_bytes: usize,
    buffered_bytes: usize,
    num_vc_blocks: u64,
    sig_to_slot: Vec<Option<usize>>,
    sigs: Vec<FstSigMeta>,
    timestamps: Vec<u64>,
    finished: bool,
}

impl FstWriter {
    pub fn create(
        path: impl AsRef<Path>,
        design: &ElaboratedDesign,
        start_fs: u64,
    ) -> std::io::Result<Self> {
        Self::create_filtered(path, design, start_fs, None)
    }

    /// Create a streaming FST writer optionally restricting traced signals to scopes/paths
    /// containing `scope_filter` (case-insensitive).
    pub fn create_filtered(
        path: impl AsRef<Path>,
        design: &ElaboratedDesign,
        start_fs: u64,
        scope_filter: Option<&str>,
    ) -> std::io::Result<Self> {
        let filter_low = scope_filter
            .map(|s| s.trim().to_ascii_lowercase())
            .filter(|s| !s.is_empty());

        let file = File::create(path.as_ref())?;
        let mut out = BufWriter::with_capacity(64 * 1024, file);
        // Reserve exact 330-byte header slot (1 byte block type + 329 byte section_len including length field)
        // patched via seek-back in `finish()`.
        out.write_all(&[0u8; 330])?;

        let mut sig_to_slot = vec![None; design.signals.len()];
        let mut raw_sigs = Vec::new();
        let mut scope_tree = FstScopeNode::default();
        for sig in &design.signals {
            if sig.state_bytes > 256 {
                continue;
            }
            if let Some(ref flt) = filter_low
                && !sig.path.to_ascii_lowercase().contains(flt) {
                    continue;
                }
            let (width, is_integer) = match &sig.layout {
                ValueLayout::Logic9 => (1, false),
                ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9) => {
                    (sig.state_bytes, false)
                }
                ValueLayout::Scalar { bits, .. } => ((*bits).max(1), true),
                ValueLayout::Enum { variants } => {
                    let w = if variants.len() <= 2 {
                        1
                    } else {
                        (usize::BITS - (variants.len() - 1).leading_zeros()).max(1) as usize
                    };
                    (w, false)
                }
                _ => continue,
            };
            let dir = match sig.port_mode {
                Some(forkline_hir::PortMode::In) => FST_VD_INPUT,
                Some(forkline_hir::PortMode::Out) | Some(forkline_hir::PortMode::Buffer) => {
                    FST_VD_OUTPUT
                }
                Some(forkline_hir::PortMode::InOut) => FST_VD_INOUT,
                _ => FST_VD_IMPLICIT,
            };
            let (scope, name) = match sig.path.rfind('.') {
                Some(idx) => (
                    sig.path[..idx].trim_start_matches('.').to_owned(),
                    sig.display_name.clone(),
                ),
                None => (design.top_name.clone(), sig.display_name.clone()),
            };
            let raw_idx = raw_sigs.len();
            let parts: Vec<&str> = scope.split('.').filter(|s| !s.is_empty()).collect();
            scope_tree.insert(&parts, raw_idx);
            let mut def_bytes = vec![0u8; sig.state_bytes.max(1)];
            crate::value::write_default_bytes(sig, &mut def_bytes);
            let init_bits = format_fst_bits(design, &def_bytes, sig.id, width);
            raw_sigs.push(FstSigMeta {
                sig: sig.id,
                width,
                is_integer,
                dir,
                scope,
                name,
                cur_bits: init_bits.clone(),
                init_bits,
                last_time_idx: 0,
                vc_stream: Vec::new(),
            });
        }

        // Order `self.sigs` in exact DFS scope-tree order so sequential `fstHandle`s in
        // `FST_BL_HIER` match `FST_BL_GEOM`, `init_bits`, and `pos_table` 1-to-1!
        let mut dfs_order = Vec::with_capacity(raw_sigs.len());
        scope_tree.collect_dfs(&mut dfs_order);
        let mut raw_opts: Vec<Option<FstSigMeta>> = raw_sigs.into_iter().map(Some).collect();
        let mut sigs = Vec::with_capacity(dfs_order.len());
        for raw_idx in dfs_order {
            if let Some(meta) = raw_opts[raw_idx].take() {
                let slot = sigs.len();
                sig_to_slot[meta.sig.0 as usize] = Some(slot);
                sigs.push(meta);
            }
        }

        Ok(Self {
            out,
            start_fs,
            started: false,
            start_time_ps: 0,
            end_time_ps: 0,
            chunk_start_ps: 0,
            chunk_end_ps: 0,
            chunk_limit_bytes: DEFAULT_FST_CHUNK_BYTES,
            buffered_bytes: 0,
            num_vc_blocks: 0,
            sig_to_slot,
            sigs,
            timestamps: Vec::new(),
            finished: false,
        })
    }

    /// Override the per-chunk flush threshold in bytes (minimum 64 bytes).
    pub fn set_chunk_limit_bytes(&mut self, bytes: usize) {
        self.chunk_limit_bytes = bytes.max(64);
    }

    /// Number of `FST_BL_VCDATA_DYN_ALIAS2` chunks flushed to disk so far.
    pub fn vc_blocks_written(&self) -> u64 {
        self.num_vc_blocks
    }

    fn flush_chunk_if_needed(&mut self, next_t_ps: u64) {
        if self.buffered_bytes < self.chunk_limit_bytes || self.timestamps.len() < 2 {
            return;
        }
        if self.write_vc_block().is_ok() {
            self.num_vc_blocks += 1;
            self.buffered_bytes = 0;
            self.timestamps.clear();
            self.timestamps.push(next_t_ps);
            self.chunk_start_ps = next_t_ps;
            self.chunk_end_ps = next_t_ps;
            for m in &mut self.sigs {
                m.init_bits.clone_from(&m.cur_bits);
                m.vc_stream.clear();
                m.last_time_idx = 0;
            }
        }
    }

    pub fn record_changes(
        &mut self,
        design: &ElaboratedDesign,
        state: &SimState,
        changed: &[SigId],
    ) {
        if state.now_fs < self.start_fs {
            return;
        }
        let t_ps = state.now_fs / 1_000;
        if !self.started {
            self.started = true;
            self.start_time_ps = t_ps;
            self.end_time_ps = t_ps;
            self.chunk_start_ps = t_ps;
            self.chunk_end_ps = t_ps;
            self.timestamps.push(t_ps);
            for meta in &mut self.sigs {
                format_fst_bits_from_state(design, state, meta.sig, meta.width, &mut meta.cur_bits);
                meta.init_bits.copy_from_slice(&meta.cur_bits);
                meta.last_time_idx = 0;
            }
            return;
        }

        let mut any_traced = false;
        for &sid in changed {
            if self.sig_to_slot[sid.0 as usize].is_some() {
                any_traced = true;
                break;
            }
        }
        if !any_traced {
            return;
        }

        if self.timestamps.last().copied() != Some(t_ps) {
            self.flush_chunk_if_needed(t_ps);
            if self.timestamps.last().copied() != Some(t_ps) {
                self.timestamps.push(t_ps);
            }
            self.end_time_ps = t_ps;
            self.chunk_end_ps = t_ps;
        }
        let cur_tidx = self.timestamps.len() - 1;

        let mut scratch = [0u8; 256];
        for &sid in changed {
            let Some(slot) = self.sig_to_slot[sid.0 as usize] else {
                continue;
            };
            let meta = &mut self.sigs[slot];
            let w = meta.width;
            if w <= scratch.len() {
                let bits = &mut scratch[..w];
                format_fst_bits_from_state(design, state, sid, w, bits);
                if cur_tidx == 0 {
                    meta.init_bits.copy_from_slice(bits);
                    meta.cur_bits.copy_from_slice(bits);
                    meta.last_time_idx = 0;
                    continue;
                }
                if bits == meta.cur_bits.as_slice() {
                    continue;
                }
                meta.cur_bits.copy_from_slice(bits);
                let tdelta = (cur_tidx - meta.last_time_idx) as u64;
                meta.last_time_idx = cur_tidx;
                let before = meta.vc_stream.len();
                encode_fst_vc(&mut meta.vc_stream, tdelta, bits);
                self.buffered_bytes += meta.vc_stream.len() - before;
            } else {
                let mut bits = vec![b'0'; w];
                format_fst_bits_from_state(design, state, sid, w, &mut bits);
                if cur_tidx == 0 {
                    meta.init_bits.clone_from(&bits);
                    meta.cur_bits = bits;
                    meta.last_time_idx = 0;
                    continue;
                }
                if bits == meta.cur_bits {
                    continue;
                }
                meta.cur_bits.clone_from(&bits);
                let tdelta = (cur_tidx - meta.last_time_idx) as u64;
                meta.last_time_idx = cur_tidx;
                let before = meta.vc_stream.len();
                encode_fst_vc(&mut meta.vc_stream, tdelta, &bits);
                self.buffered_bytes += meta.vc_stream.len() - before;
            }
        }
    }

    /// Record a raw `(time_fs, [(sig, bytes)])` batch (used when flushing [`WaveRingBuffer`]).
    pub fn record_raw_batch(
        &mut self,
        design: &ElaboratedDesign,
        time_fs: u64,
        changes: &[(SigId, SmallBytes)],
    ) {
        let t_ps = time_fs / 1_000;
        if !self.started {
            self.started = true;
            self.start_time_ps = t_ps;
            self.end_time_ps = t_ps;
            self.chunk_start_ps = t_ps;
            self.chunk_end_ps = t_ps;
            self.timestamps.push(t_ps);
            for (sid, bytes) in changes {
                if let Some(slot) = self.sig_to_slot[sid.0 as usize] {
                    let meta = &mut self.sigs[slot];
                    let b = format_fst_bits(design, bytes, *sid, meta.width);
                    meta.init_bits = b.clone();
                    meta.cur_bits = b;
                    meta.last_time_idx = 0;
                }
            }
            return;
        }
        if self.timestamps.last().copied() != Some(t_ps) {
            self.flush_chunk_if_needed(t_ps);
            if self.timestamps.last().copied() != Some(t_ps) {
                self.timestamps.push(t_ps);
            }
            self.end_time_ps = t_ps;
            self.chunk_end_ps = t_ps;
        }
        let cur_tidx = self.timestamps.len() - 1;
        for (sid, bytes) in changes {
            let Some(slot) = self.sig_to_slot[sid.0 as usize] else {
                continue;
            };
            let meta = &mut self.sigs[slot];
            let bits = format_fst_bits(design, bytes, *sid, meta.width);
            if cur_tidx == 0 {
                meta.init_bits.clone_from(&bits);
                meta.cur_bits = bits;
                meta.last_time_idx = 0;
                continue;
            }
            if bits == meta.cur_bits {
                continue;
            }
            meta.cur_bits.clone_from(&bits);
            let tdelta = (cur_tidx - meta.last_time_idx) as u64;
            meta.last_time_idx = cur_tidx;
            let before = meta.vc_stream.len();
            encode_fst_vc(&mut meta.vc_stream, tdelta, &bits);
            self.buffered_bytes += meta.vc_stream.len() - before;
        }
    }

    pub fn finish(&mut self, final_fs: u64) -> std::io::Result<()> {
        if self.finished {
            return Ok(());
        }
        self.finished = true;
        let final_ps = final_fs / 1_000;
        if !self.started {
            self.start_time_ps = final_ps;
            self.end_time_ps = final_ps;
            self.chunk_start_ps = final_ps;
            self.chunk_end_ps = final_ps;
            self.timestamps.push(final_ps);
        } else if final_ps > self.end_time_ps {
            self.end_time_ps = final_ps;
            self.chunk_end_ps = final_ps;
            if self.timestamps.last().copied() != Some(final_ps) {
                self.timestamps.push(final_ps);
            }
        }

        // Flush final VC chunk (always emit at least 1 VC block)
        if !self.timestamps.is_empty() || self.num_vc_blocks == 0 {
            self.write_vc_block()?;
            self.num_vc_blocks += 1;
        }

        // Build deduplicated hierarchy bytes (compressed with RFC 1952 gzip per `libfst`)
        let (hier_raw, num_scopes) = self.build_hierarchy();
        let hier_gzip = gzip_compress(&hier_raw);

        // Build geometry bytes (ULEB128 width per signal)
        let mut geom_raw = Vec::with_capacity(self.sigs.len() * 2);
        for meta in &self.sigs {
            write_uleb128(&mut geom_raw, meta.width as u64);
        }
        let geom_zlib = zlib_compress(&geom_raw);

        // Geometry block (block_type = 3, RFC 1950 zlib)
        let geom_sec_len = 8 + 8 + 8 + geom_zlib.len() as u64;
        self.out.write_all(&[FST_BL_GEOM])?;
        self.out.write_all(&geom_sec_len.to_be_bytes())?;
        self.out.write_all(&(geom_raw.len() as u64).to_be_bytes())?;
        self.out.write_all(&(self.sigs.len() as u64).to_be_bytes())?;
        self.out.write_all(&geom_zlib)?;

        // Hierarchy block (block_type = 4, RFC 1952 gzip)
        let hier_sec_len = 8 + 8 + hier_gzip.len() as u64;
        self.out.write_all(&[FST_BL_HIER])?;
        self.out.write_all(&hier_sec_len.to_be_bytes())?;
        self.out.write_all(&(hier_raw.len() as u64).to_be_bytes())?;
        self.out.write_all(&hier_gzip)?;

        // Seek back to byte 0 and patch the real FST_BL_HDR (exact 330 bytes = 1 + 329)
        self.out.flush()?;
        self.out.seek(SeekFrom::Start(0))?;
        self.write_header(num_scopes)?;
        self.out.flush()
    }

    fn write_header(&mut self, num_scopes: u64) -> std::io::Result<()> {
        let section_len: u64 = 329;
        self.out.write_all(&[FST_BL_HDR])?;
        self.out.write_all(&section_len.to_be_bytes())?;
        self.out.write_all(&self.start_time_ps.to_be_bytes())?;
        self.out.write_all(&self.end_time_ps.to_be_bytes())?;
        // Native-endian `e` (standard FST endianness detection marker)
        self.out.write_all(&std::f64::consts::E.to_ne_bytes())?;
        self.out.write_all(&(self.chunk_limit_bytes as u64).to_be_bytes())?; // writer_memory_use
        self.out.write_all(&num_scopes.to_be_bytes())?;
        self.out.write_all(&(self.sigs.len() as u64).to_be_bytes())?; // num_hierarchy_vars
        self.out.write_all(&(self.sigs.len() as u64).to_be_bytes())?; // num_vars
        self.out.write_all(&self.num_vc_blocks.to_be_bytes())?; // num_vc_blocks
        self.out.write_all(&[(-12i8) as u8])?; // timescale = 10^-12 (1 ps)
        let mut writer_buf = [0u8; 128];
        let wtag = b"forkline native streaming FST writer";
        writer_buf[..wtag.len()].copy_from_slice(wtag);
        self.out.write_all(&writer_buf)?;
        let mut date_buf = [0u8; 26];
        let dtag = utc_timestamp_str();
        let copy_n = dtag.len().min(date_buf.len());
        date_buf[..copy_n].copy_from_slice(&dtag.as_bytes()[..copy_n]);
        self.out.write_all(&date_buf)?;
        self.out.write_all(&[0u8; 93])?; // reserved
        self.out.write_all(&[FST_FT_VHDL])?;
        self.out.write_all(&0i64.to_be_bytes())?; // timezero
        Ok(())
    }

    fn build_hierarchy(&self) -> (Vec<u8>, u64) {
        let mut tree = FstScopeNode::default();
        for (i, m) in self.sigs.iter().enumerate() {
            let parts: Vec<&str> = m.scope.split('.').filter(|s| !s.is_empty()).collect();
            tree.insert(&parts, i);
        }
        let mut buf = Vec::new();
        let mut num_scopes = 0u64;
        tree.emit_hier(&self.sigs, &mut buf, &mut num_scopes);
        (buf, num_scopes)
    }

    fn write_vc_block(&mut self) -> std::io::Result<()> {
        let mem_req: u64 = self.sigs.iter().map(|m| m.vc_stream.len() as u64).sum();
        let mut payload = Vec::new();
        payload.extend_from_slice(&self.chunk_start_ps.to_be_bytes());
        payload.extend_from_slice(&self.chunk_end_ps.to_be_bytes());
        payload.extend_from_slice(&mem_req.to_be_bytes()); // memory_required

        // 1. Initial frame bits (`TALOS-2023-1785`: uncompressed length MUST equal sum of all signal widths!)
        let total_sig_bits: usize = self.sigs.iter().map(|m| m.width).sum();
        let mut bits_raw = Vec::with_capacity(total_sig_bits);
        for m in &self.sigs {
            debug_assert_eq!(m.init_bits.len(), m.width);
            bits_raw.extend_from_slice(&m.init_bits);
        }
        debug_assert_eq!(bits_raw.len(), total_sig_bits);
        let bits_zlib = zlib_compress(&bits_raw);
        let (bits_bytes, bits_comp_len) = if bits_zlib.len() < bits_raw.len() {
            (bits_zlib.as_slice(), bits_zlib.len() as u64)
        } else {
            (bits_raw.as_slice(), bits_raw.len() as u64)
        };
        write_uleb128(&mut payload, bits_raw.len() as u64);
        write_uleb128(&mut payload, bits_comp_len);
        write_uleb128(&mut payload, self.sigs.len() as u64);
        payload.extend_from_slice(bits_bytes);

        // 2. Per-signal compressed wave streams + position table (`chain_table`)
        write_uleb128(&mut payload, self.sigs.len() as u64);
        payload.push(b'Z'); // zlib pack type (`vc_start` offset 0)

        let mut pos_table = Vec::new();
        let mut prev_pos: i64 = 0;
        let mut cur_off: i64 = 1; // 1-based offset from `vc_start` (`packtype` byte)
        let mut zero_run: u64 = 0;

        let flush_zeros = |pt: &mut Vec<u8>, zr: &mut u64| {
            if *zr > 0 {
                // `libfst` decodes `(*pnt & 1) == 0` with unsigned `fstGetVarint32 >> 1`!
                write_uleb128(pt, (*zr) << 1);
                *zr = 0;
            }
        };

        for m in &self.sigs {
            if m.vc_stream.is_empty() {
                zero_run += 1;
            } else {
                flush_zeros(&mut pos_table, &mut zero_run);
                let delta = cur_off - prev_pos;
                prev_pos = cur_off;
                write_sleb128(&mut pos_table, (delta << 1) | 1);

                let comp = zlib_compress(&m.vc_stream);
                let before = payload.len();
                if comp.len() < m.vc_stream.len() {
                    write_uleb128(&mut payload, m.vc_stream.len() as u64);
                    payload.extend_from_slice(&comp);
                } else {
                    write_uleb128(&mut payload, 0); // 0 => uncompressed
                    payload.extend_from_slice(&m.vc_stream);
                }
                cur_off += (payload.len() - before) as i64;
            }
        }
        flush_zeros(&mut pos_table, &mut zero_run);

        payload.extend_from_slice(&pos_table);
        payload.extend_from_slice(&(pos_table.len() as u64).to_be_bytes());

        // 3. Delta-encoded timestamp table
        let mut time_raw = Vec::with_capacity(self.timestamps.len() * 2);
        let mut prev_t = 0u64;
        for &t in &self.timestamps {
            write_uleb128(&mut time_raw, t.saturating_sub(prev_t));
            prev_t = t;
        }
        let time_zlib = zlib_compress(&time_raw);
        let (time_bytes, time_comp_len) = if time_zlib.len() < time_raw.len() {
            (time_zlib.as_slice(), time_zlib.len() as u64)
        } else {
            (time_raw.as_slice(), time_raw.len() as u64)
        };
        payload.extend_from_slice(time_bytes);
        payload.extend_from_slice(&(time_raw.len() as u64).to_be_bytes());
        payload.extend_from_slice(&time_comp_len.to_be_bytes());
        payload.extend_from_slice(&(self.timestamps.len() as u64).to_be_bytes());

        let sec_len = 8 + payload.len() as u64;
        self.out.write_all(&[FST_BL_VCDATA_DYN_ALIAS2])?;
        self.out.write_all(&sec_len.to_be_bytes())?;
        self.out.write_all(&payload)?;
        Ok(())
    }
}

/// Pure-`std` UTC date string (`YYYY-MM-DD HH:MM:SS`) for the FST header without external crates.
fn utc_timestamp_str() -> String {
    let secs = crate::platform::unix_secs();
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    let hh = rem / 3600;
    let mm = (rem % 3600) / 60;
    let ss = rem % 60;
    // Howard Hinnant civil_from_days algorithm (exact proleptic Gregorian calendar)
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    format!("{y:04}-{m:02}-{d:02} {hh:02}:{mm:02}:{ss:02}")
}

#[inline]
fn format_fst_bits_from_state(
    design: &ElaboratedDesign,
    state: &SimState,
    sig: SigId,
    width: usize,
    out: &mut [u8],
) {
    let si = sig.0 as usize;
    let pkind = state.sig_packed_kind[si];
    if pkind != PackedKind::None && !state.sig_has_non_01x[si] {
        let val = state.sig_packed_val[si];
        let xmask = state.sig_packed_xmask[si];
        match pkind {
            PackedKind::Logic9 => {
                if !out.is_empty() {
                    out[0] = FST_LOGIC9_LUT[(val as usize).min(8)];
                }
                return;
            }
            PackedKind::Bool | PackedKind::BitEnum => {
                if !out.is_empty() {
                    out[0] = if val != 0 { b'1' } else { b'0' };
                }
                return;
            }
            PackedKind::LogicVec64 if width <= 64 => {
                if xmask == 0 {
                    for (i, slot) in out.iter_mut().enumerate().take(width) {
                        let shift = width - 1 - i;
                        *slot = b'0' + (((val >> shift) & 1) as u8);
                    }
                } else {
                    for (i, slot) in out.iter_mut().enumerate().take(width) {
                        let shift = width - 1 - i;
                        *slot = if ((xmask >> shift) & 1) != 0 {
                            b'x'
                        } else {
                            b'0' + (((val >> shift) & 1) as u8)
                        };
                    }
                }
                return;
            }
            PackedKind::Int | PackedKind::Enum => {
                for (i, slot) in out.iter_mut().enumerate().take(width) {
                    let shift = width - 1 - i;
                    *slot = if shift < 64 && ((val >> shift) & 1) != 0 {
                        b'1'
                    } else {
                        b'0'
                    };
                }
                return;
            }
            _ => {}
        }
    }
    format_fst_bits_into(design, state.sig_bytes(design, sig), sig, width, out);
}

#[inline]
fn format_fst_bits_into(
    design: &ElaboratedDesign,
    raw: &[u8],
    sig: SigId,
    width: usize,
    out: &mut [u8],
) {
    let info = design.signal(sig);
    match &info.layout {
        ValueLayout::Logic9 => {
            if !out.is_empty() {
                out[0] = FST_LOGIC9_LUT[(raw.first().copied().unwrap_or(0) as usize).min(8)];
            }
        }
        ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9) => {
            let n = width.min(raw.len());
            for i in 0..n {
                out[i] = FST_LOGIC9_LUT[(raw[i] as usize).min(8)];
            }
            if n < width {
                out[n..width].fill(b'0');
            }
        }
        ValueLayout::Scalar { .. } => {
            let mut arr = [0u8; 8];
            let n = raw.len().min(8);
            arr[..n].copy_from_slice(&raw[..n]);
            let u = u64::from_le_bytes(arr);
            for (i, slot) in out.iter_mut().enumerate().take(width) {
                let shift = width - 1 - i;
                *slot = if shift < 64 && ((u >> shift) & 1) != 0 {
                    b'1'
                } else {
                    b'0'
                };
            }
        }
        ValueLayout::Enum { .. } => {
            let u = if raw.len() >= 4 {
                u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]) as u64
            } else {
                raw.first().copied().unwrap_or(0) as u64
            };
            for (i, slot) in out.iter_mut().enumerate().take(width) {
                let shift = width - 1 - i;
                *slot = if shift < 64 && ((u >> shift) & 1) != 0 {
                    b'1'
                } else {
                    b'0'
                };
            }
        }
        _ => out[..width].fill(b'x'),
    }
}

fn format_fst_bits(design: &ElaboratedDesign, raw: &[u8], sig: SigId, width: usize) -> Vec<u8> {
    let mut out = vec![b'0'; width];
    format_fst_bits_into(design, raw, sig, width, &mut out);
    out
}

fn encode_fst_vc(dst: &mut Vec<u8>, tdelta: u64, bits: &[u8]) {
    if bits.len() == 1 {
        match bits[0] {
            b'0' => write_uleb128(dst, tdelta << 2),
            b'1' => write_uleb128(dst, (tdelta << 2) | 2),
            other => {
                let rc: u64 = match other {
                    b'x' => 0,
                    b'z' => 1,
                    b'h' => 2,
                    b'u' => 3,
                    b'w' => 4,
                    b'l' => 5,
                    b'-' => 6,
                    _ => 0,
                };
                write_uleb128(dst, (tdelta << 4) | (rc << 1) | 1);
            }
        }
    } else {
        let is_binary = bits.iter().all(|&b| b == b'0' || b == b'1');
        if is_binary {
            write_uleb128(dst, tdelta << 1);
            // `libfst` unpacks multi-bit binary waves MSB-aligned in byte 0:
            // `byte = j >> 3; bit = 7 - (j & 7); ch = ((vdata[byte] >> bit) & 1) | '0';`
            let nbytes = bits.len().div_ceil(8);
            let start = dst.len();
            dst.resize(start + nbytes, 0u8);
            for (j, &b) in bits.iter().enumerate() {
                if b == b'1' {
                    dst[start + (j >> 3)] |= 1u8 << (7 - (j & 7));
                }
            }
        } else {
            write_uleb128(dst, (tdelta << 1) | 1);
            dst.extend_from_slice(bits);
        }
    }
}

// =============================================================================
// Wave-on-Error Ring Buffer (Zero Disk I/O Unless a Failure Triggers!)
// =============================================================================

/// Fixed-capacity in-memory waveform ring buffer for `--wave-on-error`.
///
/// Captures the last `max_slots` simulation timestamps at near-zero overhead and
/// flushes an FST (or VCD) file ONLY when `finish(..., had_error = true)` is called.
pub struct WaveRingBuffer {
    path: PathBuf,
    max_slots: usize,
    slots: VecDeque<(u64, Vec<(SigId, SmallBytes)>)>,
    /// Tracks latest value of every traced signal (seeded at `t=0` and updated as slots evict)
    /// so signals that never toggled after `t=0` start at their true `t=0` value rather than `'x'`.
    baseline: Vec<Option<SmallBytes>>,
    traced: Vec<bool>,
    seeded_from_state: bool,
}

impl WaveRingBuffer {
    pub fn new(path: impl AsRef<Path>, design: &ElaboratedDesign, max_slots: usize) -> Self {
        let mut traced = Vec::with_capacity(design.signals.len());
        let mut baseline = Vec::with_capacity(design.signals.len());
        for s in &design.signals {
            let is_traced = s.state_bytes <= 256
                && match &s.layout {
                    ValueLayout::Logic9
                    | ValueLayout::Scalar { .. }
                    | ValueLayout::Enum { .. } => true,
                    ValueLayout::Array { elem, .. } => matches!(**elem, ValueLayout::Logic9),
                    _ => false,
                };
            traced.push(is_traced);
            if is_traced {
                let mut def = SmallBytes::zeroed(s.state_bytes.max(1));
                crate::value::write_default_bytes(s, &mut def);
                baseline.push(Some(def));
            } else {
                baseline.push(None);
            }
        }
        Self {
            path: path.as_ref().to_path_buf(),
            max_slots: max_slots.max(1),
            slots: VecDeque::with_capacity(max_slots.min(4096)),
            baseline,
            traced,
            seeded_from_state: false,
        }
    }

    /// Capture initial `t=0` signal values from `state` so signals that never toggle after `t=0`
    /// start at their true post-elaboration initial values!
    pub fn seed_initial_state(&mut self, design: &ElaboratedDesign, state: &SimState) {
        for (i, &is_traced) in self.traced.iter().enumerate() {
            if is_traced {
                let sid = SigId(i as u32);
                self.baseline[i] = Some(SmallBytes::from_slice(state.sig_bytes(design, sid)));
            }
        }
        self.seeded_from_state = true;
    }

    pub fn record_changes(
        &mut self,
        design: &ElaboratedDesign,
        state: &SimState,
        changed: &[SigId],
    ) {
        if !self.seeded_from_state {
            // Seed initial values from `state` (using `prev_sig_bytes` for signals in `changed`
            // so pre-change `t=0` values are preserved before the first slot!).
            for (i, &is_traced) in self.traced.iter().enumerate() {
                if is_traced {
                    let sid = SigId(i as u32);
                    let src = if changed.contains(&sid) {
                        state.prev_sig_bytes(design, sid)
                    } else {
                        state.sig_bytes(design, sid)
                    };
                    self.baseline[i] = Some(SmallBytes::from_slice(src));
                }
            }
            self.seeded_from_state = true;
        }
        let mut batch = Vec::new();
        for &sid in changed {
            if self.traced[sid.0 as usize] {
                batch.push((sid, SmallBytes::from_slice(state.sig_bytes(design, sid))));
            }
        }
        if batch.is_empty() {
            return;
        }
        let now = state.now_fs;
        if let Some((last_t, last_vec)) = self.slots.back_mut()
            && *last_t == now {
                for (sid, b) in batch {
                    if let Some((_, prev)) = last_vec.iter_mut().find(|(s, _)| *s == sid) {
                        *prev = b;
                    } else {
                        last_vec.push((sid, b));
                    }
                }
                return;
            }
        if self.slots.len() >= self.max_slots
            && let Some((_, evicted)) = self.slots.pop_front() {
                for (sid, b) in evicted {
                    self.baseline[sid.0 as usize] = Some(b);
                }
            }
        self.slots.push_back((now, batch));
    }

    /// Flush the ring buffer to an FST (or VCD if `.vcd` extension) file if `had_error == true`.
    /// Returns `true` if flushed.
    pub fn flush_if_error(
        &self,
        design: &ElaboratedDesign,
        final_fs: u64,
        had_error: bool,
    ) -> std::io::Result<bool> {
        if !had_error {
            return Ok(false);
        }
        let start_fs = self.slots.front().map(|(t, _)| *t).unwrap_or(0);
        let mut init_batch = Vec::new();
        for (i, bopt) in self.baseline.iter().enumerate() {
            if let Some(b) = bopt {
                init_batch.push((SigId(i as u32), b.clone()));
            }
        }
        let is_vcd = self
            .path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("vcd"));
        if is_vcd {
            let mut vcd = crate::wave::VcdWriter::create(&self.path, design, start_fs)?;
            vcd.record_raw_batch(design, start_fs, &init_batch);
            for (t, batch) in &self.slots {
                vcd.record_raw_batch(design, *t, batch);
            }
            vcd.finish(final_fs);
            return Ok(true);
        }
        let mut fst = FstWriter::create(&self.path, design, 0)?;
        if !init_batch.is_empty() || !self.slots.is_empty() {
            fst.record_raw_batch(design, start_fs, &init_batch);
            for (t, batch) in &self.slots {
                fst.record_raw_batch(design, *t, batch);
            }
        }
        fst.finish(final_fs)?;
        Ok(true)
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

/// Unified waveform sink attached to [`crate::Simulator`].
pub enum WaveSink {
    Vcd(crate::wave::VcdWriter),
    Fst(FstWriter),
    Ring(WaveRingBuffer),
}

impl WaveSink {
    pub fn record_changes(
        &mut self,
        design: &ElaboratedDesign,
        state: &SimState,
        changed: &[SigId],
    ) {
        match self {
            WaveSink::Vcd(w) => w.record_changes(design, state, changed),
            WaveSink::Fst(w) => w.record_changes(design, state, changed),
            WaveSink::Ring(r) => r.record_changes(design, state, changed),
        }
    }

    pub fn finish(&mut self, design: &ElaboratedDesign, final_fs: u64, had_error: bool) -> bool {
        match self {
            WaveSink::Vcd(w) => {
                w.finish(final_fs);
                true
            }
            WaveSink::Fst(w) => w.finish(final_fs).is_ok(),
            WaveSink::Ring(r) => r.flush_if_error(design, final_fs, had_error).unwrap_or(false),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zlib_compress_produces_valid_rfc1950_stream_and_compresses_repetitive_data() {
        let sample = b"forkline-fst-waveform-data-01010101010101010101010101010101".repeat(64);
        let comp = zlib_compress(&sample);
        assert_eq!(comp[0], 0x78);
        assert_eq!(comp[1], 0x01);
        assert!(
            comp.len() < sample.len() / 5,
            "expected >=5x compression ratio, got {} -> {}",
            sample.len(),
            comp.len()
        );
        // Verify Adler-32 trailer
        let expected_adler = adler32(&sample).to_be_bytes();
        assert_eq!(&comp[comp.len() - 4..], &expected_adler);
    }

    #[test]
    fn streaming_chunked_fst_emits_multiple_vc_blocks_with_valid_header_and_scope_filter() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_fst_chunk is
end entity tb_fst_chunk;

architecture sim of tb_fst_chunk is
  signal clk  : std_logic := '0';
  signal cnt  : unsigned(7 downto 0) := (others => '0');
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  process(clk)
  begin
    if rising_edge(clk) then
      cnt <= cnt + 1;
    end if;
  end process;
  process
  begin
    for i in 1 to 60 loop
      wait until rising_edge(clk);
    end loop;
    done <= true;
    wait;
  end process;
end architecture sim;
"#;
        let mut db = forkline_base::SourceDb::new();
        let fid = db.add_file("fst_chunk.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        let mut ws = forkline_sema::SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = forkline_elab::elaborate(
            &mut ws,
            &db,
            "tb_fst_chunk",
            &forkline_elab::ElabOptions::new(),
        )
        .unwrap();

        let tmp = std::env::temp_dir().join("forkline_streaming_chunk_test.fst");
        let mut fst = FstWriter::create_filtered(&tmp, &design, 0, Some("tb_fst_chunk")).unwrap();
        // Force frequent chunk flushes to exercise multi-block FST framing!
        fst.set_chunk_limit_bytes(64);

        let mut sim = crate::Simulator::new(&design);
        sim.attach_fst(fst);
        sim.run_until(700_000_000);
        sim.finish_wave();

        let bytes = std::fs::read(&tmp).unwrap();
        assert_eq!(bytes[0], FST_BL_HDR);
        let hdr_len = u64::from_be_bytes(bytes[1..9].try_into().unwrap());
        assert_eq!(hdr_len, 329);
        // Header offset 1+8 + 8(start) + 8(end) + 8(e) + 8(mem) + 8(scopes) + 8(hvars) + 8(vars) = 65
        let num_vc_blocks = u64::from_be_bytes(bytes[65..73].try_into().unwrap());
        assert!(
            num_vc_blocks >= 2,
            "expected multi-block chunked FST (>=2 VC blocks), got {num_vc_blocks}"
        );
        // Walk all FST block headers to verify file framing is 100% intact
        let mut pos = 0usize;
        let mut vc_seen = 0u64;
        let mut saw_geom = false;
        let mut saw_hier = false;
        while pos < bytes.len() {
            let btype = bytes[pos];
            let sec_len = u64::from_be_bytes(bytes[pos + 1..pos + 9].try_into().unwrap()) as usize;
            if btype == FST_BL_VCDATA_DYN_ALIAS2 {
                vc_seen += 1;
            } else if btype == FST_BL_GEOM {
                saw_geom = true;
            } else if btype == FST_BL_HIER {
                saw_hier = true;
            }
            pos += 1 + sec_len;
        }
        assert_eq!(pos, bytes.len());
        assert_eq!(vc_seen, num_vc_blocks);
        assert!(saw_geom && saw_hier);
        let _ = std::fs::remove_file(&tmp);
    }

    // -------------------------------------------------------------------------
    // Independent clean-room RFC 1951 / RFC 1950 / RFC 1952 + libfst validator
    // -------------------------------------------------------------------------

    fn read_uleb128(buf: &[u8], pos: &mut usize) -> u64 {
        let mut res = 0u64;
        let mut shift = 0u32;
        loop {
            let b = buf[*pos];
            *pos += 1;
            res |= ((b & 0x7F) as u64) << shift;
            if (b & 0x80) == 0 {
                break;
            }
            shift += 7;
        }
        res
    }

    fn read_sleb128(buf: &[u8], pos: &mut usize) -> i64 {
        let mut res = 0i64;
        let mut shift = 0u32;
        let mut byte: u8;
        loop {
            byte = buf[*pos];
            *pos += 1;
            res |= ((byte & 0x7F) as i64) << shift;
            shift += 7;
            if (byte & 0x80) == 0 {
                break;
            }
        }
        if shift < 64 && (byte & 0x40) != 0 {
            res |= !0i64 << shift;
        }
        res
    }

    struct BitReader<'a> {
        data: &'a [u8],
        byte_pos: usize,
        bit_pos: u8,
    }

    impl<'a> BitReader<'a> {
        fn new(data: &'a [u8]) -> Self {
            Self {
                data,
                byte_pos: 0,
                bit_pos: 0,
            }
        }

        fn read_bit(&mut self) -> u32 {
            let b = (self.data[self.byte_pos] >> self.bit_pos) & 1;
            self.bit_pos += 1;
            if self.bit_pos == 8 {
                self.bit_pos = 0;
                self.byte_pos += 1;
            }
            b as u32
        }

        fn read_bits(&mut self, n: u8) -> u32 {
            let mut v = 0u32;
            for i in 0..n {
                v |= self.read_bit() << i;
            }
            v
        }

        fn read_rev_bits(&mut self, n: u8) -> u32 {
            let mut v = 0u32;
            for _ in 0..n {
                v = (v << 1) | self.read_bit();
            }
            v
        }

        fn align_byte(&mut self) {
            if self.bit_pos != 0 {
                self.bit_pos = 0;
                self.byte_pos += 1;
            }
        }
    }

    fn inflate_raw_deflate(stream: &[u8]) -> Vec<u8> {
        let mut br = BitReader::new(stream);
        let mut out = Vec::new();
        loop {
            let bfinal = br.read_bits(1);
            let btype = br.read_bits(2);
            match btype {
                0 => {
                    br.align_byte();
                    let len = u16::from_le_bytes([
                        br.data[br.byte_pos],
                        br.data[br.byte_pos + 1],
                    ]);
                    let nlen = u16::from_le_bytes([
                        br.data[br.byte_pos + 2],
                        br.data[br.byte_pos + 3],
                    ]);
                    assert_eq!(len, !nlen, "corrupt DEFLATE stored block NLEN");
                    br.byte_pos += 4;
                    out.extend_from_slice(&br.data[br.byte_pos..br.byte_pos + len as usize]);
                    br.byte_pos += len as usize;
                }
                1 => loop {
                    let c7 = br.read_rev_bits(7);
                    let sym: u16 = if c7 <= 0b0010111 {
                        (c7 + 256) as u16
                    } else {
                        let c8 = (c7 << 1) | br.read_bit();
                        if c8 <= 0b10111111 {
                            (c8 - 0b00110000) as u16
                        } else if c8 <= 0b11000111 {
                            (c8 - 0b11000000 + 280) as u16
                        } else {
                            let c9 = (c8 << 1) | br.read_bit();
                            (c9 - 0b110010000 + 144) as u16
                        }
                    };
                    if sym < 256 {
                        out.push(sym as u8);
                    } else if sym == 256 {
                        break;
                    } else {
                        let lidx = (sym - 257) as usize;
                        let length = LEN_BASE[lidx] as usize
                            + br.read_bits(LEN_EXTRA[lidx]) as usize;
                        let didx = br.read_rev_bits(5) as usize;
                        let dist = DIST_BASE[didx] as usize
                            + br.read_bits(DIST_EXTRA[didx]) as usize;
                        for _ in 0..length {
                            let b = out[out.len() - dist];
                            out.push(b);
                        }
                    }
                },
                other => panic!("unexpected DEFLATE block type {other}"),
            }
            if bfinal != 0 {
                break;
            }
        }
        out
    }

    fn decompress_zlib_checked(data: &[u8]) -> Vec<u8> {
        assert!(data.len() >= 6, "zlib stream too short");
        assert_eq!(data[0], 0x78);
        assert_eq!(((data[0] as u16) * 256 + (data[1] as u16)) % 31, 0);
        let raw = inflate_raw_deflate(&data[2..data.len() - 4]);
        let got_adler = u32::from_be_bytes(data[data.len() - 4..].try_into().unwrap());
        assert_eq!(got_adler, adler32(&raw), "zlib Adler-32 mismatch");
        raw
    }

    fn decompress_gzip_checked(data: &[u8]) -> Vec<u8> {
        assert!(data.len() >= 18, "gzip stream too short");
        assert_eq!(&data[0..3], &[0x1F, 0x8B, 0x08], "invalid gzip magic/CM");
        assert_eq!(data[3], 0x00, "unexpected gzip FLG");
        let raw = inflate_raw_deflate(&data[10..data.len() - 8]);
        let got_crc = u32::from_le_bytes(data[data.len() - 8..data.len() - 4].try_into().unwrap());
        let got_isize = u32::from_le_bytes(data[data.len() - 4..].try_into().unwrap());
        assert_eq!(got_crc, crc32_ieee(&raw), "gzip CRC32 mismatch");
        assert_eq!(got_isize, raw.len() as u32, "gzip ISIZE mismatch");
        raw
    }

    #[test]
    fn strict_libfst_binary_parser_validates_hier_gzip_talos_1785_scopes_and_waves() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sub_mod is
  port (
    i_clk : in  std_logic;
    i_val : in  unsigned(4 downto 0);
    o_bus : out std_logic_vector(4 downto 0)
  );
end entity;

architecture rtl of sub_mod is
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      o_bus <= std_logic_vector(i_val);
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity tb_fst_strict is end entity;

architecture sim of tb_fst_strict is
  signal clk   : std_logic := '0';
  signal v5    : unsigned(4 downto 0) := "10110";
  signal obus  : std_logic_vector(4 downto 0);
  signal zbus  : std_logic_vector(4 downto 0) := "ZZZZZ";
  signal icnt  : integer := 7;
  signal const1: std_logic := '1';
  signal done  : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_a : entity work.sub_mod port map (i_clk => clk, i_val => v5, o_bus => obus);
  process
  begin
    wait until rising_edge(clk);
    v5 <= "01101";
    zbus <= "10X0Z";
    icnt <= 42;
    wait until rising_edge(clk);
    v5 <= "11000";
    wait until rising_edge(clk);
    done <= true;
    wait;
  end process;
end architecture;
"#;
        let mut db = forkline_base::SourceDb::new();
        let fid = db.add_file("fst_strict.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors());
        let mut ws = forkline_sema::SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = forkline_elab::elaborate(
            &mut ws,
            &db,
            "tb_fst_strict",
            &forkline_elab::ElabOptions::new(),
        )
        .unwrap();

        let tmp = std::env::temp_dir().join(format!(
            "forkline_strict_libfst_{}.fst",
            std::process::id()
        ));
        let fst = FstWriter::create(&tmp, &design, 0).unwrap();
        let mut sim = crate::Simulator::new(&design);
        sim.attach_fst(fst);
        sim.run_until(100_000_000);
        assert!(sim.finish_wave());

        let bytes = std::fs::read(&tmp).unwrap();
        let _ = std::fs::remove_file(&tmp);

        // 1. Parse FST_BL_HDR (block 0, section_len = 329, total 330 bytes)
        assert_eq!(bytes[0], 0);
        let hdr_sec_len = u64::from_be_bytes(bytes[1..9].try_into().unwrap());
        assert_eq!(hdr_sec_len, 329);
        let hdr_start = u64::from_be_bytes(bytes[9..17].try_into().unwrap());
        let hdr_end = u64::from_be_bytes(bytes[17..25].try_into().unwrap());
        assert!(hdr_end >= hdr_start && hdr_end > 0);
        let endian_e = f64::from_ne_bytes(bytes[25..33].try_into().unwrap());
        assert!((endian_e - std::f64::consts::E).abs() < 1e-12);
        let hdr_num_scopes = u64::from_be_bytes(bytes[41..49].try_into().unwrap());
        let hdr_num_hvars = u64::from_be_bytes(bytes[49..57].try_into().unwrap());
        let hdr_maxhandle = u64::from_be_bytes(bytes[57..65].try_into().unwrap());
        let hdr_vc_blocks = u64::from_be_bytes(bytes[65..73].try_into().unwrap());
        assert_eq!(hdr_num_hvars, hdr_maxhandle);
        assert!(hdr_vc_blocks >= 1);
        assert_eq!(bytes[73] as i8, -12); // 1 ps timescale
        assert_eq!(bytes[321], 1); // FST_FT_VHDL

        // 2. Walk blocks to collect VC blocks, GEOM, and HIER
        let mut off = 330usize;
        let mut vc_payloads: Vec<&[u8]> = Vec::new();
        let mut geom_widths: Vec<usize> = Vec::new();
        let mut hier_vars: Vec<(String, u8, usize)> = Vec::new();
        let mut scope_count = 0u64;
        let mut top_scopes_seen: Vec<String> = Vec::new();

        while off < bytes.len() {
            let btype = bytes[off];
            let sec_len = u64::from_be_bytes(bytes[off + 1..off + 9].try_into().unwrap()) as usize;
            let body = &bytes[off + 9..off + 1 + sec_len];
            match btype {
                8 => vc_payloads.push(body),
                3 => {
                    let uclen = u64::from_be_bytes(body[0..8].try_into().unwrap()) as usize;
                    let maxh = u64::from_be_bytes(body[8..16].try_into().unwrap());
                    assert_eq!(maxh, hdr_maxhandle);
                    let raw = decompress_zlib_checked(&body[16..]);
                    assert_eq!(raw.len(), uclen);
                    let mut gp = 0usize;
                    while gp < raw.len() {
                        geom_widths.push(read_uleb128(&raw, &mut gp) as usize);
                    }
                    assert_eq!(geom_widths.len() as u64, hdr_maxhandle);
                }
                4 => {
                    let uclen = u64::from_be_bytes(body[0..8].try_into().unwrap()) as usize;
                    let raw = decompress_gzip_checked(&body[8..]);
                    assert_eq!(raw.len(), uclen);
                    let mut hp = 0usize;
                    let mut scope_stack: Vec<String> = Vec::new();
                    while hp < raw.len() {
                        let tag = raw[hp];
                        hp += 1;
                        if tag == 254 {
                            // FST_ST_VCD_SCOPE
                            let stype = raw[hp];
                            hp += 1;
                            assert_eq!(stype, 12, "expected FST_ST_VHDL_ARCHITECTURE = 12");
                            let end_s = raw[hp..].iter().position(|&c| c == 0).unwrap() + hp;
                            let sname = std::str::from_utf8(&raw[hp..end_s]).unwrap().to_owned();
                            hp = end_s + 1;
                            let end_c = raw[hp..].iter().position(|&c| c == 0).unwrap() + hp;
                            hp = end_c + 1;
                            if scope_stack.is_empty() {
                                top_scopes_seen.push(sname.clone());
                            }
                            scope_stack.push(sname);
                            scope_count += 1;
                        } else if tag == 255 {
                            // FST_ST_VCD_UPSCOPE
                            assert!(scope_stack.pop().is_some(), "unmatched UPSCOPE");
                        } else {
                            assert!(
                                tag == 16 || tag == 1,
                                "expected FST_VT_VCD_WIRE(16) or FST_VT_VCD_INTEGER(1), got {tag}"
                            );
                            let _dir = raw[hp];
                            hp += 1;
                            let end_n = raw[hp..].iter().position(|&c| c == 0).unwrap() + hp;
                            let vname = std::str::from_utf8(&raw[hp..end_n]).unwrap();
                            hp = end_n + 1;
                            let vlen = read_uleb128(&raw, &mut hp) as usize;
                            let alias = read_uleb128(&raw, &mut hp);
                            assert_eq!(alias, 0);
                            let full = format!("{}.{vname}", scope_stack.join("."));
                            hier_vars.push((full, tag, vlen));
                        }
                    }
                    assert!(scope_stack.is_empty(), "unclosed FST scopes");
                }
                other => panic!("unexpected FST block type {other}"),
            }
            off += 1 + sec_len;
        }
        assert_eq!(off, bytes.len());
        assert_eq!(scope_count, hdr_num_scopes);
        assert_eq!(hier_vars.len() as u64, hdr_num_hvars);
        // Verify scope deduplication: `tb_fst_strict` appears ONCE at top-level with nested `u_a`!
        assert_eq!(top_scopes_seen, vec!["tb_fst_strict".to_owned()]);
        assert_eq!(hdr_num_scopes, 2);
        for (i, &w) in geom_widths.iter().enumerate() {
            assert_eq!(hier_vars[i].2, w, "GEOM vs HIER width mismatch at handle {}", i + 1);
        }

        // 3. Validate every VC block (`TALOS-2023-1785` + `pos_table` + wave varints + time table)
        let total_signal_bits: usize = geom_widths.iter().sum();
        let mut reconstructed: Vec<Vec<(u64, String)>> = vec![Vec::new(); hier_vars.len()];

        for vc in vc_payloads {
            let b_start = u64::from_be_bytes(vc[0..8].try_into().unwrap());
            let b_end = u64::from_be_bytes(vc[8..16].try_into().unwrap());
            assert!(b_end >= b_start);
            let mut p = 24usize;

            let bits_uclen = read_uleb128(vc, &mut p) as usize;
            let bits_clen = read_uleb128(vc, &mut p) as usize;
            let bits_cnt = read_uleb128(vc, &mut p) as usize;
            // TALOS-2023-1785 invariant: initial-bits uncompressed length MUST equal sum(sig.width)!
            assert_eq!(bits_uclen, total_signal_bits, "TALOS-2023-1785 violation!");
            assert_eq!(bits_cnt, hier_vars.len());
            let init_slice = &vc[p..p + bits_clen];
            p += bits_clen;
            let init_raw = if bits_clen < bits_uclen {
                decompress_zlib_checked(init_slice)
            } else {
                init_slice.to_vec()
            };
            assert_eq!(init_raw.len(), bits_uclen);

            // Time table at end of VC block
            let vlen = vc.len();
            let tsec_nitems = u64::from_be_bytes(vc[vlen - 8..vlen].try_into().unwrap()) as usize;
            let tsec_clen =
                u64::from_be_bytes(vc[vlen - 16..vlen - 8].try_into().unwrap()) as usize;
            let tsec_uclen =
                u64::from_be_bytes(vc[vlen - 24..vlen - 16].try_into().unwrap()) as usize;
            let t_start = vlen - 24 - tsec_clen;
            let t_raw = if tsec_clen < tsec_uclen {
                decompress_zlib_checked(&vc[t_start..vlen - 24])
            } else {
                vc[t_start..vlen - 24].to_vec()
            };
            assert_eq!(t_raw.len(), tsec_uclen);
            let mut tp = 0usize;
            let mut times = Vec::with_capacity(tsec_nitems);
            let mut acc_t = 0u64;
            for _ in 0..tsec_nitems {
                acc_t += read_uleb128(&t_raw, &mut tp);
                times.push(acc_t);
            }
            assert_eq!(tp, t_raw.len());
            assert_eq!(times[0], b_start);
            assert_eq!(*times.last().unwrap(), b_end);

            // Record t = times[0] initial values
            let mut bit_cursor = 0usize;
            for (si, &w) in geom_widths.iter().enumerate() {
                let s = std::str::from_utf8(&init_raw[bit_cursor..bit_cursor + w])
                    .unwrap()
                    .to_owned();
                reconstructed[si].push((times[0], s));
                bit_cursor += w;
            }

            // Waves & position table (`chain_table`)
            let waves_cnt = read_uleb128(vc, &mut p) as usize;
            assert_eq!(waves_cnt, hier_vars.len());
            let vc_start = p; // points to `packtype` byte (`'Z'`)
            assert_eq!(vc[vc_start], b'Z');

            let pos_len =
                u64::from_be_bytes(vc[t_start - 8..t_start].try_into().unwrap()) as usize;
            let pos_slice = &vc[t_start - 8 - pos_len..t_start - 8];
            let mut pp = 0usize;
            let mut sig_offsets: Vec<Option<usize>> = Vec::with_capacity(waves_cnt);
            let mut prev_off: i64 = 0;
            while pp < pos_slice.len() {
                if (pos_slice[pp] & 1) == 0 {
                    let zr = (read_uleb128(pos_slice, &mut pp) >> 1) as usize;
                    assert!(zr > 0);
                    sig_offsets.resize(sig_offsets.len() + zr, None);
                } else {
                    let sval = read_sleb128(pos_slice, &mut pp) >> 1;
                    assert!(sval > 0);
                    prev_off += sval;
                    sig_offsets.push(Some(prev_off as usize));
                }
            }
            assert_eq!(sig_offsets.len(), waves_cnt);

            let non_empty: Vec<(usize, usize)> = sig_offsets
                .iter()
                .enumerate()
                .filter_map(|(si, o)| o.map(|off| (si, off)))
                .collect();
            let waves_end_rel = (t_start - 8 - pos_len) - vc_start;
            for (k, &(si, rel_off)) in non_empty.iter().enumerate() {
                let next_rel = non_empty
                    .get(k + 1)
                    .map(|&(_, no)| no)
                    .unwrap_or(waves_end_rel);
                let mut sp = vc_start + rel_off;
                let end_sp = vc_start + next_rel;
                let uncomp_len = read_uleb128(vc, &mut sp) as usize;
                let wstream = if uncomp_len == 0 {
                    vc[sp..end_sp].to_vec()
                } else {
                    let d = decompress_zlib_checked(&vc[sp..end_sp]);
                    assert_eq!(d.len(), uncomp_len);
                    d
                };
                let w = geom_widths[si];
                let mut wp = 0usize;
                let mut tidx = 0usize;
                while wp < wstream.len() {
                    let vli = read_uleb128(&wstream, &mut wp);
                    if w == 1 {
                        let ch = if (vli & 1) == 0 {
                            tidx += (vli >> 2) as usize;
                            if (vli & 2) != 0 { '1' } else { '0' }
                        } else {
                            tidx += (vli >> 4) as usize;
                            b"xzhulw-?"[((vli >> 1) & 7) as usize] as char
                        };
                        reconstructed[si].push((times[tidx], ch.to_string()));
                    } else if (vli & 1) == 0 {
                        tidx += (vli >> 1) as usize;
                        let nbytes = w.div_ceil(8);
                        let raw_b = &wstream[wp..wp + nbytes];
                        wp += nbytes;
                        let mut s = String::with_capacity(w);
                        for j in 0..w {
                            let bit = (raw_b[j >> 3] >> (7 - (j & 7))) & 1;
                            s.push(if bit != 0 { '1' } else { '0' });
                        }
                        reconstructed[si].push((times[tidx], s));
                    } else {
                        tidx += (vli >> 1) as usize;
                        let s = std::str::from_utf8(&wstream[wp..wp + w]).unwrap().to_owned();
                        wp += w;
                        reconstructed[si].push((times[tidx], s));
                    }
                }
            }
        }

        // Verify 5-bit non-byte-aligned MSB-packed bus `v5` (`"10110"` -> `"01101"` -> `"11000"`),
        // `'ZZZZZ'` -> `"10110"` -> `"01101"` on `obus`, integer `icnt`, and constant `'1'`!
        let find_var = |suffix: &str| -> &[(u64, String)] {
            let idx = hier_vars
                .iter()
                .position(|(n, _, _)| n.ends_with(suffix))
                .unwrap_or_else(|| panic!("missing var {suffix} in {hier_vars:?}"));
            &reconstructed[idx]
        };
        let v5_hist: Vec<&str> = find_var(".v5").iter().map(|(_, v)| v.as_str()).collect();
        assert_eq!(v5_hist, vec!["10110", "01101", "11000"]);
        let obus_hist: Vec<&str> = find_var(".obus").iter().map(|(_, v)| v.as_str()).collect();
        assert_eq!(obus_hist[0], "uuuuu");
        assert!(obus_hist.contains(&"10110") && obus_hist.contains(&"01101"));
        let zbus_hist: Vec<&str> = find_var(".zbus").iter().map(|(_, v)| v.as_str()).collect();
        assert_eq!(zbus_hist, vec!["zzzzz", "10x0z"]);
        let const_hist: Vec<&str> = find_var(".const1").iter().map(|(_, v)| v.as_str()).collect();
        assert_eq!(const_hist, vec!["1"]);
    }

    #[test]
    fn wave_ring_buffer_supports_vcd_extension_and_preserves_t0_untoggled_signals() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;

entity tb_ring_vcd is end entity;

architecture sim of tb_ring_vcd is
  signal clk        : std_logic := '0';
  signal steady_one : std_logic := '1';
  signal steady_bus : std_logic_vector(3 downto 0) := "1010";
begin
  process
  begin
    wait for 5 ns;
    clk <= '1';
    wait for 5 ns;
    assert false report "intentional failure" severity error;
    wait;
  end process;
end architecture;
"#;
        let mut db = forkline_base::SourceDb::new();
        let fid = db.add_file("ring_vcd.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        let mut ws = forkline_sema::SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = forkline_elab::elaborate(
            &mut ws,
            &db,
            "tb_ring_vcd",
            &forkline_elab::ElabOptions::new(),
        )
        .unwrap();

        let vcd_path = std::env::temp_dir().join(format!(
            "forkline_ring_err_{}.VCD",
            std::process::id()
        ));
        let mut sim = crate::Simulator::new(&design);
        sim.quiet = true;
        sim.attach_wave_on_error(WaveRingBuffer::new(&vcd_path, &design, 16));
        sim.run_until(20_000_000);
        assert!(sim.finish_wave());

        let vcd_text = std::fs::read_to_string(&vcd_path).unwrap();
        let _ = std::fs::remove_file(&vcd_path);
        assert!(vcd_text.contains("$version"), "expected valid VCD output");
        assert!(vcd_text.contains("$dumpvars"));
        assert!(
            vcd_text.contains("b1010 "),
            "expected untoggled t=0 bus `1010` in VCD dumpvars, got:\n{vcd_text}"
        );
        assert!(
            !vcd_text.contains("bxxxx "),
            "untoggled t=0 bus must not dump as `xxxx`:\n{vcd_text}"
        );
    }
}
