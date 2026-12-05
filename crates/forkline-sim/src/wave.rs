use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

use forkline_elab::{ElaboratedDesign, SigId, ValueLayout};

use crate::state::{PackedKind, SimState};
use crate::value::SmallBytes;

/// Direct `Logic9` raw byte (0..=8) -> VCD 4-state ASCII byte LUT.
const VCD_LOGIC9_LUT: [u8; 9] = *b"xx01zx01x";

#[derive(Default)]
struct VcdScopeNode {
    vars: Vec<(SigId, String, usize)>,
    children: BTreeMap<String, VcdScopeNode>,
}

impl VcdScopeNode {
    fn insert(&mut self, parts: &[&str], var: (SigId, String, usize)) {
        if let Some((first, rest)) = parts.split_first() {
            self.children
                .entry((*first).to_owned())
                .or_default()
                .insert(rest, var);
        } else {
            self.vars.push(var);
        }
    }

    fn emit(
        &self,
        out: &mut BufWriter<File>,
        sig_codes: &mut [Option<(String, usize)>],
        traced_sigs: &mut Vec<SigId>,
        next_code: &mut usize,
    ) -> std::io::Result<()> {
        for &(sid, ref leaf, width) in &self.vars {
            let code = encode_vcd_id(*next_code);
            *next_code += 1;
            sig_codes[sid.0 as usize] = Some((code.clone(), width));
            traced_sigs.push(sid);
            writeln!(out, "$var wire {width} {code} {leaf} $end")?;
        }
        for (child_name, child_node) in &self.children {
            writeln!(out, "$scope module {child_name} $end")?;
            child_node.emit(out, sig_codes, traced_sigs, next_code)?;
            writeln!(out, "$upscope $end")?;
        }
        Ok(())
    }
}

/// Native windowed VCD waveform writer (opens directly in Surfer / GTKWave, zero external deps).
///
/// Supports starting capture at any simulation timestamp (`start_fs`), emitting `$dumpvars`
/// cleanly at window start so `[fail_t - window .. fail_t]` dumps never re-run from `t = 0`.
pub struct VcdWriter {
    out: BufWriter<File>,
    start_fs: u64,
    started: bool,
    last_time_ps: Option<u64>,
    /// `(SigId, vcd_id_code, width)` for every traced signal (skips large >256 B BRAMs).
    sig_codes: Vec<Option<(String, usize)>>,
    traced_sigs: Vec<SigId>,
}

impl VcdWriter {
    pub fn create(
        path: impl AsRef<Path>,
        design: &ElaboratedDesign,
        start_fs: u64,
    ) -> std::io::Result<Self> {
        let file = File::create(path)?;
        let mut out = BufWriter::with_capacity(64 * 1024, file);

        writeln!(out, "$version\n  forkline native VCD\n$end")?;
        writeln!(out, "$timescale 1ps $end")?;

        let mut sig_codes: Vec<Option<(String, usize)>> = vec![None; design.signals.len()];
        let mut traced_sigs = Vec::new();
        let mut next_code = 0usize;

        // Build deduplicated hierarchical scope tree
        let mut root = VcdScopeNode::default();
        for sig in &design.signals {
            if sig.state_bytes > 256 {
                continue; // skip huge BRAM arrays
            }
            let width = match &sig.layout {
                ValueLayout::Logic9 => 1,
                ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9) => {
                    sig.state_bytes
                }
                ValueLayout::Scalar { bits, .. } => (*bits).max(1),
                ValueLayout::Enum { variants } => {
                    if variants.len() <= 2 {
                        1
                    } else {
                        (usize::BITS - (variants.len() - 1).leading_zeros()).max(1) as usize
                    }
                }
                _ => continue,
            };
            let (scope, leaf) = match sig.path.rfind('.') {
                Some(idx) => (
                    sig.path[..idx].trim_start_matches('.').to_owned(),
                    sig.display_name.clone(),
                ),
                None => (design.top_name.clone(), sig.display_name.clone()),
            };
            let parts: Vec<&str> = scope.split('.').filter(|s| !s.is_empty()).collect();
            root.insert(&parts, (sig.id, leaf, width));
        }

        root.emit(&mut out, &mut sig_codes, &mut traced_sigs, &mut next_code)?;
        writeln!(out, "$enddefinitions $end")?;

        Ok(Self {
            out,
            start_fs,
            started: false,
            last_time_ps: None,
            sig_codes,
            traced_sigs,
        })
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
            self.last_time_ps = Some(t_ps);
            let _ = writeln!(self.out, "#{t_ps}");
            let _ = writeln!(self.out, "$dumpvars");
            for &sid in &self.traced_sigs {
                if let Some((ref code, width)) = self.sig_codes[sid.0 as usize] {
                    let _ = write_vcd_val(&mut self.out, design, state, sid, code, width);
                }
            }
            let _ = writeln!(self.out, "$end");
            return;
        }

        let mut wrote_ts = self.last_time_ps == Some(t_ps);
        for &sid in changed {
            if let Some((ref code, width)) = self.sig_codes[sid.0 as usize] {
                if !wrote_ts {
                    let _ = write_vcd_timestamp(&mut self.out, t_ps);
                    self.last_time_ps = Some(t_ps);
                    wrote_ts = true;
                }
                let _ = write_vcd_val(&mut self.out, design, state, sid, code, width);
            }
        }
    }

    /// Replay a raw `(time_fs, [(sig, bytes)])` batch (used by [`crate::fst::WaveRingBuffer`]).
    pub fn record_raw_batch(
        &mut self,
        design: &ElaboratedDesign,
        time_fs: u64,
        changes: &[(SigId, SmallBytes)],
    ) {
        if time_fs < self.start_fs {
            return;
        }
        let t_ps = time_fs / 1_000;
        if !self.started {
            self.started = true;
            self.last_time_ps = Some(t_ps);
            let _ = writeln!(self.out, "#{t_ps}");
            let _ = writeln!(self.out, "$dumpvars");
            for &sid in &self.traced_sigs {
                if let Some((ref code, width)) = self.sig_codes[sid.0 as usize] {
                    if let Some((_, bytes)) = changes.iter().find(|(s, _)| *s == sid) {
                        let _ = write_vcd_raw(&mut self.out, design, bytes, sid, code, width);
                    } else {
                        let mut def = vec![0u8; design.signal(sid).state_bytes.max(1)];
                        crate::value::write_default_bytes(design.signal(sid), &mut def);
                        let _ = write_vcd_raw(&mut self.out, design, &def, sid, code, width);
                    }
                }
            }
            let _ = writeln!(self.out, "$end");
            return;
        }
        let mut wrote_ts = self.last_time_ps == Some(t_ps);
        for (sid, bytes) in changes {
            if let Some((ref code, width)) = self.sig_codes[sid.0 as usize] {
                if !wrote_ts {
                    let _ = writeln!(self.out, "#{t_ps}");
                    self.last_time_ps = Some(t_ps);
                    wrote_ts = true;
                }
                let _ = write_vcd_raw(&mut self.out, design, bytes, *sid, code, width);
            }
        }
    }

    pub fn finish(&mut self, final_fs: u64) {
        let t_ps = final_fs / 1_000;
        if self.started && self.last_time_ps != Some(t_ps) {
            let _ = writeln!(self.out, "#{t_ps}");
        }
        let _ = self.out.flush();
    }
}

#[inline]
fn write_vcd_timestamp(out: &mut BufWriter<File>, mut t_ps: u64) -> std::io::Result<()> {
    let mut buf = [0u8; 24];
    let mut pos = buf.len() - 1;
    buf[pos] = b'\n';
    if t_ps == 0 {
        pos -= 1;
        buf[pos] = b'0';
    } else {
        while t_ps > 0 {
            pos -= 1;
            buf[pos] = b'0' + (t_ps % 10) as u8;
            t_ps /= 10;
        }
    }
    pos -= 1;
    buf[pos] = b'#';
    out.write_all(&buf[pos..])
}

#[inline]
fn write_vcd_val(
    out: &mut BufWriter<File>,
    design: &ElaboratedDesign,
    state: &SimState,
    sig: SigId,
    code: &str,
    width: usize,
) -> std::io::Result<()> {
    let si = sig.0 as usize;
    let pkind = state.sig_packed_kind[si];
    if pkind != PackedKind::None && !state.sig_has_non_01x[si] {
        let val = state.sig_packed_val[si];
        let xmask = state.sig_packed_xmask[si];
        let code_b = code.as_bytes();
        if width == 1 {
            let ch = match pkind {
                PackedKind::Logic9 => VCD_LOGIC9_LUT[(val as usize).min(8)],
                PackedKind::Bool | PackedKind::BitEnum | PackedKind::Enum | PackedKind::Int => {
                    if val != 0 { b'1' } else { b'0' }
                }
                PackedKind::LogicVec64 => {
                    if (xmask & 1) != 0 {
                        b'x'
                    } else if (val & 1) != 0 {
                        b'1'
                    } else {
                        b'0'
                    }
                }
                PackedKind::None => b'0',
            };
            let mut line = [0u8; 16];
            if 2 + code_b.len() <= line.len() {
                line[0] = ch;
                line[1..1 + code_b.len()].copy_from_slice(code_b);
                line[1 + code_b.len()] = b'\n';
                return out.write_all(&line[..2 + code_b.len()]);
            }
            out.write_all(&[ch])?;
            out.write_all(code_b)?;
            return out.write_all(b"\n");
        }
        if width <= 64 {
            let mut line = [0u8; 80];
            line[0] = b'b';
            match pkind {
                PackedKind::LogicVec64 => {
                    if xmask == 0 {
                        for i in 0..width {
                            let shift = width - 1 - i;
                            line[1 + i] = b'0' + (((val >> shift) & 1) as u8);
                        }
                    } else {
                        for i in 0..width {
                            let shift = width - 1 - i;
                            line[1 + i] = if ((xmask >> shift) & 1) != 0 {
                                b'x'
                            } else {
                                b'0' + (((val >> shift) & 1) as u8)
                            };
                        }
                    }
                }
                PackedKind::Int | PackedKind::Enum | PackedKind::Bool | PackedKind::BitEnum => {
                    for i in 0..width {
                        let shift = width - 1 - i;
                        line[1 + i] = b'0' + (((val >> shift) & 1) as u8);
                    }
                }
                _ => {
                    line[1..1 + width].fill(b'x');
                }
            }
            let sp = 1 + width;
            if sp + 2 + code_b.len() <= line.len() {
                line[sp] = b' ';
                line[sp + 1..sp + 1 + code_b.len()].copy_from_slice(code_b);
                line[sp + 1 + code_b.len()] = b'\n';
                return out.write_all(&line[..sp + 2 + code_b.len()]);
            }
            out.write_all(&line[..sp])?;
            out.write_all(b" ")?;
            out.write_all(code_b)?;
            return out.write_all(b"\n");
        }
    }
    write_vcd_raw(out, design, state.sig_bytes(design, sig), sig, code, width)
}

fn write_vcd_raw(
    out: &mut BufWriter<File>,
    design: &ElaboratedDesign,
    raw: &[u8],
    sig: SigId,
    code: &str,
    width: usize,
) -> std::io::Result<()> {
    let info = design.signal(sig);
    let code_b = code.as_bytes();
    if width == 1 {
        let ch = match &info.layout {
            ValueLayout::Logic9 => VCD_LOGIC9_LUT[(raw.first().copied().unwrap_or(0) as usize).min(8)],
            ValueLayout::Enum { .. } => {
                if raw.first().copied().unwrap_or(0) != 0 { b'1' } else { b'0' }
            }
            ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9) => {
                VCD_LOGIC9_LUT[(raw.first().copied().unwrap_or(0) as usize).min(8)]
            }
            _ => b'0',
        };
        let mut line = [0u8; 16];
        if 2 + code_b.len() <= line.len() {
            line[0] = ch;
            line[1..1 + code_b.len()].copy_from_slice(code_b);
            line[1 + code_b.len()] = b'\n';
            return out.write_all(&line[..2 + code_b.len()]);
        }
        out.write_all(&[ch])?;
        out.write_all(code_b)?;
        return out.write_all(b"\n");
    }
    let mut stack = [0u8; 280];
    if width <= 256 {
        stack[0] = b'b';
        match &info.layout {
            ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9) => {
                let n = width.min(raw.len());
                for i in 0..n {
                    stack[1 + i] = VCD_LOGIC9_LUT[(raw[i] as usize).min(8)];
                }
                if n < width {
                    stack[1 + n..1 + width].fill(b'x');
                }
            }
            ValueLayout::Scalar { .. } => {
                let mut arr = [0u8; 8];
                let n = raw.len().min(8);
                arr[..n].copy_from_slice(&raw[..n]);
                let u = u64::from_le_bytes(arr);
                for i in 0..width {
                    let shift = width - 1 - i;
                    stack[1 + i] = if shift < 64 && ((u >> shift) & 1) != 0 {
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
                for i in 0..width {
                    let shift = width - 1 - i;
                    stack[1 + i] = if shift < 64 && ((u >> shift) & 1) != 0 {
                        b'1'
                    } else {
                        b'0'
                    };
                }
            }
            _ => {
                stack[1..1 + width].fill(b'x');
            }
        }
        let sp = 1 + width;
        if sp + 2 + code_b.len() <= stack.len() {
            stack[sp] = b' ';
            stack[sp + 1..sp + 1 + code_b.len()].copy_from_slice(code_b);
            stack[sp + 1 + code_b.len()] = b'\n';
            return out.write_all(&stack[..sp + 2 + code_b.len()]);
        }
        out.write_all(&stack[..sp])?;
        out.write_all(b" ")?;
        out.write_all(code_b)?;
        return out.write_all(b"\n");
    }
    out.write_all(b"b")?;
    for _ in 0..width {
        out.write_all(b"x")?;
    }
    out.write_all(b" ")?;
    out.write_all(code_b)?;
    out.write_all(b"\n")
}

fn encode_vcd_id(mut n: usize) -> String {
    let mut chars = Vec::new();
    loop {
        chars.push((33 + (n % 94)) as u8 as char);
        if n < 94 {
            break;
        }
        n = n / 94 - 1;
    }
    chars.into_iter().collect()
}
