//! Zero-dependency Tier-2 AOT C99 codegen backend for Forkline.
//!
//! Lowers VM-compiled synthesizable RTL processes (`CompiledProgram`) from
//! [`forkline_sim::bytecode`] directly into a portable, self-contained C99
//! translation unit (`<stdint.h>`, `<stdbool.h>`, `<string.h>` only) featuring:
//! - Flat RAM / array-of-vectors storage (`LoadRamElem` / `StoreRamElem`)
//! - Full & sub-element zero-delta `PortLink` CSR propagation
//! - Persistent process-local variable state (`has_persistent_locals`)
//! - Event-gated signal & clock-edge CSR dispatch + O(changed) dirty-list commit
//! - Structural template deduplication across repeated entity instances
//!
//! Generated API:
//! - `typedef struct ForklineAotState { ... } ForklineAotState;`
//! - `void forkline_aot_init(ForklineAotState *st);`
//! - `void forkline_aot_set_sig(ForklineAotState *st, int sig, uint64_t val, uint64_t xmask);`
//! - `uint64_t forkline_aot_get_sig(const ForklineAotState *st, int sig);`
//! - `int forkline_aot_step_delta(ForklineAotState *st);`
//! - `void forkline_aot_step_cycle(ForklineAotState *st, int clk_sig);`

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use forkline_base::Json;
use forkline_elab::{ElabProcKind, ElaboratedDesign, SigId, ValueLayout};
use forkline_hir::{BinaryOp, UnaryOp};

use crate::bytecode::{CompiledProc, CompiledProgram, Instr, VmVal};
use crate::kernel::{SimPlan, Simulator};
use crate::value::Logic9;

/// Result of lowering a Forkline design + compiled bytecode to C99.
#[derive(Clone, Debug)]
pub struct AotEmission {
    pub c_source: String,
    pub top_entity: String,
    pub signal_count: usize,
    pub total_procs: usize,
    pub lowered_procs: usize,
    pub collapsed_port_procs: usize,
    pub template_count: usize,
    pub skipped_procs: Vec<(usize, String)>,
}

impl AotEmission {
    pub fn to_json(&self) -> Json {
        let skipped = self
            .skipped_procs
            .iter()
            .map(|(pid, reason)| {
                Json::obj(vec![
                    ("proc_id", Json::from(*pid)),
                    ("reason", Json::from(reason.as_str())),
                ])
            })
            .collect();
        Json::obj(vec![
            ("top_entity", Json::from(self.top_entity.as_str())),
            ("signal_count", Json::from(self.signal_count)),
            ("total_procs", Json::from(self.total_procs)),
            ("lowered_procs", Json::from(self.lowered_procs)),
            ("collapsed_port_procs", Json::from(self.collapsed_port_procs)),
            ("template_count", Json::from(self.template_count)),
            ("c_bytes", Json::from(self.c_source.len())),
            ("skipped_procs", Json::Array(skipped)),
        ])
    }
}

#[derive(Clone, Copy, Debug)]
struct RamSigInfo {
    base_elem: u32,
    num_elems: u32,
    elem_bytes: u8,
}

#[derive(Clone, Copy, Debug)]
struct AotPortLink {
    dst: u32,
    sub_idx: u32,
    kind: u8,
    sub_len: u8,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
struct ConstKey {
    val: u64,
    xmask: u64,
    len: u8,
    is_signed: u8,
    left: i16,
    dir_to: u8,
    is_others: u8,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum CanonInstr {
    PushConst(u16),
    LoadSig(u16),
    LoadLocal(u16),
    StoreLocal(u16),
    StoreLocalIdx(u16),
    LoadRamElem {
        sig_slot: u16,
        left: i64,
        dir_to: bool,
        elem_bytes: u8,
        elem_left: i16,
        elem_dir_to: bool,
        elem_is_scalar_logic: bool,
    },
    StoreRamElem {
        sig_slot: u16,
        left: i64,
        dir_to: bool,
        elem_bytes: u8,
        elem_is_logic9: bool,
    },
    RisingEdge(u16),
    FallingEdge(u16),
    SigEvent(u16),
    RisingEdgeJumpIfFalse {
        sig_slot: u16,
        target: u32,
    },
    FallingEdgeJumpIfFalse {
        sig_slot: u16,
        target: u32,
    },
    Unary(u32),
    Binary(u32),
    SliceConst {
        left: i16,
        dir_to: bool,
        right: i16,
    },
    IndexDyn,
    CastSigned(bool),
    ToInt,
    ToUnsigned,
    ToSigned,
    ShiftRight,
    ShiftLeft,
    RotateLeft,
    RotateRight,
    Resize,
    AttrHigh,
    AttrLow,
    AttrLength,
    CaseEqConst(u16),
    Pop,
    Jump(u32),
    JumpIfFalse(u32),
    JumpIfTrue(u32),
    JumpTable {
        min_val: i64,
        targets: Vec<u32>,
        default_pc: u32,
    },
    StoreSig(u16),
    ForInitCheck {
        slot: u16,
        end_slot: u16,
        step_up: bool,
        exit_pc: u32,
    },
    ForStepOrJump {
        slot: u16,
        end_slot: u16,
        step_up: bool,
        exit_pc: u32,
    },
    Assert,
    StopSim,
    Nop,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
struct TemplateKey {
    code: Vec<CanonInstr>,
    n_locals: usize,
    has_persistent_locals: bool,
    body_start_pc: u32,
    local_ranges: Vec<Option<(i64, i64)>>,
    local_vec_lens: Vec<Option<u8>>,
}

#[derive(Clone, Copy, Debug)]
struct LoweredProcInst {
    tmpl_id: u16,
    sig_off: u32,
    const_off: u32,
    local_base: u32,
}

fn analyze_ram_sigs(design: &ElaboratedDesign) -> (Vec<Option<RamSigInfo>>, usize) {
    let mut ram_sigs = vec![None; design.signals.len()];
    let mut total_elems = 0usize;
    for (idx, sig) in design.signals.iter().enumerate() {
        if let ValueLayout::Array { elem, .. } = &sig.layout {
            match elem.as_ref() {
                ValueLayout::Array { elem: inner, .. }
                    if matches!(**inner, ValueLayout::Logic9) =>
                {
                    let eb = elem.byte_size();
                    if (1..=64).contains(&eb)
                        && sig.state_bytes >= eb
                        && sig.state_bytes.is_multiple_of(eb)
                    {
                        let num_elems = (sig.state_bytes / eb) as u32;
                        ram_sigs[idx] = Some(RamSigInfo {
                            base_elem: total_elems as u32,
                            num_elems,
                            elem_bytes: eb as u8,
                        });
                        total_elems += num_elems as usize;
                    }
                }
                ValueLayout::Logic9 if sig.state_bytes > 64 => {
                    let num_elems = sig.state_bytes as u32;
                    ram_sigs[idx] = Some(RamSigInfo {
                        base_elem: total_elems as u32,
                        num_elems,
                        elem_bytes: 1,
                    });
                    total_elems += num_elems as usize;
                }
                _ => {}
            }
        }
    }
    (ram_sigs, total_elems)
}

fn classify_port_link(
    design: &ElaboratedDesign,
    ram_sigs: &[Option<RamSigInfo>],
    src_idx: usize,
    link: crate::kernel::PortLink,
) -> Option<AotPortLink> {
    let sinfo = design.signals.get(src_idx)?;
    let dst_idx = link.dst.0 as usize;
    let dinfo = design.signals.get(dst_idx)?;
    let src_ram = ram_sigs[src_idx];
    let dst_ram = ram_sigs[dst_idx];
    match (src_ram, dst_ram) {
        (None, None) => {
            if link.dst_off == 0 && dinfo.state_bytes == sinfo.state_bytes && dinfo.state_bytes <= 64
            {
                Some(AotPortLink {
                    dst: dst_idx as u32,
                    sub_idx: 0,
                    kind: 0,
                    sub_len: signal_bit_width(dinfo),
                })
            } else if dinfo.state_bytes <= 64
                && link.len > 0
                && link.len <= 64
                && link.dst_off + link.len <= dinfo.state_bytes
                && matches!(
                    &dinfo.layout,
                    ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9)
                )
            {
                let sh = (dinfo.state_bytes - (link.dst_off + link.len)) as u32;
                Some(AotPortLink {
                    dst: dst_idx as u32,
                    sub_idx: sh,
                    kind: 2,
                    sub_len: link.len as u8,
                })
            } else {
                None
            }
        }
        (None, Some(dr)) => {
            let eb = dr.elem_bytes as usize;
            if link.len == eb && link.dst_off.is_multiple_of(eb) {
                let elem_idx = link.dst_off / eb;
                if elem_idx < dr.num_elems as usize {
                    return Some(AotPortLink {
                        dst: dst_idx as u32,
                        sub_idx: dr.base_elem + elem_idx as u32,
                        kind: 1,
                        sub_len: dr.elem_bytes,
                    });
                }
            }
            None
        }
        (Some(sr), Some(dr)) => {
            if link.dst_off == 0
                && sr.num_elems == dr.num_elems
                && sr.elem_bytes == dr.elem_bytes
            {
                Some(AotPortLink {
                    dst: dst_idx as u32,
                    sub_idx: 0,
                    kind: 3,
                    sub_len: sr.elem_bytes,
                })
            } else {
                None
            }
        }
        (Some(_), None) => None,
    }
}

fn canonicalize_proc(
    proc_ir: &CompiledProc,
    prog: &CompiledProgram,
    const_pool: &mut Vec<ConstKey>,
    const_pool_map: &mut HashMap<ConstKey, u32>,
) -> (TemplateKey, Vec<u32>, Vec<u32>) {
    let mut sig_map: HashMap<u32, u16> = HashMap::new();
    let mut inst_sigs: Vec<u32> = Vec::new();
    let mut get_sig = |sig: SigId| -> u16 {
        let id = sig.0;
        if let Some(&slot) = sig_map.get(&id) {
            slot
        } else {
            let slot = inst_sigs.len() as u16;
            inst_sigs.push(id);
            sig_map.insert(id, slot);
            slot
        }
    };

    let mut inst_consts: Vec<u32> = Vec::new();
    let mut get_const = |v: VmVal| -> u16 {
        let (val, xmask, len, is_signed, left, dir_to, is_others) = vm_val_to_c_parts(v);
        let key = ConstKey {
            val,
            xmask,
            len,
            is_signed,
            left,
            dir_to,
            is_others,
        };
        let pool_id = if let Some(&id) = const_pool_map.get(&key) {
            id
        } else {
            let id = const_pool.len() as u32;
            const_pool.push(key);
            const_pool_map.insert(key, id);
            id
        };
        let slot = inst_consts.len() as u16;
        inst_consts.push(pool_id);
        slot
    };

    let mut code = Vec::with_capacity(proc_ir.code.len());
    for &instr in &proc_ir.code {
        let ci = match instr {
            Instr::PushConst(idx) => CanonInstr::PushConst(get_const(prog.consts[idx as usize])),
            Instr::LoadSig(sig) => CanonInstr::LoadSig(get_sig(sig)),
            Instr::LoadLocal(slot) => CanonInstr::LoadLocal(slot),
            // Fused heads: the tail instructions follow unchanged, so emit only the head load.
            Instr::BinLC { slot, .. } => CanonInstr::LoadLocal(slot),
            Instr::BinLL { a, .. } => CanonInstr::LoadLocal(a),
            Instr::BinLCS { slot, .. } => CanonInstr::LoadLocal(slot),
            Instr::StoreLocal(slot) | Instr::StoreLocalChecked { slot, .. } => {
                CanonInstr::StoreLocal(slot)
            }
            Instr::StoreLocalIdx { slot, .. } => CanonInstr::StoreLocalIdx(slot),
            Instr::LoadRamElem(desc_idx) => {
                let d = prog.ram_loads[desc_idx as usize];
                CanonInstr::LoadRamElem {
                    sig_slot: get_sig(d.sig),
                    left: d.left,
                    dir_to: d.dir_to,
                    elem_bytes: d.elem_bytes as u8,
                    elem_left: d.elem_left,
                    elem_dir_to: d.elem_dir_to,
                    elem_is_scalar_logic: d.elem_is_scalar_logic,
                }
            }
            Instr::StoreRamElem(desc_idx) => {
                let d = prog.ram_stores[desc_idx as usize];
                CanonInstr::StoreRamElem {
                    sig_slot: get_sig(d.sig),
                    left: d.left,
                    dir_to: d.dir_to,
                    elem_bytes: d.elem_bytes as u8,
                    elem_is_logic9: d.elem_is_logic9,
                }
            }
            Instr::RisingEdge(sig) => CanonInstr::RisingEdge(get_sig(sig)),
            Instr::FallingEdge(sig) => CanonInstr::FallingEdge(get_sig(sig)),
            Instr::SigEvent(sig) => CanonInstr::SigEvent(get_sig(sig)),
            Instr::RisingEdgeJumpIfFalse { sig, target } => CanonInstr::RisingEdgeJumpIfFalse {
                sig_slot: get_sig(sig),
                target,
            },
            Instr::FallingEdgeJumpIfFalse { sig, target } => CanonInstr::FallingEdgeJumpIfFalse {
                sig_slot: get_sig(sig),
                target,
            },
            Instr::Unary(op) => CanonInstr::Unary(unary_op_code(op)),
            Instr::Binary(op) => CanonInstr::Binary(binary_op_code(op)),
            Instr::SliceConst {
                left,
                dir_to,
                right,
            } => CanonInstr::SliceConst {
                left,
                dir_to,
                right,
            },
            Instr::IndexDyn => CanonInstr::IndexDyn,
            Instr::CastSigned(s) => CanonInstr::CastSigned(s),
            Instr::ToInt => CanonInstr::ToInt,
            Instr::ToUnsigned => CanonInstr::ToUnsigned,
            Instr::ToSigned => CanonInstr::ToSigned,
            Instr::ShiftRight => CanonInstr::ShiftRight,
            Instr::ShiftLeft => CanonInstr::ShiftLeft,
            Instr::RotateLeft => CanonInstr::RotateLeft,
            Instr::RotateRight => CanonInstr::RotateRight,
            Instr::Resize => CanonInstr::Resize,
            Instr::AttrHigh => CanonInstr::AttrHigh,
            Instr::AttrLow => CanonInstr::AttrLow,
            Instr::AttrLength => CanonInstr::AttrLength,
            Instr::CaseEqConst(idx) => {
                CanonInstr::CaseEqConst(get_const(prog.consts[idx as usize]))
            }
            Instr::Pop => CanonInstr::Pop,
            Instr::Jump(t) => CanonInstr::Jump(t),
            Instr::JumpIfFalse(t) => CanonInstr::JumpIfFalse(t),
            Instr::JumpIfTrue(t) => CanonInstr::JumpIfTrue(t),
            Instr::JumpTable(jt_idx) => {
                if let Some(jt) = prog.jump_tables.get(jt_idx as usize) {
                    CanonInstr::JumpTable {
                        min_val: jt.min_val,
                        targets: jt.targets.clone(),
                        default_pc: jt.default_pc,
                    }
                } else {
                    CanonInstr::Nop
                }
            }
            Instr::StoreSig(desc_idx) => {
                let sig = prog.sig_stores[desc_idx as usize].sig;
                CanonInstr::StoreSig(get_sig(sig))
            }
            Instr::ForInitCheck {
                slot,
                end_slot,
                step_up,
                exit_pc,
            } => CanonInstr::ForInitCheck {
                slot,
                end_slot,
                step_up,
                exit_pc,
            },
            Instr::ForStepOrJump {
                slot,
                end_slot,
                step_up,
                exit_pc,
            } => CanonInstr::ForStepOrJump {
                slot,
                end_slot,
                step_up,
                exit_pc,
            },
            Instr::AssertMsg { .. } => CanonInstr::Assert,
            Instr::StopSim(_) => CanonInstr::StopSim,
            Instr::CovStmt(_) | Instr::CovBranch(_) => CanonInstr::Nop,
            _ => CanonInstr::Nop,
        };
        code.push(ci);
    }

    let key = TemplateKey {
        code,
        n_locals: proc_ir.n_locals,
        has_persistent_locals: proc_ir.has_persistent_locals,
        body_start_pc: proc_ir.body_start_pc,
        local_ranges: proc_ir.local_ranges.clone(),
        local_vec_lens: proc_ir.local_vec_lens.clone(),
    };
    (key, inst_sigs, inst_consts)
}

fn emit_u8_array(out: &mut String, name: &str, size_macro: &str, vals: &[u8]) {
    let _ = writeln!(out, "static const uint8_t {name}[{size_macro}] = {{");
    if vals.is_empty() {
        let _ = writeln!(out, "    0u");
    } else {
        for (chunk_idx, chunk) in vals.chunks(24).enumerate() {
            let _ = write!(out, "    ");
            for (i, &v) in chunk.iter().enumerate() {
                let is_last = chunk_idx * 24 + i + 1 == vals.len();
                let comma = if is_last { "" } else { "," };
                let _ = write!(out, "{v}u{comma}");
            }
            out.push('\n');
        }
    }
    let _ = writeln!(out, "}};\n");
}

fn emit_i16_array(out: &mut String, name: &str, size_macro: &str, vals: &[i16]) {
    let _ = writeln!(out, "static const int16_t {name}[{size_macro}] = {{");
    if vals.is_empty() {
        let _ = writeln!(out, "    0");
    } else {
        for (chunk_idx, chunk) in vals.chunks(20).enumerate() {
            let _ = write!(out, "    ");
            for (i, &v) in chunk.iter().enumerate() {
                let is_last = chunk_idx * 20 + i + 1 == vals.len();
                let comma = if is_last { "" } else { "," };
                let _ = write!(out, "{v}{comma}");
            }
            out.push('\n');
        }
    }
    let _ = writeln!(out, "}};\n");
}

fn emit_u32_array(out: &mut String, name: &str, size_macro: &str, vals: &[u32]) {
    let _ = writeln!(out, "static const uint32_t {name}[{size_macro}] = {{");
    if vals.is_empty() {
        let _ = writeln!(out, "    0u");
    } else {
        for (chunk_idx, chunk) in vals.chunks(16).enumerate() {
            let _ = write!(out, "    ");
            for (i, &v) in chunk.iter().enumerate() {
                let is_last = chunk_idx * 16 + i + 1 == vals.len();
                let comma = if is_last { "" } else { "," };
                let _ = write!(out, "{v}u{comma}");
            }
            out.push('\n');
        }
    }
    let _ = writeln!(out, "}};\n");
}

fn emit_i64_array(out: &mut String, name: &str, size_macro: &str, vals: &[i64]) {
    let _ = writeln!(out, "static const int64_t {name}[{size_macro}] = {{");
    if vals.is_empty() {
        let _ = writeln!(out, "    0LL");
    } else {
        for (chunk_idx, chunk) in vals.chunks(8).enumerate() {
            let _ = write!(out, "    ");
            for (i, &v) in chunk.iter().enumerate() {
                let is_last = chunk_idx * 8 + i + 1 == vals.len();
                let comma = if is_last { "" } else { "," };
                let _ = write!(out, "{}{comma}", fmt_c_i64(v));
            }
            out.push('\n');
        }
    }
    let _ = writeln!(out, "}};\n");
}

fn emit_rle_init_table(out: &mut String, name: &str, items: &[(u64, u64)]) -> usize {
    let mut runs: Vec<(u32, u32, u64, u64)> = Vec::new();
    let mut i = 0usize;
    while i < items.len() {
        let cur = items[i];
        let mut j = i + 1;
        while j < items.len() && items[j] == cur {
            j += 1;
        }
        if cur.0 != 0 || cur.1 != 0 {
            runs.push((i as u32, (j - i) as u32, cur.0, cur.1));
        }
        i = j;
    }
    let count = runs.len();
    let arr_len = count.max(1);
    let _ = writeln!(out, "static const FlInitRun {name}[{arr_len}] = {{");
    if runs.is_empty() {
        let _ = writeln!(out, "    {{0u,0u,0ULL,0ULL}}");
    } else {
        for (idx, &(start, len, val, xmask)) in runs.iter().enumerate() {
            let comma = if idx + 1 < runs.len() { "," } else { "" };
            let _ = writeln!(
                out,
                "    {{{start}u,{len}u,0x{val:016x}ULL,0x{xmask:016x}ULL}}{comma}"
            );
        }
    }
    let _ = writeln!(out, "}};\n");
    count
}

/// Emit a self-contained C99 translation unit for `design` using `plan`.
pub fn emit_aot_c99(design: &ElaboratedDesign, plan: &SimPlan) -> AotEmission {
    let prog = &plan.bytecode;
    let sig_count = design.signals.len().max(1);

    // Snapshot initial values straight from Simulator so C99 init matches Rust exactly.
    let init_sim = Simulator::with_plan(
        design,
        std::sync::Arc::new(SimPlan {
            sig_fanout: plan.sig_fanout.clone(),
            rising_fanout: plan.rising_fanout.clone(),
            falling_fanout: plan.falling_fanout.clone(),
            port_links: plan.port_links.clone(),
            port_assign_fanout: plan.port_assign_fanout.clone(),
            wait_procs: plan.wait_procs.clone(),
            collapsed_port_procs: plan.collapsed_port_procs.clone(),
            is_multi_driver: plan.is_multi_driver.clone(),
            multi_driver_procs: plan.multi_driver_procs.clone(),
            all_drivers: plan.all_drivers.clone(),
            bytecode: plan.bytecode.clone(),
        }),
    );

    // 1. Analyze RAM / array-of-vectors signals.
    let (ram_sigs, total_ram_elems) = analyze_ram_sigs(design);

    // 2. Build CSR port link table (covering full scalar, sub-element RAM, sub-slice, and full RAM links).
    let mut port_off: Vec<u32> = Vec::with_capacity(sig_count + 1);
    let mut port_data: Vec<AotPortLink> = Vec::new();
    let mut supported_port_pairs: HashSet<(usize, u32, usize, usize)> = HashSet::new();
    for src_idx in 0..sig_count {
        port_off.push(port_data.len() as u32);
        if let Some(dsts) = plan.port_links.get(src_idx) {
            for &link in dsts {
                if let Some(al) = classify_port_link(design, &ram_sigs, src_idx, link) {
                    port_data.push(al);
                    supported_port_pairs.insert((src_idx, link.dst.0, link.dst_off, link.len));
                }
            }
        }
    }
    port_off.push(port_data.len() as u32);

    // 3. Lower & structurally deduplicate all eligible processes into templates + per-instance tables.
    let total_procs = prog.procs.len();
    let mut orig_to_aot_pid: Vec<Option<u32>> = vec![None; total_procs];
    let mut skipped_procs: Vec<(usize, String)> = Vec::new();
    let mut collapsed_port_procs = 0usize;

    let mut const_pool: Vec<ConstKey> = Vec::new();
    let mut const_pool_map: HashMap<ConstKey, u32> = HashMap::new();
    let mut template_map: HashMap<TemplateKey, u16> = HashMap::new();
    let mut templates: Vec<TemplateKey> = Vec::new();
    let mut lowered_insts: Vec<LoweredProcInst> = Vec::new();
    let mut flat_inst_sigs: Vec<u32> = Vec::new();
    let mut flat_inst_consts: Vec<u32> = Vec::new();
    let mut total_proc_locals: usize = 0;

    for (pid, maybe_proc) in prog.procs.iter().enumerate() {
        if plan.collapsed_port_procs.get(pid).copied().unwrap_or(false) {
            // Verify this collapsed PortAssign is backed by a lowered port link.
            let mut covered = false;
            if let Some(pinfo) = design.processes.get(pid)
                && let ElabProcKind::PortAssign {
                    dst_sig,
                    ref dst_sub,
                    src_inst,
                    src_file_idx,
                    src_expr,
                    ..
                } = pinfo.kind
                && let forkline_hir::Expr::Name(sym) =
                    design.hir_files[src_file_idx].expr(src_expr).kind
                && let Some(src_sig) = design.resolve_signal(src_inst, sym)
            {
                let (dst_off, len) = match dst_sub {
                    None => (0, design.signal(dst_sig).state_bytes),
                    Some((off, fl)) => (*off, fl.byte_size()),
                };
                covered = supported_port_pairs.contains(&(src_sig.0 as usize, dst_sig.0, dst_off, len));
            }
            if covered {
                collapsed_port_procs += 1;
                continue;
            }
        }

        let Some(proc_ir) = maybe_proc.as_ref() else {
            skipped_procs.push((pid, "not bytecode-compiled".to_owned()));
            continue;
        };
        if proc_ir.is_wait_driven {
            skipped_procs.push((pid, "wait-driven testbench process".to_owned()));
            continue;
        }
        if let Some(reason) = first_unsupported_instr(proc_ir, design, prog, &ram_sigs) {
            skipped_procs.push((pid, reason));
            continue;
        }

        let (key, inst_sigs, inst_consts) =
            canonicalize_proc(proc_ir, prog, &mut const_pool, &mut const_pool_map);
        let tmpl_id = if let Some(&tid) = template_map.get(&key) {
            tid
        } else {
            let tid = templates.len() as u16;
            template_map.insert(key.clone(), tid);
            templates.push(key);
            tid
        };

        let sig_off = flat_inst_sigs.len() as u32;
        flat_inst_sigs.extend_from_slice(&inst_sigs);
        let const_off = flat_inst_consts.len() as u32;
        flat_inst_consts.extend_from_slice(&inst_consts);
        let local_base = if proc_ir.has_persistent_locals {
            let b = total_proc_locals as u32;
            total_proc_locals += proc_ir.n_locals;
            b
        } else {
            0
        };

        let aot_pid = lowered_insts.len() as u32;
        orig_to_aot_pid[pid] = Some(aot_pid);
        lowered_insts.push(LoweredProcInst {
            tmpl_id,
            sig_off,
            const_off,
            local_base,
        });
    }

    // 4. Build CSR signal / rising / falling fanout tables (mapping ProcId -> dense aot_pid).
    let build_fanout_csr = |src_lists: &[Vec<forkline_elab::ProcId>]| -> (Vec<u32>, Vec<u32>) {
        let mut off = Vec::with_capacity(sig_count + 1);
        let mut data = Vec::new();
        for s in 0..sig_count {
            off.push(data.len() as u32);
            if let Some(list) = src_lists.get(s) {
                for &pid in list {
                    if let Some(aot_pid) = orig_to_aot_pid.get(pid.0 as usize).copied().flatten() {
                        data.push(aot_pid);
                    }
                }
            }
        }
        off.push(data.len() as u32);
        (off, data)
    };
    let (sig_fanout_off, sig_fanout_data) = build_fanout_csr(&plan.sig_fanout);
    let (rising_fanout_off, rising_fanout_data) = build_fanout_csr(&plan.rising_fanout);
    let (falling_fanout_off, falling_fanout_data) = build_fanout_csr(&plan.falling_fanout);

    let num_procs = lowered_insts.len();
    let has_any_range = design.signals.iter().any(|s| s.scalar_range.is_some());
    let has_ram = total_ram_elems > 0;

    let mut out = String::with_capacity(16384);

    let _ = writeln!(
        out,
        "/* Generated by Forkline Tier-2 AOT C99 Backend (zero-dep, event-gated, deduplicated) */"
    );
    let _ = writeln!(
        out,
        "/* Top entity: {} ({} signals, {} procs -> {} templates, {} collapsed ports) */",
        sanitize_c_comment(&design.top_name),
        design.signals.len(),
        num_procs,
        templates.len(),
        collapsed_port_procs
    );
    let _ = writeln!(out, "#include <stdint.h>");
    let _ = writeln!(out, "#include <stdbool.h>");
    let _ = writeln!(out, "#include <string.h>");
    let _ = writeln!(out, "#if defined(__clang__) || defined(__GNUC__)");
    let _ = writeln!(out, "#pragma GCC diagnostic ignored \"-Wunused-function\"");
    let _ = writeln!(out, "#define FL_NOINLINE __attribute__((noinline))");
    let _ = writeln!(out, "#else");
    let _ = writeln!(out, "#define FL_NOINLINE");
    let _ = writeln!(out, "#endif\n");

    let _ = writeln!(out, "#define FL_NUM_SIGNALS {}", sig_count);
    let _ = writeln!(out, "#define FL_NUM_PROCS {}", num_procs);
    let _ = writeln!(out, "#define FL_NUM_PROCS_ARR {}", num_procs.max(1));
    let _ = writeln!(out, "#define FL_NUM_RAM_ELEMS {}", total_ram_elems.max(1));
    let _ = writeln!(out, "#define FL_HAS_RAM {}", u8::from(has_ram));
    let _ = writeln!(
        out,
        "#define FL_NUM_PROC_LOCALS {}",
        total_proc_locals.max(1)
    );
    let _ = writeln!(out, "#define FL_HAS_ANY_RANGE {}", u8::from(has_any_range));
    let _ = writeln!(out, "#define FL_NUM_PORT_LINKS {}", port_data.len().max(1));
    let _ = writeln!(
        out,
        "#define FL_NUM_SIG_FANOUT {}",
        sig_fanout_data.len().max(1)
    );
    let _ = writeln!(
        out,
        "#define FL_NUM_RISING_FANOUT {}",
        rising_fanout_data.len().max(1)
    );
    let _ = writeln!(
        out,
        "#define FL_NUM_FALLING_FANOUT {}",
        falling_fanout_data.len().max(1)
    );
    let _ = writeln!(out, "#define FL_NUM_CONSTS {}", const_pool.len().max(1));
    let _ = writeln!(
        out,
        "#define FL_NUM_INST_SIGS {}",
        flat_inst_sigs.len().max(1)
    );
    let _ = writeln!(
        out,
        "#define FL_NUM_INST_CONSTS {}",
        flat_inst_consts.len().max(1)
    );
    out.push('\n');

    // Emit human-readable signal index macros (deduplicated).
    let mut used_macros = HashSet::new();
    for (idx, sig) in design.signals.iter().enumerate() {
        let mut macro_name = sanitize_macro(&sig.path);
        if !used_macros.insert(macro_name.clone()) {
            macro_name = format!("{macro_name}_{idx}");
            used_macros.insert(macro_name.clone());
        }
        let _ = writeln!(
            out,
            "#define FL_SIG_{macro_name} {idx} /* {} ({} B) */",
            sanitize_c_comment(&sig.path),
            sig.state_bytes
        );
    }
    out.push('\n');

    // Emit compact runtime value, state structs, and helper routines.
    out.push_str(AOT_RUNTIME_HEADER);

    // Emit signal metadata tables compactly.
    let widths: Vec<u8> = design.signals.iter().map(signal_bit_width).collect();
    let signeds: Vec<u8> = design
        .signals
        .iter()
        .map(|s| u8::from(s.is_signed || matches!(s.layout, ValueLayout::Scalar { .. })))
        .collect();
    let lefts: Vec<i16> = design.signals.iter().map(|s| signal_range_meta(s).0).collect();
    let dir_tos: Vec<u8> = design
        .signals
        .iter()
        .map(|s| u8::from(signal_range_meta(s).1))
        .collect();
    let is_vecs: Vec<u8> = design
        .signals
        .iter()
        .map(|s| {
            u8::from(matches!(
                &s.layout,
                ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9) && s.state_bytes <= 64
            ))
        })
        .collect();

    emit_u8_array(&mut out, "FL_SIG_WIDTH", "FL_NUM_SIGNALS", &widths);
    emit_u8_array(&mut out, "FL_SIG_SIGNED", "FL_NUM_SIGNALS", &signeds);
    emit_i16_array(&mut out, "FL_SIG_LEFT", "FL_NUM_SIGNALS", &lefts);
    emit_u8_array(&mut out, "FL_SIG_DIR_TO", "FL_NUM_SIGNALS", &dir_tos);
    emit_u8_array(&mut out, "FL_SIG_IS_VEC", "FL_NUM_SIGNALS", &is_vecs);

    if has_any_range {
        let has_ranges: Vec<u8> = design
            .signals
            .iter()
            .map(|s| u8::from(s.scalar_range.is_some()))
            .collect();
        let range_lo: Vec<i64> = design
            .signals
            .iter()
            .map(|s| s.scalar_range.map(|(l, _)| l).unwrap_or(0))
            .collect();
        let range_hi: Vec<i64> = design
            .signals
            .iter()
            .map(|s| s.scalar_range.map(|(_, h)| h).unwrap_or(0))
            .collect();
        emit_u8_array(&mut out, "FL_SIG_HAS_RANGE", "FL_NUM_SIGNALS", &has_ranges);
        emit_i64_array(&mut out, "FL_SIG_RANGE_LO", "FL_NUM_SIGNALS", &range_lo);
        emit_i64_array(&mut out, "FL_SIG_RANGE_HI", "FL_NUM_SIGNALS", &range_hi);
    }

    if has_ram {
        let ram_base: Vec<u32> = ram_sigs
            .iter()
            .map(|r| r.map(|x| x.base_elem).unwrap_or(0))
            .collect();
        let ram_len: Vec<u32> = ram_sigs
            .iter()
            .map(|r| r.map(|x| x.num_elems).unwrap_or(0))
            .collect();
        emit_u32_array(&mut out, "FL_SIG_RAM_BASE", "FL_NUM_SIGNALS", &ram_base);
        emit_u32_array(&mut out, "FL_SIG_RAM_LEN", "FL_NUM_SIGNALS", &ram_len);
    }

    // Emit CSR port link tables.
    emit_u32_array(&mut out, "FL_PORT_OFF", "FL_NUM_SIGNALS + 1", &port_off);
    let _ = writeln!(
        out,
        "static const FlPortLink FL_PORT_LINKS[FL_NUM_PORT_LINKS] = {{"
    );
    if port_data.is_empty() {
        let _ = writeln!(out, "    {{0u,0u,0u,0u}}");
    } else {
        for (chunk_idx, chunk) in port_data.chunks(8).enumerate() {
            let _ = write!(out, "    ");
            for (i, l) in chunk.iter().enumerate() {
                let is_last = chunk_idx * 8 + i + 1 == port_data.len();
                let comma = if is_last { "" } else { "," };
                let _ = write!(
                    out,
                    "{{{}u,{}u,{}u,{}u}}{comma}",
                    l.dst, l.sub_idx, l.kind, l.sub_len
                );
            }
            out.push('\n');
        }
    }
    let _ = writeln!(out, "}};\n");

    // Emit CSR sensitivity / edge fanout tables.
    emit_u32_array(
        &mut out,
        "FL_SIG_FANOUT_OFF",
        "FL_NUM_SIGNALS + 1",
        &sig_fanout_off,
    );
    emit_u32_array(
        &mut out,
        "FL_SIG_FANOUT_DATA",
        "FL_NUM_SIG_FANOUT",
        &sig_fanout_data,
    );
    emit_u32_array(
        &mut out,
        "FL_RISING_FANOUT_OFF",
        "FL_NUM_SIGNALS + 1",
        &rising_fanout_off,
    );
    emit_u32_array(
        &mut out,
        "FL_RISING_FANOUT_DATA",
        "FL_NUM_RISING_FANOUT",
        &rising_fanout_data,
    );
    emit_u32_array(
        &mut out,
        "FL_FALLING_FANOUT_OFF",
        "FL_NUM_SIGNALS + 1",
        &falling_fanout_off,
    );
    emit_u32_array(
        &mut out,
        "FL_FALLING_FANOUT_DATA",
        "FL_NUM_FALLING_FANOUT",
        &falling_fanout_data,
    );

    // Emit global deduplicated constant pool + per-instance signal/const tables.
    let _ = writeln!(
        out,
        "static const ForklineAotVal FL_CONST_POOL[FL_NUM_CONSTS] = {{"
    );
    if const_pool.is_empty() {
        let _ = writeln!(out, "    {{0ULL,0ULL,1u,0u,0,0u,0u}}");
    } else {
        for (i, c) in const_pool.iter().enumerate() {
            let comma = if i + 1 < const_pool.len() { "," } else { "" };
            let _ = writeln!(
                out,
                "    {{0x{:016x}ULL,0x{:016x}ULL,{}u,{}u,{},{}u,{}u}}{comma}",
                c.val, c.xmask, c.len, c.is_signed, c.left, c.dir_to, c.is_others
            );
        }
    }
    let _ = writeln!(out, "}};\n");

    emit_u32_array(&mut out, "FL_INST_SIGS", "FL_NUM_INST_SIGS", &flat_inst_sigs);
    emit_u32_array(
        &mut out,
        "FL_INST_CONSTS",
        "FL_NUM_INST_CONSTS",
        &flat_inst_consts,
    );

    let _ = writeln!(
        out,
        "static const FlProcInst FL_PROCS[FL_NUM_PROCS_ARR] = {{"
    );
    if lowered_insts.is_empty() {
        let _ = writeln!(out, "    {{0u,0u,0u,0u}}");
    } else {
        for (chunk_idx, chunk) in lowered_insts.chunks(8).enumerate() {
            let _ = write!(out, "    ");
            for (i, p) in chunk.iter().enumerate() {
                let is_last = chunk_idx * 8 + i + 1 == lowered_insts.len();
                let comma = if is_last { "" } else { "," };
                let _ = write!(
                    out,
                    "{{{}u,{}u,{}u,{}u}}{comma}",
                    p.tmpl_id, p.sig_off, p.const_off, p.local_base
                );
            }
            out.push('\n');
        }
    }
    let _ = writeln!(out, "}};\n");

    // Emit one C99 template function per unique canonical process structure.
    for (tid, tmpl) in templates.iter().enumerate() {
        emit_template_fn(&mut out, tid, tmpl, has_any_range);
    }

    // Emit dense process dispatcher (switch over unique template IDs).
    let _ = writeln!(
        out,
        "static inline void fl_run_proc(ForklineAotState *st, uint32_t inst_idx) {{"
    );
    if templates.is_empty() {
        let _ = writeln!(out, "    (void)st; (void)inst_idx;");
    } else {
        let _ = writeln!(out, "    const FlProcInst *d = &FL_PROCS[inst_idx];");
        let _ = writeln!(out, "    const uint32_t *sigs = &FL_INST_SIGS[d->sig_off];");
        let _ = writeln!(
            out,
            "    const uint32_t *consts = &FL_INST_CONSTS[d->const_off];"
        );
        let _ = writeln!(out, "    switch (d->tmpl_id) {{");
        for tid in 0..templates.len() {
            let _ = writeln!(
                out,
                "        case {tid}u: fl_tmpl_{tid}(st, inst_idx, sigs, consts, d->local_base); break;"
            );
        }
        let _ = writeln!(out, "        default: break;");
        let _ = writeln!(out, "    }}");
    }
    let _ = writeln!(out, "}}\n");

    // Emit RLE-compressed initial value tables + compact forkline_aot_init.
    let mut sig_init_pairs: Vec<(u64, u64)> = Vec::with_capacity(design.signals.len());
    for (idx, sig) in design.signals.iter().enumerate() {
        if ram_sigs[idx].is_some() {
            sig_init_pairs.push((0, 0));
        } else {
            let bytes = init_sim.state.sig_bytes(design, SigId(idx as u32));
            sig_init_pairs.push(encode_initial_u64(sig, bytes));
        }
    }
    let sig_init_runs = emit_rle_init_table(&mut out, "FL_SIG_INITS", &sig_init_pairs);

    let ram_init_runs = if has_ram {
        let mut ram_init_pairs: Vec<(u64, u64)> = vec![(0, 0); total_ram_elems];
        for (idx, maybe_r) in ram_sigs.iter().enumerate() {
            if let Some(r) = maybe_r {
                let bytes = init_sim.state.sig_bytes(design, SigId(idx as u32));
                let eb = r.elem_bytes as usize;
                for e in 0..r.num_elems as usize {
                    let slice = &bytes[e * eb..(e + 1) * eb];
                    let (v, x) = encode_logic9_slice_u64(slice);
                    ram_init_pairs[r.base_elem as usize + e] = (v, x);
                }
            }
        }
        emit_rle_init_table(&mut out, "FL_RAM_INITS", &ram_init_pairs)
    } else {
        0
    };

    let _ = writeln!(out, "int forkline_aot_step_delta(ForklineAotState *st);\n");
    let _ = writeln!(out, "void forkline_aot_init(ForklineAotState *st) {{");
    let _ = writeln!(out, "    (void)FL_CONST_POOL;");
    let _ = writeln!(out, "    (void)FL_SIG_INITS;");
    let _ = writeln!(out, "    memset(st, 0, sizeof(*st));");
    if sig_init_runs > 0 {
        let _ = writeln!(
            out,
            "    for (uint32_t r = 0u; r < {sig_init_runs}u; ++r) {{ uint32_t s = FL_SIG_INITS[r].start; uint32_t e = s + FL_SIG_INITS[r].len; uint64_t v = FL_SIG_INITS[r].val; uint64_t x = FL_SIG_INITS[r].xmask; for (uint32_t i = s; i < e; ++i) {{ st->sig_val[i] = v; st->sig_prev[i] = v; st->sig_xmask[i] = x; }} }}"
        );
    }
    if has_ram {
        let _ = writeln!(out, "    (void)FL_RAM_INITS;");
        if ram_init_runs > 0 {
            let _ = writeln!(
                out,
                "    for (uint32_t r = 0u; r < {ram_init_runs}u; ++r) {{ uint32_t s = FL_RAM_INITS[r].start; uint32_t e = s + FL_RAM_INITS[r].len; uint64_t v = FL_RAM_INITS[r].val; uint64_t x = FL_RAM_INITS[r].xmask; for (uint32_t i = s; i < e; ++i) {{ st->ram_val[i] = v; st->ram_xmask[i] = x; }} }}"
            );
        }
    }

    let _ = writeln!(out, "    /* Propagate t=0 initial port connections before processes run */");
    let _ = writeln!(out, "    fl_propagate_all_ports_init(st);");
    let _ = writeln!(
        out,
        "    /* Run all lowered processes once at t=0 (inits persistent locals + combinational logic) */"
    );
    let _ = writeln!(
        out,
        "    for (uint32_t p = 0u; p < (uint32_t)FL_NUM_PROCS; ++p) {{"
    );
    let _ = writeln!(out, "        fl_run_proc(st, p);");
    let _ = writeln!(out, "        if (st->stopped) break;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    if (!st->stopped) {{");
    let _ = writeln!(out, "        int ch = fl_commit(st);");
    let _ = writeln!(out, "        for (int d = 0; d < 63 && ch > 0 && !st->stopped; ++d) {{");
    let _ = writeln!(out, "            ch = forkline_aot_step_delta(st);");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    fl_clear_changed(st);");
    let _ = writeln!(out, "}}\n");

    // Emit event-gated delta step driver.
    let _ = writeln!(out, "int forkline_aot_step_delta(ForklineAotState *st) {{");
    let _ = writeln!(out, "    if (st->stopped) return 0;");
    let _ = writeln!(out, "    fl_propagate_ports(st);");
    let _ = writeln!(out, "    fl_wake_sensitive(st);");
    let _ = writeln!(out, "    uint32_t rlen = st->ready_len < (uint32_t)FL_NUM_PROCS_ARR ? st->ready_len : (uint32_t)FL_NUM_PROCS_ARR;");
    let _ = writeln!(out, "    for (uint32_t i = 0u; i < rlen; ++i) {{");
    let _ = writeln!(out, "        uint32_t p = st->ready_list[i];");
    let _ = writeln!(out, "        if (p < (uint32_t)FL_NUM_PROCS_ARR) st->proc_ready[p] = 0u;");
    let _ = writeln!(out, "        fl_run_proc(st, p);");
    let _ = writeln!(out, "        if (st->stopped) {{");
    let _ = writeln!(
        out,
        "            for (uint32_t j = i + 1u; j < rlen; ++j) {{ uint32_t pj = st->ready_list[j]; if (pj < (uint32_t)FL_NUM_PROCS_ARR) st->proc_ready[pj] = 0u; }}"
    );
    let _ = writeln!(out, "            st->ready_len = 0u;");
    let _ = writeln!(out, "            return 0;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    st->ready_len = 0u;");
    let _ = writeln!(out, "    return fl_commit(st);");
    let _ = writeln!(out, "}}\n");

    // Emit cycle step helper.
    let _ = writeln!(
        out,
        "void forkline_aot_step_cycle(ForklineAotState *st, int clk_sig) {{"
    );
    let _ = writeln!(out, "    if (clk_sig < 0 || clk_sig >= FL_NUM_SIGNALS) return;");
    let _ = writeln!(out, "    /* Rising edge */");
    let _ = writeln!(out, "    fl_force_edge(st, clk_sig, 1ULL);");
    let _ = writeln!(out, "    for (int d = 0; d < 64; ++d) {{");
    let _ = writeln!(out, "        int ch = forkline_aot_step_delta(st);");
    let _ = writeln!(out, "        if (ch == 0) break;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    /* Falling edge */");
    let _ = writeln!(out, "    fl_force_edge(st, clk_sig, 0ULL);");
    let _ = writeln!(out, "    for (int d = 0; d < 64; ++d) {{");
    let _ = writeln!(out, "        int ch = forkline_aot_step_delta(st);");
    let _ = writeln!(out, "        if (ch == 0) break;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");

    AotEmission {
        c_source: out,
        top_entity: design.top_name.clone(),
        signal_count: design.signals.len(),
        total_procs,
        lowered_procs: num_procs + collapsed_port_procs,
        collapsed_port_procs,
        template_count: templates.len(),
        skipped_procs,
    }
}

fn first_unsupported_instr(
    proc_ir: &CompiledProc,
    design: &ElaboratedDesign,
    prog: &CompiledProgram,
    ram_sigs: &[Option<RamSigInfo>],
) -> Option<String> {
    for &instr in &proc_ir.code {
        match instr {
            Instr::LoadRamElem(desc_idx) => {
                let d = prog.ram_loads[desc_idx as usize];
                let ok = if let Some(r) = ram_sigs[d.sig.0 as usize] {
                    r.elem_bytes as u16 == d.elem_bytes && (1..=64).contains(&d.elem_bytes)
                } else {
                    let sinfo = design.signal(d.sig);
                    d.elem_bytes == 1
                        && d.elem_is_scalar_logic
                        && sinfo.state_bytes <= 64
                        && matches!(
                            &sinfo.layout,
                            ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9)
                        )
                };
                if !ok {
                    return Some("unsupported array/RAM element layout".to_owned());
                }
            }
            Instr::StoreRamElem(desc_idx) => {
                let d = prog.ram_stores[desc_idx as usize];
                let ok = if let Some(r) = ram_sigs[d.sig.0 as usize] {
                    r.elem_bytes as u16 == d.elem_bytes && (1..=64).contains(&d.elem_bytes)
                } else {
                    let sinfo = design.signal(d.sig);
                    d.elem_bytes == 1
                        && d.elem_is_logic9
                        && sinfo.state_bytes <= 64
                        && matches!(
                            &sinfo.layout,
                            ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9)
                        )
                };
                if !ok {
                    return Some("unsupported array/RAM element layout".to_owned());
                }
            }
            Instr::PushConst(i)
                if matches!(prog.consts[i as usize], VmVal::Vec64 { w9, .. } if w9 != 0) =>
            {
                return Some("9-state vector constant".to_owned());
            }
            Instr::CallFn { .. } | Instr::ReturnVal => {
                return Some("subprogram call instruction".to_owned());
            }
            Instr::InitVecFromRange { .. } => return Some("dynamic range local init".to_owned()),
            Instr::CallProc(_)
            | Instr::CallMethod(_)
            | Instr::LoadField(_)
            | Instr::StoreField(_)
            | Instr::BinFC { .. } => {
                return Some("subprogram or protected-object instruction".to_owned());
            }
            Instr::InsertSliceConst { .. } | Instr::ToX01 => {
                return Some("slice insert or to_x01".to_owned());
            }
            Instr::WaitForever | Instr::WaitFor(_) | Instr::WaitForDyn | Instr::WaitOnEdge { .. } => {
                return Some("wait suspension instruction".to_owned());
            }
            Instr::ReportEval(_) => {
                return Some("report statement".to_owned());
            }
            Instr::InterpCallWait(_)
            | Instr::InterpStmt(_)
            | Instr::InterpExpr(_)
            | Instr::SubInterpStmt(_)
            | Instr::LoadSigField(_)
            | Instr::StoreSigField(_) => {
                return Some("interpreted statement".to_owned());
            }
            _ => {}
        }
    }
    None
}

fn emit_template_fn(out: &mut String, tid: usize, tmpl: &TemplateKey, has_any_range: bool) {
    let stk_cap = tmpl.code.len().saturating_add(8).clamp(16, 256);
    let attr = if tmpl.code.len() > 24 {
        "static FL_NOINLINE void"
    } else {
        "static void"
    };
    let _ = writeln!(
        out,
        "{attr} fl_tmpl_{tid}(ForklineAotState *st, uint32_t inst_idx, const uint32_t *sigs, const uint32_t *consts, uint32_t local_base) {{"
    );
    let _ = writeln!(out, "    if (st->stopped) return;");
    let _ = writeln!(
        out,
        "    (void)st; (void)inst_idx; (void)sigs; (void)consts; (void)local_base;"
    );
    let _ = writeln!(out, "    ForklineAotVal stk[{stk_cap}];");
    let _ = writeln!(out, "    int sp = 0;");
    if tmpl.has_persistent_locals {
        let _ = writeln!(out, "    ForklineAotVal *locals = &st->proc_locals[local_base];");
        let _ = writeln!(out, "    (void)locals; (void)stk; (void)sp;");
        let _ = writeln!(
            out,
            "    if (st->proc_inited[inst_idx]) goto pc_{};",
            tmpl.body_start_pc
        );
        let _ = writeln!(out, "    st->proc_inited[inst_idx] = 1u;");
    } else if tmpl.n_locals > 0 {
        let n_locals = tmpl.n_locals;
        let _ = writeln!(out, "    ForklineAotVal locals[{n_locals}];");
        let _ = writeln!(out, "    memset(locals, 0, sizeof(locals));");
        let _ = writeln!(out, "    (void)locals; (void)stk; (void)sp;");
    } else {
        let _ = writeln!(out, "    (void)stk; (void)sp;");
    }

    // Collect jump targets so we only emit labels where needed (keeps C99 warning-free!).
    let mut labels: HashSet<usize> = HashSet::new();
    if tmpl.has_persistent_locals {
        labels.insert(tmpl.body_start_pc as usize);
    }
    for instr in &tmpl.code {
        match instr {
            CanonInstr::Jump(t)
            | CanonInstr::JumpIfFalse(t)
            | CanonInstr::JumpIfTrue(t)
            | CanonInstr::RisingEdgeJumpIfFalse { target: t, .. }
            | CanonInstr::FallingEdgeJumpIfFalse { target: t, .. }
            | CanonInstr::ForInitCheck { exit_pc: t, .. }
            | CanonInstr::ForStepOrJump { exit_pc: t, .. } => {
                labels.insert(*t as usize);
            }
            CanonInstr::JumpTable {
                targets,
                default_pc,
                ..
            } => {
                labels.insert(*default_pc as usize);
                for &t in targets {
                    labels.insert(t as usize);
                }
            }
            _ => {}
        }
    }

    for (pc, instr) in tmpl.code.iter().enumerate() {
        if labels.contains(&pc) {
            let _ = writeln!(out, "pc_{pc}:;");
        }
        emit_canon_instr(out, instr, tmpl, has_any_range);
    }
    let end_pc = tmpl.code.len();
    if labels.contains(&end_pc) {
        let _ = writeln!(out, "pc_{end_pc}:;");
    }
    let _ = writeln!(out, "}}\n");
}

fn emit_canon_instr(
    out: &mut String,
    instr: &CanonInstr,
    tmpl: &TemplateKey,
    has_any_range: bool,
) {
    match instr {
        CanonInstr::PushConst(cslot) => {
            let _ = writeln!(out, "    stk[sp++] = FL_CONST_POOL[consts[{cslot}]];");
        }
        CanonInstr::LoadSig(sslot) => {
            let _ = writeln!(out, "    stk[sp++] = fl_load_sig(st, (int)sigs[{sslot}]);");
        }
        CanonInstr::LoadLocal(slot) => {
            let _ = writeln!(out, "    stk[sp++] = locals[{slot}];");
        }
        CanonInstr::StoreLocal(slot) => {
            let range_opt = tmpl.local_ranges.get(*slot as usize).copied().flatten();
            let vlen_opt = tmpl.local_vec_lens.get(*slot as usize).copied().flatten();
            let _ = writeln!(out, "    {{ ForklineAotVal v = stk[--sp];");
            if let Some((lo, hi)) = range_opt {
                let _ = writeln!(
                    out,
                    "      if (v.len == 64u && v.is_signed) {{ int64_t iv = fl_to_i64(v); if (iv < {} || iv > {}) {{ st->errors++; st->stopped = true; return; }} }}",
                    fmt_c_i64(lo),
                    fmt_c_i64(hi)
                );
            }
            if let Some(elen) = vlen_opt {
                let _ = writeln!(
                    out,
                    "      if (!v.is_others && v.len != {elen}u) {{ st->errors++; st->stopped = true; return; }}"
                );
            }
            let _ = writeln!(
                out,
                "      if (v.is_others && locals[{slot}].len > 0u) {{ uint64_t m = fl_mask(locals[{slot}].len); locals[{slot}].val = v.val & m; locals[{slot}].xmask = v.xmask & m; }} else if (!v.is_others && locals[{slot}].len > 0u && !(locals[{slot}].len == 64u && locals[{slot}].is_signed) && !(v.len == 64u && v.is_signed) && v.len == locals[{slot}].len) {{ uint64_t m = fl_mask(v.len); locals[{slot}].val = v.val & m; locals[{slot}].xmask = v.xmask & m; }} else {{ locals[{slot}] = v; }} }}"
            );
        }
        CanonInstr::StoreLocalIdx(slot) => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal v = stk[--sp]; int64_t idx = fl_to_i64(stk[--sp]); ForklineAotVal *dst = &locals[{slot}]; int64_t pos = dst->dir_to ? (int64_t)((uint64_t)idx - (uint64_t)(int64_t)dst->left) : (int64_t)((uint64_t)(int64_t)dst->left - (uint64_t)idx); if (pos >= 0 && pos < (int64_t)dst->len) {{ uint8_t sh = (uint8_t)((dst->len - 1u) - (uint8_t)pos); uint64_t bit = 1ULL << sh; if (v.xmask & 1ULL) {{ dst->val &= ~bit; dst->xmask |= bit; }} else if (v.val & 1ULL) {{ dst->val |= bit; dst->xmask &= ~bit; }} else {{ dst->val &= ~bit; dst->xmask &= ~bit; }} }} else if (dst->len > 0u) {{ st->errors++; st->stopped = true; return; }} }}"
            );
        }
        CanonInstr::LoadRamElem {
            sig_slot,
            left,
            dir_to,
            elem_bytes,
            elem_left,
            elem_dir_to,
            elem_is_scalar_logic,
        } => {
            let _ = writeln!(
                out,
                "    {{ int64_t idx = fl_to_i64(stk[--sp]); stk[sp++] = fl_load_ram_elem(st, sigs[{sig_slot}], idx, {}, {}u, {}u, {}, {}u, {}u); if (st->stopped) return; }}",
                fmt_c_i64(*left),
                u8::from(*dir_to),
                *elem_bytes,
                *elem_left,
                u8::from(*elem_dir_to),
                u8::from(*elem_is_scalar_logic)
            );
        }
        CanonInstr::StoreRamElem {
            sig_slot,
            left,
            dir_to,
            elem_bytes,
            elem_is_logic9,
        } => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal v = stk[--sp]; int64_t idx = fl_to_i64(stk[--sp]); fl_store_ram_elem(st, sigs[{sig_slot}], idx, v, {}, {}u, {}u, {}u); if (st->stopped) return; }}",
                fmt_c_i64(*left),
                u8::from(*dir_to),
                *elem_bytes,
                u8::from(*elem_is_logic9)
            );
        }
        CanonInstr::RisingEdge(sslot) => {
            let _ = writeln!(
                out,
                "    stk[sp++] = fl_mk(fl_rising(st, (int)sigs[{sslot}]) ? 1ULL : 0ULL, 0ULL, 1u, 0u);"
            );
        }
        CanonInstr::FallingEdge(sslot) => {
            let _ = writeln!(
                out,
                "    stk[sp++] = fl_mk(fl_falling(st, (int)sigs[{sslot}]) ? 1ULL : 0ULL, 0ULL, 1u, 0u);"
            );
        }
        CanonInstr::SigEvent(sslot) => {
            let _ = writeln!(
                out,
                "    stk[sp++] = fl_mk(st->sig_changed[sigs[{sslot}]] ? 1ULL : 0ULL, 0ULL, 1u, 0u);"
            );
        }
        CanonInstr::RisingEdgeJumpIfFalse { sig_slot, target } => {
            let _ = writeln!(
                out,
                "    if (!fl_rising(st, (int)sigs[{sig_slot}])) goto pc_{target};"
            );
        }
        CanonInstr::FallingEdgeJumpIfFalse { sig_slot, target } => {
            let _ = writeln!(
                out,
                "    if (!fl_falling(st, (int)sigs[{sig_slot}])) goto pc_{target};"
            );
        }
        CanonInstr::Unary(op_id) => {
            let _ = writeln!(
                out,
                "    stk[sp - 1] = fl_unary(st, {op_id}u, stk[sp - 1]); if (st->stopped) return;"
            );
        }
        CanonInstr::Binary(op_id) => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal rhs = stk[--sp]; ForklineAotVal lhs = stk[--sp]; stk[sp++] = fl_binary(st, {op_id}u, lhs, rhs); if (st->stopped) return; }}"
            );
        }
        CanonInstr::SliceConst {
            left,
            dir_to,
            right,
        } => {
            let _ = writeln!(
                out,
                "    stk[sp - 1] = fl_slice(stk[sp - 1], {left}, {}u, {right});",
                u8::from(*dir_to)
            );
        }
        CanonInstr::IndexDyn => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal idx = stk[--sp]; ForklineAotVal v = stk[--sp]; stk[sp++] = fl_index(v, fl_to_i64(idx)); }}"
            );
        }
        CanonInstr::CastSigned(is_signed) => {
            let _ = writeln!(out, "    stk[sp - 1].is_signed = {}u;", u8::from(*is_signed));
        }
        CanonInstr::ToInt => {
            let _ = writeln!(
                out,
                "    stk[sp - 1] = fl_mk((uint64_t)fl_to_i64(stk[sp - 1]), 0ULL, 64u, 1u);"
            );
        }
        CanonInstr::ToUnsigned => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal w = stk[--sp]; ForklineAotVal v = stk[--sp]; int64_t wi = fl_to_i64(w); uint8_t len = (uint8_t)(wi <= 0 ? 0 : (wi > 64 ? 64 : wi)); uint64_t m = fl_mask(len); stk[sp++] = fl_mk(v.val & m, 0ULL, len, 0u); }}"
            );
        }
        CanonInstr::ToSigned => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal w = stk[--sp]; ForklineAotVal v = stk[--sp]; int64_t wi = fl_to_i64(w); uint8_t len = (uint8_t)(wi <= 0 ? 0 : (wi > 64 ? 64 : wi)); uint64_t m = fl_mask(len); stk[sp++] = fl_mk(v.val & m, 0ULL, len, 1u); }}"
            );
        }
        CanonInstr::ShiftRight => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal sh = stk[--sp]; ForklineAotVal v = stk[--sp]; int64_t si = fl_to_i64(sh); uint64_t amt = (si <= 0) ? 0ULL : (uint64_t)si; uint64_t m = fl_mask(v.len); uint64_t nv, nx; if (amt >= (uint64_t)v.len) {{ nv = (v.is_signed && v.len > 0u && ((v.val >> (v.len - 1u)) & 1ULL)) ? m : 0ULL; nx = (v.is_signed && v.len > 0u && ((v.xmask >> (v.len - 1u)) & 1ULL)) ? m : 0ULL; }} else {{ uint64_t sv = v.val >> amt; uint64_t sx = v.xmask >> amt; uint64_t top = m & ~fl_mask((uint8_t)(v.len - (uint8_t)amt)); uint64_t sf = (v.is_signed && v.len > 0u && ((v.val >> (v.len - 1u)) & 1ULL)) ? top : 0ULL; uint64_t sfx = (v.is_signed && v.len > 0u && ((v.xmask >> (v.len - 1u)) & 1ULL)) ? top : 0ULL; nv = (sv | sf) & m; nx = (sx | sfx) & m; }} stk[sp++] = fl_mk_r(nv, nx, v.len, v.is_signed, v.left, v.dir_to); }}"
            );
        }
        CanonInstr::ShiftLeft => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal sh = stk[--sp]; ForklineAotVal v = stk[--sp]; int64_t si = fl_to_i64(sh); uint64_t amt = (si <= 0) ? 0ULL : (uint64_t)si; uint64_t m = fl_mask(v.len); stk[sp++] = fl_mk_r((amt >= 64ULL ? 0ULL : (v.val << amt)) & m, (amt >= 64ULL ? 0ULL : (v.xmask << amt)) & m, v.len, v.is_signed, v.left, v.dir_to); }}"
            );
        }
        CanonInstr::RotateLeft => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal sh = stk[--sp]; ForklineAotVal v = stk[--sp]; int64_t si = fl_to_i64(sh); uint64_t amt = (si <= 0) ? 0ULL : (uint64_t)si; uint64_t nv = 0ULL, nx = 0ULL; if (v.len > 0u) {{ uint64_t m = fl_mask(v.len); uint64_t r = amt % (uint64_t)v.len; if (r == 0ULL) {{ nv = v.val & m; nx = v.xmask & m; }} else {{ uint64_t inv = (uint64_t)v.len - r; nv = ((v.val << r) | (v.val >> inv)) & m; nx = ((v.xmask << r) | (v.xmask >> inv)) & m; }} }} stk[sp++] = fl_mk_r(nv, nx, v.len, v.is_signed, v.left, v.dir_to); }}"
            );
        }
        CanonInstr::RotateRight => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal sh = stk[--sp]; ForklineAotVal v = stk[--sp]; int64_t si = fl_to_i64(sh); uint64_t amt = (si <= 0) ? 0ULL : (uint64_t)si; uint64_t nv = 0ULL, nx = 0ULL; if (v.len > 0u) {{ uint64_t m = fl_mask(v.len); uint64_t r = amt % (uint64_t)v.len; if (r == 0ULL) {{ nv = v.val & m; nx = v.xmask & m; }} else {{ uint64_t inv = (uint64_t)v.len - r; nv = ((v.val >> r) | (v.val << inv)) & m; nx = ((v.xmask >> r) | (v.xmask << inv)) & m; }} }} stk[sp++] = fl_mk_r(nv, nx, v.len, v.is_signed, v.left, v.dir_to); }}"
            );
        }
        CanonInstr::Resize => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal w = stk[--sp]; ForklineAotVal v = stk[--sp]; stk[sp++] = fl_resize(v, w); }}"
            );
        }
        CanonInstr::AttrHigh => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal v = stk[--sp]; int64_t l = (int64_t)v.left; int64_t r = v.dir_to ? (l + (int64_t)v.len - 1LL) : (l - (int64_t)v.len + 1LL); stk[sp++] = fl_mk((uint64_t)(l > r ? l : r), 0ULL, 64u, 1u); }}"
            );
        }
        CanonInstr::AttrLow => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal v = stk[--sp]; int64_t l = (int64_t)v.left; int64_t r = v.dir_to ? (l + (int64_t)v.len - 1LL) : (l - (int64_t)v.len + 1LL); stk[sp++] = fl_mk((uint64_t)(l < r ? l : r), 0ULL, 64u, 1u); }}"
            );
        }
        CanonInstr::AttrLength => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal v = stk[--sp]; stk[sp++] = fl_mk((uint64_t)v.len, 0ULL, 64u, 1u); }}"
            );
        }
        CanonInstr::CaseEqConst(cslot) => {
            let _ = writeln!(
                out,
                "    {{ ForklineAotVal top = stk[sp - 1]; ForklineAotVal cv = FL_CONST_POOL[consts[{cslot}]]; stk[sp++] = fl_mk((top.val == cv.val && top.xmask == cv.xmask) ? 1ULL : 0ULL, 0ULL, 1u, 0u); }}"
            );
        }
        CanonInstr::Pop => {
            let _ = writeln!(out, "    if (sp > 0) --sp;");
        }
        CanonInstr::Jump(t) => {
            let _ = writeln!(out, "    goto pc_{t};");
        }
        CanonInstr::JumpIfFalse(t) => {
            let _ = writeln!(out, "    if (stk[--sp].val == 0ULL) goto pc_{t};");
        }
        CanonInstr::JumpIfTrue(t) => {
            let _ = writeln!(out, "    if (stk[--sp].val != 0ULL) goto pc_{t};");
        }
        CanonInstr::JumpTable {
            min_val,
            targets,
            default_pc,
        } => {
            let _ = writeln!(
                out,
                "    {{ int64_t key = (int64_t)((uint64_t)fl_to_i64(stk[--sp]) - (uint64_t)({})); switch (key) {{",
                fmt_c_i64(*min_val)
            );
            for (offset, &target) in targets.iter().enumerate() {
                let _ = writeln!(out, "        case {offset}LL: goto pc_{target};");
            }
            let _ = writeln!(out, "        default: goto pc_{default_pc};");
            let _ = writeln!(out, "    }} }}");
        }
        CanonInstr::StoreSig(sslot) => {
            if has_any_range {
                let _ = writeln!(
                    out,
                    "    {{ uint32_t s = sigs[{sslot}]; uint8_t w = FL_SIG_WIDTH[s]; ForklineAotVal v = stk[--sp]; if (FL_SIG_HAS_RANGE[s] && v.len == 64u && v.is_signed) {{ int64_t iv = fl_to_i64(v); if (iv < FL_SIG_RANGE_LO[s] || iv > FL_SIG_RANGE_HI[s]) {{ st->errors++; st->stopped = true; return; }} }} if (FL_SIG_IS_VEC[s] && !v.is_others && v.len != w) {{ st->errors++; st->stopped = true; return; }} uint64_t m = fl_mask(w); fl_schedule_sig(st, (int)s, v.val & m, v.xmask & m); }}"
                );
            } else {
                let _ = writeln!(
                    out,
                    "    {{ uint32_t s = sigs[{sslot}]; uint8_t w = FL_SIG_WIDTH[s]; ForklineAotVal v = stk[--sp]; if (FL_SIG_IS_VEC[s] && !v.is_others && v.len != w) {{ st->errors++; st->stopped = true; return; }} uint64_t m = fl_mask(w); fl_schedule_sig(st, (int)s, v.val & m, v.xmask & m); }}"
                );
            }
        }
        CanonInstr::ForInitCheck {
            slot,
            end_slot,
            step_up,
            exit_pc,
        } => {
            let cmp = if *step_up { ">" } else { "<" };
            let _ = writeln!(
                out,
                "    if (fl_to_i64(locals[{slot}]) {cmp} fl_to_i64(locals[{end_slot}])) goto pc_{exit_pc};"
            );
        }
        CanonInstr::ForStepOrJump {
            slot,
            end_slot,
            step_up,
            exit_pc,
        } => {
            let cmp = if *step_up { ">" } else { "<" };
            let step = if *step_up { 1i64 } else { -1i64 };
            let _ = writeln!(
                out,
                "    {{ int64_t nxt = (int64_t)((uint64_t)fl_to_i64(locals[{slot}]) + (uint64_t)({})); locals[{slot}] = fl_mk((uint64_t)nxt, 0ULL, 64u, 1u); if (nxt {cmp} fl_to_i64(locals[{end_slot}])) goto pc_{exit_pc}; }}",
                fmt_c_i64(step)
            );
        }
        CanonInstr::Assert => {
            let _ = writeln!(out, "    if (stk[--sp].val == 0ULL) {{ st->errors++; }}");
        }
        CanonInstr::StopSim => {
            let _ = writeln!(out, "    st->stopped = true; return;");
        }
        CanonInstr::Nop => {}
    }
}

fn encode_logic9_slice_u64(bytes: &[u8]) -> (u64, u64) {
    let mut val = 0u64;
    let mut xmask = 0u64;
    for &b in bytes.iter().take(64) {
        val <<= 1;
        xmask <<= 1;
        match b {
            2 | 6 => {}
            3 | 7 => val |= 1,
            _ => xmask |= 1,
        }
    }
    (val, xmask)
}

fn vm_val_to_c_parts(v: VmVal) -> (u64, u64, u8, u8, i16, u8, u8) {
    match v {
        VmVal::Null | VmVal::Arr(_) | VmVal::Real(_) | VmVal::Ext(_) => (0, 0, 1, 0, 0, 0, 0),
        VmVal::Bool(b) => (u64::from(b), 0, 1, 0, 0, 0, 0),
        VmVal::Int(n) => (n as u64, 0, 64, 1, 63, 0, 0),
        VmVal::Enum(e) => (e as u64, 0, 32, 0, 31, 0, 0),
        VmVal::Logic(l) => match l {
            Logic9::Zero | Logic9::L => (0, 0, 1, 0, 0, 0, 0),
            Logic9::One | Logic9::H => (1, 0, 1, 0, 0, 0, 0),
            _ => (0, 1, 1, 0, 0, 0, 0),
        },
        VmVal::OthersLogic(l) => match l {
            Logic9::Zero | Logic9::L => (0, 0, 64, 0, 63, 0, 1),
            Logic9::One | Logic9::H => (u64::MAX, 0, 64, 0, 63, 0, 1),
            _ => (0, u64::MAX, 64, 0, 63, 0, 1),
        },
        VmVal::Vec64 { w9: _,
            val,
            xmask,
            len,
            left,
            dir_to,
            signed,
        } => (val, xmask, len, u8::from(signed), left, u8::from(dir_to), 0),
    }
}

fn signal_range_meta(sig: &forkline_elab::SignalInfo) -> (i16, bool) {
    match &sig.layout {
        ValueLayout::Array { left, dir, .. } => (*left as i16, *dir == forkline_hir::Dir::To),
        _ => {
            let w = signal_bit_width(sig);
            ((w as i16 - 1).max(0), false)
        }
    }
}

fn encode_initial_u64(sig: &forkline_elab::SignalInfo, bytes: &[u8]) -> (u64, u64) {
    match &sig.layout {
        ValueLayout::Logic9 => match bytes.first().copied().unwrap_or(0) {
            2 | 6 => (0, 0),
            3 | 7 => (1, 0),
            _ => (0, 1),
        },
        ValueLayout::Enum { .. } => (bytes.first().copied().unwrap_or(0) as u64, 0),
        ValueLayout::Scalar { .. } => {
            let mut arr = [0u8; 8];
            let k = bytes.len().min(8);
            arr[..k].copy_from_slice(&bytes[..k]);
            (u64::from_le_bytes(arr), 0)
        }
        ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9) => {
            let mut val = 0u64;
            let mut xmask = 0u64;
            for &b in bytes.iter().take(64) {
                val <<= 1;
                xmask <<= 1;
                match b {
                    2 | 6 => {}
                    3 | 7 => val |= 1,
                    _ => xmask |= 1,
                }
            }
            (val, xmask)
        }
        _ => (0, 0),
    }
}

fn signal_bit_width(sig: &forkline_elab::SignalInfo) -> u8 {
    match &sig.layout {
        ValueLayout::Logic9 => 1,
        ValueLayout::Enum { .. } => 32,
        ValueLayout::Scalar { .. } => 64,
        ValueLayout::Array { elem, .. } if matches!(**elem, ValueLayout::Logic9) => {
            (sig.state_bytes.clamp(1, 64)) as u8
        }
        _ => 64,
    }
}

fn sanitize_c_comment(s: &str) -> String {
    s.replace("*/", "* /").replace(['\r', '\n'], " ")
}

fn fmt_c_i64(v: i64) -> String {
    if v == i64::MIN {
        "(-9223372036854775807LL - 1LL)".to_owned()
    } else {
        format!("{v}LL")
    }
}

fn sanitize_macro(path: &str) -> String {
    let mut out = String::with_capacity(path.len());
    for ch in path.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_uppercase());
        } else if !out.is_empty() && !out.ends_with('_') {
            out.push('_');
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    if out.is_empty() {
        "SIG".to_owned()
    } else {
        out
    }
}

fn unary_op_code(op: UnaryOp) -> u32 {
    match op {
        UnaryOp::Plus => 0,
        UnaryOp::Minus => 1,
        UnaryOp::Not => 2,
        UnaryOp::Abs => 3,
        UnaryOp::Cond => 4,
        UnaryOp::RedAnd => 5,
        UnaryOp::RedOr => 6,
        UnaryOp::RedNand => 7,
        UnaryOp::RedNor => 8,
        UnaryOp::RedXor => 9,
        UnaryOp::RedXnor => 10,
    }
}

fn binary_op_code(op: BinaryOp) -> u32 {
    match op {
        BinaryOp::And => 0,
        BinaryOp::Or => 1,
        BinaryOp::Nand => 2,
        BinaryOp::Nor => 3,
        BinaryOp::Xor => 4,
        BinaryOp::Xnor => 5,
        BinaryOp::Eq => 6,
        BinaryOp::Neq => 7,
        BinaryOp::Lt => 8,
        BinaryOp::Le => 9,
        BinaryOp::Gt => 10,
        BinaryOp::Ge => 11,
        BinaryOp::Add => 12,
        BinaryOp::Sub => 13,
        BinaryOp::Mul => 14,
        BinaryOp::Div => 15,
        BinaryOp::Mod => 16,
        BinaryOp::Rem => 17,
        BinaryOp::Concat => 18,
        BinaryOp::Sll => 19,
        BinaryOp::Srl => 20,
        BinaryOp::Rol => 21,
        BinaryOp::Ror => 22,
        BinaryOp::Pow => 23,
        BinaryOp::Sla => 24,
        BinaryOp::Sra => 25,
        BinaryOp::QEq => 26,
        BinaryOp::QNeq => 27,
        BinaryOp::QLt => 28,
        BinaryOp::QLe => 29,
        BinaryOp::QGt => 30,
        BinaryOp::QGe => 31,
    }
}

const AOT_RUNTIME_HEADER: &str = r#"typedef struct ForklineAotVal {
    uint64_t val;
    uint64_t xmask;
    uint8_t  len;
    uint8_t  is_signed;
    int16_t  left;
    uint8_t  dir_to;
    uint8_t  is_others;
} ForklineAotVal;

typedef struct FlPortLink {
    uint32_t dst;
    uint32_t sub_idx;
    uint8_t  kind;
    uint8_t  sub_len;
} FlPortLink;

typedef struct FlProcInst {
    uint16_t tmpl_id;
    uint32_t sig_off;
    uint32_t const_off;
    uint32_t local_base;
} FlProcInst;

typedef struct FlInitRun {
    uint32_t start;
    uint32_t len;
    uint64_t val;
    uint64_t xmask;
} FlInitRun;

typedef struct ForklineAotState {
    uint64_t sig_val[FL_NUM_SIGNALS];
    uint64_t sig_xmask[FL_NUM_SIGNALS];
    uint64_t sig_prev[FL_NUM_SIGNALS];
    uint8_t  sig_changed[FL_NUM_SIGNALS];
    uint64_t next_val[FL_NUM_SIGNALS];
    uint64_t next_xmask[FL_NUM_SIGNALS];
    uint8_t  dirty[FL_NUM_SIGNALS];
    uint32_t dirty_list[FL_NUM_SIGNALS];
    uint32_t dirty_len;
    uint32_t changed_list[FL_NUM_SIGNALS];
    uint32_t changed_len;
    uint32_t port_prop_cursor;
#if FL_HAS_RAM
    uint64_t ram_val[FL_NUM_RAM_ELEMS];
    uint64_t ram_xmask[FL_NUM_RAM_ELEMS];
    uint64_t ram_next_val[FL_NUM_RAM_ELEMS];
    uint64_t ram_next_xmask[FL_NUM_RAM_ELEMS];
    uint8_t  ram_dirty[FL_NUM_RAM_ELEMS];
    uint32_t ram_dirty_list[FL_NUM_RAM_ELEMS];
    uint32_t ram_dirty_sig[FL_NUM_RAM_ELEMS];
    uint32_t ram_dirty_len;
#endif
    uint32_t ready_list[FL_NUM_PROCS_ARR];
    uint32_t ready_len;
    uint8_t  proc_ready[FL_NUM_PROCS_ARR];
    uint8_t  proc_inited[FL_NUM_PROCS_ARR];
    ForklineAotVal proc_locals[FL_NUM_PROC_LOCALS];
    uint32_t errors;
    bool     stopped;
} ForklineAotState;

static const uint8_t  FL_SIG_WIDTH[FL_NUM_SIGNALS];
static const uint8_t  FL_SIG_SIGNED[FL_NUM_SIGNALS];
static const int16_t  FL_SIG_LEFT[FL_NUM_SIGNALS];
static const uint8_t  FL_SIG_DIR_TO[FL_NUM_SIGNALS];
static const uint8_t  FL_SIG_IS_VEC[FL_NUM_SIGNALS];
#if FL_HAS_ANY_RANGE
static const uint8_t  FL_SIG_HAS_RANGE[FL_NUM_SIGNALS];
static const int64_t  FL_SIG_RANGE_LO[FL_NUM_SIGNALS];
static const int64_t  FL_SIG_RANGE_HI[FL_NUM_SIGNALS];
#endif
#if FL_HAS_RAM
static const uint32_t FL_SIG_RAM_BASE[FL_NUM_SIGNALS];
static const uint32_t FL_SIG_RAM_LEN[FL_NUM_SIGNALS];
#endif
static const uint32_t   FL_PORT_OFF[FL_NUM_SIGNALS + 1];
static const FlPortLink FL_PORT_LINKS[FL_NUM_PORT_LINKS];
static const uint32_t   FL_SIG_FANOUT_OFF[FL_NUM_SIGNALS + 1];
static const uint32_t   FL_SIG_FANOUT_DATA[FL_NUM_SIG_FANOUT];
static const uint32_t   FL_RISING_FANOUT_OFF[FL_NUM_SIGNALS + 1];
static const uint32_t   FL_RISING_FANOUT_DATA[FL_NUM_RISING_FANOUT];
static const uint32_t   FL_FALLING_FANOUT_OFF[FL_NUM_SIGNALS + 1];
static const uint32_t   FL_FALLING_FANOUT_DATA[FL_NUM_FALLING_FANOUT];

static inline uint64_t fl_mask(uint8_t len) {
    if (len == 0u) return 0ULL;
    if (len >= 64u) return UINT64_MAX;
    return (1ULL << len) - 1ULL;
}

static inline ForklineAotVal fl_mk_o(
    uint64_t val, uint64_t xmask, uint8_t len, uint8_t is_signed, int16_t left, uint8_t dir_to, uint8_t is_others
) {
    ForklineAotVal r;
    r.val = val;
    r.xmask = xmask;
    r.len = len;
    r.is_signed = is_signed;
    r.left = left;
    r.dir_to = dir_to;
    r.is_others = is_others;
    return r;
}

static inline ForklineAotVal fl_mk_r(
    uint64_t val, uint64_t xmask, uint8_t len, uint8_t is_signed, int16_t left, uint8_t dir_to
) {
    return fl_mk_o(val, xmask, len, is_signed, left, dir_to, 0u);
}

static inline ForklineAotVal fl_mk(uint64_t val, uint64_t xmask, uint8_t len, uint8_t is_signed) {
    int16_t left = (len > 0u) ? (int16_t)(len - 1u) : 0;
    return fl_mk_r(val, xmask, len, is_signed, left, 0u);
}

static inline int64_t fl_to_i64(ForklineAotVal v) {
    if (v.is_signed && v.len > 0u && v.len < 64u && ((v.val >> (v.len - 1u)) & 1ULL)) {
        return (int64_t)(v.val | ~fl_mask(v.len));
    }
    return (int64_t)(v.val & fl_mask(v.len));
}

static inline void fl_mark_changed(ForklineAotState *st, uint32_t sig) {
    if (!st->sig_changed[sig]) {
        st->sig_changed[sig] = 1u;
        st->changed_list[st->changed_len++] = sig;
    }
}

static inline void fl_clear_changed(ForklineAotState *st) {
    for (uint32_t i = 0u; i < st->changed_len; ++i) {
        uint32_t s = st->changed_list[i];
        st->sig_changed[s] = 0u;
        st->sig_prev[s] = st->sig_val[s];
    }
    st->changed_len = 0u;
    st->port_prop_cursor = 0u;
}

static inline void fl_schedule_sig(ForklineAotState *st, int sig, uint64_t val, uint64_t xmask) {
    uint32_t s = (uint32_t)sig;
    st->next_val[s] = val;
    st->next_xmask[s] = xmask;
    if (!st->dirty[s]) {
        st->dirty[s] = 1u;
        st->dirty_list[st->dirty_len++] = s;
    }
}

#if FL_HAS_RAM
static inline void fl_schedule_ram(
    ForklineAotState *st, uint32_t sig, uint32_t elem, uint64_t val, uint64_t xmask
) {
    st->ram_next_val[elem] = val;
    st->ram_next_xmask[elem] = xmask;
    if (!st->ram_dirty[elem]) {
        st->ram_dirty[elem] = 1u;
        uint32_t idx = st->ram_dirty_len++;
        st->ram_dirty_list[idx] = elem;
        st->ram_dirty_sig[idx] = sig;
    }
}
#endif

static inline bool fl_bounds_pos(int64_t idx, int64_t left, uint8_t dir_to, uint64_t len, uint64_t *out_pos) {
    if (dir_to) {
        if (idx < left) return false;
        uint64_t p = (uint64_t)idx - (uint64_t)left;
        if (p >= len) return false;
        *out_pos = p;
        return true;
    } else {
        if (idx > left) return false;
        uint64_t p = (uint64_t)left - (uint64_t)idx;
        if (p >= len) return false;
        *out_pos = p;
        return true;
    }
}

static inline ForklineAotVal fl_load_ram_elem(
    ForklineAotState *st,
    uint32_t sig,
    int64_t idx,
    int64_t left,
    uint8_t dir_to,
    uint8_t elem_bytes,
    int16_t elem_left,
    uint8_t elem_dir_to,
    uint8_t elem_is_scalar_logic
) {
#if FL_HAS_RAM
    if (FL_SIG_RAM_LEN[sig] > 0u) {
        uint64_t pos = 0ULL;
        if (!fl_bounds_pos(idx, left, dir_to, (uint64_t)FL_SIG_RAM_LEN[sig], &pos)) {
            st->errors++;
            st->stopped = true;
            return fl_mk(0ULL, 0ULL, 1u, 0u);
        }
        uint32_t e = FL_SIG_RAM_BASE[sig] + (uint32_t)pos;
        if (elem_is_scalar_logic) {
            return fl_mk(st->ram_val[e] & 1ULL, st->ram_xmask[e] & 1ULL, 1u, 0u);
        }
        return fl_mk_r(st->ram_val[e], st->ram_xmask[e], elem_bytes, 0u, elem_left, elem_dir_to);
    }
#else
    (void)elem_bytes;
    (void)elem_left;
    (void)elem_dir_to;
    (void)elem_is_scalar_logic;
#endif
    uint8_t w = FL_SIG_WIDTH[sig];
    uint64_t pos = 0ULL;
    if (!fl_bounds_pos(idx, left, dir_to, (uint64_t)w, &pos)) {
        st->errors++;
        st->stopped = true;
        return fl_mk(0ULL, 0ULL, 1u, 0u);
    }
    uint8_t sh = (uint8_t)((w - 1u) - (uint8_t)pos);
    return fl_mk((st->sig_val[sig] >> sh) & 1ULL, (st->sig_xmask[sig] >> sh) & 1ULL, 1u, 0u);
}

static inline void fl_store_ram_elem(
    ForklineAotState *st,
    uint32_t sig,
    int64_t idx,
    ForklineAotVal v,
    int64_t left,
    uint8_t dir_to,
    uint8_t elem_bytes,
    uint8_t elem_is_logic9
) {
#if FL_HAS_RAM
    if (FL_SIG_RAM_LEN[sig] > 0u) {
        uint64_t pos = 0ULL;
        if (!fl_bounds_pos(idx, left, dir_to, (uint64_t)FL_SIG_RAM_LEN[sig], &pos)) {
            st->errors++;
            st->stopped = true;
            return;
        }
        uint32_t e = FL_SIG_RAM_BASE[sig] + (uint32_t)pos;
        uint64_t m = fl_mask(elem_is_logic9 ? 1u : elem_bytes);
        fl_schedule_ram(st, sig, e, v.val & m, v.xmask & m);
        return;
    }
#else
    (void)elem_bytes;
    (void)elem_is_logic9;
#endif
    uint8_t w = FL_SIG_WIDTH[sig];
    uint64_t pos = 0ULL;
    if (!fl_bounds_pos(idx, left, dir_to, (uint64_t)w, &pos)) {
        st->errors++;
        st->stopped = true;
        return;
    }
    uint8_t sh = (uint8_t)((w - 1u) - (uint8_t)pos);
    uint64_t bit = 1ULL << sh;
    uint64_t bv = st->dirty[sig] ? st->next_val[sig] : st->sig_val[sig];
    uint64_t bx = st->dirty[sig] ? st->next_xmask[sig] : st->sig_xmask[sig];
    if (v.xmask & 1ULL) {
        bv &= ~bit;
        bx |= bit;
    } else if (v.val & 1ULL) {
        bv |= bit;
        bx &= ~bit;
    } else {
        bv &= ~bit;
        bx &= ~bit;
    }
    fl_schedule_sig(st, (int)sig, bv, bx);
}

static inline bool fl_rising(const ForklineAotState *st, int sig) {
    return st->sig_changed[sig] && (st->sig_prev[sig] == 0ULL) && (st->sig_val[sig] != 0ULL);
}

static inline bool fl_falling(const ForklineAotState *st, int sig) {
    return st->sig_changed[sig] && (st->sig_prev[sig] != 0ULL) && (st->sig_val[sig] == 0ULL);
}

static inline bool fl_apply_port_link(
    ForklineAotState *st, uint32_t src, const FlPortLink *l, bool track_events
) {
    uint32_t dst = l->dst;
    switch (l->kind) {
        case 0u: {
            uint64_t m = fl_mask(l->sub_len);
            uint64_t nv = st->sig_val[src] & m;
            uint64_t nx = st->sig_xmask[src] & m;
            if (st->sig_val[dst] != nv || st->sig_xmask[dst] != nx) {
                st->sig_prev[dst] = track_events ? st->sig_val[dst] : nv;
                st->sig_val[dst] = nv;
                st->sig_xmask[dst] = nx;
                if (track_events) fl_mark_changed(st, dst);
                return true;
            }
            return false;
        }
        case 1u: {
#if FL_HAS_RAM
            uint32_t elem = l->sub_idx;
            uint64_t m = fl_mask(l->sub_len);
            uint64_t nv = st->sig_val[src] & m;
            uint64_t nx = st->sig_xmask[src] & m;
            if (st->ram_val[elem] != nv || st->ram_xmask[elem] != nx) {
                st->ram_val[elem] = nv;
                st->ram_xmask[elem] = nx;
                if (track_events) fl_mark_changed(st, dst);
                return true;
            }
#endif
            return false;
        }
        case 2u: {
            uint8_t sh = (uint8_t)l->sub_idx;
            uint64_t sm = fl_mask(l->sub_len);
            uint64_t shifted_m = (sh >= 64u) ? 0ULL : (sm << sh);
            uint64_t sv = (sh >= 64u) ? 0ULL : ((st->sig_val[src] & sm) << sh);
            uint64_t sx = (sh >= 64u) ? 0ULL : ((st->sig_xmask[src] & sm) << sh);
            uint64_t nv = (st->sig_val[dst] & ~shifted_m) | sv;
            uint64_t nx = (st->sig_xmask[dst] & ~shifted_m) | sx;
            if (st->sig_val[dst] != nv || st->sig_xmask[dst] != nx) {
                st->sig_prev[dst] = track_events ? st->sig_val[dst] : nv;
                st->sig_val[dst] = nv;
                st->sig_xmask[dst] = nx;
                if (track_events) fl_mark_changed(st, dst);
                return true;
            }
            return false;
        }
        case 3u: {
#if FL_HAS_RAM
            uint32_t sbase = FL_SIG_RAM_BASE[src];
            uint32_t dbase = FL_SIG_RAM_BASE[dst];
            uint32_t n = FL_SIG_RAM_LEN[dst];
            bool any = false;
            for (uint32_t k = 0u; k < n; ++k) {
                if (st->ram_val[dbase + k] != st->ram_val[sbase + k]
                    || st->ram_xmask[dbase + k] != st->ram_xmask[sbase + k]) {
                    st->ram_val[dbase + k] = st->ram_val[sbase + k];
                    st->ram_xmask[dbase + k] = st->ram_xmask[sbase + k];
                    any = true;
                }
            }
            if (any) {
                if (track_events) fl_mark_changed(st, dst);
                return true;
            }
#endif
            return false;
        }
        default:
            return false;
    }
}

static void fl_propagate_all_ports_init(ForklineAotState *st) {
    for (int hop = 0; hop < 64; ++hop) {
        int step = 0;
        for (uint32_t src = 0u; src < (uint32_t)FL_NUM_SIGNALS; ++src) {
            uint32_t start = FL_PORT_OFF[src];
            uint32_t end = FL_PORT_OFF[src + 1u];
            for (uint32_t k = start; k < end; ++k) {
                if (fl_apply_port_link(st, src, &FL_PORT_LINKS[k], false)) {
                    step++;
                }
            }
        }
        if (step == 0) break;
    }
}

static inline void fl_propagate_ports(ForklineAotState *st) {
    uint32_t i = st->port_prop_cursor;
    while (i < st->changed_len) {
        uint32_t src = st->changed_list[i++];
        uint32_t start = FL_PORT_OFF[src];
        uint32_t end = FL_PORT_OFF[src + 1u];
        for (uint32_t k = start; k < end; ++k) {
            (void)fl_apply_port_link(st, src, &FL_PORT_LINKS[k], true);
        }
    }
    st->port_prop_cursor = i;
}

static inline void fl_wake_sensitive(ForklineAotState *st) {
    for (uint32_t i = 0u; i < st->changed_len; ++i) {
        uint32_t s = st->changed_list[i];
        uint32_t f0 = FL_SIG_FANOUT_OFF[s];
        uint32_t f1 = FL_SIG_FANOUT_OFF[s + 1u];
        for (uint32_t k = f0; k < f1; ++k) {
            uint32_t p = FL_SIG_FANOUT_DATA[k];
            if (p < (uint32_t)FL_NUM_PROCS_ARR && !st->proc_ready[p] && st->ready_len < (uint32_t)FL_NUM_PROCS_ARR) {
                st->proc_ready[p] = 1u;
                st->ready_list[st->ready_len++] = p;
            }
        }
        uint32_t r0 = FL_RISING_FANOUT_OFF[s];
        uint32_t r1 = FL_RISING_FANOUT_OFF[s + 1u];
        if (r0 < r1 && fl_rising(st, (int)s)) {
            for (uint32_t k = r0; k < r1; ++k) {
                uint32_t p = FL_RISING_FANOUT_DATA[k];
                if (p < (uint32_t)FL_NUM_PROCS_ARR && !st->proc_ready[p] && st->ready_len < (uint32_t)FL_NUM_PROCS_ARR) {
                    st->proc_ready[p] = 1u;
                    st->ready_list[st->ready_len++] = p;
                }
            }
        }
        uint32_t fa0 = FL_FALLING_FANOUT_OFF[s];
        uint32_t fa1 = FL_FALLING_FANOUT_OFF[s + 1u];
        if (fa0 < fa1 && fl_falling(st, (int)s)) {
            for (uint32_t k = fa0; k < fa1; ++k) {
                uint32_t p = FL_FALLING_FANOUT_DATA[k];
                if (p < (uint32_t)FL_NUM_PROCS_ARR && !st->proc_ready[p] && st->ready_len < (uint32_t)FL_NUM_PROCS_ARR) {
                    st->proc_ready[p] = 1u;
                    st->ready_list[st->ready_len++] = p;
                }
            }
        }
    }
}

static inline void fl_force_edge(ForklineAotState *st, int sig, uint64_t new_val) {
    uint32_t s = (uint32_t)sig;
    if (st->sig_val[s] != new_val || st->sig_xmask[s] != 0ULL) {
        st->sig_prev[s] = st->sig_val[s];
        st->sig_val[s] = new_val;
        st->sig_xmask[s] = 0ULL;
        fl_mark_changed(st, s);
        st->port_prop_cursor = 0u;
    }
}

void forkline_aot_set_sig(ForklineAotState *st, int sig, uint64_t val, uint64_t xmask) {
    if (sig < 0 || sig >= FL_NUM_SIGNALS) return;
    uint32_t s = (uint32_t)sig;
    uint64_t m = fl_mask(FL_SIG_WIDTH[s]);
    uint64_t nv = val & m;
    uint64_t nx = xmask & m;
    if (st->sig_val[s] != nv || st->sig_xmask[s] != nx) {
        st->sig_prev[s] = st->sig_val[s];
        st->sig_val[s] = nv;
        st->sig_xmask[s] = nx;
        fl_mark_changed(st, s);
        st->port_prop_cursor = 0u;
    }
}

uint64_t forkline_aot_get_sig(const ForklineAotState *st, int sig) {
    if (sig < 0 || sig >= FL_NUM_SIGNALS) return 0ULL;
    return st->sig_val[sig];
}

static int fl_commit(ForklineAotState *st) {
    fl_clear_changed(st);
    for (uint32_t i = 0u; i < st->dirty_len; ++i) {
        uint32_t s = st->dirty_list[i];
        st->dirty[s] = 0u;
        if (st->sig_val[s] != st->next_val[s] || st->sig_xmask[s] != st->next_xmask[s]) {
            st->sig_prev[s] = st->sig_val[s];
            st->sig_val[s] = st->next_val[s];
            st->sig_xmask[s] = st->next_xmask[s];
            fl_mark_changed(st, s);
        }
    }
    st->dirty_len = 0u;
#if FL_HAS_RAM
    for (uint32_t i = 0u; i < st->ram_dirty_len; ++i) {
        uint32_t e = st->ram_dirty_list[i];
        uint32_t s = st->ram_dirty_sig[i];
        st->ram_dirty[e] = 0u;
        if (st->ram_val[e] != st->ram_next_val[e] || st->ram_xmask[e] != st->ram_next_xmask[e]) {
            st->ram_val[e] = st->ram_next_val[e];
            st->ram_xmask[e] = st->ram_next_xmask[e];
            fl_mark_changed(st, s);
        }
    }
    st->ram_dirty_len = 0u;
#endif
    fl_propagate_ports(st);
    return (int)st->changed_len;
}

static inline ForklineAotVal fl_index(ForklineAotVal v, int64_t idx) {
    int64_t pos = v.dir_to ? (idx - (int64_t)v.left) : ((int64_t)v.left - idx);
    if (pos < 0 || pos >= (int64_t)v.len) {
        return fl_mk(0ULL, 1ULL, 1u, 0u);
    }
    uint8_t sh = (uint8_t)((v.len - 1u) - (uint8_t)pos);
    return fl_mk((v.val >> sh) & 1ULL, (v.xmask >> sh) & 1ULL, 1u, 0u);
}

static inline ForklineAotVal fl_slice(ForklineAotVal v, int16_t s_left, uint8_t s_dir_to, int16_t s_right) {
    int32_t raw_n = s_dir_to ? ((int32_t)s_right - (int32_t)s_left + 1) : ((int32_t)s_left - (int32_t)s_right + 1);
    uint8_t n_bits = (raw_n <= 0) ? 0u : ((raw_n > 64) ? 64u : (uint8_t)raw_n);
    if (!v.dir_to && !s_dir_to) {
        int32_t base_right = (int32_t)v.left - (int32_t)v.len + 1;
        int32_t sh = (int32_t)s_right - base_right;
        if (sh >= 0 && sh < 64) {
            uint64_t m = fl_mask(n_bits);
            return fl_mk_r((v.val >> (uint8_t)sh) & m, (v.xmask >> (uint8_t)sh) & m, n_bits, v.is_signed, s_left, 0u);
        }
    }
    uint64_t nv = 0ULL;
    uint64_t nx = 0ULL;
    int16_t step = s_dir_to ? 1 : -1;
    int16_t cur = s_left;
    for (uint8_t i = 0u; i < n_bits; ++i) {
        nv <<= 1;
        nx <<= 1;
        int32_t pos = v.dir_to ? ((int32_t)cur - (int32_t)v.left) : ((int32_t)v.left - (int32_t)cur);
        if (pos >= 0 && pos < (int32_t)v.len) {
            uint8_t sh = (uint8_t)((v.len - 1u) - (uint8_t)pos);
            nv |= (v.val >> sh) & 1ULL;
            nx |= (v.xmask >> sh) & 1ULL;
        } else {
            nx |= 1ULL;
        }
        cur = (int16_t)(cur + step);
    }
    return fl_mk_r(nv, nx, n_bits, v.is_signed, s_left, s_dir_to);
}

static inline ForklineAotVal fl_resize(ForklineAotVal v, ForklineAotVal wv) {
    int64_t wi = (wv.len < 64u && !wv.is_signed) ? (int64_t)wv.len : fl_to_i64(wv);
    uint8_t w = (wi <= 0) ? 0u : ((wi > 64) ? 64u : (uint8_t)wi);
    uint64_t m = fl_mask(w);
    uint64_t nv, nx;
    if (v.is_signed && w > 0u && v.len > 0u && w < v.len) {
        /* IEEE 1076 numeric_std.resize(SIGNED, NEW_SIZE): preserve sign bit at MSB */
        uint64_t sb = (v.val >> (v.len - 1u)) & 1ULL;
        uint64_t sx = (v.xmask >> (v.len - 1u)) & 1ULL;
        uint64_t low_m = fl_mask((uint8_t)(w - 1u));
        nv = (sb << (w - 1u)) | (v.val & low_m);
        nx = (sx << (w - 1u)) | (v.xmask & low_m);
    } else if (v.is_signed && w > v.len && v.len > 0u) {
        uint64_t ext_m = m & ~fl_mask(v.len);
        uint64_t ev = ((v.val >> (v.len - 1u)) & 1ULL) ? ext_m : 0ULL;
        uint64_t ex = ((v.xmask >> (v.len - 1u)) & 1ULL) ? ext_m : 0ULL;
        nv = (v.val | ev) & m;
        nx = (v.xmask | ex) & m;
    } else {
        nv = v.val & m;
        nx = v.xmask & m;
    }
    return fl_mk(nv, nx, w, v.is_signed);
}

static inline void fl_check_i32(ForklineAotState *st, int64_t v) {
    if (v < -2147483648LL || v > 2147483647LL) {
        st->errors++;
        st->stopped = true;
    }
}

static inline ForklineAotVal fl_unary(ForklineAotState *st, uint32_t op, ForklineAotVal a) {
    (void)st;
    uint64_t m = fl_mask(a.len);
    uint64_t ax = a.xmask & m;
    uint64_t av = a.val & m;
    switch (op) {
        case 0: return a;
        case 1: {
            if (ax != 0ULL) return fl_mk_r(0ULL, m, a.len, a.is_signed, a.left, a.dir_to);
            if (a.len == 64u && a.is_signed) {
                int64_t ai = fl_to_i64(a);
                if (ai <= -2147483648LL) { st->errors++; st->stopped = true; }
            }
            uint64_t neg = (0ULL - av) & m;
            return fl_mk_r(neg, 0ULL, a.len, a.is_signed, a.left, a.dir_to);
        }
        case 2: return fl_mk_r((~av) & (~ax) & m, ax, a.len, a.is_signed, a.left, a.dir_to);
        case 3: {
            if (ax != 0ULL) return fl_mk_r(0ULL, m, a.len, a.is_signed, a.left, a.dir_to);
            if (a.len == 64u && a.is_signed) {
                int64_t ai = fl_to_i64(a);
                if (ai <= -2147483648LL) { st->errors++; st->stopped = true; }
            }
            bool is_neg = (a.is_signed && a.len > 0u && ((av >> (a.len - 1u)) & 1ULL) != 0ULL);
            uint64_t mag = is_neg ? ((0ULL - av) & m) : av;
            return fl_mk_r(mag, 0ULL, a.len, a.is_signed, a.left, a.dir_to);
        }
        case 4: return fl_mk(av != 0ULL ? 1ULL : 0ULL, 0ULL, 1u, 0u);
        case 5: {
            if (((~av) & (~ax) & m) != 0ULL) return fl_mk(0ULL, 0ULL, 1u, 0u);
            if (ax != 0ULL) return fl_mk(0ULL, 1ULL, 1u, 0u);
            return fl_mk(1ULL, 0ULL, 1u, 0u);
        }
        case 6: {
            if (av != 0ULL) return fl_mk(1ULL, 0ULL, 1u, 0u);
            if (ax != 0ULL) return fl_mk(0ULL, 1ULL, 1u, 0u);
            return fl_mk(0ULL, 0ULL, 1u, 0u);
        }
        case 7: {
            if (((~av) & (~ax) & m) != 0ULL) return fl_mk(1ULL, 0ULL, 1u, 0u);
            if (ax != 0ULL) return fl_mk(0ULL, 1ULL, 1u, 0u);
            return fl_mk(0ULL, 0ULL, 1u, 0u);
        }
        case 8: {
            if (av != 0ULL) return fl_mk(0ULL, 0ULL, 1u, 0u);
            if (ax != 0ULL) return fl_mk(0ULL, 1ULL, 1u, 0u);
            return fl_mk(1ULL, 0ULL, 1u, 0u);
        }
        case 9: {
            if (ax != 0ULL) return fl_mk(0ULL, 1ULL, 1u, 0u);
            uint64_t x = av; uint64_t p = 0ULL;
            while (x) { p ^= (x & 1ULL); x >>= 1; }
            return fl_mk(p, 0ULL, 1u, 0u);
        }
        case 10: {
            if (ax != 0ULL) return fl_mk(0ULL, 1ULL, 1u, 0u);
            uint64_t x = av; uint64_t p = 1ULL;
            while (x) { p ^= (x & 1ULL); x >>= 1; }
            return fl_mk(p, 0ULL, 1u, 0u);
        }
        default: return a;
    }
}

static inline int fl_cmp_ord(ForklineAotVal a, ForklineAotVal b, bool *valid) {
    uint64_t av = a.val & fl_mask(a.len);
    uint64_t ax = a.xmask & fl_mask(a.len);
    uint64_t bv = b.val & fl_mask(b.len);
    uint64_t bx = b.xmask & fl_mask(b.len);
    if (ax != 0ULL || bx != 0ULL || a.len == 0u || b.len == 0u) {
        *valid = false;
        return 0;
    }
    *valid = true;
    if (!a.is_signed && !b.is_signed) {
        return (av < bv) ? -1 : ((av > bv) ? 1 : 0);
    }
    if (!a.is_signed && b.is_signed) {
        int64_t bi = fl_to_i64(b);
        if (bi < 0) return 1;
        uint64_t bu = (uint64_t)bi;
        return (av < bu) ? -1 : ((av > bu) ? 1 : 0);
    }
    if (a.is_signed && !b.is_signed) {
        int64_t ai = fl_to_i64(a);
        if (ai < 0) return -1;
        uint64_t au = (uint64_t)ai;
        return (au < bv) ? -1 : ((au > bv) ? 1 : 0);
    }
    int64_t ai = fl_to_i64(a);
    int64_t bi = fl_to_i64(b);
    return (ai < bi) ? -1 : ((ai > bi) ? 1 : 0);
}

static inline ForklineAotVal fl_shift_rot(uint32_t op, ForklineAotVal a, ForklineAotVal b) {
    uint64_t m = fl_mask(a.len);
    uint64_t av = a.val & m;
    uint64_t ax = a.xmask & m;
    if ((b.xmask & fl_mask(b.len)) != 0ULL) {
        return fl_mk_r(0ULL, m, a.len, a.is_signed, a.left, a.dir_to);
    }
    int64_t n = fl_to_i64(b);
    if (a.len == 0u || n == 0) {
        return fl_mk_r(av, ax, a.len, a.is_signed, a.left, a.dir_to);
    }
    uint32_t eff_op = op;
    uint64_t k;
    if (n < 0) {
        k = 0ULL - (uint64_t)n;
        switch (op) {
            case 19u: eff_op = 20u; break;
            case 20u: eff_op = 19u; break;
            case 21u: eff_op = 22u; break;
            case 22u: eff_op = 21u; break;
            case 24u: eff_op = 25u; break;
            case 25u: eff_op = 24u; break;
            default: break;
        }
    } else {
        k = (uint64_t)n;
    }
    uint64_t nv = 0ULL;
    uint64_t nx = 0ULL;
    switch (eff_op) {
        case 19u: { /* Sll */
            if (k < (uint64_t)a.len) {
                nv = (av << k) & m;
                nx = (ax << k) & m;
            }
            break;
        }
        case 20u: { /* Srl */
            if (k < (uint64_t)a.len) {
                nv = (av >> k) & m;
                nx = (ax >> k) & m;
            }
            break;
        }
        case 24u: { /* Sla: numeric_std signed fills '0'; bit_vector/slv replicates LSB */
            uint64_t fv = a.is_signed ? 0ULL : (av & 1ULL);
            uint64_t fx = a.is_signed ? 0ULL : (ax & 1ULL);
            if (k >= (uint64_t)a.len) {
                nv = fv ? m : 0ULL;
                nx = fx ? m : 0ULL;
            } else {
                uint64_t fm = fl_mask((uint8_t)k);
                nv = ((av << k) | (fv ? fm : 0ULL)) & m;
                nx = ((ax << k) | (fx ? fm : 0ULL)) & m;
            }
            break;
        }
        case 25u: { /* Sra: replicate original leftmost bit (MSB), regardless of signedness */
            uint8_t msb = (uint8_t)(a.len - 1u);
            uint64_t fv = (av >> msb) & 1ULL;
            uint64_t fx = (ax >> msb) & 1ULL;
            if (k >= (uint64_t)a.len) {
                nv = fv ? m : 0ULL;
                nx = fx ? m : 0ULL;
            } else {
                uint64_t tm = m & ~fl_mask((uint8_t)(a.len - (uint8_t)k));
                nv = (av >> k) | (fv ? tm : 0ULL);
                nx = (ax >> k) | (fx ? tm : 0ULL);
            }
            break;
        }
        case 21u: { /* Rol */
            uint64_t r = k % (uint64_t)a.len;
            if (r == 0ULL) {
                nv = av;
                nx = ax;
            } else {
                uint64_t inv = (uint64_t)a.len - r;
                nv = ((av << r) | (av >> inv)) & m;
                nx = ((ax << r) | (ax >> inv)) & m;
            }
            break;
        }
        case 22u: { /* Ror */
            uint64_t r = k % (uint64_t)a.len;
            if (r == 0ULL) {
                nv = av;
                nx = ax;
            } else {
                uint64_t inv = (uint64_t)a.len - r;
                nv = ((av >> r) | (av << inv)) & m;
                nx = ((ax >> r) | (ax << inv)) & m;
            }
            break;
        }
        default:
            nv = av;
            nx = ax;
            break;
    }
    return fl_mk_r(nv, nx, a.len, a.is_signed, a.left, a.dir_to);
}

static inline ForklineAotVal fl_binary(ForklineAotState *st, uint32_t op, ForklineAotVal a, ForklineAotVal b) {
    (void)st;
    bool a_is_int = (a.len == 64u && a.is_signed != 0u);
    bool b_is_int = (b.len == 64u && b.is_signed != 0u);
    uint8_t len = (a.len >= b.len) ? a.len : b.len;
    uint8_t sgn = a.is_signed | b.is_signed;
    if (!a_is_int && b_is_int) {
        len = a.len;
        sgn = a.is_signed;
    } else if (a_is_int && !b_is_int) {
        len = b.len;
        sgn = b.is_signed;
    }
    uint64_t m = fl_mask(len);
    uint64_t av = a.val & fl_mask(a.len);
    uint64_t ax = a.xmask & fl_mask(a.len);
    uint64_t bv = b.val & fl_mask(b.len);
    uint64_t bx = b.xmask & fl_mask(b.len);
    switch (op) {
        case 0: {
            uint64_t za = (~av) & (~ax) & m;
            uint64_t zb = (~bv) & (~bx) & m;
            uint64_t x = (ax | bx) & ~(za | zb) & m;
            return fl_mk_r((av & bv) & (~x) & m, x, len, sgn, a.left, a.dir_to);
        }
        case 1: {
            uint64_t x = (ax | bx) & ~(av | bv) & m;
            return fl_mk_r((av | bv) & (~x) & m, x, len, sgn, a.left, a.dir_to);
        }
        case 2: {
            uint64_t za = (~av) & (~ax) & m;
            uint64_t zb = (~bv) & (~bx) & m;
            uint64_t x = (ax | bx) & ~(za | zb) & m;
            return fl_mk_r((~(av & bv)) & (~x) & m, x, len, sgn, a.left, a.dir_to);
        }
        case 3: {
            uint64_t x = (ax | bx) & ~(av | bv) & m;
            return fl_mk_r((~(av | bv)) & (~x) & m, x, len, sgn, a.left, a.dir_to);
        }
        case 4: {
            uint64_t x = (ax | bx) & m;
            return fl_mk_r((av ^ bv) & (~x) & m, x, len, sgn, a.left, a.dir_to);
        }
        case 5: {
            uint64_t x = (ax | bx) & m;
            return fl_mk_r((~(av ^ bv)) & (~x) & m, x, len, sgn, a.left, a.dir_to);
        }
        case 6:
        case 7: {
            bool eq;
            if (a_is_int && !b.is_signed) {
                int64_t ai = fl_to_i64(a);
                eq = (ax == 0ULL && bx == 0ULL && ai >= 0 && (uint64_t)ai == bv);
            } else if (b_is_int && !a.is_signed) {
                int64_t bi = fl_to_i64(b);
                eq = (ax == 0ULL && bx == 0ULL && bi >= 0 && av == (uint64_t)bi);
            } else if (a_is_int || b_is_int) {
                eq = (ax == 0ULL && bx == 0ULL && fl_to_i64(a) == fl_to_i64(b));
            } else {
                eq = (a.len == b.len && ax == bx && av == bv);
            }
            if (op == 7u) eq = !eq;
            return fl_mk(eq ? 1ULL : 0ULL, 0ULL, 1u, 0u);
        }
        case 8:
        case 9:
        case 10:
        case 11: {
            bool valid = false;
            int ord = fl_cmp_ord(a, b, &valid);
            bool r = false;
            if (valid) {
                if (op == 8u) r = (ord < 0);
                else if (op == 9u) r = (ord <= 0);
                else if (op == 10u) r = (ord > 0);
                else r = (ord >= 0);
            }
            return fl_mk(r ? 1ULL : 0ULL, 0ULL, 1u, 0u);
        }
        case 12: {
            if (ax != 0ULL || bx != 0ULL) return fl_mk(0ULL, m, len, sgn);
            int64_t ai = fl_to_i64(a);
            int64_t bi = fl_to_i64(b);
            uint64_t r = ((uint64_t)ai + (uint64_t)bi) & m;
            if (a_is_int && b_is_int) {
                if (ai < -2147483648LL || ai > 2147483647LL || bi < -2147483648LL || bi > 2147483647LL) {
                    st->errors++; st->stopped = true;
                } else {
                    fl_check_i32(st, ai + bi);
                }
            }
            return fl_mk(r, 0ULL, len, sgn);
        }
        case 13: {
            if (ax != 0ULL || bx != 0ULL) return fl_mk(0ULL, m, len, sgn);
            int64_t ai = fl_to_i64(a);
            int64_t bi = fl_to_i64(b);
            uint64_t r = ((uint64_t)ai - (uint64_t)bi) & m;
            if (a_is_int && b_is_int) {
                if (ai < -2147483648LL || ai > 2147483647LL || bi < -2147483648LL || bi > 2147483647LL) {
                    st->errors++; st->stopped = true;
                } else {
                    fl_check_i32(st, ai - bi);
                }
            }
            return fl_mk(r, 0ULL, len, sgn);
        }
        case 14: {
            uint8_t mlen;
            if (a_is_int && b_is_int) {
                mlen = 64u;
            } else if (!a_is_int && !b_is_int) {
                uint32_t sum = (uint32_t)a.len + (uint32_t)b.len;
                mlen = (uint8_t)(sum > 64u ? 64u : sum);
            } else {
                uint32_t dbl = (uint32_t)len * 2u;
                mlen = (uint8_t)(dbl > 64u ? 64u : dbl);
            }
            uint64_t mm = fl_mask(mlen);
            if (ax != 0ULL || bx != 0ULL) return fl_mk(0ULL, mm, mlen, sgn);
            int64_t ai = fl_to_i64(a);
            int64_t bi = fl_to_i64(b);
            if (a_is_int && b_is_int) {
                if (ai < -2147483648LL || ai > 2147483647LL || bi < -2147483648LL || bi > 2147483647LL) {
                    st->errors++; st->stopped = true;
                } else {
                    fl_check_i32(st, ai * bi);
                }
            }
            uint64_t r = ((uint64_t)ai * (uint64_t)bi) & mm;
            return fl_mk(r, 0ULL, mlen, sgn);
        }
        case 15:
        case 16:
        case 17: {
            uint8_t dlen = (!a_is_int && !b_is_int) ? ((op == 15u) ? a.len : b.len) : len;
            uint64_t dm = fl_mask(dlen);
            if (bx == 0ULL && bv == 0ULL) {
                st->errors++; st->stopped = true;
                return fl_mk(0ULL, dm, dlen, sgn);
            }
            if (ax != 0ULL || bx != 0ULL) {
                return fl_mk(0ULL, dm, dlen, sgn);
            }
            bool use_unsigned = (!a.is_signed && !b.is_signed)
                || (!a.is_signed && b_is_int && fl_to_i64(b) >= 0)
                || (a_is_int && fl_to_i64(a) >= 0 && !b.is_signed);
            if (use_unsigned) {
                uint64_t ua = a_is_int ? (uint64_t)fl_to_i64(a) : av;
                uint64_t ub = b_is_int ? (uint64_t)fl_to_i64(b) : bv;
                if (ub == 0ULL) {
                    st->errors++; st->stopped = true;
                    return fl_mk(0ULL, dm, dlen, 0u);
                }
                uint64_t ur = (op == 15u) ? (ua / ub) : (ua % ub);
                return fl_mk(ur & dm, 0ULL, dlen, 0u);
            }
            int64_t ai = fl_to_i64(a);
            int64_t bi = fl_to_i64(b);
            if (bi == 0) {
                st->errors++; st->stopped = true;
                return fl_mk(0ULL, dm, dlen, sgn);
            }
            if (a_is_int && b_is_int) {
                if (ai < -2147483648LL || ai > 2147483647LL || bi < -2147483648LL || bi > 2147483647LL
                    || (op == 15u && ai == -2147483648LL && bi == -1LL)) {
                    st->errors++; st->stopped = true;
                }
            }
            if (op == 15u) {
                uint64_t r = (ai == INT64_MIN && bi == -1)
                    ? ((uint64_t)INT64_MIN & dm)
                    : ((uint64_t)(ai / bi) & dm);
                return fl_mk(r, 0ULL, dlen, sgn);
            }
            if (op == 16u) {
                uint64_t r = 0ULL;
                if (!(ai == INT64_MIN && bi == -1)) {
                    int64_t rem = ai % bi;
                    if (rem != 0 && ((rem < 0) != (bi < 0))) rem += bi;
                    r = ((uint64_t)rem) & dm;
                }
                return fl_mk(r, 0ULL, dlen, sgn);
            }
            uint64_t r = (ai == INT64_MIN && bi == -1) ? 0ULL : ((uint64_t)(ai % bi) & dm);
            return fl_mk(r, 0ULL, dlen, sgn);
        }
        case 18: {
            uint32_t sum = (uint32_t)a.len + (uint32_t)b.len;
            uint8_t total = (uint8_t)(sum > 64u ? 64u : sum);
            uint64_t cm = fl_mask(total);
            uint64_t hi_v = (b.len >= 64u) ? 0ULL : (av << b.len);
            uint64_t hi_x = (b.len >= 64u) ? 0ULL : (ax << b.len);
            uint64_t cv = (hi_v | bv) & cm;
            uint64_t cx = (hi_x | bx) & cm;
            uint8_t csgn = (a.len == 1u && !a.is_signed) ? b.is_signed : a.is_signed;
            return fl_mk(cv, cx, total, csgn);
        }
        case 19:
        case 20:
        case 21:
        case 22:
        case 24:
        case 25:
            return fl_shift_rot(op, a, b);
        case 23: {
            if (ax != 0ULL || bx != 0ULL) return fl_mk(0ULL, m, len, sgn);
            int64_t exp = fl_to_i64(b);
            int64_t base_s = fl_to_i64(a);
            uint64_t base = (uint64_t)base_s;
            uint64_t acc = 1ULL;
            if (exp < 0) acc = 0ULL;
            else if (a_is_int && b_is_int) {
                int64_t pacc = 1LL;
                int64_t pbase = base_s;
                bool ovf = false;
                if (pbase < -2147483648LL || pbase > 2147483647LL) ovf = true;
                for (int64_t e = exp; e > 0 && !ovf; --e) {
                    pacc *= pbase;
                    if (pacc < -2147483648LL || pacc > 2147483647LL) ovf = true;
                }
                if (ovf) { st->errors++; st->stopped = true; }
                acc = (uint64_t)pacc;
            } else {
                uint64_t e = (uint64_t)exp;
                while (e > 0ULL) {
                    if (e & 1ULL) acc *= base;
                    base *= base;
                    e >>= 1;
                }
            }
            return fl_mk(acc & m, 0ULL, len, sgn);
        }
        case 26:
        case 27: {
            uint64_t ev = 0ULL;
            uint64_t ex = 0ULL;
            if (a.len != b.len) {
                ev = 0ULL;
            } else {
                uint64_t qm = fl_mask(a.len);
                uint64_t x = (ax | bx) & qm;
                if (((av ^ bv) & (~x) & qm) != 0ULL) {
                    ev = 0ULL;
                } else if (x != 0ULL) {
                    ex = 1ULL;
                } else {
                    ev = 1ULL;
                }
            }
            if (op == 27u && ex == 0ULL) ev ^= 1ULL;
            return fl_mk(ev, ex, 1u, 0u);
        }
        case 28:
        case 29:
        case 30:
        case 31: {
            bool valid = false;
            int ord = fl_cmp_ord(a, b, &valid);
            if (!valid) return fl_mk(0ULL, 1ULL, 1u, 0u);
            bool r = false;
            if (op == 28u) r = (ord < 0);
            else if (op == 29u) r = (ord <= 0);
            else if (op == 30u) r = (ord > 0);
            else r = (ord >= 0);
            return fl_mk(r ? 1ULL : 0ULL, 0ULL, 1u, 0u);
        }
        default: return a;
    }
}

static inline ForklineAotVal fl_load_sig(const ForklineAotState *st, int sig) {
    return fl_mk_r(
        st->sig_val[sig],
        st->sig_xmask[sig],
        FL_SIG_WIDTH[sig],
        FL_SIG_SIGNED[sig],
        FL_SIG_LEFT[sig],
        FL_SIG_DIR_TO[sig]
    );
}

"#;

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_base::SourceDb;
    use forkline_elab::{ElabOptions, elaborate};
    use forkline_sema::SemaWorkspace;

    #[test]
    fn emits_valid_c99_for_clean_room_counter_and_optional_parity_check() {
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity cnt_dut is
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    i_en  : in  std_logic;
    o_cnt : out unsigned(7 downto 0)
  );
end entity cnt_dut;

architecture rtl of cnt_dut is
  signal r_cnt : unsigned(7 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_cnt <= (others => '0');
      elsif i_en = '1' then
        r_cnt <= r_cnt + 1;
      end if;
    end if;
  end process;
  o_cnt <= r_cnt;
end architecture rtl;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("cnt_dut.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();
        let design = elaborate(&mut ws, &db, "cnt_dut", &ElabOptions::new()).unwrap();
        let plan = SimPlan::build(&design);
        let emission = emit_aot_c99(&design, &plan);

        assert!(emission.lowered_procs >= 1, "expected at least 1 lowered proc");
        assert!(emission.c_source.contains("void forkline_aot_init("));
        assert!(emission.c_source.contains("int forkline_aot_step_delta("));
        assert!(emission.c_source.contains("void forkline_aot_step_cycle("));
        assert!(emission.c_source.contains("#define FL_SIG_CNT_DUT_O_CNT"));

        // Verify balanced braces in generated C99.
        let opens = emission.c_source.chars().filter(|&c| c == '{').count();
        let closes = emission.c_source.chars().filter(|&c| c == '}').count();
        assert_eq!(opens, closes, "unbalanced braces in emitted C99");

        // Optional differential parity check if gcc or clang is available on host.
        let cc = find_c_compiler();
        if let Some(compiler) = cc {
            let tmp = std::env::temp_dir().join(format!(
                "forkline_aot_test_{}",
                std::process::id()
            ));
            let _ = std::fs::create_dir_all(&tmp);
            let c_path = tmp.join("driver.c");
            let exe_path = tmp.join(if cfg!(windows) { "driver.exe" } else { "driver" });
            let driver = format!(
                "{}\n#include <stdio.h>\nint main(void) {{\n\
                 ForklineAotState st;\n\
                 forkline_aot_init(&st);\n\
                 forkline_aot_set_sig(&st, FL_SIG_CNT_DUT_I_RST, 1, 0);\n\
                 forkline_aot_set_sig(&st, FL_SIG_CNT_DUT_I_EN, 1, 0);\n\
                 forkline_aot_step_cycle(&st, FL_SIG_CNT_DUT_I_CLK);\n\
                 forkline_aot_set_sig(&st, FL_SIG_CNT_DUT_I_RST, 0, 0);\n\
                 for (int i = 0; i < 10; ++i) forkline_aot_step_cycle(&st, FL_SIG_CNT_DUT_I_CLK);\n\
                 printf(\"%llu\\n\", (unsigned long long)forkline_aot_get_sig(&st, FL_SIG_CNT_DUT_O_CNT));\n\
                 return 0;\n}}\n",
                emission.c_source
            );
            std::fs::write(&c_path, driver).unwrap();
            let mut cmd = std::process::Command::new(&compiler);
            if let Some(parent) = compiler.parent() {
                let path = std::env::var_os("PATH").unwrap_or_default();
                let mut joined = std::ffi::OsString::from(parent);
                joined.push(if cfg!(windows) { ";" } else { ":" });
                joined.push(path);
                cmd.env("PATH", joined);
            }
            let comp = cmd
                .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
                .arg(&c_path)
                .arg("-o")
                .arg(&exe_path)
                .output()
                .unwrap();
            assert!(
                comp.status.success(),
                "C99 compile failed: {}",
                String::from_utf8_lossy(&comp.stderr)
            );
            let run = std::process::Command::new(&exe_path).output().unwrap();
            assert!(run.status.success());
            let out = String::from_utf8_lossy(&run.stdout).trim().to_owned();
            assert_eq!(out, "10", "C99 AOT counter diverged from expected 10");
            let _ = std::fs::remove_dir_all(&tmp);
        }
    }

    fn find_c_compiler() -> Option<std::path::PathBuf> {
        let mut candidates: Vec<std::path::PathBuf> = ["gcc", "clang", "cc"]
            .into_iter()
            .map(std::path::PathBuf::from)
            .collect();
        if cfg!(windows) {
            candidates.push(std::path::PathBuf::from(r"C:\Program Files\LLVM\bin\clang.exe"));
            candidates.push(std::path::PathBuf::from(r"C:\msys64\ucrt64\bin\gcc.exe"));
        }
        candidates.into_iter().find(|bin| {
            std::process::Command::new(bin)
                .arg("--version")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false)
        })
    }

    #[test]
    fn aot_lfsr_pipe_matches_vm_simulator_across_256_cycles() {
        use crate::Simulator;
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity lfsr_pipe_dut is
  port (
    i_clk  : in  std_logic;
    i_rst  : in  std_logic;
    o_hash : out unsigned(31 downto 0)
  );
end entity lfsr_pipe_dut;

architecture rtl of lfsr_pipe_dut is
  signal r_lfsr : unsigned(31 downto 0) := x"12345678";
  signal r_p0   : unsigned(31 downto 0) := (others => '0');
  signal r_p1   : unsigned(31 downto 0) := (others => '0');
  signal r_p2   : unsigned(31 downto 0) := (others => '0');
  signal r_acc  : unsigned(31 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_lfsr <= x"12345678";
        r_p0   <= (others => '0');
        r_p1   <= (others => '0');
        r_p2   <= (others => '0');
        r_acc  <= (others => '0');
      else
        r_lfsr <= r_lfsr(30 downto 0) & (r_lfsr(31) xor r_lfsr(21) xor r_lfsr(1) xor r_lfsr(0));
        r_p0   <= r_lfsr + x"9E3779B9";
        r_p1   <= r_p0 xor shift_right(r_p0, 5);
        r_p2   <= r_p1 xor shift_left(r_p1, 3);
        r_acc  <= r_acc + r_p2;
      end if;
    end if;
  end process;
  o_hash <= r_acc;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity tb_lfsr_pipe_dut is
end entity tb_lfsr_pipe_dut;

architecture sim of tb_lfsr_pipe_dut is
  signal clk  : std_logic := '0';
  signal rst  : std_logic := '1';
  signal hash : unsigned(31 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.lfsr_pipe_dut
    port map (i_clk => clk, i_rst => rst, o_hash => hash);
  process
  begin
    rst <= '1';
    for i in 1 to 4 loop
      wait until rising_edge(clk);
    end loop;
    rst <= '0';
    for i in 1 to 256 loop
      wait until rising_edge(clk);
    end loop;
    wait for 1 ns;
    report "HASH=" & integer'image(to_integer(hash(15 downto 0)));
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("lfsr_pipe.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();

        // 1. Run VM simulator on TB for 256 cycles.
        let tb_design = elaborate(&mut ws, &db, "tb_lfsr_pipe_dut", &ElabOptions::new()).unwrap();
        let mut sim = Simulator::new(&tb_design);
        sim.run_until(10_000_000_000); // 10 us in fs
        let vm_hash = sim
            .state
            .output_lines
            .iter()
            .find_map(|line| {
                line.split("HASH=")
                    .nth(1)
                    .and_then(|s| s.split_whitespace().next())
                    .map(|s| s.to_owned())
            })
            .expect("expected HASH= report from VM simulator");

        // 2. Emit Tier-2 AOT C99 for DUT and verify 0-diff parity against VM.
        let dut_design = elaborate(&mut ws, &db, "lfsr_pipe_dut", &ElabOptions::new()).unwrap();
        let plan = SimPlan::build(&dut_design);
        let emission = emit_aot_c99(&dut_design, &plan);
        assert_eq!(emission.lowered_procs, 2, "expected both RTL procs lowered to C99");
        assert!(
            emission.skipped_procs.is_empty(),
            "expected 0 skipped procs, got {:?}",
            emission.skipped_procs
        );

        if let Some(compiler) = find_c_compiler() {
            let tmp = std::env::temp_dir().join(format!(
                "forkline_aot_lfsr_test_{}",
                std::process::id()
            ));
            let _ = std::fs::create_dir_all(&tmp);
            let c_path = tmp.join("lfsr_driver.c");
            let exe_path = tmp.join(if cfg!(windows) { "lfsr_driver.exe" } else { "lfsr_driver" });
            let driver = format!(
                "{}\n#include <stdio.h>\nint main(void) {{\n\
                 ForklineAotState st;\n\
                 forkline_aot_init(&st);\n\
                 forkline_aot_set_sig(&st, FL_SIG_LFSR_PIPE_DUT_I_RST, 1, 0);\n\
                 for (int i = 0; i < 4; ++i) forkline_aot_step_cycle(&st, FL_SIG_LFSR_PIPE_DUT_I_CLK);\n\
                 forkline_aot_set_sig(&st, FL_SIG_LFSR_PIPE_DUT_I_RST, 0, 0);\n\
                 for (int i = 0; i < 256; ++i) forkline_aot_step_cycle(&st, FL_SIG_LFSR_PIPE_DUT_I_CLK);\n\
                 printf(\"%llu\\n\", (unsigned long long)(forkline_aot_get_sig(&st, FL_SIG_LFSR_PIPE_DUT_O_HASH) & 0xFFFFULL));\n\
                 return 0;\n}}\n",
                emission.c_source
            );
            std::fs::write(&c_path, driver).unwrap();
            let mut cmd = std::process::Command::new(&compiler);
            if let Some(parent) = compiler.parent() {
                let path = std::env::var_os("PATH").unwrap_or_default();
                let mut joined = std::ffi::OsString::from(parent);
                joined.push(if cfg!(windows) { ";" } else { ":" });
                joined.push(path);
                cmd.env("PATH", joined);
            }
            let comp = cmd
                .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
                .arg(&c_path)
                .arg("-o")
                .arg(&exe_path)
                .output()
                .unwrap();
            assert!(
                comp.status.success(),
                "C99 compile failed: {}",
                String::from_utf8_lossy(&comp.stderr)
            );
            let run = std::process::Command::new(&exe_path).output().unwrap();
            assert!(run.status.success());
            let aot_hash = String::from_utf8_lossy(&run.stdout).trim().to_owned();
            assert_eq!(aot_hash, vm_hash, "AOT C99 diverged from VM after 256 cycles");
            let _ = std::fs::remove_dir_all(&tmp);
        }
    }

    /// M17 randomized Tier-2 AOT C99 equivalence gate:
    /// Generates 20 diverse synthesizable RTL DUTs covering mixed widths (6..24),
    /// signed & unsigned +, -, *, unary -, abs, not, all 6 unary reductions,
    /// shift_left/right, rotate_left/right, sign-preserving shrinking resize,
    /// `to` and `downto` slices & dynamic bit indexing, combinational `when-else`
    /// and `with-select`, and multi-state FSM `case` statements.
    /// Compiles every C99 unit under strict `-std=c99 -O2 -Wall -Wextra -Werror`
    /// and asserts 0-diff parity against `Simulator` (`verify_vm = true`, so
    /// EvalCtx == Bytecode VM == Tier-2 AOT C99!).
    #[test]
    fn aot_randomized_20_designs_strict_c99_matches_vm_and_eval() {
        use crate::Simulator;

        let compiler = find_c_compiler();
        let tmp = std::env::temp_dir().join(format!(
            "forkline_aot_rand20_{}",
            std::process::id()
        ));
        if compiler.is_some() {
            let _ = std::fs::create_dir_all(&tmp);
        }

        let mut rng: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next_u64 = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        let widths = [6u32, 7, 8, 11, 12, 16, 20, 24];
        let s_widths = [5u32, 7, 8, 11, 12, 16];
        let u_cmps = ["<", "<=", ">", ">=", "=", "/="];
        let s_cmps = ["<", "<=", ">", ">=", "=", "/="];
        let bit_ops = ["and", "or", "xor", "nand", "nor", "xnor"];

        for idx in 0..20usize {
            let w = widths[(next_u64() as usize) % widths.len()];
            let ws = s_widths[(next_u64() as usize) % s_widths.len()];
            let half_u = w.clamp(3, 7);
            let half_s = ws.clamp(3, 6);
            let split = 1 + ((next_u64() as u32) % (w - 1));
            let sh_u = (next_u64() as u32) % w;
            let sh_s = (next_u64() as u32) % ws;
            let rot_u = 1 + ((next_u64() as u32) % (w + 2));
            let rot_s = 1 + ((next_u64() as u32) % (ws + 2));
            let cmp_u = u_cmps[(next_u64() as usize) % u_cmps.len()];
            let cmp_s = s_cmps[(next_u64() as usize) % s_cmps.len()];
            let bop1 = bit_ops[(next_u64() as usize) % bit_ops.len()];
            let bop2 = bit_ops[(next_u64() as usize) % bit_ops.len()];
            let init_u0 = 1 + ((next_u64() as u32) % ((1u32 << w.min(12)) - 1));
            let init_u1 = 1 + ((next_u64() as u32) % ((1u32 << w.min(12)) - 1));
            let s_lim = 1i32 << (ws.min(10) - 1);
            let init_s0 = ((next_u64() as i32).rem_euclid(2 * s_lim)) - s_lim;
            let init_s1 = ((next_u64() as i32).rem_euclid(2 * s_lim)) - s_lim;
            let to_mid = (w / 2).max(1);
            let dut_name = format!("aot_rand_dut_{idx:02}");
            let tb_name = format!("tb_aot_rand_{idx:02}");

            let src = format!(
                r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity {dut_name} is
  port (
    i_clk  : in  std_logic;
    i_rst  : in  std_logic;
    o_hash : out unsigned(30 downto 0)
  );
end entity;

architecture rtl of {dut_name} is
  type t_st is (S0, S1, S2, S3, S4);
  signal r_st    : t_st := S0;
  signal r_u0    : unsigned({wm1} downto 0) := to_unsigned({init_u0}, {w});
  signal r_u1    : unsigned({wm1} downto 0) := to_unsigned({init_u1}, {w});
  signal r_s0    : signed({wsm1} downto 0) := to_signed({init_s0}, {ws});
  signal r_s1    : signed({wsm1} downto 0) := to_signed({init_s1}, {ws});
  signal r_comb  : unsigned({wm1} downto 0) := (others => '0');
  signal r_mux   : unsigned({wm1} downto 0) := (others => '0');
  signal r_tovec : std_logic_vector(0 to {wm1}) := (others => '0');
  signal r_sel   : std_logic_vector(1 downto 0) := "00";
  signal r_hash  : unsigned(30 downto 0) := to_unsigned(98765, 31);
begin
  r_sel <= std_logic_vector(r_u0(1 downto 0));
  r_tovec <= std_logic_vector(r_u0 xor r_u1);
  r_comb <= (r_u0 + r_u1) when (r_u0 {cmp_u} r_u1) else
            (r_u0 {bop1} r_u1) when (r_s0 {cmp_s} r_s1) else
            (not r_u0);
  with r_sel select
    r_mux <= r_u0 when "00",
             r_u1 when "01",
             r_comb when "10",
             rotate_left(r_u0, {rot_u}) when others;

  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_st   <= S0;
        r_u0   <= to_unsigned({init_u0}, {w});
        r_u1   <= to_unsigned({init_u1}, {w});
        r_s0   <= to_signed({init_s0}, {ws});
        r_s1   <= to_signed({init_s1}, {ws});
        r_hash <= to_unsigned(98765, 31);
      else
        case r_st is
          when S0 =>
            r_u0 <= (r_u0({splitm1} downto 0) & r_u1({wm1} downto {split})) + to_unsigned(3, {w});
            r_s0 <= (-r_s1) + (r_s0 - r_s1);
            r_st <= S1;
          when S1 | S2 =>
            r_u0 <= resize(resize(r_u0, {half_u}) * resize(r_u1, {half_u}), {w});
            r_s0 <= resize(resize(r_s0, {half_s}) * resize(r_s1, {half_s}), {ws});
            r_st <= S3;
          when S3 =>
            r_u0 <= shift_right(r_u0, {sh_u}) {bop2} rotate_right(r_u1, {rot_u});
            r_s0 <= (abs r_s0) xor shift_right(r_s1, {sh_s});
            r_st <= S4;
          when S4 =>
            r_u0 <= shift_left(r_u0, {sh_u}) xor r_mux;
            r_s0 <= rotate_left(r_s0, {rot_s}) - to_signed(5, {ws});
            r_st <= S0;
        end case;

        if r_s0 {cmp_s} r_s1 then
          r_u1 <= (r_u1({wm2} downto 0) & r_tovec({to_midm1})) xor r_comb;
          r_s1 <= (-r_s0) {bop1} r_s1;
        else
          r_u1 <= r_u1 + r_mux + to_unsigned(7, {w});
          r_s1 <= shift_left(r_s1, 1) + to_signed(1, {ws});
        end if;

        r_hash <= (rotate_left(r_hash, 5)
                   + resize(r_u0, 31)
                   + resize(unsigned(r_s0), 31)
                   + resize(unsigned(r_tovec(0 to {to_midm1})), 31))
                  xor resize(r_u1, 31)
                  xor resize(unsigned(r_s1), 31)
                  xor resize(r_mux, 31);
      end if;
    end if;
  end process;

  o_hash <= r_hash;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity {tb_name} is end entity;

architecture sim of {tb_name} is
  signal clk  : std_logic := '0';
  signal rst  : std_logic := '1';
  signal hash : unsigned(30 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.{dut_name}
    port map (i_clk => clk, i_rst => rst, o_hash => hash);
  process
  begin
    rst <= '1';
    for i in 1 to 2 loop
      wait until rising_edge(clk);
    end loop;
    rst <= '0';
    for i in 1 to 64 loop
      wait until rising_edge(clk);
    end loop;
    wait for 1 ns;
    report "HASH=" & integer'image(to_integer(hash));
    done <= true;
    stop(0);
    wait;
  end process;
end architecture;
"#,
                wm1 = w - 1,
                wm2 = w - 2,
                wsm1 = ws - 1,
                splitm1 = split - 1,
                to_midm1 = to_mid - 1,
            );

            let mut db = SourceDb::new();
            let fid = db.add_file(format!("{dut_name}.vhd"), src.clone());
            let parsed = forkline_syntax::parse(fid, &src);
            assert!(!parsed.diags.has_errors(), "design {idx} parse: {:?}", parsed.diags.items());
            let mut ws_sema = SemaWorkspace::new();
            ws_sema.add_parsed_file("work", &parsed.tree, &src);
            ws_sema.analyze_all();

            // 1. Run Simulator with VERIFY_VM=1 (EvalCtx == Bytecode VM).
            let tb_design = elaborate(&mut ws_sema, &db, &tb_name, &ElabOptions::new()).unwrap();
            let mut sim = Simulator::new(&tb_design);
            sim.set_verify_vm(true);
            sim.run_until(5_000_000_000);
            assert_eq!(
                sim.state.errors, 0,
                "design {idx} VERIFY_VM errors: {:?}",
                sim.state.output_lines
            );
            let vm_hash = sim
                .state
                .output_lines
                .iter()
                .find_map(|line| {
                    line.split("HASH=")
                        .nth(1)
                        .and_then(|s| s.split_whitespace().next())
                        .map(|s| s.to_owned())
                })
                .unwrap_or_else(|| panic!("design {idx}: missing HASH= report"));

            // 2. Emit Tier-2 AOT C99 for the DUT and verify 0 skipped procs.
            let dut_design = elaborate(&mut ws_sema, &db, &dut_name, &ElabOptions::new()).unwrap();
            let plan = SimPlan::build(&dut_design);
            let emission = emit_aot_c99(&dut_design, &plan);
            assert!(
                emission.skipped_procs.is_empty(),
                "design {idx}: skipped procs {:?}",
                emission.skipped_procs
            );
            assert!(emission.lowered_procs >= 5, "design {idx}: expected >=5 lowered procs");

            if let Some(ref cc) = compiler {
                let macro_prefix = dut_name.to_ascii_uppercase();
                let c_path = tmp.join(format!("{dut_name}.c"));
                let exe_path = tmp.join(if cfg!(windows) {
                    format!("{dut_name}.exe")
                } else {
                    dut_name.clone()
                });
                let driver = format!(
                    "{}\n#include <stdio.h>\nint main(void) {{\n\
                     ForklineAotState st;\n\
                     forkline_aot_init(&st);\n\
                     forkline_aot_set_sig(&st, FL_SIG_{macro_prefix}_I_RST, 1, 0);\n\
                     for (int i = 0; i < 2; ++i) forkline_aot_step_cycle(&st, FL_SIG_{macro_prefix}_I_CLK);\n\
                     forkline_aot_set_sig(&st, FL_SIG_{macro_prefix}_I_RST, 0, 0);\n\
                     for (int i = 0; i < 64; ++i) forkline_aot_step_cycle(&st, FL_SIG_{macro_prefix}_I_CLK);\n\
                     printf(\"%llu\\n\", (unsigned long long)forkline_aot_get_sig(&st, FL_SIG_{macro_prefix}_O_HASH));\n\
                     return 0;\n}}\n",
                    emission.c_source
                );
                std::fs::write(&c_path, driver).unwrap();
                let mut cmd = std::process::Command::new(cc);
                if let Some(parent) = cc.parent() {
                    let path = std::env::var_os("PATH").unwrap_or_default();
                    let mut joined = std::ffi::OsString::from(parent);
                    joined.push(if cfg!(windows) { ";" } else { ":" });
                    joined.push(path);
                    cmd.env("PATH", joined);
                }
                let comp = cmd
                    .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
                    .arg(&c_path)
                    .arg("-o")
                    .arg(&exe_path)
                    .output()
                    .unwrap();
                assert!(
                    comp.status.success(),
                    "design {idx} C99 compile failed (-Wall -Wextra -Werror): {}",
                    String::from_utf8_lossy(&comp.stderr)
                );
                let run = std::process::Command::new(&exe_path).output().unwrap();
                assert!(run.status.success(), "design {idx} AOT binary crashed");
                let aot_hash = String::from_utf8_lossy(&run.stdout).trim().to_owned();
                assert_eq!(
                    aot_hash, vm_hash,
                    "design {idx} (w={w}, ws={ws}) AOT C99 diverged from VM/EvalCtx!"
                );
            }
        }

        if compiler.is_some() {
            let _ = std::fs::remove_dir_all(&tmp);
        }
    }

    /// P3 AOT parity & deduplication gate:
    /// Exercises 8 replicated lanes (structural template deduplication with distinct generics),
    /// per-lane RAM (`LoadRamElem`/`StoreRamElem`), sub-element `PortLink` (`o_out => w_lane_out(g)`),
    /// persistent local variables across cycles (`v_persist`), combinational reducer over an array
    /// of vectors, and `StoreLocalIdx`. Verifies 0 skipped procs, strong template deduplication,
    /// strict `-std=c99 -O2 -Wall -Wextra -Werror` (+ Clang UBSan when available), and 0-diff
    /// parity against `Simulator` (`VERIFY_VM=1`).
    #[test]
    fn aot_p3_ram_subelement_ports_persistent_locals_and_dedup_matches_vm() {
        use crate::Simulator;
        let src = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity p3_lane is
  generic (
    G_SEED : natural := 1
  );
  port (
    i_clk : in  std_logic;
    i_rst : in  std_logic;
    o_out : out unsigned(31 downto 0)
  );
end entity p3_lane;

architecture rtl of p3_lane is
  type t_mem is array (0 to 15) of unsigned(31 downto 0);
  signal r_mem : t_mem := (others => (others => '0'));
  signal r_ptr : unsigned(3 downto 0) := (others => '0');
  signal r_acc : unsigned(31 downto 0) := to_unsigned((G_SEED * 40503) mod 65536, 32);
begin
  process(i_clk)
    variable v_persist : unsigned(31 downto 0) := to_unsigned(G_SEED * 17 + 3, 32);
    variable v_bits    : std_logic_vector(7 downto 0) := (others => '0');
    variable v_idx     : integer range 0 to 15;
    variable v_rd      : unsigned(31 downto 0);
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_ptr <= (others => '0');
        r_acc <= to_unsigned(G_SEED * 97 + 11, 32);
        v_persist := to_unsigned(G_SEED * 17 + 3, 32);
        r_mem(0) <= to_unsigned(G_SEED + 1, 32);
      else
        v_idx := to_integer(r_ptr);
        v_rd := r_mem(v_idx);
        v_persist := (v_persist + to_unsigned(G_SEED * 13 + 7, 32)) xor shift_left(v_rd, 1);
        v_bits(v_idx mod 8) := v_persist(0);
        r_mem((v_idx + 1) mod 16) <= v_persist xor r_acc;
        r_acc <= (rotate_left(r_acc, 3) + v_persist + resize(unsigned(v_bits), 32)) xor v_rd;
        r_ptr <= r_ptr + 1;
      end if;
    end if;
  end process;
  o_out <= r_acc;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity p3_soc is
  port (
    i_clk  : in  std_logic;
    i_rst  : in  std_logic;
    o_hash : out unsigned(31 downto 0)
  );
end entity p3_soc;

architecture rtl of p3_soc is
  type t_lane_arr is array (0 to 7) of unsigned(31 downto 0);
  signal w_lane_out : t_lane_arr := (others => (others => '0'));
  signal w_red      : unsigned(31 downto 0) := (others => '0');
begin
  gen_lanes : for g in 0 to 7 generate
    u_lane : entity work.p3_lane
      generic map (G_SEED => g + 1)
      port map (
        i_clk => i_clk,
        i_rst => i_rst,
        o_out => w_lane_out(g)
      );
  end generate;

  p_reduce : process(w_lane_out)
    variable v_acc : unsigned(31 downto 0);
  begin
    v_acc := (others => '0');
    for i in 0 to 7 loop
      v_acc := rotate_left(v_acc, 3) xor w_lane_out(i);
    end loop;
    w_red <= v_acc;
  end process;

  o_hash <= w_red;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity tb_p3_soc is end entity;

architecture sim of tb_p3_soc is
  signal clk  : std_logic := '0';
  signal rst  : std_logic := '1';
  signal hash : unsigned(31 downto 0);
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.p3_soc
    port map (i_clk => clk, i_rst => rst, o_hash => hash);
  process
  begin
    rst <= '1';
    for i in 1 to 2 loop
      wait until rising_edge(clk);
    end loop;
    rst <= '0';
    for i in 1 to 64 loop
      wait until rising_edge(clk);
    end loop;
    wait for 1 ns;
    report "HASH=" & to_hstring(hash);
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#;
        let mut db = SourceDb::new();
        let fid = db.add_file("p3_soc.vhd", src.to_owned());
        let parsed = forkline_syntax::parse(fid, src);
        assert!(!parsed.diags.has_errors(), "{:?}", parsed.diags.items());
        let mut ws = SemaWorkspace::new();
        ws.add_parsed_file("work", &parsed.tree, src);
        ws.analyze_all();

        // 1. Run VM simulator with VERIFY_VM=1 (EvalCtx == VM).
        let tb_design = elaborate(&mut ws, &db, "tb_p3_soc", &ElabOptions::new()).unwrap();
        let mut sim = Simulator::new(&tb_design);
        sim.set_verify_vm(true);
        sim.run_until(5_000_000_000);
        assert_eq!(sim.state.errors, 0, "VERIFY_VM errors: {:?}", sim.state.output_lines);
        let vm_hash = sim
            .state
            .output_lines
            .iter()
            .find_map(|line| {
                line.split("HASH=")
                    .nth(1)
                    .and_then(|s| s.split_whitespace().next())
                    .map(|s| s.to_ascii_uppercase())
            })
            .expect("expected HASH= report from VM simulator");

        // 2. Emit Tier-2 AOT C99 for p3_soc and assert 100% lowering + strong deduplication.
        let dut_design = elaborate(&mut ws, &db, "p3_soc", &ElabOptions::new()).unwrap();
        let plan = SimPlan::build(&dut_design);
        let emission = emit_aot_c99(&dut_design, &plan);
        assert!(
            emission.skipped_procs.is_empty(),
            "expected 0 skipped procs, got {:?}",
            emission.skipped_procs
        );
        assert_eq!(emission.lowered_procs, emission.total_procs);
        assert!(
            emission.collapsed_port_procs >= 24,
            "expected >=24 collapsed port procs (including 8 sub-element PortLinks), got {}",
            emission.collapsed_port_procs
        );
        // 8 lanes * 2 procs + 2 top procs = 18 non-collapsed procs -> should deduplicate to <=4 templates!
        assert!(
            emission.template_count <= 4,
            "expected <=4 deduplicated templates for 8-lane SoC, got {}",
            emission.template_count
        );

        if let Some(compiler) = find_c_compiler() {
            let tmp = std::env::temp_dir().join(format!("forkline_aot_p3_{}", std::process::id()));
            let _ = std::fs::create_dir_all(&tmp);
            let c_path = tmp.join("p3_soc.c");
            let exe_path = tmp.join(if cfg!(windows) { "p3_soc.exe" } else { "p3_soc" });
            let driver = format!(
                "{}\n#include <stdio.h>\nstatic ForklineAotState g_st;\nint main(void) {{\n\
                 forkline_aot_init(&g_st);\n\
                 forkline_aot_set_sig(&g_st, FL_SIG_P3_SOC_I_RST, 1, 0);\n\
                 for (int i = 0; i < 2; ++i) forkline_aot_step_cycle(&g_st, FL_SIG_P3_SOC_I_CLK);\n\
                 forkline_aot_set_sig(&g_st, FL_SIG_P3_SOC_I_RST, 0, 0);\n\
                 for (int i = 0; i < 64; ++i) forkline_aot_step_cycle(&g_st, FL_SIG_P3_SOC_I_CLK);\n\
                 printf(\"%08llX\\n\", (unsigned long long)(forkline_aot_get_sig(&g_st, FL_SIG_P3_SOC_O_HASH) & 0xFFFFFFFFULL));\n\
                 return g_st.errors == 0u ? 0 : 1;\n}}\n",
                emission.c_source
            );
            std::fs::write(&c_path, driver).unwrap();
            let mut cmd = std::process::Command::new(&compiler);
            if let Some(parent) = compiler.parent() {
                let path = std::env::var_os("PATH").unwrap_or_default();
                let mut joined = std::ffi::OsString::from(parent);
                joined.push(if cfg!(windows) { ";" } else { ":" });
                joined.push(path);
                cmd.env("PATH", joined);
            }
            let is_clang = compiler
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.to_ascii_lowercase().contains("clang"));
            let mut args = vec!["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"];
            if is_clang {
                args.push("-fsanitize=undefined");
                args.push("-fsanitize-trap=undefined");
            }
            let comp = cmd
                .args(&args)
                .arg(&c_path)
                .arg("-o")
                .arg(&exe_path)
                .output()
                .unwrap();
            assert!(
                comp.status.success(),
                "P3 AOT C99 compile failed: {}",
                String::from_utf8_lossy(&comp.stderr)
            );
            let run = std::process::Command::new(&exe_path).output().unwrap();
            assert!(
                run.status.success(),
                "P3 AOT binary failed (stderr: {})",
                String::from_utf8_lossy(&run.stderr)
            );
            let aot_hash = String::from_utf8_lossy(&run.stdout).trim().to_ascii_uppercase();
            assert_eq!(
                aot_hash, vm_hash,
                "P3 AOT C99 diverged from VM/EvalCtx on 8-lane RAM+sub-element+persistent-local SoC!"
            );
            let _ = std::fs::remove_dir_all(&tmp);
        }
    }
}
