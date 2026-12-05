#!/usr/bin/env python3
"""
Forkline M22 — 4-Way Cross-Simulator Differential Oracle, Normalized VCD Trace Differ,
VHDLSmith v2 RTL/Timing/9-State/Wide-Vector/Hierarchy Fuzzer & Delta-Debugging Shrinker.

Compares Forkline (with FORKLINE_VERIFY_VM=1 so EvalCtx == Bytecode VM is verified on
every process execution!) against Questa 2025.2, NVC, and GHDL on:
  1. Clean-room corpus benches (4-way accept/pass parity).
  2. VHDLSmith v2 deterministic VHDL-2008 designs across 5 stress profiles:
       - core_rtl         : mixed bitwidths (4..32), downto/to, unsigned/signed, loops, fns, BRAM, FSMs
       - wide_vec         : >64-bit vectors (65, 72, 96, 128, 192, 256-bit) arithmetic/shift/slice/resize/cmp
       - logic9_bus       : full 9-state IEEE 1164 (U/X/0/1/Z/W/L/H/-), multi-driver resolved buses, std_match, case?
       - multi_clk_timing : coprime dual-clock CDC, inertial vs reject-inertial vs transport delays, wait for 0 ns
       - hier_types       : multi-entity hierarchy, for-generate, records, 2D arrays, non-zero-based ranges
     Verifies BOTH stdout hash parity (incl. exact 9-state hashes) AND full normalized
     VCD trace parity (every common signal at every picosecond timestamp!).
  3. Negative compile/elab differential oracle (44+ illegal VHDL-2008 designs, 4-way).
  4. Runtime-trap differential oracle (IEEE 1076 §14.7 bounds/length/overflow traps, 4-way).
  5. Optional automatic delta-debugging shrinker (`--shrink`) saving minimal reproducers.

Zero external Python dependencies (stdlib only).
"""

import argparse
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

QUESTA_LOCK = threading.Lock()

HASH_RE = re.compile(r"HASH=([A-Za-z0-9_:-]+)")

CORPUS_BENCHES = [
    ("01_alu_pkg_chain", "tb_cr01_alu_pkg_chain"),
    ("02_tristate_i2c_bus", "tb_cr02_tristate_i2c_bus"),
    ("03_uart_tx_rx", "tb_cr03_uart_tx_rx"),
    ("04_async_fifo_bram", "tb_cr04_async_fifo_bram"),
    ("05_parity_pipe_fi", "tb_cr05_parity_pipe_fi"),
    ("06_psl_arbiter", "tb_cr06_psl_arbiter"),
    ("07_formal_cov_hole", "tb_cr07_formal_cov_hole"),
    ("08_vhdl2008_tb_features", "tb_cr08_vhdl2008_features"),
    ("10_cocotb_spi_dut", "tb_cr10_spi_ctrl"),
]

VHDLSMITH_PROFILES = [
    "core_rtl",
    "wide_vec",
    "logic9_bus",
    "multi_clk_timing",
    "hier_types",
]

# =============================================================================
# Tool & License Discovery
# =============================================================================


def _safe_is_file(p: Path) -> bool:
    try:
        return p.is_file()
    except OSError:
        return False


def find_tool(explicit: str | None, names: list[str], extra_paths: list[str], extra_globs: list[str]) -> str | None:
    if explicit:
        p = Path(explicit)
        return str(p) if _safe_is_file(p) else shutil.which(explicit)
    for n in names:
        hit = shutil.which(n)
        if hit:
            return hit
    for env_var in ("FORKLINE_TOOL_DIRS", "FORKLINE_SOLVER_DIR"):
        raw = os.environ.get(env_var)
        if raw:
            for d in raw.split(os.pathsep):
                if d:
                    dp = Path(d)
                    for n in names:
                        cand = dp / n
                        if _safe_is_file(cand):
                            return str(cand)
    home = Path.home()
    for rel in extra_paths:
        cand = home / rel
        if _safe_is_file(cand):
            return str(cand)
    for pat in extra_globs:
        try:
            matches = sorted(home.glob(pat))
        except OSError:
            continue
        for cand in matches:
            if _safe_is_file(cand):
                return str(cand)
    return None


def find_questa_license() -> str | None:
    for var in ("SALT_LICENSE_SERVER", "LM_LICENSE_FILE", "MGLS_LICENSE_FILE"):
        val = os.environ.get(var)
        if val:
            return val
    lic_env = os.environ.get("QUESTA_LICENSE_DIR")
    if lic_env:
        lp = Path(lic_env)
        if lp.is_file():
            return str(lp)
        if lp.is_dir():
            for dat in sorted(lp.glob("*.dat")):
                return str(dat)
    return None


def questa_env(lic: str | None) -> dict[str, str]:
    env = os.environ.copy()
    if lic:
        env["SALT_LICENSE_SERVER"] = lic
        env["LM_LICENSE_FILE"] = lic
    return env


# =============================================================================
# Normalized VCD Parser & 4-Way Trace Comparator (Pure Stdlib)
# =============================================================================

_TIMESCALE_FS = {
    "fs": 1,
    "ps": 1_000,
    "ns": 1_000_000,
    "us": 1_000_000_000,
    "ms": 1_000_000_000_000,
    "s": 1_000_000_000_000_000,
}

_BIT_NORM = {
    "0": "0",
    "l": "0",
    "L": "0",
    "1": "1",
    "h": "1",
    "H": "1",
    "z": "z",
    "Z": "z",
    "x": "x",
    "X": "x",
    "u": "x",
    "U": "x",
    "w": "x",
    "W": "x",
    "-": "x",
}

_SKIP_TOP_SCOPES = {
    "standard",
    "textio",
    "std_logic_1164",
    "numeric_std",
    "numeric_std_unsigned",
    "std_logic_textio",
    "env",
}


def _norm_vcd_bits(raw: str, width: int) -> str:
    mapped = "".join(_BIT_NORM.get(c, "x") for c in raw)
    if len(mapped) < width:
        pad = "0" if mapped and mapped[0] in ("0", "1") else (mapped[0] if mapped else "x")
        mapped = pad * (width - len(mapped)) + mapped
    elif len(mapped) > width:
        mapped = mapped[-width:]
    return mapped


def parse_vcd_normalized(vcd_path: Path, max_time_ps: int | None = None) -> dict[str, list[tuple[int, str]]]:
    """
    Parse a VCD file from Forkline, Questa, NVC, or GHDL into a canonical dictionary:
        signal_path (lowercase, dot-separated) -> [(t_ps, settled_4state_bits), ...]

    Handles:
      - arbitrary $timescale units (fs/ps/ns/...) normalized to picoseconds
      - NVC/GHDL vector range suffixes (`d[7:0]`, `up[0:3]`)
      - Questa bit-blasted vectors (`$var wire 1 & d [7] $end` ... `d [0]`) reassembled
        in exact VHDL left-to-right declaration order
      - aliased VCD IDs across scopes (e.g. parent signal & child port sharing an ID)
      - multi-delta same-timestamp updates collapsed to the final settled value at each t_ps
      - skipping non-binary VCD string/real encodings (`s...`, `r...`)
    """
    text = vcd_path.read_text(encoding="utf-8", errors="replace")
    lines = text.splitlines()

    scale_fs = 1_000  # default 1ps
    scope_stack: list[str] = []

    # Per signal path: either scalar/vector direct var, or list of bit-blasted codes (Questa)
    # sig_info[path] = {"width": int, "is_bits": bool, "codes": [code, ...]}
    sig_info: dict[str, dict] = {}
    # code -> list of (path, bit_pos_or_None)
    code_targets: dict[str, list[tuple[str, int | None]]] = {}

    i = 0
    n = len(lines)
    while i < n:
        line = lines[i].strip()
        i += 1
        if not line:
            continue
        if line.startswith("$enddefinitions"):
            break
        if line.startswith("$timescale"):
            block = line
            while "$end" not in block and i < n:
                block += " " + lines[i].strip()
                i += 1
            m = re.search(r"(\d+)\s*(fs|ps|ns|us|ms|s)", block)
            if m:
                scale_fs = int(m.group(1)) * _TIMESCALE_FS[m.group(2)]
        elif line.startswith("$scope"):
            toks = line.split()
            # $scope <type> <name> $end
            if len(toks) >= 3:
                scope_stack.append(toks[2].lower())
        elif line.startswith("$upscope"):
            if scope_stack:
                scope_stack.pop()
        elif line.startswith("$var"):
            # Gather until $end
            block = line
            while "$end" not in block and i < n:
                block += " " + lines[i].strip()
                i += 1
            toks = block.split()
            # Format: $var <type> <size> <id> <ref> [optional_idx] $end
            if len(toks) < 6:
                continue
            if scope_stack and scope_stack[0] in _SKIP_TOP_SCOPES:
                continue
            vtype = toks[1].lower()
            if vtype in ("real", "realtime", "string", "event", "parameter"):
                continue
            try:
                width = int(toks[2])
            except ValueError:
                continue
            code = toks[3]
            ref = toks[4]
            extra = toks[5:-1]  # tokens before $end

            # Strip trailing [hi:lo] or (hi:lo) from ref (NVC/GHDL)
            base_ref = re.sub(r"\[[^\]]+\]$", "", ref).lower()
            # Detect Questa bit-blasted index: e.g. extra == ['[7]'] or ref == 'a[7]' with width==1
            is_bit_elem = False
            if width == 1 and extra and re.fullmatch(r"\[\d+\]", extra[0]):
                is_bit_elem = True
            elif width == 1 and re.search(r"\[\d+\]$", ref):
                is_bit_elem = True

            full_path = ".".join(scope_stack + [base_ref]) if scope_stack else base_ref

            if is_bit_elem:
                info = sig_info.get(full_path)
                if info is None:
                    info = {"width": 0, "is_bits": True, "codes": []}
                    sig_info[full_path] = info
                bit_pos = len(info["codes"])
                info["codes"].append(code)
                info["width"] = len(info["codes"])
                code_targets.setdefault(code, []).append((full_path, bit_pos))
            else:
                if full_path not in sig_info:
                    sig_info[full_path] = {"width": width, "is_bits": False, "codes": [code]}
                code_targets.setdefault(code, []).append((full_path, None))

    # Current state of each signal
    cur_val: dict[str, list[str] | str] = {}
    for path, info in sig_info.items():
        if info["is_bits"]:
            cur_val[path] = ["x"] * info["width"]
        else:
            cur_val[path] = "x" * info["width"]

    # Skip signals that ever receive non-binary 's'/'r' values (e.g. Questa string enum dumps)
    invalid_sigs: set[str] = set()
    # Settled timeline per signal: path -> dict[t_ps, val_str]
    settled: dict[str, dict[int, str]] = {p: {} for p in sig_info}
    cur_t_ps = 0
    dirty_at_t: set[str] = set()

    def flush_t() -> None:
        if max_time_ps is not None and cur_t_ps > max_time_ps:
            dirty_at_t.clear()
            return
        for p in dirty_at_t:
            if p in invalid_sigs:
                continue
            v = cur_val[p]
            settled[p][cur_t_ps] = "".join(v) if isinstance(v, list) else v
        dirty_at_t.clear()

    while i < n:
        line = lines[i].strip()
        i += 1
        if not line or line.startswith("$"):
            continue
        c0 = line[0]
        if c0 == "#":
            flush_t()
            try:
                raw_t = int(line[1:].strip())
            except ValueError:
                continue
            cur_t_ps = (raw_t * scale_fs) // 1_000
            continue
        if c0 in ("b", "B"):
            parts = line[1:].split()
            if len(parts) < 2:
                continue
            bits_raw, code = parts[0], parts[1]
            for path, bit_pos in code_targets.get(code, ()):
                info = sig_info[path]
                if bit_pos is not None:
                    cur_val[path][bit_pos] = _BIT_NORM.get(bits_raw[-1], "x")  # type: ignore[index]
                else:
                    cur_val[path] = _norm_vcd_bits(bits_raw, info["width"])
                dirty_at_t.add(path)
        elif c0 in ("s", "S", "r", "R"):
            parts = line[1:].split()
            if len(parts) >= 2:
                code = parts[1]
                for path, _ in code_targets.get(code, ()):
                    invalid_sigs.add(path)
        elif c0 in _BIT_NORM:
            bit_ch = _BIT_NORM[c0]
            code = line[1:].strip()
            for path, bit_pos in code_targets.get(code, ()):
                info = sig_info[path]
                if bit_pos is not None:
                    cur_val[path][bit_pos] = bit_ch  # type: ignore[index]
                else:
                    cur_val[path] = _norm_vcd_bits(bit_ch, info["width"])
                dirty_at_t.add(path)

    flush_t()

    # Collapse settled dicts into minimal transition lists [(t_ps, val), ...]
    result: dict[str, list[tuple[int, str]]] = {}
    for path, tmap in settled.items():
        if path in invalid_sigs or not tmap:
            continue
        timeline: list[tuple[int, str]] = []
        last_v: str | None = None
        for t_ps in sorted(tmap.keys()):
            v = tmap[t_ps]
            if v != last_v:
                timeline.append((t_ps, v))
                last_v = v
        if timeline:
            result[path] = timeline
    return result


def compare_vcds(
    traces: dict[str, dict[str, list[tuple[int, str]]]],
    min_common_sigs: int = 3,
    ignore_suffixes: tuple[str, ...] = (),
) -> tuple[bool, str]:
    """
    Compare normalized VCD traces across all active simulators (Forkline + Questa/NVC/GHDL).
    Returns `(ok, detail_message)`.
    """
    sim_names = list(traces.keys())
    if len(sim_names) < 2:
        return True, "single-sim"

    # Common signals across all simulators that have identical bit widths
    common_sigs = set(traces[sim_names[0]].keys())
    for name in sim_names[1:]:
        common_sigs &= set(traces[name].keys())

    # Filter out ignored suffixes and width-mismatched (e.g. enum binary vs 32-bit int)
    filtered: list[str] = []
    for sig in sorted(common_sigs):
        if any(sig.endswith(sfx) for sfx in ignore_suffixes):
            continue
        widths = {len(traces[s][sig][0][1]) for s in sim_names}
        if len(widths) == 1:
            filtered.append(sig)

    if len(filtered) < min_common_sigs:
        counts = {s: len(traces[s]) for s in sim_names}
        return False, f"VCD too few common signals ({len(filtered)} < {min_common_sigs}; per-sim counts={counts})"

    # Find the earliest diverging timestamp across ALL common signals
    earliest_diff: tuple[int, str, dict[str, str]] | None = None
    for sig in filtered:
        # Union of all transition timestamps across all simulators for this signal
        all_ts: set[int] = set()
        for s in sim_names:
            for t_ps, _ in traces[s][sig]:
                all_ts.add(t_ps)

        # Evaluate each simulator's value at every timestamp in sorted order
        idxs = {s: 0 for s in sim_names}
        vals = {s: traces[s][sig][0][1] for s in sim_names}
        for t_ps in sorted(all_ts):
            for s in sim_names:
                tl = traces[s][sig]
                idx = idxs[s]
                while idx < len(tl) and tl[idx][0] <= t_ps:
                    vals[s] = tl[idx][1]
                    idx += 1
                idxs[s] = idx
            if len(set(vals.values())) > 1:
                if earliest_diff is None or t_ps < earliest_diff[0]:
                    earliest_diff = (t_ps, sig, dict(vals))
                break

    if earliest_diff is not None:
        t_ps, sig, vals = earliest_diff
        tuple_str = ", ".join(f"{k}={v}" for k, v in vals.items())
        return False, f"VCD divergence at t={t_ps}ps on `{sig}`: {tuple_str}"

    return True, f"vcd_ok({len(filtered)} sigs)"


# =============================================================================
# VHDLSmith v2 — 5-Profile Deterministic VHDL-2008 Generator
# =============================================================================


def _gen_core_rtl(design_idx: int, seed: int) -> tuple[str, str, str]:
    """Profile 1: Mixed bitwidths (4..32), downto/to, unsigned/signed, loops, fns, BRAM, FSMs."""
    rng = random.Random(seed * 1_000_003 + design_idx * 9176 + 17)
    top = f"tb_smith_{design_idx:03d}"
    w = rng.choice([4, 6, 7, 8, 11, 12, 16, 20, 24, 31])
    w_s = rng.choice([4, 7, 8, 12, 16, 24])
    use_to_vec = rng.random() < 0.4
    use_bram = rng.random() < 0.6
    use_9state = rng.random() < 0.35
    use_loop = rng.random() < 0.6
    use_fn = rng.random() < 0.5
    use_red = rng.random() < 0.5
    n_states = 9 if use_9state else rng.choice([4, 5, 6, 7])
    states = [f"ST_{i}" for i in range(n_states)]

    def rand_u_expr(depth: int = 0) -> str:
        atoms = ["r_u0", "r_u1", "r_u2", f"to_unsigned({rng.randint(0, (1 << min(w, 12)) - 1)}, {w})"]
        if depth >= 2:
            return rng.choice(atoms)
        kind = rng.choice([
            "atom", "add", "sub", "bit", "not", "shift", "rot", "mul", "slice_cat", "bit_cat", "cmp_mux",
        ])
        if kind == "atom":
            return rng.choice(atoms)
        if kind == "add":
            return f"({rand_u_expr(depth + 1)} + {rand_u_expr(depth + 1)})"
        if kind == "sub":
            return f"({rand_u_expr(depth + 1)} - {rand_u_expr(depth + 1)})"
        if kind == "bit":
            op = rng.choice(["and", "or", "xor", "nand", "nor", "xnor"])
            return f"({rand_u_expr(depth + 1)} {op} {rand_u_expr(depth + 1)})"
        if kind == "not":
            return f"(not {rand_u_expr(depth + 1)})"
        if kind == "shift":
            sh = rng.choice([0, 1, 2, max(1, w // 2), w - 1])
            if rng.random() < 0.5:
                op = rng.choice(["sll", "srl", "sla", "sra"])
                return f"({rand_u_expr(depth + 1)} {op} {sh})"
            fn = rng.choice(["shift_left", "shift_right"])
            return f"{fn}({rand_u_expr(depth + 1)}, {sh})"
        if kind == "rot":
            sh = rng.choice([0, 1, 3, w - 1])
            if rng.random() < 0.5:
                op = rng.choice(["rol", "ror"])
                return f"({rand_u_expr(depth + 1)} {op} {sh})"
            fn = rng.choice(["rotate_left", "rotate_right"])
            return f"{fn}({rand_u_expr(depth + 1)}, {sh})"
        if kind == "mul":
            half = max(2, min(w, 8))
            return f"resize(resize({rand_u_expr(depth + 1)}, {half}) * resize({rand_u_expr(depth + 1)}, {half}), {w})"
        if kind == "slice_cat":
            split = rng.randint(1, w - 1)
            a = rng.choice(["r_u0", "r_u1", "r_u2"])
            b = rng.choice(["r_u0", "r_u1", "r_u2"])
            return f"({a}({split - 1} downto 0) & {b}({w - 1} downto {split}))"
        if kind == "bit_cat":
            a = rng.choice(["r_u0", "r_u1", "r_u2"])
            b = rng.choice(["r_u0", "r_u1", "r_u2"])
            if rng.random() < 0.5:
                return f"({a}({w - 2} downto 0) & {b}(0))"
            return f"({b}({w - 1}) & {a}({w - 1} downto 1))"
        op = rng.choice(["=", "/=", "<", "<=", ">", ">="])
        a = rng.choice(["r_u0", "r_u1"])
        b = rng.choice(["r_u1", "r_u2"])
        return f"({a} xor {b})" if op == "=" else f"({a} + to_unsigned(1, {w}))"

    def rand_s_expr(depth: int = 0) -> str:
        lo = -(1 << min(w_s - 1, 10))
        hi = (1 << min(w_s - 1, 10)) - 1
        atoms = ["r_s0", "r_s1", f"to_signed({rng.randint(lo, hi)}, {w_s})"]
        if depth >= 2:
            return rng.choice(atoms)
        kind = rng.choice(["atom", "add", "sub", "neg", "abs", "shift", "rot", "bit", "mul"])
        if kind == "atom":
            return rng.choice(atoms)
        if kind == "add":
            return f"({rand_s_expr(depth + 1)} + {rand_s_expr(depth + 1)})"
        if kind == "sub":
            return f"({rand_s_expr(depth + 1)} - {rand_s_expr(depth + 1)})"
        if kind == "neg":
            return f"(-{rand_s_expr(depth + 1)})"
        if kind == "abs":
            return f"(abs {rand_s_expr(depth + 1)})"
        if kind == "shift":
            sh = rng.choice([0, 1, 2, w_s - 1])
            if rng.random() < 0.5:
                op = rng.choice(["sll", "srl", "sla", "sra"])
                return f"({rand_s_expr(depth + 1)} {op} {sh})"
            fn = rng.choice(["shift_left", "shift_right"])
            return f"{fn}({rand_s_expr(depth + 1)}, {sh})"
        if kind == "rot":
            sh = rng.choice([0, 1, 2, w_s - 1])
            if rng.random() < 0.5:
                op = rng.choice(["rol", "ror"])
                return f"({rand_s_expr(depth + 1)} {op} {sh})"
            fn = rng.choice(["rotate_left", "rotate_right"])
            return f"{fn}({rand_s_expr(depth + 1)}, {sh})"
        if kind == "bit":
            op = rng.choice(["and", "or", "xor", "nand", "nor", "xnor"])
            return f"({rand_s_expr(depth + 1)} {op} {rand_s_expr(depth + 1)})"
        half = max(2, min(w_s, 6))
        return f"resize(resize({rand_s_expr(depth + 1)}, {half}) * resize({rand_s_expr(depth + 1)}, {half}), {w_s})"

    init_u0 = rng.randint(1, (1 << min(w, 15)) - 1)
    init_u1 = rng.randint(1, (1 << min(w, 15)) - 1)
    init_u2 = rng.randint(1, (1 << min(w, 15)) - 1)
    init_s0 = rng.randint(-(1 << min(w_s - 1, 10)), (1 << min(w_s - 1, 10)) - 1)
    init_s1 = rng.randint(-(1 << min(w_s - 1, 10)), (1 << min(w_s - 1, 10)) - 1)
    cmp_u_op = rng.choice(["<", "<=", ">", ">=", "=", "/="])
    cmp_s_op = rng.choice(["<", "<=", ">", ">=", "=", "/="])

    case_arms = []
    idx = 0
    while idx < n_states:
        if idx == 1 and n_states >= 5:
            choice = f"{states[1]} | {states[2]}"
            nxt = states[3]
            idx += 2
        else:
            choice = states[idx]
            nxt = states[(idx + 1) % n_states]
            idx += 1
        case_arms.append(
            f"        when {choice} =>\n"
            f"          r_u0 <= {rand_u_expr(0)};\n"
            f"          r_s0 <= {rand_s_expr(0)};\n"
            f"          r_st <= {nxt};"
        )

    to_decl = to_comb = to_mix = ""
    if use_to_vec:
        to_decl = f"  signal r_tovec : std_logic_vector(0 to {w - 1}) := (others => '0');\n"
        to_comb = "  r_tovec <= std_logic_vector(r_u0 xor r_u2);\n"
        mid = max(1, w // 2)
        to_mix = (
            f"      v_h := v_h xor resize(unsigned(r_tovec(0 to {mid - 1})), 31);\n"
            f"      if r_tovec({mid - 1}) = '1' then v_h := v_h + to_unsigned(19, 31); end if;\n"
        )

    bram_decl = bram_rw = bram_mix = ""
    if use_bram:
        bram_decl = (
            f"  type t_ram is array (0 to 15) of std_logic_vector({w - 1} downto 0);\n"
            f"  signal r_ram   : t_ram := (others => (others => '0'));\n"
            f"  signal r_rdata : std_logic_vector({w - 1} downto 0) := (others => '0');\n"
        )
        bram_rw = (
            "      v_addr := to_integer(r_u0(3 downto 0));\n"
            "      r_ram(v_addr) <= std_logic_vector(r_u1 xor r_comb);\n"
            "      r_rdata <= r_ram((v_addr + 13) mod 16);\n"
        )
        bram_mix = "      v_h := v_h xor resize(unsigned(r_rdata), 31);\n"

    if use_loop:
        n_iter = rng.randint(2, min(w, 8))
        loop_body = (
            f"      v_acc := (others => '0');\n"
            f"      for k in 0 to {n_iter - 1} loop\n"
            f"        if r_u1(k) = '1' then\n"
            f"          v_acc := v_acc + to_unsigned(k * 7 + 3, {w});\n"
            f"        else\n"
            f"          v_acc := v_acc xor shift_left(r_u2, k mod 4);\n"
            f"        end if;\n"
            f"      end loop;\n"
            f"      r_u2 <= v_acc xor r_comb;\n"
        )
    else:
        loop_body = f"      r_u2 <= {rand_u_expr(0)};\n"

    fn_decl = fn_mix = ""
    if use_fn:
        fn_decl = (
            f"  function mix_fn(a : unsigned({w - 1} downto 0); b : unsigned({w - 1} downto 0)) return unsigned is\n"
            f"    variable res : unsigned(a'range);\n"
            f"  begin\n"
            f"    res := a xor rotate_left(b, 1);\n"
            f"    for i in {w - 1} downto 0 loop\n"
            f"      next when i = 1;\n"
            f"      if b(i) = '1' then\n"
            f"        res(i) := not res(i);\n"
            f"      end if;\n"
            f"    end loop;\n"
            f"    return res;\n"
            f"  end function;\n"
        )
        fn_mix = "      v_h := v_h xor resize(mix_fn(r_u0, r_u2), 31);\n"

    red_mix = ""
    if use_red:
        red_mix = (
            "      if (xor std_logic_vector(r_u0)) = '1' then v_h := v_h + to_unsigned(3, 31); end if;\n"
            "      if (xnor std_logic_vector(r_u1)) = '1' then v_h := v_h + to_unsigned(5, 31); end if;\n"
            "      if (or std_logic_vector(r_u2)) = '1' then v_h := v_h + to_unsigned(7, 31); end if;\n"
            "      if (nor std_logic_vector(r_u0)) = '1' then v_h := v_h + to_unsigned(11, 31); end if;\n"
            "      if (and std_logic_vector(r_u1)) = '1' then v_h := v_h + to_unsigned(13, 31); end if;\n"
            "      if (nand std_logic_vector(r_u2)) = '1' then v_h := v_h + to_unsigned(17, 31); end if;\n"
        )

    vhdl = f"""-- VHDLSmith v2 [core_rtl] (design={design_idx}, seed={seed}, w={w}, ws={w_s}, states={n_states})
library std;
use std.textio.all;
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity {top} is end entity;

architecture sim of {top} is
  type t_state is ({", ".join(states)});
  signal clk    : std_logic := '0';
  signal done   : boolean := false;
  signal r_st   : t_state := {states[0]};
  signal r_u0   : unsigned({w - 1} downto 0) := to_unsigned({init_u0}, {w});
  signal r_u1   : unsigned({w - 1} downto 0) := to_unsigned({init_u1}, {w});
  signal r_u2   : unsigned({w - 1} downto 0) := to_unsigned({init_u2}, {w});
  signal r_s0   : signed({w_s - 1} downto 0) := to_signed({init_s0}, {w_s});
  signal r_s1   : signed({w_s - 1} downto 0) := to_signed({init_s1}, {w_s});
  signal r_comb : unsigned({w - 1} downto 0) := (others => '0');
  signal r_sel  : std_logic_vector(1 downto 0) := "00";
  signal r_mux  : unsigned({w - 1} downto 0) := (others => '0');
  signal r_hash : unsigned(30 downto 0) := to_unsigned(1234567, 31);
{to_decl}{bram_decl}{fn_decl}begin
  clk <= not clk after 5 ns when not done else '0';
  r_sel <= std_logic_vector(r_u0(1 downto 0));
{to_comb}
  r_comb <= (r_u0 + r_u1) when (r_u0 {cmp_u_op} r_u1) else
            (r_u1 xor r_u2) when (r_s0 {cmp_s_op} r_s1) else
            (not r_u0);

  with r_sel select
    r_mux <= r_u0 when "00",
             r_u1 when "01",
             r_u2 when "10",
             r_comb when others;

  p_rtl : process(clk)
    variable v_addr    : integer := 0;
    variable v_acc     : unsigned({w - 1} downto 0) := (others => '0');
    variable v_persist : unsigned(15 downto 0) := to_unsigned(23, 16);
    variable v_h       : unsigned(30 downto 0) := (others => '0');
  begin
    if rising_edge(clk) then
{bram_rw}      if r_s0 {cmp_s_op} r_s1 then
        r_u1 <= {rand_u_expr(0)};
        r_s1 <= {rand_s_expr(0)};
      elsif r_u0 {cmp_u_op} r_u2 then
        r_u1 <= r_mux + to_unsigned(5, {w});
        r_s1 <= r_s1 - to_signed(3, {w_s});
      else
        r_u1 <= r_comb xor r_mux;
        r_s1 <= -r_s0;
      end if;

      case r_st is
{chr(10).join(case_arms)}
      end case;

{loop_body}      v_persist := v_persist + resize(r_u0, 16) + to_unsigned(1, 16);
      v_h := rotate_left(r_hash, 5) + resize(r_u0, 31);
      v_h := v_h xor resize(r_u1, 31) xor resize(r_u2, 31);
      v_h := v_h + resize(unsigned(r_s0), 31) + resize(unsigned(r_s1), 31);
      v_h := v_h xor resize(r_mux, 31) xor resize(v_persist, 31);
{to_mix}{bram_mix}{fn_mix}{red_mix}      r_hash <= v_h;
    end if;
  end process;

  p_tb : process
    variable v_line : line;
    variable v_hex8 : std_logic_vector(7 downto 0);
  begin
    for cyc in 1 to 64 loop
      wait until rising_edge(clk);
      wait for 1 ns;
      if (cyc mod 16) = 0 then
        v_hex8 := std_logic_vector(resize(r_u0, 8) sll 1) xor std_logic_vector(resize(r_u1, 8) sra 1);
        hwrite(v_line, v_hex8);
        assert t_state'image(r_st) /= "" severity failure;
        assert boolean'image(done) /= "" severity failure;
        report "HASH=" & integer'image(cyc) & ":" & integer'image(to_integer(r_hash)) & ":" & v_line.all;
        deallocate(v_line);
      end if;
    end loop;
    done <= true;
    wait;
  end process;
end architecture;
"""
    return top, vhdl, "core_rtl"


def _gen_wide_vec(design_idx: int, seed: int) -> tuple[str, str, str]:
    """Profile 2: Wide (>64-bit) unsigned & signed arithmetic, shifts, rotates, slices, resize, compares."""
    rng = random.Random(seed * 1_000_033 + design_idx * 104729 + 31)
    top = f"tb_wide_{design_idx:03d}"
    w = rng.choice([65, 72, 96, 128, 192, 256])
    ws = rng.choice([65, 72, 96, 128])
    half_mul = rng.choice([33, 40, 48, 64])
    half_mul = min(half_mul, w // 2)
    half_smul = min(rng.choice([33, 40, 48]), ws // 2)

    def rand_bits(n: int) -> str:
        return "".join(rng.choice("01") for _ in range(n))

    init_u0 = rand_bits(w)
    init_u1 = rand_bits(w)
    init_s0 = rand_bits(ws)
    init_s1 = rand_bits(ws)
    sh1 = rng.choice([0, 1, 7, 31, 63, 64, 65, w - 1, w])
    sh2 = rng.choice([1, 13, 32, 63, 64, w - 2])
    shs = rng.choice([0, 1, 7, 32, 63, 64, ws - 1])
    rot1 = rng.choice([1, 17, 63, 64, 65, w - 1])
    split = rng.choice([63, 64, min(65, w - 1), w // 2])
    split = max(1, min(w - 1, split))
    cmp_u = rng.choice(["<", "<=", ">", ">=", "=", "/="])
    cmp_s = rng.choice(["<", "<=", ">", ">=", "=", "/="])

    # Fold wide vectors in 31-bit chunks so every single bit affects r_hash
    fold_lines = []
    pos = 0
    while pos < w:
        hi = min(w - 1, pos + 30)
        fold_lines.append(f"      v_h := rotate_left(v_h, 3) xor resize(r_u0({hi} downto {pos}), 31);")
        fold_lines.append(f"      v_h := v_h + resize(r_u1({hi} downto {pos}), 31);")
        pos += 31
    pos = 0
    while pos < ws:
        hi = min(ws - 1, pos + 30)
        fold_lines.append(f"      v_h := rotate_left(v_h, 5) xor resize(unsigned(r_s0({hi} downto {pos})), 31);")
        fold_lines.append(f"      v_h := v_h + resize(unsigned(r_s1({hi} downto {pos})), 31);")
        pos += 31

    vhdl = f"""-- VHDLSmith v2 [wide_vec] (design={design_idx}, seed={seed}, w={w}, ws={ws})
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity {top} is end entity;

architecture sim of {top} is
  signal clk    : std_logic := '0';
  signal done   : boolean := false;
  signal r_u0   : unsigned({w - 1} downto 0) := "{init_u0}";
  signal r_u1   : unsigned({w - 1} downto 0) := "{init_u1}";
  signal r_u2   : unsigned({w - 1} downto 0) := (others => '0');
  signal r_s0   : signed({ws - 1} downto 0) := "{init_s0}";
  signal r_s1   : signed({ws - 1} downto 0) := "{init_s1}";
  signal r_hash : unsigned(30 downto 0) := to_unsigned(9876543, 31);
begin
  clk <= not clk after 5 ns when not done else '0';

  r_u2 <= (r_u0 + r_u1) when (r_u0 {cmp_u} r_u1) else
          (r_u0 - r_u1) when (r_s0 {cmp_s} r_s1) else
          (r_u0 xor rotate_left(r_u1, {rot1}));

  p_wide : process(clk)
    variable v_h   : unsigned(30 downto 0) := (others => '0');
    variable v_mul : unsigned({w - 1} downto 0) := (others => '0');
    variable v_sm  : signed({ws - 1} downto 0) := (others => '0');
    variable v_cat : unsigned({w - 1} downto 0) := (others => '0');
    variable v_nar : signed(31 downto 0) := (others => '0');
  begin
    if rising_edge(clk) then
      v_mul := resize(r_u0({half_mul - 1} downto 0) * r_u1({half_mul - 1} downto 0), {w});
      v_cat := r_u0({split - 1} downto 0) & r_u1({w - 1} downto {split});
      r_u0 <= (shift_left(r_u0, {sh1}) + shift_right(r_u1, {sh2})) xor v_mul;
      r_u1 <= rotate_right(v_cat, {rot1}) - r_u2 + to_unsigned(17, {w});

      v_sm := resize(r_s0({half_smul - 1} downto 0) * r_s1({half_smul - 1} downto 0), {ws});
      v_nar := resize(r_s0, 32);
      if r_s0 {cmp_s} r_s1 then
        r_s0 <= shift_right(r_s0, {shs}) + resize(v_nar, {ws}) + v_sm;
        r_s1 <= -r_s1;
      else
        r_s0 <= (abs r_s0) - shift_left(r_s1, {shs});
        r_s1 <= rotate_left(r_s1, {shs}) xor r_s0;
      end if;

      v_h := rotate_left(r_hash, 7);
{chr(10).join(fold_lines)}
      if (xor std_logic_vector(r_u0)) = '1' then v_h := v_h + to_unsigned(13, 31); end if;
      if (or std_logic_vector(r_s0)) = '1' then v_h := v_h + to_unsigned(29, 31); end if;
      r_hash <= v_h;
    end if;
  end process;

  p_tb : process
  begin
    for cyc in 1 to 40 loop
      wait until rising_edge(clk);
      wait for 1 ns;
      if (cyc mod 10) = 0 then
        report "HASH=" & integer'image(cyc) & ":" & integer'image(to_integer(r_hash));
      end if;
    end loop;
    done <= true;
    wait;
  end process;
end architecture;
"""
    return top, vhdl, "wide_vec"


def _gen_logic9_bus(design_idx: int, seed: int) -> tuple[str, str, str]:
    """Profile 3: Full 9-state IEEE 1164, multi-driver resolved buses, std_match, case?, to_x01/to_01/is_x."""
    rng = random.Random(seed * 1_000_037 + design_idx * 65537 + 53)
    top = f"tb_l9_{design_idx:03d}"
    states9 = ["'U'", "'X'", "'0'", "'1'", "'Z'", "'W'", "'L'", "'H'", "'-'"]
    w = rng.choice([6, 8, 12, 16])

    def rand_9vec(length: int) -> str:
        return '"' + "".join(rng.choice("UX01ZWLH-") for _ in range(length)) + '"'

    # Deterministic stimulus table of 16 9-state vectors for 3 concurrent bus drivers
    drv_a = [rand_9vec(w) for _ in range(16)]
    drv_b = [rand_9vec(w) for _ in range(16)]
    drv_c = [rand_9vec(w) for _ in range(16)]
    # Guaranteed-disjoint 4-bit case? patterns (IEEE 1076-2008 §10.9 forbids overlapping '-' choices!)
    b0 = rng.choice(["0", "1"])
    b1 = rng.choice(["0", "1"])
    pat_m0 = f'"00{b0}-"'
    pat_m1 = f'"01-{b1}"'
    pat_m2 = f'"1-{b0}{b1}"'

    vhdl = f"""-- VHDLSmith v2 [logic9_bus] (design={design_idx}, seed={seed}, w={w})
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity {top} is end entity;

architecture sim of {top} is
  type t_stim is array (0 to 15) of std_logic_vector({w - 1} downto 0);
  constant C_A : t_stim := ({", ".join(drv_a)});
  constant C_B : t_stim := ({", ".join(drv_b)});
  constant C_C : t_stim := ({", ".join(drv_c)});

  signal clk     : std_logic := '0';
  signal done    : boolean := false;
  signal step_i  : integer range 0 to 15 := 0;
  signal bus_res : std_logic_vector({w - 1} downto 0);
  signal bit_res : std_logic;
  signal v_and   : std_logic_vector({w - 1} downto 0) := (others => 'U');
  signal v_or    : std_logic_vector({w - 1} downto 0) := (others => 'U');
  signal v_xor   : std_logic_vector({w - 1} downto 0) := (others => 'U');
  signal v_not   : std_logic_vector({w - 1} downto 0) := (others => 'U');
  signal v_x01   : std_logic_vector({w - 1} downto 0) := (others => '0');
  signal v_01    : std_logic_vector({w - 1} downto 0) := (others => '0');
  signal r_hash  : unsigned(30 downto 0) := to_unsigned(5551212, 31);

  -- Exact 9-state code so every state U/X/0/1/Z/W/L/H/- is distinguished in hash!
  function l9_code(c : std_logic) return unsigned is
  begin
    case c is
      when 'U' => return to_unsigned(1, 31);
      when 'X' => return to_unsigned(2, 31);
      when '0' => return to_unsigned(3, 31);
      when '1' => return to_unsigned(4, 31);
      when 'Z' => return to_unsigned(5, 31);
      when 'W' => return to_unsigned(6, 31);
      when 'L' => return to_unsigned(7, 31);
      when 'H' => return to_unsigned(8, 31);
      when '-' => return to_unsigned(9, 31);
    end case;
  end function;

  function hash9(v : std_logic_vector) return unsigned is
    variable acc : unsigned(30 downto 0) := (others => '0');
  begin
    for i in v'range loop
      acc := rotate_left(acc, 4) + l9_code(v(i));
    end loop;
    return acc;
  end function;
begin
  clk <= not clk after 5 ns when not done else '0';

  -- Three concurrent drivers on resolved std_logic_vector & std_logic!
  p_drv_a : process(step_i)
  begin
    bus_res <= C_A(step_i);
    bit_res <= C_A(step_i)(0);
  end process;

  p_drv_b : process(step_i)
  begin
    bus_res <= C_B(step_i);
    bit_res <= C_B(step_i)(1);
  end process;

  p_drv_c : process(step_i)
  begin
    if (step_i mod 2) = 0 then
      bus_res <= C_C(step_i);
      bit_res <= C_C(step_i)(2);
    else
      bus_res <= (others => 'Z');
      bit_res <= 'Z';
    end if;
  end process;

  v_and <= bus_res and C_A(step_i);
  v_or  <= bus_res or C_B(step_i);
  v_xor <= bus_res xor C_C(step_i);
  v_not <= not bus_res;
  v_x01 <= to_x01(bus_res);
  v_01  <= to_01(bus_res, '0');

  p_check : process(clk)
    variable v_h   : unsigned(30 downto 0) := (others => '0');
    variable nib   : std_logic_vector(3 downto 0);
    variable c_tag : unsigned(30 downto 0);
  begin
    if rising_edge(clk) then
      nib := v_01(3 downto 0);
      c_tag := (others => '0');
      case? nib is
        when {pat_m0} => c_tag := to_unsigned(101, 31);
        when {pat_m1} => c_tag := to_unsigned(202, 31);
        when {pat_m2} => c_tag := to_unsigned(303, 31);
        when others   => c_tag := to_unsigned(404, 31);
      end case?;

      v_h := rotate_left(r_hash, 5);
      v_h := v_h xor hash9(bus_res) xor hash9(v_and) xor hash9(v_or);
      v_h := v_h + hash9(v_xor) + hash9(v_not) + hash9(v_x01) + hash9(v_01);
      v_h := v_h + l9_code(bit_res) + c_tag;
      if is_x(bus_res) then v_h := v_h + to_unsigned(71, 31); end if;
      if is_x(bit_res) then v_h := v_h + to_unsigned(83, 31); end if;
      if std_match(nib, {pat_m0}) then v_h := v_h + to_unsigned(97, 31); end if;
      if std_match(bus_res(3 downto 0), {pat_m1}) then v_h := v_h + to_unsigned(113, 31); end if;

      r_hash <= v_h;
      if step_i = 15 then
        step_i <= 0;
      else
        step_i <= step_i + 1;
      end if;
    end if;
  end process;

  p_tb : process
  begin
    for cyc in 1 to 32 loop
      wait until rising_edge(clk);
      wait for 1 ns;
      if (cyc mod 8) = 0 then
        report "HASH=" & integer'image(cyc) & ":" & integer'image(to_integer(r_hash));
      end if;
    end loop;
    done <= true;
    wait;
  end process;
end architecture;
"""
    return top, vhdl, "logic9_bus"


def _gen_multi_clk_timing(design_idx: int, seed: int) -> tuple[str, str, str]:
    """Profile 4: Coprime dual-clock CDC, inertial vs reject-inertial vs transport delays, wait for 0 ns."""
    rng = random.Random(seed * 1_000_039 + design_idx * 31337 + 71)
    top = f"tb_clk_{design_idx:03d}"
    ha = rng.choice([5, 7, 9])
    hb = rng.choice([8, 11, 13])
    if ha == hb:
        hb += 4
    w = rng.choice([6, 8, 12])
    init_a = rng.randint(1, (1 << w) - 1)
    d_inert = rng.choice([6, 8, 10])
    d_rej = max(2, d_inert // 2)
    d_trans = rng.choice([5, 7, 9])

    vhdl = f"""-- VHDLSmith v2 [multi_clk_timing] (design={design_idx}, seed={seed}, ha={ha}ns, hb={hb}ns)
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity {top} is end entity;

architecture sim of {top} is
  signal clk_a    : std_logic := '0';
  signal clk_b    : std_logic := '0';
  signal done     : boolean := false;
  signal cnt_a    : unsigned({w - 1} downto 0) := to_unsigned({init_a}, {w});
  signal gray_a   : std_logic_vector({w - 1} downto 0) := (others => '0');
  signal sync1_b  : std_logic_vector({w - 1} downto 0) := (others => '0');
  signal sync2_b  : std_logic_vector({w - 1} downto 0) := (others => '0');
  signal acc_b    : unsigned(30 downto 0) := to_unsigned(314159, 31);

  -- Inertial, reject-inertial, transport & delta-cascade signals
  signal src_pulse : std_logic := '0';
  signal sig_inert : std_logic := '0';
  signal sig_rejin : std_logic := '0';
  signal sig_trans : std_logic := '0';
  signal d0        : unsigned(7 downto 0) := x"01";
  signal d1        : unsigned(7 downto 0) := x"00";
  signal d2        : unsigned(7 downto 0) := x"00";
  signal d_obs     : unsigned(7 downto 0) := x"00";
begin
  clk_a <= not clk_a after {ha} ns when not done else '0';
  clk_b <= not clk_b after {hb} ns when not done else '0';

  -- Domain A: Gray-code counter
  p_dom_a : process(clk_a)
    variable nxt : unsigned({w - 1} downto 0);
  begin
    if rising_edge(clk_a) then
      nxt := cnt_a + to_unsigned(1, {w});
      cnt_a <= nxt;
      gray_a <= std_logic_vector(nxt xor shift_right(nxt, 1));
    end if;
  end process;

  -- Domain B: 2-FF synchronizer + accumulator sampling delayed lines too
  p_dom_b : process(clk_b)
    variable v_h : unsigned(30 downto 0);
  begin
    if rising_edge(clk_b) then
      sync1_b <= gray_a;
      sync2_b <= sync1_b;
      v_h := rotate_left(acc_b, 3) xor resize(unsigned(sync2_b), 31) xor resize(d_obs, 31);
      if sig_inert = '1' then v_h := v_h + to_unsigned(11, 31); end if;
      if sig_rejin = '1' then v_h := v_h + to_unsigned(23, 31); end if;
      if sig_trans = '1' then v_h := v_h + to_unsigned(47, 31); end if;
      acc_b <= v_h;
    end if;
  end process;

  -- Inertial vs reject-inertial vs transport delay lines
  sig_inert <= src_pulse after {d_inert} ns;
  sig_rejin <= reject {d_rej} ns inertial src_pulse after {d_inert} ns;
  sig_trans <= transport src_pulse after {d_trans} ns;

  -- Glitch generator with pulses shorter than d_rej, between d_rej & d_inert, and longer than d_inert
  p_glitch : process
  begin
    wait for 10 ns;
    -- Narrow glitch (1 ns < d_rej): rejected by both inertial and reject-inertial, preserved by transport!
    src_pulse <= '1'; wait for 1 ns; src_pulse <= '0'; wait for 20 ns;
    -- Medium pulse (d_rej + 1 ns < d_inert): rejected by default inertial, passed by reject-inertial & transport!
    src_pulse <= '1'; wait for {d_rej + 1} ns; src_pulse <= '0'; wait for 20 ns;
    -- Wide pulse (d_inert + 4 ns): passed by all three!
    src_pulse <= '1'; wait for {d_inert + 4} ns; src_pulse <= '0'; wait for 20 ns;
    -- Back-to-back pulses testing transport queue & inertial preemption
    src_pulse <= '1'; wait for 2 ns; src_pulse <= '0'; wait for 2 ns;
    src_pulse <= '1'; wait for {d_inert + 3} ns; src_pulse <= '0';
    wait;
  end process;

  -- Zero-delay delta cascade (`wait for 0 ns`)
  d1 <= d0 + x"05";
  d2 <= d1 xor x"A5";

  p_delta : process
  begin
    for k in 1 to 6 loop
      wait for 25 ns;
      d0 <= d0 + to_unsigned(k * 3, 8);
      wait for 0 ns; -- delta 1: d0 updated, d1 scheduled
      wait for 0 ns; -- delta 2: d1 updated, d2 scheduled
      wait for 0 ns; -- delta 3: d2 updated!
      d_obs <= d0 xor d1 xor d2;
    end loop;
    wait;
  end process;

  p_tb : process
  begin
    for cyc in 1 to 32 loop
      wait until rising_edge(clk_b);
      wait for 1 ns;
      if (cyc mod 8) = 0 then
        report "HASH=" & integer'image(cyc) & ":" & integer'image(to_integer(acc_b));
      end if;
    end loop;
    done <= true;
    wait;
  end process;
end architecture;
"""
    return top, vhdl, "multi_clk_timing"


def _gen_hier_types(design_idx: int, seed: int) -> tuple[str, str, str]:
    """Profile 5: Multi-entity hierarchy, for-generate, records, 2D arrays, non-zero-based ranges."""
    rng = random.Random(seed * 1_000_081 + design_idx * 49999 + 97)
    top = f"tb_hier_{design_idx:03d}"
    pkg = f"pkg_hier_{design_idx:03d}"
    child = f"lane_hier_{design_idx:03d}"
    n_lanes = rng.choice([2, 3, 4])
    lo_idx = rng.choice([2, 4, 5])
    w = rng.choice([8, 12, 16])
    hi_idx = lo_idx + w - 1
    up_lo = rng.choice([1, 3])
    up_hi = up_lo + 7
    k_seed = rng.randint(1, 250)

    vhdl = f"""-- VHDLSmith v2 [hier_types] (design={design_idx}, seed={seed}, lanes={n_lanes}, range={hi_idx} downto {lo_idx})
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package {pkg} is
  subtype t_nz_vec is unsigned({hi_idx} downto {lo_idx});
  subtype t_up_vec is std_logic_vector({up_lo} to {up_hi});
  type t_pkt is record
    valid : std_logic;
    tag   : unsigned(3 downto 0);
    data  : t_nz_vec;
  end record;
  type t_pkt_arr is array (0 to {n_lanes - 1}) of t_pkt;
  type t_mat2d is array (0 to 3, 0 to 3) of unsigned(7 downto 0);
end package;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.{pkg}.all;

entity {child} is
  generic (
    G_LANE : integer := 0;
    G_BIAS : integer := 7
  );
  port (
    clk   : in  std_logic;
    i_pkt : in  t_pkt;
    o_pkt : out t_pkt;
    o_up  : out t_up_vec
  );
end entity;

architecture rtl of {child} is
  signal r_acc : t_nz_vec := to_unsigned(G_BIAS + G_LANE * 11, t_nz_vec'length);
  signal r_tag : unsigned(3 downto 0) := to_unsigned(G_LANE, 4);
  signal r_vld : std_logic := '0';
  signal r_up  : t_up_vec := (others => '0');
begin
  o_pkt.valid <= r_vld;
  o_pkt.tag   <= r_tag;
  o_pkt.data  <= r_acc;
  o_up        <= r_up;

  process(clk)
    variable v_tmp : t_nz_vec;
  begin
    if rising_edge(clk) then
      r_vld <= i_pkt.valid;
      if i_pkt.valid = '1' then
        v_tmp := (r_acc + i_pkt.data) xor to_unsigned(G_BIAS + G_LANE * 5, t_nz_vec'length);
        r_acc <= rotate_left(v_tmp, (G_LANE mod 3) + 1);
        r_tag <= i_pkt.tag + to_unsigned(G_LANE + 1, 4);
        r_up  <= std_logic_vector(v_tmp({lo_idx + 7} downto {lo_idx}));
      else
        r_acc <= r_acc xor to_unsigned(3, t_nz_vec'length);
      end if;
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.{pkg}.all;

entity {top} is end entity;

architecture sim of {top} is
  signal clk     : std_logic := '0';
  signal done    : boolean := false;
  signal in_pkts : t_pkt_arr := (others => (valid => '0', tag => (others => '0'), data => (others => '0')));
  signal out_pkts: t_pkt_arr;
  type t_up_arr is array (0 to {n_lanes - 1}) of t_up_vec;
  signal out_ups : t_up_arr;
  signal r_hash  : unsigned(30 downto 0) := to_unsigned(777333, 31);
begin
  clk <= not clk after 5 ns when not done else '0';

  gen_lanes : for g in 0 to {n_lanes - 1} generate
    u_lane : entity work.{child}
      generic map (G_LANE => g, G_BIAS => {k_seed} + g * 13)
      port map (
        clk   => clk,
        i_pkt => in_pkts(g),
        o_pkt => out_pkts(g),
        o_up  => out_ups(g)
      );
  end generate;

  p_ctrl : process(clk)
    variable v_mat : t_mat2d := (others => (others => x"01"));
    variable v_h   : unsigned(30 downto 0);
    variable v_r   : integer range 0 to 3;
    variable v_c   : integer range 0 to 3;
    variable v_cyc : integer := 0;
  begin
    if rising_edge(clk) then
      v_cyc := v_cyc + 1;
      for g in 0 to {n_lanes - 1} loop
        in_pkts(g).valid <= '1' when ((v_cyc + g) mod 3) /= 0 else '0';
        in_pkts(g).tag   <= to_unsigned((v_cyc + g * 3) mod 16, 4);
        in_pkts(g).data  <= to_unsigned((v_cyc * 17 + g * 29 + {k_seed}) mod (2**8), t_nz_vec'length);
      end loop;

      v_r := v_cyc mod 4;
      v_c := (v_cyc / 4) mod 4;
      v_mat(v_r, v_c) := v_mat(v_r, v_c) + resize(out_pkts(0).data({lo_idx + 7} downto {lo_idx}), 8);

      v_h := rotate_left(r_hash, 4) xor resize(v_mat(v_r, v_c), 31);
      for g in 0 to {n_lanes - 1} loop
        if out_pkts(g).valid = '1' then
          v_h := v_h + resize(out_pkts(g).data, 31) + resize(out_pkts(g).tag, 31);
          v_h := v_h xor resize(unsigned(out_ups(g)({up_lo} to {up_lo + 3})), 31);
        end if;
      end loop;
      r_hash <= v_h;
    end if;
  end process;

  p_tb : process
  begin
    for cyc in 1 to 40 loop
      wait until rising_edge(clk);
      wait for 1 ns;
      if (cyc mod 10) = 0 then
        report "HASH=" & integer'image(cyc) & ":" & integer'image(to_integer(r_hash));
      end if;
    end loop;
    done <= true;
    wait;
  end process;
end architecture;
"""
    return top, vhdl, "hier_types"


def generate_vhdlsmith(design_idx: int, seed: int, profile: str = "all") -> tuple[str, str, str]:
    """Generate a deterministic VHDLSmith v2 design. Returns `(top, vhdl_src, profile_name)`."""
    if profile == "all":
        chosen = VHDLSMITH_PROFILES[design_idx % len(VHDLSMITH_PROFILES)]
    else:
        chosen = profile
    if chosen == "core_rtl":
        return _gen_core_rtl(design_idx, seed)
    if chosen == "wide_vec":
        return _gen_wide_vec(design_idx, seed)
    if chosen == "logic9_bus":
        return _gen_logic9_bus(design_idx, seed)
    if chosen == "multi_clk_timing":
        return _gen_multi_clk_timing(design_idx, seed)
    if chosen == "hier_types":
        return _gen_hier_types(design_idx, seed)
    raise ValueError(f"unknown profile: {chosen}")


# =============================================================================
# 4-Way Simulator Runners (Forkline, Questa 2025.2, NVC, GHDL)
# =============================================================================


def run_forkline(
    forkline_bin: str,
    vhds: list[Path],
    top: str,
    stop: str,
    verify_vm: bool,
    vcd_path: Path | None = None,
) -> tuple[bool, list[str], str]:
    env = os.environ.copy()
    if verify_vm:
        env["FORKLINE_VERIFY_VM"] = "1"
    else:
        env.pop("FORKLINE_VERIFY_VM", None)
    cmd = [forkline_bin, "sim", "--top", top, "--stop", stop]
    if vcd_path is not None:
        cmd += ["--wave", str(vcd_path)]
    cmd += [str(v) for v in vhds]
    p = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=45)
    out = p.stdout + "\n" + p.stderr
    return p.returncode == 0, HASH_RE.findall(out), out


def run_nvc(
    nvc_bin: str,
    vhds: list[Path],
    top: str,
    stop: str,
    workdir: Path,
    vcd_path: Path | None = None,
) -> tuple[bool, list[str], str]:
    wd = workdir / f"nvc_{top}_{uuid.uuid4().hex[:6]}"
    wd.mkdir(parents=True, exist_ok=True)
    cmd_a = [nvc_bin, "--std=08", f"--work={wd / 'work'}", "-a"] + [str(v) for v in vhds]
    pa = subprocess.run(cmd_a, capture_output=True, text=True, cwd=wd, timeout=45)
    if pa.returncode != 0:
        return False, [], f"[nvc -a fail]\n{pa.stdout}\n{pa.stderr}"
    cmd_e = [nvc_bin, "--std=08", f"--work={wd / 'work'}", "-e", top]
    pe = subprocess.run(cmd_e, capture_output=True, text=True, cwd=wd, timeout=45)
    if pe.returncode != 0:
        return False, [], f"[nvc -e fail]\n{pe.stdout}\n{pe.stderr}"
    cmd_r = [nvc_bin, "--std=08", f"--work={wd / 'work'}", "-r", top, f"--stop-time={stop}", "--exit-severity=error"]
    if vcd_path is not None:
        cmd_r += ["--format=vcd", f"--wave={vcd_path}"]
    pr = subprocess.run(cmd_r, capture_output=True, text=True, cwd=wd, timeout=45)
    out = pr.stdout + "\n" + pr.stderr
    return pr.returncode == 0, HASH_RE.findall(out), out


def run_ghdl(
    ghdl_bin: str,
    vhds: list[Path],
    top: str,
    stop: str,
    workdir: Path,
    vcd_path: Path | None = None,
) -> tuple[bool, list[str], str]:
    wd = workdir / f"ghdl_{top}_{uuid.uuid4().hex[:6]}"
    wd.mkdir(parents=True, exist_ok=True)
    for vhd in vhds:
        pa = subprocess.run([ghdl_bin, "-a", "--std=08", str(vhd)], capture_output=True, text=True, cwd=wd, timeout=45)
        if pa.returncode != 0:
            return False, [], f"[ghdl -a fail]\n{pa.stdout}\n{pa.stderr}"
    pe = subprocess.run([ghdl_bin, "-e", "--std=08", top], capture_output=True, text=True, cwd=wd, timeout=45)
    if pe.returncode != 0:
        return False, [], f"[ghdl -e fail]\n{pe.stdout}\n{pe.stderr}"
    cmd_r = [ghdl_bin, "-r", "--std=08", top, f"--stop-time={stop}", "--assert-level=error"]
    if vcd_path is not None:
        cmd_r.append(f"--vcd={vcd_path}")
    pr = subprocess.run(cmd_r, capture_output=True, text=True, cwd=wd, timeout=45)
    out = pr.stdout + "\n" + pr.stderr
    return pr.returncode == 0, HASH_RE.findall(out), out


def run_questa(
    questa_vsim: str,
    lic: str | None,
    vhds: list[Path],
    top: str,
    stop: str,
    workdir: Path,
    vcd_path: Path | None = None,
) -> tuple[bool, list[str], str]:
    qdir = Path(questa_vsim).parent
    vlib = str(qdir / ("vlib.exe" if os.name == "nt" else "vlib"))
    vcom = str(qdir / ("vcom.exe" if os.name == "nt" else "vcom"))
    wd = workdir / f"questa_{top}_{uuid.uuid4().hex[:6]}"
    wd.mkdir(parents=True, exist_ok=True)
    env = questa_env(lic)

    pl = subprocess.run([vlib, "work"], capture_output=True, text=True, cwd=wd, env=env, timeout=30)
    if pl.returncode != 0:
        return False, [], f"[questa vlib fail]\n{pl.stdout}\n{pl.stderr}"
    pc = subprocess.run(
        [vcom, "-2008", "-quiet", "-work", "work"] + [str(v) for v in vhds],
        capture_output=True, text=True, cwd=wd, env=env, timeout=45,
    )
    if pc.returncode != 0:
        return False, [], f"[questa vcom fail]\n{pc.stdout}\n{pc.stderr}"

    do_lines = [
        "onerror {quit -code 1 -f}",
        "onbreak {quit -code 1 -f}",
        "set BreakOnAssertion 2",
    ]
    if vcd_path is not None:
        vcd_tcl = str(vcd_path).replace("\\", "/")
        do_lines.append(f'vcd file "{vcd_tcl}"')
        do_lines.append("vcd add -r /*")
    do_lines.append(f"run {stop}")
    if vcd_path is not None:
        do_lines.append("vcd flush")
    do_lines.append("quit -code 0 -f")
    do_file = wd / "run.do"
    do_file.write_text("\n".join(do_lines) + "\n", encoding="utf-8")

    cmd = [questa_vsim, "-c", "-quiet", "-t", "1ps"]
    if vcd_path is not None:
        cmd.append("-voptargs=+acc")
    cmd += ["-do", str(do_file), f"work.{top}"]
    with QUESTA_LOCK:
        ps = subprocess.run(cmd, capture_output=True, text=True, cwd=wd, env=env, timeout=60)
    out = ps.stdout + "\n" + ps.stderr
    has_err = ("** Error:" in out) or ("** Fatal:" in out) or ("** Failure:" in out)
    ok = (ps.returncode == 0) and (not has_err)
    return ok, HASH_RE.findall(out), out


def run_forkline_check(forkline_bin: str, vhd: Path, top: str) -> tuple[bool, bool, str]:
    p = subprocess.run(
        [forkline_bin, "check", "--top", top, str(vhd)],
        capture_output=True, text=True, timeout=30,
    )
    out = p.stdout + "\n" + p.stderr
    panicked = "panicked at" in out or p.returncode < 0
    return p.returncode == 0, panicked, out


def run_nvc_check(nvc_bin: str, vhd: Path, top: str, workdir: Path) -> tuple[bool, str]:
    wd = workdir / f"nvc_neg_{top}_{uuid.uuid4().hex[:6]}"
    wd.mkdir(parents=True, exist_ok=True)
    p = subprocess.run(
        [nvc_bin, "--std=08", "-a", str(vhd), "-e", top],
        capture_output=True, text=True, cwd=wd, timeout=30,
    )
    return p.returncode == 0, p.stdout + "\n" + p.stderr


def run_ghdl_check(ghdl_bin: str, vhd: Path, top: str, workdir: Path) -> tuple[bool, str]:
    wd = workdir / f"ghdl_neg_{top}_{uuid.uuid4().hex[:6]}"
    wd.mkdir(parents=True, exist_ok=True)
    pa = subprocess.run([ghdl_bin, "-a", "--std=08", str(vhd)], capture_output=True, text=True, cwd=wd, timeout=30)
    if pa.returncode != 0:
        return False, pa.stdout + "\n" + pa.stderr
    pe = subprocess.run([ghdl_bin, "-e", "--std=08", top], capture_output=True, text=True, cwd=wd, timeout=30)
    return pe.returncode == 0, pe.stdout + "\n" + pe.stderr


def run_questa_check(questa_vsim: str, lic: str | None, vhd: Path, top: str, workdir: Path) -> tuple[bool, str]:
    qdir = Path(questa_vsim).parent
    vlib = str(qdir / ("vlib.exe" if os.name == "nt" else "vlib"))
    vcom = str(qdir / ("vcom.exe" if os.name == "nt" else "vcom"))
    wd = workdir / f"questa_neg_{top}_{uuid.uuid4().hex[:6]}"
    wd.mkdir(parents=True, exist_ok=True)
    env = questa_env(lic)
    subprocess.run([vlib, "work"], capture_output=True, text=True, cwd=wd, env=env, timeout=30)
    pc = subprocess.run([vcom, "-2008", "-quiet", "-work", "work", str(vhd)], capture_output=True, text=True, cwd=wd, env=env, timeout=30)
    if pc.returncode != 0:
        return False, pc.stdout + "\n" + pc.stderr
    do_file = wd / "elab.do"
    do_file.write_text("onerror {quit -code 1 -f}\nquit -code 0 -f\n", encoding="utf-8")
    with QUESTA_LOCK:
        ps = subprocess.run(
            [questa_vsim, "-c", "-quiet", "-do", str(do_file), f"work.{top}"],
            capture_output=True, text=True, cwd=wd, env=env, timeout=45,
        )
    out = ps.stdout + "\n" + ps.stderr
    ok = (ps.returncode == 0) and ("** Error:" not in out) and ("** Fatal:" not in out)
    return ok, out


# =============================================================================
# Automatic Delta-Debugging Shrinker (for failing VHDLSmith reproducers)
# =============================================================================


def shrink_vhdl_reproducer(
    src: str,
    top: str,
    reproduces_fn,
    max_rounds: int = 3,
) -> str:
    """
    Line-oriented ddmin shrinker: removes non-structural lines (assignments, `if`/`report`
    statements, comments) while preserving the failure condition reported by `reproduces_fn(candidate_src)`.
    """
    lines = src.splitlines(keepends=True)

    def can_drop(line: str) -> bool:
        s = line.strip().lower()
        if not s:
            return True
        if s.startswith("--"):
            return True
        # Never drop structural delimiters that would break syntax in bulk
        for kw in ("library ", "use ", "entity ", "end entity", "architecture ", "end architecture",
                   "package ", "end package", "begin", "process", "end process", "if ", "elsif ",
                   "else", "end if", "case", "end case", "when ", "for ", "end loop", "function ",
                   "end function", "record", "end record", "generic", "port", "generate", "end generate",
                   "done <=", "wait;"):
            if s.startswith(kw):
                return False
        # Candidate droppable single-line statements (signal/var assigns ending in `;`)
        return s.endswith(";") and ("<=" in s or ":=" in s)

    droppable_idxs = [i for i, l in enumerate(lines) if can_drop(l)]
    if not droppable_idxs:
        return src

    kept = set(range(len(lines)))

    def test_without(drop_set: set[int]) -> bool:
        cand = "".join(lines[i] for i in range(len(lines)) if i in kept and i not in drop_set)
        return reproduces_fn(cand)

    for _ in range(max_rounds):
        changed = False
        active = [i for i in droppable_idxs if i in kept]
        if not active:
            break
        gran = max(1, len(active) // 2)
        while gran >= 1:
            idx = 0
            while idx < len(active):
                chunk = set(active[idx:idx + gran])
                if chunk and test_without(chunk):
                    kept -= chunk
                    active = [i for i in active if i not in chunk]
                    changed = True
                else:
                    idx += gran
            gran //= 2
        if not changed:
            break

    return "".join(lines[i] for i in range(len(lines)) if i in kept)


# =============================================================================
# Negative & Runtime-Trap Suites
# =============================================================================


def generate_negative_cases(seed: int) -> list[tuple[str, str, str]]:
    """Curated + fuzz-mutated illegal VHDL-2008 cases that reference simulators reject at compile/elab."""
    cases: list[tuple[str, str, str]] = [
        ("neg_undecl_rhs", "neg_e01",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e01 is port (o : out std_logic); end entity;\n"
         "architecture a of neg_e01 is begin o <= ghost_sig; end architecture;\n"),
        ("neg_undecl_type", "neg_e02",
         "entity neg_e02 is end entity;\n"
         "architecture a of neg_e02 is signal s : no_such_type; begin end architecture;\n"),
        ("neg_undecl_fn", "neg_e03",
         "entity neg_e03 is end entity;\n"
         "architecture a of neg_e03 is signal s : integer; begin s <= no_such_fn(1); end architecture;\n"),
        ("neg_undecl_proc", "neg_e04",
         "entity neg_e04 is end entity;\n"
         "architecture a of neg_e04 is begin process begin no_such_proc(1); wait; end process; end architecture;\n"),
        ("neg_bad_field", "neg_e05",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e05 is end entity;\n"
         "architecture a of neg_e05 is type t_r is record v : std_logic; end record;\n"
         "signal r : t_r; signal o : std_logic; begin o <= r.missing; end architecture;\n"),
        ("neg_write_in_port", "neg_e06",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e06 is port (i_x : in std_logic); end entity;\n"
         "architecture a of neg_e06 is begin i_x <= '1'; end architecture;\n"),
        ("neg_write_in_port_bit", "neg_e07",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e07 is port (i_v : in std_logic_vector(3 downto 0)); end entity;\n"
         "architecture a of neg_e07 is begin i_v(0) <= '1'; end architecture;\n"),
        ("neg_write_const", "neg_e08",
         "entity neg_e08 is end entity;\n"
         "architecture a of neg_e08 is constant C : integer := 1;\n"
         "begin process begin C := 2; wait; end process; end architecture;\n"),
        ("neg_write_loop_var", "neg_e09",
         "entity neg_e09 is end entity;\n"
         "architecture a of neg_e09 is begin process begin for i in 0 to 3 loop i := i + 1; end loop; wait; end process; end architecture;\n"),
        ("neg_sig_assign_var", "neg_e10",
         "entity neg_e10 is end entity;\n"
         "architecture a of neg_e10 is begin process variable v : integer := 0; begin v <= 1; wait; end process; end architecture;\n"),
        ("neg_var_assign_sig", "neg_e11",
         "entity neg_e11 is end entity;\n"
         "architecture a of neg_e11 is signal s : integer := 0; begin process begin s := 1; wait; end process; end architecture;\n"),
        ("neg_unmapped_in_port", "neg_e12",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_c12 is port (a : in std_logic; b : in std_logic); end entity;\n"
         "architecture rtl of neg_c12 is begin end architecture;\n"
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e12 is end entity;\n"
         "architecture a of neg_e12 is signal s : std_logic := '0'; begin u0 : entity work.neg_c12 port map (a => s); end architecture;\n"),
        ("neg_in_to_child_out", "neg_e13",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_c13 is port (o : out std_logic); end entity;\n"
         "architecture rtl of neg_c13 is begin o <= '1'; end architecture;\n"
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e13 is port (i_x : in std_logic); end entity;\n"
         "architecture a of neg_e13 is begin u0 : entity work.neg_c13 port map (o => i_x); end architecture;\n"),
        ("neg_const_in_sens", "neg_e14",
         "entity neg_e14 is end entity;\n"
         "architecture a of neg_e14 is constant C : integer := 1; signal s : integer;\n"
         "begin process(C) begin s <= C; end process; end architecture;\n"),
        ("neg_int_to_slv", "neg_e15",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e15 is end entity;\n"
         "architecture a of neg_e15 is signal s : std_logic_vector(7 downto 0); begin s <= 42; end architecture;\n"),
        ("neg_uns_to_slv", "neg_e16",
         "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;\n"
         "entity neg_e16 is end entity;\n"
         "architecture a of neg_e16 is signal u : unsigned(7 downto 0) := (others => '0'); signal s : std_logic_vector(7 downto 0);\n"
         "begin s <= u; end architecture;\n"),
        ("neg_sgn_to_uns", "neg_e17",
         "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;\n"
         "entity neg_e17 is end entity;\n"
         "architecture a of neg_e17 is signal sg : signed(7 downto 0) := (others => '0'); signal u : unsigned(7 downto 0);\n"
         "begin u <= sg; end architecture;\n"),
        ("neg_if_cond_int", "neg_e18",
         "entity neg_e18 is end entity;\n"
         "architecture a of neg_e18 is signal x, y : integer := 0;\n"
         "begin process(x) begin if x then y <= 1; end if; end process; end architecture;\n"),
        ("neg_if_cond_slv", "neg_e19",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e19 is end entity;\n"
         "architecture a of neg_e19 is signal v : std_logic_vector(3 downto 0) := \"0001\"; signal y : std_logic;\n"
         "begin process(v) begin if v then y <= '1'; end if; end process; end architecture;\n"),
        ("neg_slv_plus_slv", "neg_e20",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e20 is end entity;\n"
         "architecture a of neg_e20 is signal x, y, z : std_logic_vector(7 downto 0) := (others => '0');\n"
         "begin z <= x + y; end architecture;\n"),
        ("neg_uns_plus_sgn", "neg_e21",
         "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;\n"
         "entity neg_e21 is end entity;\n"
         "architecture a of neg_e21 is signal u : unsigned(7 downto 0) := (others => '0'); signal sg : signed(7 downto 0) := (others => '0'); signal z : unsigned(7 downto 0);\n"
         "begin z <= u + sg; end architecture;\n"),
        ("neg_not_int", "neg_e22",
         "entity neg_e22 is end entity;\n"
         "architecture a of neg_e22 is signal x, z : integer := 0; begin z <= not x; end architecture;\n"),
        ("neg_neg_unsigned", "neg_e23",
         "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;\n"
         "entity neg_e23 is end entity;\n"
         "architecture a of neg_e23 is signal u, z : unsigned(7 downto 0) := (others => '0'); begin z <= -u; end architecture;\n"),
        ("neg_cast_int_slv", "neg_e24",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e24 is end entity;\n"
         "architecture a of neg_e24 is signal z : std_logic_vector(7 downto 0); begin z <= std_logic_vector(42); end architecture;\n"),
        ("neg_width_lit", "neg_e25",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e25 is end entity;\n"
         "architecture a of neg_e25 is signal s8 : std_logic_vector(7 downto 0); begin s8 <= \"1010\"; end architecture;\n"),
        ("neg_width_hex", "neg_e26",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e26 is end entity;\n"
         "architecture a of neg_e26 is signal s8 : std_logic_vector(7 downto 0); begin s8 <= x\"FFFF\"; end architecture;\n"),
        ("neg_width_port", "neg_e27",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_c27 is port (d : in std_logic_vector(7 downto 0)); end entity;\n"
         "architecture rtl of neg_c27 is begin end architecture;\n"
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e27 is end entity;\n"
         "architecture a of neg_e27 is signal w : std_logic_vector(15 downto 0) := (others => '0');\n"
         "begin u0 : entity work.neg_c27 port map (d => w); end architecture;\n"),
        ("neg_case_dup", "neg_e28",
         "entity neg_e28 is end entity;\n"
         "architecture a of neg_e28 is signal x, y : integer := 0;\n"
         "begin process(x) begin case x is when 1 => y <= 1; when 1 => y <= 2; when others => y <= 0; end case; end process; end architecture;\n"),
        ("neg_case_non_exh_enum", "neg_e29",
         "entity neg_e29 is end entity;\n"
         "architecture a of neg_e29 is type t_s is (S0, S1, S2); signal s : t_s := S0; signal y : integer;\n"
         "begin process(s) begin case s is when S0 => y <= 0; when S1 => y <= 1; end case; end process; end architecture;\n"),
        ("neg_case_non_exh_slv", "neg_e30",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e30 is end entity;\n"
         "architecture a of neg_e30 is signal s : std_logic_vector(1 downto 0) := \"00\"; signal y : std_logic;\n"
         "begin process(s) begin case s is when \"00\" => y <= '0'; when \"01\" => y <= '1'; when \"10\" => y <= '1'; when \"11\" => y <= '0'; end case; end process; end architecture;\n"),
        ("neg_case_others_first", "neg_e31",
         "entity neg_e31 is end entity;\n"
         "architecture a of neg_e31 is signal x, y : integer := 0;\n"
         "begin process(x) begin case x is when others => y <= 0; when 1 => y <= 1; end case; end process; end architecture;\n"),
        ("neg_multidrv_sul", "neg_e32",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e32 is end entity;\n"
         "architecture a of neg_e32 is signal u : std_ulogic; begin u <= '0'; u <= '1'; end architecture;\n"),
        ("neg_multidrv_bit", "neg_e33",
         "entity neg_e33 is end entity;\n"
         "architecture a of neg_e33 is signal b : bit; begin p1 : process begin b <= '0'; wait; end process; p2 : process begin b <= '1'; wait; end process; end architecture;\n"),
        ("neg_multidrv_int", "neg_e34",
         "entity neg_e34 is end entity;\n"
         "architecture a of neg_e34 is signal n : integer; begin n <= 1; n <= 2; end architecture;\n"),
        ("neg_multidrv_overlap", "neg_e35",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e35 is end entity;\n"
         "architecture a of neg_e35 is signal v : std_ulogic_vector(3 downto 0); begin v(3 downto 1) <= \"101\"; v(1 downto 0) <= \"01\"; end architecture;\n"),
        ("neg_mod_unary_minus", "neg_e36",
         "entity neg_e36 is end entity;\n"
         "architecture a of neg_e36 is constant C : integer := 5 mod -3; begin end architecture;\n"),
        ("neg_ambig_concat_eq", "neg_e37",
         "library ieee; use ieee.std_logic_1164.all;\n"
         "entity neg_e37 is end entity;\n"
         "architecture a of neg_e37 is signal b : boolean; begin b <= (\"01\" & \"10\") = \"0110\"; end architecture;\n"),
        ("neg_intra_file_fwd_pkg", "neg_e38",
         "use work.pkg_fwd_38.all;\n"
         "entity neg_e38 is end entity;\n"
         "architecture a of neg_e38 is signal x : integer := C_FWD; begin end architecture;\n"
         "package pkg_fwd_38 is constant C_FWD : integer := 7; end package;\n"),
    ]
    rng = random.Random(seed * 7919 + 31337)
    mutations = [
        ("undecl", lambda s: s.replace("r_u0 <= ", "r_u0 <= ghost_fuzz_sig + ", 1)),
        ("var_sig_swap", lambda s: s.replace("r_u0 <= ", "r_u0 := ", 1)),
        ("bad_width_lit", lambda s: s.replace("r_u0 <= (others => '0');", "r_u0 <= \"101\";", 1)),
        ("bad_if_cond", lambda s: s.replace("if rising_edge(clk) then", "if r_u0 then", 1)),
        ("bad_unary_neg", lambda s: s.replace("r_u1 <= ", "r_u1 <= -r_u0; --", 1)),
        ("bad_mix_add", lambda s: s.replace("r_u0 <= ", "r_u0 <= r_u0 + r_s0; --", 1)),
        ("bad_after_int", lambda s: s.replace("after 5 ns", "after 5", 1)),
        ("bad_proc_call", lambda s: s.replace("wait for 1 ns;", "bogus_proc(1, 2); wait for 1 ns;", 1)),
        ("bad_type_decl", lambda s: s.replace("signal clk", "signal bad_x : bogus_fuzz_type;\n  signal clk", 1)),
        ("bad_multidrv_bit", lambda s: s.replace("signal done : boolean", "signal bad_bit : bit;\n  signal done : boolean", 1).replace("begin\n", "begin\n  bad_bit <= '0'; bad_bit <= '1';\n", 1)),
    ]
    for idx, (mname, mut_fn) in enumerate(mutations):
        top, valid_src, _ = _gen_core_rtl(500 + idx, seed + rng.randint(1, 999))
        mut_src = mut_fn(valid_src)
        if mut_src != valid_src:
            cases.append((f"neg_fuzz_{mname}", top, mut_src))
    return cases


RT_TRAP_CASES: list[tuple[str, str, str]] = [
    ("rt_nat_neg", "rt_e01",
     "entity rt_e01 is end entity;\n"
     "architecture a of rt_e01 is signal i : integer := -1; signal n : natural := 0;\n"
     "begin process(i) begin n <= i; end process; end architecture;\n"),
    ("rt_pos_zero", "rt_e02",
     "entity rt_e02 is end entity;\n"
     "architecture a of rt_e02 is signal i : integer := 0; signal p : positive := 1;\n"
     "begin process(i) begin p <= i; end process; end architecture;\n"),
    ("rt_custom_rng", "rt_e03",
     "entity rt_e03 is end entity;\n"
     "architecture a of rt_e03 is signal i : integer := 16; signal nib : integer range 0 to 15 := 0;\n"
     "begin process(i) begin nib <= i; end process; end architecture;\n"),
    ("rt_port_narrow", "rt_e04",
     "entity rt_c04 is port (i_n : in natural); end entity;\n"
     "architecture rtl of rt_c04 is begin end architecture;\n"
     "entity rt_e04 is end entity;\n"
     "architecture a of rt_e04 is signal i : integer := -5;\n"
     "begin u0 : entity work.rt_c04 port map (i_n => i); end architecture;\n"),
    ("rt_vec_len", "rt_e05",
     "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;\n"
     "entity rt_e05 is end entity;\n"
     "architecture a of rt_e05 is signal w : integer := 12; signal u8 : unsigned(7 downto 0) := (others => '0');\n"
     "begin process(w) begin u8 <= to_unsigned(5, w); end process; end architecture;\n"),
    ("rt_idx_oob", "rt_e06",
     "library ieee; use ieee.std_logic_1164.all;\n"
     "entity rt_e06 is end entity;\n"
     "architecture a of rt_e06 is signal idx : integer := 8; signal v : std_logic_vector(0 to 7) := (others => '0');\n"
     "begin process(idx) begin v(idx) <= '1'; end process; end architecture;\n"),
    ("rt_int32_add", "rt_e07",
     "entity rt_e07 is end entity;\n"
     "architecture a of rt_e07 is signal x : integer := 2000000000; signal y : integer := 2000000000; signal r : integer := 0;\n"
     "begin process(x, y) begin r <= x + y; end process; end architecture;\n"),
    ("rt_int32_mul", "rt_e08",
     "entity rt_e08 is end entity;\n"
     "architecture a of rt_e08 is signal x : integer := 100000; signal y : integer := 100000; signal r : integer := 0;\n"
     "begin process(x, y) begin r <= x * y; end process; end architecture;\n"),
]


# =============================================================================
# Main CLI
# =============================================================================


def main() -> int:
    ap = argparse.ArgumentParser(description="Forkline 4-way differential oracle + VHDLSmith v2 + VCD trace differ")
    ap.add_argument("--forkline", default=None, help="Path to forkline binary")
    ap.add_argument("--questa", default=None, help="Path to Questa vsim binary")
    ap.add_argument("--no-questa", action="store_true", help="Disable Questa even if installed")
    ap.add_argument("--nvc", default=None, help="Path to nvc binary")
    ap.add_argument("--ghdl", default=None, help="Path to ghdl binary")
    ap.add_argument("--corpus", action="store_true", help="Run clean-room corpus 4-way oracle")
    ap.add_argument("--negative", action="store_true", help="Run 4-way negative compile/elab + runtime-trap oracle")
    ap.add_argument("--smith", type=int, default=25, help="Number of VHDLSmith v2 designs to test (default 25)")
    ap.add_argument("--profile", default="all", choices=["all"] + VHDLSMITH_PROFILES, help="VHDLSmith v2 profile")
    ap.add_argument("--vcd", action="store_true", help="Enable normalized VCD-level trace diffing across all active simulators")
    ap.add_argument("--shrink", action="store_true", help="Automatically delta-debug shrink failing VHDLSmith cases")
    ap.add_argument("--seed", type=int, default=42, help="VHDLSmith PRNG seed (default 42)")
    ap.add_argument("--jobs", "-j", type=int, default=4, help="Parallel worker threads")
    ap.add_argument("--save-fail-dir", default=None, help="Directory to save failing reproducer .vhd files")
    ap.add_argument(
        "--min-oracles",
        type=int,
        default=1,
        help="Minimum number of active simulators (including Forkline) required (default 1; pass 2+ to prevent silent 1-way self-checks)",
    )
    args = ap.parse_args()

    repo = Path(__file__).resolve().parent.parent
    forkline_bin = args.forkline or str(
        repo / "target" / "release" / ("forkline.exe" if os.name == "nt" else "forkline")
    )
    if not Path(forkline_bin).is_file():
        print(f"ERROR: forkline binary not found at {forkline_bin}", file=sys.stderr)
        return 2

    questa_bin = None if args.no_questa else find_tool(
        args.questa or os.environ.get("QUESTA_BIN"),
        ["vsim", "vsim.exe"],
        ["altera_lite/questa_fse/win64/vsim.exe", "intelFPGA_lite/questa_fse/win64/vsim.exe", "altera_lite/questa_fse/linux_x86_64/vsim"],
        ["*/questa*/win64/vsim.exe", "*/questa*/linux_x86_64/vsim"],
    )
    questa_lic = find_questa_license() if questa_bin else None
    if questa_bin and not questa_lic:
        print("  [WARN] Questa binary found but no license file (SALT_LICENSE_SERVER/LM_LICENSE_FILE/QUESTA_LICENSE_DIR) — skipping Questa")
        questa_bin = None

    nvc_bin = find_tool(
        args.nvc or os.environ.get("NVC_BIN"),
        ["nvc", "nvc.exe"],
        ["oss-cad-suite/bin/nvc", "oss-cad-suite/bin/nvc.exe"],
        [],
    )
    ghdl_bin = find_tool(
        args.ghdl or os.environ.get("GHDL_BIN"),
        ["ghdl", "ghdl.exe"],
        ["oss-cad-suite/bin/ghdl", "oss-cad-suite/bin/ghdl.exe"],
        [],
    )

    n_engines = 1 + sum(1 for x in (questa_bin, nvc_bin, ghdl_bin) if x)
    print(f"=== Forkline M22 {n_engines}-Way Differential Oracle (VCD={'ON' if args.vcd else 'OFF'}) ===")
    print(f"  Forkline : {forkline_bin} (FORKLINE_VERIFY_VM=1)")
    print(f"  Questa   : {questa_bin or '(not found - skipping)'}")
    print(f"  NVC      : {nvc_bin or '(not found - skipping)'}")
    print(f"  GHDL     : {ghdl_bin or '(not found - skipping)'}")
    if n_engines < 2:
        print(
            "  [WARN] Running 1-way (Forkline-only, 0 external reference simulators found). "
            "Set QUESTA_BIN/QUESTA_LICENSE_DIR, NVC_BIN, GHDL_BIN, or FORKLINE_TOOL_DIRS for multi-simulator diffing!"
        )
    if n_engines < args.min_oracles:
        print(
            f"ERROR: active simulators ({n_engines}) < --min-oracles ({args.min_oracles})",
            file=sys.stderr,
        )
        return 2

    failures: list[tuple[str, str]] = []
    t0 = time.perf_counter()

    with tempfile.TemporaryDirectory(prefix="forkline_diff_") as tmp:
        tmp_path = Path(tmp)

        if args.corpus:
            print(f"\n--- [1] Clean-Room Corpus {n_engines}-Way Oracle ({len(CORPUS_BENCHES)} benches) ---")
            for subdir, top in CORPUS_BENCHES:
                cdir = repo / "corpus" / subdir
                vhds = sorted(cdir.glob("*.vhd"))
                vhds.sort(key=lambda p: (0 if "pkg" in p.name else (2 if p.name.startswith("tb_") else 1), p.name))
                ok_f, _, out_f = run_forkline(forkline_bin, vhds, top, "1ms", verify_vm=True)
                ok_q, _, out_q = run_questa(questa_bin, questa_lic, vhds, top, "1ms", tmp_path) if questa_bin else (True, [], "")
                ok_n, _, out_n = run_nvc(nvc_bin, vhds, top, "1ms", tmp_path) if nvc_bin else (True, [], "")
                ok_g, _, out_g = run_ghdl(ghdl_bin, vhds, top, "1ms", tmp_path) if ghdl_bin else (True, [], "")
                all_ok = ok_f and ok_q and ok_n and ok_g
                tag = "PASS" if all_ok else "FAIL"
                print(
                    f"  [{tag}] {top:<26s} forkline={ok_f} "
                    f"questa={ok_q if questa_bin else '-'} "
                    f"nvc={ok_n if nvc_bin else '-'} "
                    f"ghdl={ok_g if ghdl_bin else '-'}"
                )
                if not all_ok:
                    failures.append((
                        top,
                        f"forkline={ok_f} questa={ok_q} nvc={ok_n} ghdl={ok_g}\n"
                        f"F:\n{out_f[-350:]}\nQ:\n{out_q[-350:]}\nN:\n{out_n[-350:]}\nG:\n{out_g[-350:]}",
                    ))

        if args.smith > 0:
            print(
                f"\n--- [2] VHDLSmith v2 {n_engines}-Way Fuzzing "
                f"({args.smith} designs, profile={args.profile}, seed={args.seed}, vcd={'ON' if args.vcd else 'OFF'}) ---"
            )
            smith_dir = tmp_path / "smith"
            smith_dir.mkdir(parents=True, exist_ok=True)
            fail_save = Path(args.save_fail_dir) if args.save_fail_dir else None
            if fail_save:
                fail_save.mkdir(parents=True, exist_ok=True)

            def eval_design(src: str, top: str, work_sub: Path, do_vcd: bool) -> tuple[bool, str]:
                work_sub.mkdir(parents=True, exist_ok=True)
                vhd = work_sub / f"{top}.vhd"
                vhd.write_text(src, encoding="utf-8")
                vhds = [vhd]
                stop = "2us"
                vcd_f = (work_sub / "forkline.vcd") if do_vcd else None
                vcd_q = (work_sub / "questa.vcd") if (do_vcd and questa_bin) else None
                vcd_n = (work_sub / "nvc.vcd") if (do_vcd and nvc_bin) else None
                vcd_g = (work_sub / "ghdl.vcd") if (do_vcd and ghdl_bin) else None

                ok_f, hf, out_f = run_forkline(forkline_bin, vhds, top, stop, verify_vm=True, vcd_path=vcd_f)
                if not ok_f or len(hf) != 4:
                    return False, f"Forkline(VERIFY_VM) failed (ok={ok_f}, hashes={hf}):\n{out_f[-600:]}"

                if questa_bin:
                    ok_q, hq, out_q = run_questa(questa_bin, questa_lic, vhds, top, stop, work_sub, vcd_path=vcd_q)
                    if not ok_q or hq != hf:
                        return False, f"Questa mismatch! forkline={hf} vs questa={hq} (ok_q={ok_q})\nQUESTA:\n{out_q[-500:]}"

                if nvc_bin:
                    ok_n, hn, out_n = run_nvc(nvc_bin, vhds, top, stop, work_sub, vcd_path=vcd_n)
                    if not ok_n or hn != hf:
                        return False, f"NVC mismatch! forkline={hf} vs nvc={hn} (ok_n={ok_n})\nNVC:\n{out_n[-500:]}"

                if ghdl_bin:
                    ok_g, hg, out_g = run_ghdl(ghdl_bin, vhds, top, stop, work_sub, vcd_path=vcd_g)
                    if not ok_g or hg != hf:
                        return False, f"GHDL mismatch! forkline={hf} vs ghdl={hg} (ok_g={ok_g})\nGHDL:\n{out_g[-500:]}"

                vcd_note = ""
                if do_vcd:
                    traces: dict[str, dict[str, list[tuple[int, str]]]] = {}
                    for sname, vp in (("forkline", vcd_f), ("questa", vcd_q), ("nvc", vcd_n), ("ghdl", vcd_g)):
                        if vp is not None:
                            if not vp.is_file():
                                return False, f"Missing VCD file from {sname}: {vp}"
                            traces[sname] = parse_vcd_normalized(vp, max_time_ps=1_990_000)
                    v_ok, v_msg = compare_vcds(traces, min_common_sigs=3)
                    if not v_ok:
                        return False, v_msg
                    vcd_note = f", {v_msg}"

                return True, f"hashes={hf[-1]}{vcd_note}"

            def check_one(i: int) -> tuple[int, str, str, bool, str]:
                top, src, prof = generate_vhdlsmith(i, args.seed, args.profile)
                ok, msg = eval_design(src, top, smith_dir / f"d_{i:03d}", args.vcd)
                if not ok:
                    if fail_save:
                        (fail_save / f"{top}.vhd").write_text(src, encoding="utf-8")
                    if args.shrink:
                        shrink_idx = [0]

                        def repro(cand: str) -> bool:
                            shrink_idx[0] += 1
                            c_ok, _ = eval_design(cand, top, smith_dir / f"sh_{i:03d}_{shrink_idx[0]}", args.vcd)
                            return not c_ok

                        shrunk = shrink_vhdl_reproducer(src, top, repro)
                        if fail_save:
                            (fail_save / f"{top}_shrunk.vhd").write_text(shrunk, encoding="utf-8")
                        msg += f"\n  [shrunk {len(src.splitlines())} -> {len(shrunk.splitlines())} lines]"
                return i, top, prof, ok, msg

            passed_smith = 0
            prof_counts: dict[str, list[int]] = {}
            with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
                futs = [ex.submit(check_one, i) for i in range(args.smith)]
                for fut in as_completed(futs):
                    i, top, prof, ok, msg = fut.result()
                    prof_counts.setdefault(prof, [0, 0])[1] += 1
                    if ok:
                        passed_smith += 1
                        prof_counts[prof][0] += 1
                    else:
                        print(f"  [FAIL] {top} ({prof}): {msg}")
                        failures.append((f"{top}({prof})", msg))
            prof_summary = ", ".join(f"{k}={v[0]}/{v[1]}" for k, v in sorted(prof_counts.items()))
            print(f"  VHDLSmith v2 summary: {passed_smith}/{args.smith} designs 0-diff ({prof_summary})")

        if args.negative:
            neg_cases = generate_negative_cases(args.seed)
            print(f"\n--- [3] Negative {n_engines}-Way Differential Oracle ({len(neg_cases)} illegal VHDL-2008 cases) ---")
            neg_dir = tmp_path / "negative"
            neg_dir.mkdir(parents=True, exist_ok=True)

            def check_neg(item: tuple[str, str, str]) -> tuple[str, bool, str]:
                name, top, src = item
                vhd = neg_dir / f"{name}.vhd"
                vhd.write_text(src, encoding="utf-8")
                acc_f, panicked, out_f = run_forkline_check(forkline_bin, vhd, top)
                if panicked:
                    return name, False, f"Forkline PANICKED on `{name}`:\n{out_f[-500:]}"
                acc_q, out_q = run_questa_check(questa_bin, questa_lic, vhd, top, tmp_path) if questa_bin else (False, "")
                acc_n, out_n = run_nvc_check(nvc_bin, vhd, top, tmp_path) if nvc_bin else (False, "")
                acc_g, out_g = run_ghdl_check(ghdl_bin, vhd, top, tmp_path) if ghdl_bin else (False, "")
                oracle_rejected = (not acc_q) and (not acc_n) and (not acc_g)
                if oracle_rejected and acc_f:
                    return (
                        name,
                        False,
                        f"Forkline ACCEPTED illegal design rejected by reference oracles!\n"
                        f"QUESTA: {out_q[-200:]}\nNVC: {out_n[-200:]}\nGHDL: {out_g[-200:]}",
                    )
                return name, True, f"rejected(q={acc_q},n={acc_n},g={acc_g})"

            passed_neg = 0
            with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
                futs = [ex.submit(check_neg, c) for c in neg_cases]
                for fut in as_completed(futs):
                    name, ok, msg = fut.result()
                    if ok:
                        passed_neg += 1
                    else:
                        print(f"  [FAIL] {name}: {msg}")
                        failures.append((name, msg))
            print(f"  Negative Oracle summary: {passed_neg}/{len(neg_cases)} illegal designs rejected {n_engines}-way with 0 panics")

            print(f"\n--- [4] Runtime-Trap {n_engines}-Way Oracle ({len(RT_TRAP_CASES)} IEEE 1076 §14.7 trap cases) ---")
            rt_dir = tmp_path / "rt_traps"
            rt_dir.mkdir(parents=True, exist_ok=True)

            def check_rt(item: tuple[str, str, str]) -> tuple[str, bool, str]:
                name, top, src = item
                vhd = rt_dir / f"{name}.vhd"
                vhd.write_text(src, encoding="utf-8")
                ok_f, _, out_f = run_forkline(forkline_bin, [vhd], top, "100ns", verify_vm=False)
                ok_q, _, out_q = run_questa(questa_bin, questa_lic, [vhd], top, "100ns", tmp_path) if questa_bin else (False, [], "")
                ok_n, _, out_n = run_nvc(nvc_bin, [vhd], top, "100ns", tmp_path) if nvc_bin else (False, [], "")
                ok_g, _, out_g = run_ghdl(ghdl_bin, [vhd], top, "100ns", tmp_path) if ghdl_bin else (False, [], "")
                if "panicked at" in out_f:
                    return name, False, f"Forkline PANICKED:\n{out_f[-400:]}"
                if (not ok_q) and (not ok_n) and (not ok_g) and ok_f:
                    return name, False, f"Forkline missed runtime trap!\nQ:{out_q[-150:]}\nN:{out_n[-150:]}\nG:{out_g[-150:]}"
                if not ok_f:
                    return name, True, f"trapped(q={not ok_q},n={not ok_n},g={not ok_g})"
                return name, False, f"unexpected pass (f={ok_f}, q={ok_q}, n={ok_n}, g={ok_g})"

            passed_rt = 0
            with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
                futs = [ex.submit(check_rt, c) for c in RT_TRAP_CASES]
                for fut in as_completed(futs):
                    name, ok, msg = fut.result()
                    if ok:
                        passed_rt += 1
                    else:
                        print(f"  [FAIL] {name}: {msg}")
                        failures.append((name, msg))
            print(f"  Runtime-Trap summary: {passed_rt}/{len(RT_TRAP_CASES)} runtime traps caught {n_engines}-way with 0 panics")

    elapsed = time.perf_counter() - t0
    print(f"\n=== {n_engines}-Way Differential Oracle finished in {elapsed:.2f}s ({len(failures)} failures) ===")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
