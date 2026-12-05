"""First-class high-speed Custom TB SDK (`forkline_tb`) over `forkline_vpi`.

Zero event-loop overhead, direct CoW timeline branching (`with sim.branch():`),
fault injection (`inject_bit_flip`), X-guard (`xguard`), live coverage (`coverage`),
and deterministic signal force/release/deposit.
"""

from __future__ import annotations

import ctypes
import json
from contextlib import contextmanager
from pathlib import Path
from typing import Any, Callable, Iterable, Iterator, Optional

from forkline_cocotb.runner import (
    FL_KIND_ENUM,
    FL_KIND_INTEGER,
    FL_KIND_LOGIC,
    FL_KIND_LOGIC_ARRAY,
    FL_KIND_REAL,
    SVpiTime,
    SVpiValue,
    VPI_BIN_STR_VAL,
    VPI_FORCE_FLAG,
    VPI_FULL_NAME,
    VPI_HEX_STR_VAL,
    VPI_INT_VAL,
    VPI_MODULE,
    VPI_NAME,
    VPI_NET,
    VPI_NO_DELAY,
    VPI_PORT,
    VPI_REAL_VAL,
    VPI_RELEASE_FLAG,
    VPI_SIGNED,
    VPI_SIZE,
    VPI_STRING_VAL,
    find_vpi_library,
    load_vpi_cdll,
)
from forkline_cocotb.simulator_backend import _bind_vpi_abi


def _bin_to_int(bs: str, signed: bool) -> int:
    norm = bs.replace("L", "0").replace("l", "0").replace("H", "1").replace("h", "1")
    v = int(norm, 2)
    if signed and norm[0] == "1":
        v -= 1 << len(norm)
    return v


class Signal:
    """Direct, zero-overhead handle to a VHDL signal or port."""

    __slots__ = ("_session", "_h", "name", "_kind")

    def __init__(self, session: "ForklineSession", handle: int, name: str):
        self._session = session
        self._h = int(handle)
        self.name = name
        self._kind: Optional[int] = None

    @property
    def kind(self) -> int:
        if self._kind is None:
            self._kind = int(
                self._session._lib.forkline_vpi_sig_kind(ctypes.c_void_p(self._h))
            )
        return self._kind

    @property
    def width(self) -> int:
        return int(self._session._lib.vpi_get(VPI_SIZE, ctypes.c_void_p(self._h)))

    @property
    def signed(self) -> bool:
        return bool(self._session._lib.vpi_get(VPI_SIGNED, ctypes.c_void_p(self._h)))

    @property
    def full_name(self) -> str:
        raw = self._session._lib.vpi_get_str(VPI_FULL_NAME, ctypes.c_void_p(self._h))
        return raw.decode("utf-8") if raw else self.name

    @property
    def binstr(self) -> str:
        sv = SVpiValue()
        sv.format = VPI_BIN_STR_VAL
        self._session._lib.vpi_get_value(ctypes.c_void_p(self._h), ctypes.byref(sv))
        return sv.value.str_val.decode("utf-8") if sv.value.str_val else ""

    @property
    def bin(self) -> str:
        """Full 9-state VHDL bit string (alias of `.binstr`)."""
        return self.binstr

    @property
    def hex(self) -> str:
        """Hexadecimal string representation via `VPI_HEX_STR_VAL`."""
        sv = SVpiValue()
        sv.format = VPI_HEX_STR_VAL
        self._session._lib.vpi_get_value(ctypes.c_void_p(self._h), ctypes.byref(sv))
        return sv.value.str_val.decode("utf-8") if sv.value.str_val else ""

    @property
    def str_val(self) -> str:
        """String or enum literal name via `VPI_STRING_VAL`."""
        sv = SVpiValue()
        sv.format = VPI_STRING_VAL
        self._session._lib.vpi_get_value(ctypes.c_void_p(self._h), ctypes.byref(sv))
        return sv.value.str_val.decode("utf-8") if sv.value.str_val else ""

    @property
    def enum_name(self) -> str:
        """VHDL enum literal name (alias of `.str_val`)."""
        return self.str_val

    @property
    def real(self) -> float:
        """IEEE-754 float value via `VPI_REAL_VAL`."""
        sv = SVpiValue()
        sv.format = VPI_REAL_VAL
        self._session._lib.vpi_get_value(ctypes.c_void_p(self._h), ctypes.byref(sv))
        return float(sv.value.real)

    @property
    def is_unknown(self) -> bool:
        """True iff this logic/vector signal currently contains any `U`/`X`/`Z`/`W`/`-` metavalue."""
        if self.kind not in (FL_KIND_LOGIC, FL_KIND_LOGIC_ARRAY):
            return False
        bs = self.binstr
        return bool(bs) and any(c not in "01LHlh" for c in bs)

    @property
    def int_or_zero(self) -> int:
        """Permissive integer read that coerces any unknown logic metavalue to `0`."""
        if self.kind in (FL_KIND_LOGIC, FL_KIND_LOGIC_ARRAY):
            bs = self.binstr
            if not bs or any(c not in "01LHlh" for c in bs):
                return 0
            return _bin_to_int(bs, self.signed)
        sv = SVpiValue()
        sv.format = VPI_INT_VAL
        self._session._lib.vpi_get_value(ctypes.c_void_p(self._h), ctypes.byref(sv))
        return int(sv.value.integer)

    @property
    def value(self) -> int | float:
        k = self.kind
        if k == FL_KIND_REAL:
            return self.real
        if k in (FL_KIND_LOGIC, FL_KIND_LOGIC_ARRAY):
            bs = self.binstr
            if not bs or any(c not in "01LHlh" for c in bs):
                if self._session.strict_x:
                    raise ValueError(
                        f"Signal `{self.full_name}` contains unknown metavalues: '{bs}' "
                        f"(use `.bin`, `.is_unknown`, `.int_or_zero`, or `strict_x=False`)"
                    )
                return 0
            return _bin_to_int(bs, self.signed)
        if k in (FL_KIND_INTEGER, FL_KIND_ENUM):
            sv = SVpiValue()
            sv.format = VPI_INT_VAL
            self._session._lib.vpi_get_value(ctypes.c_void_p(self._h), ctypes.byref(sv))
            return int(sv.value.integer)
        width = self.width
        if width > 31:
            bs = self.binstr
            if not bs or any(c not in "01LHlh" for c in bs):
                if self._session.strict_x:
                    raise ValueError(
                        f"Signal `{self.full_name}` contains unknown metavalues: '{bs}'"
                    )
                return 0
            return _bin_to_int(bs, self.signed)
        sv = SVpiValue()
        sv.format = VPI_INT_VAL
        self._session._lib.vpi_get_value(ctypes.c_void_p(self._h), ctypes.byref(sv))
        return int(sv.value.integer)

    @value.setter
    def value(self, v: int | str) -> None:
        self.deposit(v)

    def _put(self, v: int | str, flags: int) -> None:
        sv = SVpiValue()
        if isinstance(v, str):
            raw = v.encode("utf-8")
            sv.format = VPI_BIN_STR_VAL
            sv.value.str_val = raw
        else:
            val_int = int(v)
            width = max(1, self.width)
            if width > 31 or val_int < 0:
                mask = (1 << width) - 1
                raw = format(val_int & mask, f"0{width}b").encode("utf-8")
                sv.format = VPI_BIN_STR_VAL
                sv.value.str_val = raw
            else:
                sv.format = VPI_INT_VAL
                sv.value.integer = val_int
        self._session._lib.vpi_put_value(
            ctypes.c_void_p(self._h), ctypes.byref(sv), None, flags
        )

    def deposit(self, v: int | str) -> None:
        self._put(v, VPI_NO_DELAY)

    def force(self, v: int | str) -> None:
        self._put(v, VPI_FORCE_FLAG)

    def release(self) -> None:
        self._session._lib.vpi_put_value(
            ctypes.c_void_p(self._h), None, None, VPI_RELEASE_FLAG
        )

    def inject_bit_flip(self, bit_lsb: int = 0, *, stuck: bool = False) -> None:
        rc = self._session._lib.forkline_vpi_inject_bit_flip(
            ctypes.c_void_p(self._h), int(bit_lsb), 1 if stuck else 0
        )
        if rc != 0:
            raise RuntimeError(
                f"inject_bit_flip({self.name}[{bit_lsb}]) failed with rc={rc}"
            )


class ForklineSession:
    """High-speed custom testbench session directly driving Forkline's Rust kernel."""

    def __init__(
        self,
        sources: Iterable[str | Path],
        top: str,
        *,
        generics: Optional[dict[str, Any]] = None,
        enable_coverage: bool = False,
        quiet: bool = True,
        strict_x: bool = True,
        vpi_lib: Optional[str | Path] = None,
    ):
        lib_path = find_vpi_library(vpi_lib)
        self._lib = load_vpi_cdll(lib_path)
        _bind_vpi_abi(self._lib)
        self._lib.forkline_vpi_sig_kind.argtypes = [ctypes.c_void_p]
        self._lib.forkline_vpi_sig_kind.restype = ctypes.c_int
        self._lib.forkline_vpi_step_until.argtypes = [ctypes.c_uint64]
        self._lib.forkline_vpi_step_until.restype = ctypes.c_int
        self._lib.forkline_vpi_snapshot_list_json.argtypes = []
        self._lib.forkline_vpi_snapshot_list_json.restype = ctypes.c_char_p
        self.strict_x = bool(strict_x)

        files_csv = ";".join(str(p) for p in sources)
        gen_csv = (
            ";".join(f"{k}={v}" for k, v in generics.items()) if generics else ""
        )
        rc = self._lib.forkline_vpi_load_opts(
            top.encode("utf-8"),
            files_csv.encode("utf-8"),
            gen_csv.encode("utf-8") if gen_csv else None,
            1 if enable_coverage else 0,
        )
        if rc != 0:
            err_raw = self._lib.forkline_vpi_last_error()
            err_msg = err_raw.decode("utf-8", errors="replace") if err_raw else ""
            raise RuntimeError(f"Failed to load `{top}` (rc={rc}): {err_msg}")
        self._lib.forkline_vpi_set_quiet(1 if quiet else 0)

        self.top_name = top
        self._top_handle = int(self._lib.vpi_handle(VPI_MODULE, None))
        if not self._top_handle:
            raise RuntimeError(f"Top module handle `{top}` not found")
        self._sig_cache: dict[str, Signal] = {}
        self._branch_seq = 0

    @property
    def now_fs(self) -> int:
        t = SVpiTime()
        self._lib.vpi_get_time(None, ctypes.byref(t))
        return (int(t.high) << 32) | int(t.low)

    @property
    def now_ns(self) -> float:
        return self.now_fs / 1_000_000.0

    @property
    def time_ns(self) -> float:
        """Current simulation time in nanoseconds (alias of `.now_ns`)."""
        return self.now_ns

    @property
    def sim_time_ns(self) -> float:
        """Current simulation time in nanoseconds (alias of `.now_ns`)."""
        return self.now_ns

    @property
    def time_fs(self) -> int:
        """Current simulation time in femtoseconds (alias of `.now_fs`)."""
        return self.now_fs

    @property
    def sim_time_fs(self) -> int:
        """Current simulation time in femtoseconds (alias of `.now_fs`)."""
        return self.now_fs

    @property
    def stopped(self) -> bool:
        return bool(self._lib.forkline_vpi_is_stopped())

    def signal(self, name: str) -> Signal:
        key = name.lower()
        cached = self._sig_cache.get(key)
        if cached is not None:
            return cached
        h = self._lib.vpi_handle_by_name(
            name.encode("utf-8"), ctypes.c_void_p(self._top_handle)
        )
        if not h:
            raise KeyError(f"Signal `{name}` not found under `{self.top_name}`")
        sig = Signal(self, int(h), name)
        self._sig_cache[key] = sig
        return sig

    def __getattr__(self, name: str) -> Signal:
        if name.startswith("_"):
            raise AttributeError(name)
        return self.signal(name)

    def signals(self) -> list[Signal]:
        """List all top-level ports and signals in the loaded entity."""
        seen: set[int] = set()
        out: list[Signal] = []
        for kind in (VPI_PORT, VPI_NET):
            it = self._lib.vpi_iterate(kind, ctypes.c_void_p(self._top_handle))
            if not it:
                continue
            while True:
                h = self._lib.vpi_scan(ctypes.c_void_p(it))
                if not h:
                    break
                hi = int(h)
                if hi not in seen:
                    seen.add(hi)
                    raw_name = self._lib.vpi_get_str(VPI_NAME, ctypes.c_void_p(hi))
                    name = raw_name.decode("utf-8") if raw_name else f"sig_{hi}"
                    out.append(Signal(self, hi, name))
        return out

    def settle(self) -> int:
        """Settle all pending delta cycles at `now_fs`; returns number of changed signals."""
        return int(self._lib.forkline_vpi_settle_deltas(None, 0))

    def step_fs(self, delta_fs: int) -> int:
        target = self.now_fs + int(delta_fs)
        rc = self._lib.forkline_vpi_step_until(target)
        if rc < 0:
            err_raw = self._lib.forkline_vpi_last_error()
            err_msg = err_raw.decode("utf-8", errors="replace") if err_raw else ""
            detail = f": {err_msg}" if err_msg else ""
            raise RuntimeError(f"forkline_vpi_step_until failed (rc={rc}){detail}")
        return self.now_fs

    def step_ns(self, delta_ns: float) -> int:
        return self.step_fs(int(round(delta_ns * 1_000_000)))

    def tick_clock(
        self, clk: str | Signal, cycles: int = 1, *, half_period_ns: float = 5.0
    ) -> int:
        """Drive `cycles` full low->high clock cycles on `clk` and settle deltas."""
        sig = self.signal(clk) if isinstance(clk, str) else clk
        half_fs = int(round(half_period_ns * 1_000_000))
        for _ in range(cycles):
            sig.deposit("0")
            self.step_fs(half_fs)
            sig.deposit("1")
            self.step_fs(half_fs)
        return self.now_fs

    def run_until(
        self,
        predicate: Callable[["ForklineSession"], bool],
        *,
        clk: Optional[str | Signal] = None,
        half_period_ns: float = 5.0,
        max_cycles: int = 10_000,
    ) -> bool:
        """Tick `clk` (or step by `half_period_ns`) until `predicate(self)` is True."""
        for _ in range(max_cycles):
            if predicate(self):
                return True
            if clk is not None:
                self.tick_clock(clk, 1, half_period_ns=half_period_ns)
            else:
                self.step_ns(half_period_ns)
        return bool(predicate(self))

    def snapshot(self, tag: str) -> None:
        if self._lib.forkline_vpi_snapshot_save(tag.encode("utf-8")) != 0:
            raise RuntimeError(f"snapshot `{tag}` failed")

    def restore(self, tag: str) -> None:
        if self._lib.forkline_vpi_snapshot_restore(tag.encode("utf-8")) != 0:
            raise RuntimeError(f"restore `{tag}` failed")

    def drop_snapshot(self, tag: str) -> None:
        self._lib.forkline_vpi_snapshot_drop(tag.encode("utf-8"))

    def snapshots(self) -> list[str]:
        raw = self._lib.forkline_vpi_snapshot_list_json()
        return json.loads(raw.decode("utf-8")) if raw else []

    @contextmanager
    def branch(self, tag: Optional[str] = None) -> Iterator[str]:
        """CoW timeline branch context manager: restores exact state on exit."""
        self._branch_seq += 1
        auto = tag is None
        name = tag or f"__branch_{self._branch_seq}"
        self.snapshot(name)
        try:
            yield name
        finally:
            self.restore(name)
            if auto:
                self.drop_snapshot(name)

    def xguard(self, filter_substr: str = "") -> list[dict[str, str]]:
        """Return all signals currently holding X/U/W/`-` metavalues."""
        raw = self._lib.forkline_vpi_xguard_json(
            filter_substr.encode("utf-8") if filter_substr else None
        )
        return json.loads(raw.decode("utf-8")) if raw else []

    def coverage(self) -> Optional[dict[str, Any]]:
        """Return live statement/branch/FSM/toggle coverage JSON (if `enable_coverage=True`)."""
        raw = self._lib.forkline_vpi_cov_json()
        return json.loads(raw.decode("utf-8")) if raw else None
