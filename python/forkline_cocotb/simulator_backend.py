"""Full async `cocotb` GPI backend (`cocotb.simulator` implementation) over `forkline_vpi`.

Allows running unmodified `@cocotb.test()` suites (`Clock`, `RisingEdge`, `FallingEdge`,
`Edge`, `ValueChange`, `Timer`, `ReadOnly`, `ReadWrite`, `NextTimeStep`, `First`,
`Combine`, `Force`, `Release`, `Deposit`, `cocotb.start_soon`) directly against
Forkline's zero-dependency Rust VHDL-2008 kernel on Windows, Linux, and macOS —
plus optional Forkline CoW `snapshot()` / `restore()` time-travel from inside tests.
"""

from __future__ import annotations

import ctypes
import heapq
import logging
import os
import sys
import types
from pathlib import Path
from typing import Any, Callable, Iterable, Optional

from .runner import (
    SVpiTime,
    SVpiValue,
    VPI_BIN_STR_VAL,
    VPI_DEF_NAME,
    VPI_FORCE_FLAG,
    VPI_FULL_NAME,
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
    VPI_TYPE,
    find_vpi_library,
)

# ---------------------------------------------------------------------------
# cocotb.simulator GPI constants (exact values matching cocotb 2.x)
# ---------------------------------------------------------------------------
UNKNOWN = 0
MEMORY = 1
MODULE = 2
NETARRAY = 6
ENUM = 7
STRUCTURE = 8
REAL = 9
INTEGER = 10
STRING = 11
FIXED_STRING = 12
GENARRAY = 13
PACKAGE = 14
PACKED = 15
LOGIC = 16
LOGIC_ARRAY = 17

OBJECTS = 1
DRIVERS = 2
LOADS = 3

VALUE_CHANGE = 0
RISING = 1
FALLING = 2

RANGE_DOWN = -1
RANGE_NO_DIR = 0
RANGE_UP = 1

# Forkline C-ABI signal kinds (`forkline_vpi_sig_kind`)
_FL_KIND_LOGIC = 1
_FL_KIND_LOGIC_ARRAY = 2
_FL_KIND_INTEGER = 3
_FL_KIND_REAL = 4
_FL_KIND_ENUM = 5
_FL_KIND_RECORD = 6
_FL_KIND_ARRAY = 7

_FL_KIND_TO_GPI = {
    _FL_KIND_LOGIC: LOGIC,
    _FL_KIND_LOGIC_ARRAY: LOGIC_ARRAY,
    _FL_KIND_INTEGER: INTEGER,
    _FL_KIND_REAL: REAL,
    _FL_KIND_ENUM: ENUM,
    _FL_KIND_RECORD: STRUCTURE,
    _FL_KIND_ARRAY: NETARRAY,
}

# _GPISetAction values in cocotb 2.x
_GPI_DEPOSIT = 0
_GPI_FORCE = 1
_GPI_RELEASE = 2
_GPI_NO_DELAY = 3

_ACTIVE_BACKEND: Optional["_ForklineGpiBackend"] = None


def _bind_vpi_abi(lib: ctypes.CDLL) -> None:
    lib.forkline_vpi_load_opts.argtypes = [
        ctypes.c_char_p,
        ctypes.c_char_p,
        ctypes.c_char_p,
        ctypes.c_int,
    ]
    lib.forkline_vpi_load_opts.restype = ctypes.c_int
    lib.forkline_vpi_last_error.argtypes = []
    lib.forkline_vpi_last_error.restype = ctypes.c_char_p
    lib.forkline_vpi_set_quiet.argtypes = [ctypes.c_int]
    lib.forkline_vpi_set_quiet.restype = ctypes.c_int
    lib.forkline_vpi_next_event_fs.argtypes = [ctypes.POINTER(ctypes.c_uint64)]
    lib.forkline_vpi_next_event_fs.restype = ctypes.c_int
    lib.forkline_vpi_has_deltas.argtypes = []
    lib.forkline_vpi_has_deltas.restype = ctypes.c_int
    lib.forkline_vpi_is_stopped.argtypes = []
    lib.forkline_vpi_is_stopped.restype = ctypes.c_int
    lib.forkline_vpi_settle_deltas.argtypes = [ctypes.POINTER(ctypes.c_size_t), ctypes.c_size_t]
    lib.forkline_vpi_settle_deltas.restype = ctypes.c_int
    lib.forkline_vpi_step_slot.argtypes = [
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_size_t),
        ctypes.c_size_t,
    ]
    lib.forkline_vpi_step_slot.restype = ctypes.c_int
    lib.forkline_vpi_sig_kind.argtypes = [ctypes.c_void_p]
    lib.forkline_vpi_sig_kind.restype = ctypes.c_int
    lib.forkline_vpi_sig_range.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int),
    ]
    lib.forkline_vpi_sig_range.restype = ctypes.c_int
    lib.forkline_vpi_snapshot_save.argtypes = [ctypes.c_char_p]
    lib.forkline_vpi_snapshot_save.restype = ctypes.c_int
    lib.forkline_vpi_snapshot_restore.argtypes = [ctypes.c_char_p]
    lib.forkline_vpi_snapshot_restore.restype = ctypes.c_int
    lib.forkline_vpi_snapshot_drop.argtypes = [ctypes.c_char_p]
    lib.forkline_vpi_snapshot_drop.restype = ctypes.c_int
    lib.forkline_vpi_inject_bit_flip.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_int]
    lib.forkline_vpi_inject_bit_flip.restype = ctypes.c_int
    lib.forkline_vpi_xguard_json.argtypes = [ctypes.c_char_p]
    lib.forkline_vpi_xguard_json.restype = ctypes.c_char_p
    lib.forkline_vpi_cov_json.argtypes = []
    lib.forkline_vpi_cov_json.restype = ctypes.c_char_p

    lib.vpi_handle.argtypes = [ctypes.c_int, ctypes.c_void_p]
    lib.vpi_handle.restype = ctypes.c_void_p
    lib.vpi_handle_by_name.argtypes = [ctypes.c_char_p, ctypes.c_void_p]
    lib.vpi_handle_by_name.restype = ctypes.c_void_p
    lib.vpi_handle_by_index.argtypes = [ctypes.c_void_p, ctypes.c_int]
    lib.vpi_handle_by_index.restype = ctypes.c_void_p
    lib.vpi_iterate.argtypes = [ctypes.c_int, ctypes.c_void_p]
    lib.vpi_iterate.restype = ctypes.c_void_p
    lib.vpi_scan.argtypes = [ctypes.c_void_p]
    lib.vpi_scan.restype = ctypes.c_void_p
    lib.vpi_get.argtypes = [ctypes.c_int, ctypes.c_void_p]
    lib.vpi_get.restype = ctypes.c_int
    lib.vpi_get_str.argtypes = [ctypes.c_int, ctypes.c_void_p]
    lib.vpi_get_str.restype = ctypes.c_char_p
    lib.vpi_get_time.argtypes = [ctypes.c_void_p, ctypes.POINTER(SVpiTime)]
    lib.vpi_get_time.restype = None
    lib.vpi_get_value.argtypes = [ctypes.c_void_p, ctypes.POINTER(SVpiValue)]
    lib.vpi_get_value.restype = None
    lib.vpi_put_value.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(SVpiValue),
        ctypes.POINTER(SVpiTime),
        ctypes.c_int,
    ]
    lib.vpi_put_value.restype = ctypes.c_void_p
    lib.vpi_control.argtypes = [ctypes.c_int]
    lib.vpi_control.restype = ctypes.c_int


class sim_callback:
    """Handle to a registered GPI callback."""

    def __init__(self, cb_id: int, deregister_fn: Callable[[int], None]):
        self._id = cb_id
        self._deregister_fn = deregister_fn
        self.active = True

    def deregister(self) -> None:
        if self.active:
            self.active = False
            self._deregister_fn(self._id)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, sim_callback) and self._id == other._id

    def __ne__(self, other: object) -> bool:
        return not self.__eq__(other)

    def __hash__(self) -> int:
        return hash(self._id)


class sim_obj_iterator:
    """Iterator over `sim_obj` children."""

    def __init__(self, items: list["sim_obj"]):
        self._items = items
        self._idx = 0

    def __iter__(self) -> "sim_obj_iterator":
        return self

    def __next__(self) -> "sim_obj":
        if self._idx >= len(self._items):
            raise StopIteration
        item = self._items[self._idx]
        self._idx += 1
        return item


class sim_obj:
    """`cocotb.simulator.sim_obj` backed by a `forkline_vpi` handle."""

    def __init__(self, backend: "_ForklineGpiBackend", handle: int):
        self._backend = backend
        self._h = int(handle)
        self._vpi_type = int(backend.lib.vpi_get(VPI_TYPE, ctypes.c_void_p(self._h)))
        if self._vpi_type == VPI_MODULE:
            self._gpi_type = MODULE
        else:
            kind = int(backend.lib.forkline_vpi_sig_kind(ctypes.c_void_p(self._h)))
            self._gpi_type = _FL_KIND_TO_GPI.get(kind, LOGIC)

    def get_const(self) -> bool:
        return False

    def get_definition_file(self) -> str:
        return ""

    def get_definition_name(self) -> str:
        raw = self._backend.lib.vpi_get_str(VPI_DEF_NAME, ctypes.c_void_p(self._h))
        return raw.decode("utf-8") if raw else ""

    def get_name_string(self) -> str:
        raw = self._backend.lib.vpi_get_str(VPI_NAME, ctypes.c_void_p(self._h))
        return raw.decode("utf-8") if raw else ""

    def get_type(self) -> int:
        return self._gpi_type

    def get_type_string(self) -> str:
        raw = self._backend.lib.vpi_get_str(VPI_TYPE, ctypes.c_void_p(self._h))
        return raw.decode("utf-8") if raw else "vpiNet"

    def get_indexable(self) -> bool:
        return self._gpi_type in (LOGIC_ARRAY, NETARRAY, MEMORY)

    def get_num_elems(self) -> int:
        return int(self._backend.lib.vpi_get(VPI_SIZE, ctypes.c_void_p(self._h)))

    def get_range(self) -> tuple[int, int, int]:
        left = ctypes.c_int(0)
        right = ctypes.c_int(0)
        direction = ctypes.c_int(0)
        rc = self._backend.lib.forkline_vpi_sig_range(
            ctypes.c_void_p(self._h),
            ctypes.byref(left),
            ctypes.byref(right),
            ctypes.byref(direction),
        )
        if rc != 0:
            return (0, 0, RANGE_NO_DIR)
        return (int(left.value), int(right.value), int(direction.value))

    def get_signed(self) -> int:
        return int(self._backend.lib.vpi_get(VPI_SIGNED, ctypes.c_void_p(self._h)))

    def get_handle_by_name(
        self, name: str, discovery_method: Any = None
    ) -> Optional["sim_obj"]:
        h = self._backend.lib.vpi_handle_by_name(
            name.encode("utf-8"), ctypes.c_void_p(self._h)
        )
        if not h:
            return None
        return self._backend.wrap_handle(int(h))

    def get_handle_by_index(self, index: int) -> Optional["sim_obj"]:
        h = self._backend.lib.vpi_handle_by_index(ctypes.c_void_p(self._h), int(index))
        if not h:
            return None
        return self._backend.wrap_handle(int(h))

    def iterate(self, mode: int) -> sim_obj_iterator:
        if self._gpi_type != MODULE or mode != OBJECTS:
            return sim_obj_iterator([])
        seen: set[int] = set()
        out: list[sim_obj] = []
        for vpi_kind in (VPI_MODULE, VPI_PORT, VPI_NET):
            it = self._backend.lib.vpi_iterate(vpi_kind, ctypes.c_void_p(self._h))
            if not it:
                continue
            while True:
                child = self._backend.lib.vpi_scan(ctypes.c_void_p(it))
                if not child:
                    break
                ch_int = int(child)
                if ch_int not in seen:
                    seen.add(ch_int)
                    out.append(self._backend.wrap_handle(ch_int))
        return sim_obj_iterator(out)

    def get_signal_val_binstr(self) -> str:
        sv = SVpiValue()
        sv.format = VPI_BIN_STR_VAL
        self._backend.lib.vpi_get_value(ctypes.c_void_p(self._h), ctypes.byref(sv))
        return sv.value.str_val.decode("utf-8") if sv.value.str_val else "X"

    def get_signal_val_long(self) -> int:
        if self._gpi_type in (LOGIC, LOGIC_ARRAY) and self.get_num_elems() > 31:
            bs = self.get_signal_val_binstr()
            if not bs or any(c not in "01" for c in bs):
                return 0
            v = int(bs, 2)
            if self.get_signed() and bs[0] == "1":
                v -= 1 << len(bs)
            return v
        sv = SVpiValue()
        sv.format = VPI_INT_VAL
        self._backend.lib.vpi_get_value(ctypes.c_void_p(self._h), ctypes.byref(sv))
        return int(sv.value.integer)

    def get_signal_val_real(self) -> float:
        sv = SVpiValue()
        sv.format = VPI_REAL_VAL
        self._backend.lib.vpi_get_value(ctypes.c_void_p(self._h), ctypes.byref(sv))
        return float(sv.value.real)

    def get_signal_val_str(self) -> bytes:
        return self.get_signal_val_binstr().encode("utf-8")

    def _action_to_vpi_flags(self, action: int) -> int:
        if action == _GPI_FORCE:
            return VPI_FORCE_FLAG
        if action == _GPI_RELEASE:
            return VPI_RELEASE_FLAG
        return VPI_NO_DELAY

    def set_signal_val_binstr(self, action: int, value: str) -> None:
        flags = self._action_to_vpi_flags(action)
        if flags == VPI_RELEASE_FLAG:
            self._backend.lib.vpi_put_value(
                ctypes.c_void_p(self._h), None, None, VPI_RELEASE_FLAG
            )
            return
        sv = SVpiValue()
        raw = str(value).encode("utf-8")
        sv.format = VPI_BIN_STR_VAL
        sv.value.str_val = raw
        self._backend.lib.vpi_put_value(
            ctypes.c_void_p(self._h), ctypes.byref(sv), None, flags
        )

    def set_signal_val_int(self, action: int, value: int) -> None:
        flags = self._action_to_vpi_flags(action)
        if flags == VPI_RELEASE_FLAG:
            self._backend.lib.vpi_put_value(
                ctypes.c_void_p(self._h), None, None, VPI_RELEASE_FLAG
            )
            return
        val_int = int(value)
        width = max(1, self.get_num_elems())
        if self._gpi_type in (LOGIC, LOGIC_ARRAY) and (width > 31 or val_int < 0):
            mask = (1 << width) - 1
            bin_s = format(val_int & mask, f"0{width}b")
            self.set_signal_val_binstr(action, bin_s)
            return
        sv = SVpiValue()
        sv.format = VPI_INT_VAL
        sv.value.integer = val_int
        self._backend.lib.vpi_put_value(
            ctypes.c_void_p(self._h), ctypes.byref(sv), None, flags
        )

    def set_signal_val_real(self, action: int, value: float) -> None:
        flags = self._action_to_vpi_flags(action)
        if flags == VPI_RELEASE_FLAG:
            self._backend.lib.vpi_put_value(
                ctypes.c_void_p(self._h), None, None, VPI_RELEASE_FLAG
            )
            return
        sv = SVpiValue()
        sv.format = VPI_REAL_VAL
        sv.value.real = float(value)
        self._backend.lib.vpi_put_value(
            ctypes.c_void_p(self._h), ctypes.byref(sv), None, flags
        )

    def set_signal_val_str(self, action: int, value: bytes) -> None:
        s = value.decode("utf-8") if isinstance(value, (bytes, bytearray)) else str(value)
        self.set_signal_val_binstr(action, s)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, sim_obj) and self._h == other._h

    def __ne__(self, other: object) -> bool:
        return not self.__eq__(other)

    def __hash__(self) -> int:
        return hash(self._h)


class cpp_clock:
    """Native GPI clock driver scheduled inside `_ForklineGpiBackend`."""

    def __init__(self, backend: "_ForklineGpiBackend", hdl: sim_obj):
        self._backend = backend
        self._hdl = hdl
        self._running = False
        self._period = 0
        self._high = 0
        self._low = 0
        self._action = _GPI_DEPOSIT
        self._next_val = 0
        self._cb_id: Optional[int] = None

    def start(
        self, period_steps: int, high_steps: int, start_high: bool, set_action: int
    ) -> None:
        self._period = int(period_steps)
        self._high = int(high_steps)
        self._low = max(1, self._period - self._high)
        self._action = int(set_action)
        self._running = True
        init_val = "1" if start_high else "0"
        self._hdl.set_signal_val_binstr(self._action, init_val)
        self._next_val = 0 if start_high else 1
        first_delay = self._high if start_high else self._low
        self._schedule_next(first_delay)

    def _schedule_next(self, delay_fs: int) -> None:
        if not self._running:
            return
        self._cb_id = self._backend._schedule_clock_tick(delay_fs, self._tick)

    def _tick(self) -> None:
        if not self._running or not self._backend.running:
            return
        val = self._next_val
        self._hdl.set_signal_val_binstr(self._action, "1" if val else "0")
        self._next_val = 0 if val else 1
        self._schedule_next(self._high if val else self._low)

    def stop(self) -> None:
        self._running = False
        if self._cb_id is not None:
            self._backend._cancel_clock_tick(self._cb_id)
            self._cb_id = None


class _ForklineGpiBackend:
    """In-process GPI scheduler bridging `cocotb` coroutines to `forkline_vpi`."""

    def __init__(
        self,
        sources: Iterable[str | Path],
        top: str,
        *,
        generics: Optional[dict[str, Any]] = None,
        enable_coverage: bool = False,
        plusargs: Optional[list[str]] = None,
        vpi_lib: Optional[str | Path] = None,
        quiet: bool = True,
    ):
        lib_path = find_vpi_library(vpi_lib)
        self.lib = ctypes.CDLL(str(lib_path))
        _bind_vpi_abi(self.lib)

        files_csv = ";".join(str(p) for p in sources)
        gen_csv = (
            ";".join(f"{k}={v}" for k, v in generics.items()) if generics else ""
        )
        rc = self.lib.forkline_vpi_load_opts(
            top.encode("utf-8"),
            files_csv.encode("utf-8"),
            gen_csv.encode("utf-8") if gen_csv else None,
            1 if enable_coverage else 0,
        )
        if rc != 0:
            err_raw = self.lib.forkline_vpi_last_error()
            err_msg = err_raw.decode("utf-8", errors="replace") if err_raw else ""
            raise RuntimeError(
                f"forkline_vpi_load_opts failed (rc={rc}): {err_msg}"
            )
        self.lib.forkline_vpi_set_quiet(1 if quiet else 0)

        self.top_name = top
        self.argv = list(plusargs or [])
        self.running = True
        self._handles: dict[int, sim_obj] = {}
        self._next_cb_id = 1

        # Callback tables
        self._timed_heap: list[tuple[int, int, Callable[..., Any], tuple[Any, ...]]] = []
        self._timed_active: set[int] = set()
        self._clock_heap: list[tuple[int, int, Callable[[], None]]] = []
        self._clock_active: set[int] = set()
        self._clock_snaps: dict[str, tuple[list[tuple[int, int, Callable[[], None]]], set[int]]] = {}
        self._vc_cbs: dict[int, tuple[int, int, Callable[..., Any], tuple[Any, ...], str]] = {}
        self._vc_by_handle: dict[int, list[int]] = {}
        self._rw_cbs: list[tuple[int, Callable[..., Any], tuple[Any, ...]]] = []
        self._ro_cbs: list[tuple[int, Callable[..., Any], tuple[Any, ...]]] = []
        self._nextstep_cbs: list[tuple[int, Callable[..., Any], tuple[Any, ...]]] = []
        self._sim_event_cb: Optional[Callable[[], Any]] = None
        self._changed_buf = (ctypes.c_size_t * 4096)()

    def wrap_handle(self, h: int) -> sim_obj:
        obj = self._handles.get(h)
        if obj is None:
            obj = sim_obj(self, h)
            self._handles[h] = obj
        return obj

    def now_fs(self) -> int:
        t = SVpiTime()
        self.lib.vpi_get_time(None, ctypes.byref(t))
        return (int(t.high) << 32) | int(t.low)

    def get_sim_time(self) -> tuple[int, int]:
        t = SVpiTime()
        self.lib.vpi_get_time(None, ctypes.byref(t))
        return (int(t.high), int(t.low))

    def get_root_handle(self, name: Optional[str]) -> Optional[sim_obj]:
        if name:
            h = self.lib.vpi_handle_by_name(name.encode("utf-8"), None)
            if h:
                return self.wrap_handle(int(h))
        h = self.lib.vpi_handle(VPI_MODULE, None)
        return self.wrap_handle(int(h)) if h else None

    def root_iterate(self) -> sim_obj_iterator:
        root = self.get_root_handle(None)
        return sim_obj_iterator([root] if root is not None else [])

    def _alloc_id(self) -> int:
        cid = self._next_cb_id
        self._next_cb_id += 1
        return cid

    def _schedule_clock_tick(self, delay_fs: int, fn: Callable[[], None]) -> int:
        cid = self._alloc_id()
        wake = self.now_fs() + max(1, int(delay_fs))
        self._clock_active.add(cid)
        heapq.heappush(self._clock_heap, (wake, cid, fn))
        return cid

    def _cancel_clock_tick(self, cid: int) -> None:
        self._clock_active.discard(cid)

    def register_timed_callback(
        self, delay_steps: int, func: Callable[..., Any], *args: Any
    ) -> sim_callback:
        cid = self._alloc_id()
        wake = self.now_fs() + max(0, int(delay_steps))
        self._timed_active.add(cid)
        heapq.heappush(self._timed_heap, (wake, cid, func, args))
        return sim_callback(cid, self._timed_active.discard)

    def register_value_change_callback(
        self, signal: sim_obj, func: Callable[..., Any], edge: int, *args: Any
    ) -> sim_callback:
        cid = self._alloc_id()
        cur = signal.get_signal_val_binstr()
        self._vc_cbs[cid] = (signal._h, int(edge), func, args, cur)
        self._vc_by_handle.setdefault(signal._h, []).append(cid)
        return sim_callback(cid, self._remove_vc_cb)

    def _remove_vc_cb(self, cid: int) -> None:
        entry = self._vc_cbs.pop(cid, None)
        if entry is not None:
            sig_h = entry[0]
            lst = self._vc_by_handle.get(sig_h)
            if lst and cid in lst:
                lst.remove(cid)
                if not lst:
                    self._vc_by_handle.pop(sig_h, None)

    def register_rwsynch_callback(
        self, func: Callable[..., Any], *args: Any
    ) -> sim_callback:
        cid = self._alloc_id()
        self._rw_cbs.append((cid, func, args))
        return sim_callback(cid, lambda c: self._drop_list_cb(self._rw_cbs, c))

    def register_readonly_callback(
        self, func: Callable[..., Any], *args: Any
    ) -> sim_callback:
        cid = self._alloc_id()
        self._ro_cbs.append((cid, func, args))
        return sim_callback(cid, lambda c: self._drop_list_cb(self._ro_cbs, c))

    def register_nextstep_callback(
        self, func: Callable[..., Any], *args: Any
    ) -> sim_callback:
        cid = self._alloc_id()
        self._nextstep_cbs.append((cid, func, args))
        return sim_callback(cid, lambda c: self._drop_list_cb(self._nextstep_cbs, c))

    @staticmethod
    def _drop_list_cb(
        lst: list[tuple[int, Callable[..., Any], tuple[Any, ...]]], cid: int
    ) -> None:
        for idx, item in enumerate(lst):
            if item[0] == cid:
                lst.pop(idx)
                break

    def _peek_heap_time(self, heap: list[Any], active: set[int]) -> Optional[int]:
        while heap and heap[0][1] not in active:
            heapq.heappop(heap)
        return heap[0][0] if heap else None

    def _fire_value_changes(self, changed_handles: list[int]) -> None:
        if not changed_handles or not self._vc_by_handle:
            return
        to_fire: list[tuple[Callable[..., Any], tuple[Any, ...]]] = []
        for h in changed_handles:
            cids = self._vc_by_handle.get(h)
            if not cids:
                continue
            cur = self.wrap_handle(h).get_signal_val_binstr()
            for cid in list(cids):
                entry = self._vc_cbs.get(cid)
                if entry is None:
                    continue
                sig_h, edge, fn, args, prev = entry
                if cur == prev:
                    continue
                self._vc_cbs[cid] = (sig_h, edge, fn, args, cur)
                if edge == VALUE_CHANGE:
                    matched = True
                elif edge == RISING:
                    matched = prev != "1" and cur == "1"
                elif edge == FALLING:
                    matched = prev != "0" and cur == "0"
                else:
                    matched = True
                if matched:
                    self._remove_vc_cb(cid)
                    to_fire.append((fn, args))
        for fn, args in to_fire:
            if not self.running:
                break
            fn(*args)

    def _extract_changed(self, n: int) -> list[int]:
        if n <= 0:
            return []
        cap = len(self._changed_buf)
        take = min(n, cap)
        changed = [int(self._changed_buf[i]) for i in range(take)]
        if n >= cap:
            new_cap = max(cap * 2, n + 1024)
            self._changed_buf = (ctypes.c_size_t * new_cap)()
            if n > cap and self._vc_by_handle:
                seen = set(changed)
                for h in self._vc_by_handle:
                    if h not in seen:
                        seen.add(h)
                        changed.append(h)
        return changed

    def _settle_and_dispatch(self) -> None:
        for _ in range(1000):
            if not self.running:
                return
            if not self.lib.forkline_vpi_has_deltas():
                break
            n = self.lib.forkline_vpi_settle_deltas(
                self._changed_buf, len(self._changed_buf)
            )
            if n > 0:
                changed = self._extract_changed(n)
                self._fire_value_changes(changed)
            else:
                break

    def _refresh_vc_baselines(self) -> None:
        for cid, (sig_h, edge, fn, args, _prev) in list(self._vc_cbs.items()):
            cur = self.wrap_handle(sig_h).get_signal_val_binstr()
            self._vc_cbs[cid] = (sig_h, edge, fn, args, cur)

    def run_event_loop(self, max_fs: int = 10_000_000_000_000) -> None:
        """Pump IEEE GPI phases until `stop_simulator()` or no active user callbacks remain."""
        next_sim_fs = ctypes.c_uint64(0)
        for _ in range(2_000_000):
            if not self.running or self.lib.forkline_vpi_is_stopped():
                break

            # 1. Settle any immediate deltas written by callbacks/clocks
            self._settle_and_dispatch()
            if not self.running:
                break

            # 2. Fire due timed callbacks at exact current now_fs (including 0-delay)
            now = self.now_fs()
            fired_timed = False
            while True:
                t_wake = self._peek_heap_time(self._timed_heap, self._timed_active)
                if t_wake is None or t_wake > now:
                    break
                _, cid, fn, args = heapq.heappop(self._timed_heap)
                self._timed_active.discard(cid)
                fired_timed = True
                fn(*args)
                if not self.running:
                    break
            if fired_timed:
                continue

            # 3. Fire ReadWriteSynch callbacks (with delta re-entry if they write signals)
            if self._rw_cbs:
                batch = list(self._rw_cbs)
                self._rw_cbs.clear()
                for _, fn, args in batch:
                    if not self.running:
                        break
                    fn(*args)
                if self.lib.forkline_vpi_has_deltas() or self._rw_cbs:
                    continue

            # 4. Fire ReadOnlySynch callbacks
            if self._ro_cbs:
                batch = list(self._ro_cbs)
                self._ro_cbs.clear()
                for _, fn, args in batch:
                    if not self.running:
                        break
                    fn(*args)
                if not self.running:
                    break

            # 5. Determine whether any user trigger is still waiting
            next_timed = self._peek_heap_time(self._timed_heap, self._timed_active)
            next_clk = self._peek_heap_time(self._clock_heap, self._clock_active)
            has_sim = self.lib.forkline_vpi_next_event_fs(ctypes.byref(next_sim_fs)) == 1
            sim_t = int(next_sim_fs.value) if has_sim else None

            has_user_wait = (
                next_timed is not None
                or bool(self._vc_cbs)
                or bool(self._nextstep_cbs)
                or bool(self._rw_cbs)
                or bool(self._ro_cbs)
            )
            if not has_user_wait:
                break

            candidates = [t for t in (next_timed, next_clk, sim_t) if t is not None]
            if not candidates:
                if self._nextstep_cbs:
                    target = now + 1
                else:
                    break
            else:
                target = min(candidates)

            if target > max_fs:
                break

            # 6. Advance simulation slot to `target`
            n = self.lib.forkline_vpi_step_slot(
                target, self._changed_buf, len(self._changed_buf)
            )
            if n == -2:
                break
            changed = self._extract_changed(n)

            new_now = self.now_fs()

            # 7. Fire due native GPI clock ticks at `new_now` and settle their deltas
            clk_fired = False
            while True:
                c_wake = self._peek_heap_time(self._clock_heap, self._clock_active)
                if c_wake is None or c_wake > new_now:
                    break
                _, cid, fn = heapq.heappop(self._clock_heap)
                self._clock_active.discard(cid)
                clk_fired = True
                fn()

            if clk_fired and self.lib.forkline_vpi_has_deltas():
                n2 = self.lib.forkline_vpi_settle_deltas(
                    self._changed_buf, len(self._changed_buf)
                )
                if n2 > 0:
                    seen = set(changed)
                    for h in self._extract_changed(n2):
                        if h not in seen:
                            seen.add(h)
                            changed.append(h)

            # 8. Dispatch NextTimeStep callbacks if simulation time advanced
            if new_now > now and self._nextstep_cbs:
                batch = list(self._nextstep_cbs)
                self._nextstep_cbs.clear()
                for _, fn, args in batch:
                    if not self.running:
                        break
                    fn(*args)

            # 9. Dispatch edge / value-change callbacks
            if changed:
                self._fire_value_changes(changed)

        # Shutdown sequence
        self.running = False
        if self._sim_event_cb is not None:
            cb = self._sim_event_cb
            self._sim_event_cb = None
            cb()

    def snapshot(self, tag: str) -> None:
        if self.lib.forkline_vpi_snapshot_save(tag.encode("utf-8")) != 0:
            raise RuntimeError(f"Forkline snapshot `{tag}` failed")
        self._clock_snaps[tag] = (list(self._clock_heap), set(self._clock_active))

    def restore(self, tag: str) -> None:
        if self.lib.forkline_vpi_snapshot_restore(tag.encode("utf-8")) != 0:
            raise RuntimeError(f"Forkline restore `{tag}` failed")
        snap = self._clock_snaps.get(tag)
        if snap is not None:
            self._clock_heap = list(snap[0])
            self._clock_active = set(snap[1])
        self._refresh_vc_baselines()


def _build_simulator_module(backend: _ForklineGpiBackend) -> types.ModuleType:
    """Create a `cocotb.simulator` module backed by `backend`."""
    mod = types.ModuleType("cocotb.simulator")

    # Constants
    for k, v in (
        ("UNKNOWN", UNKNOWN),
        ("MEMORY", MEMORY),
        ("MODULE", MODULE),
        ("NETARRAY", NETARRAY),
        ("ENUM", ENUM),
        ("STRUCTURE", STRUCTURE),
        ("REAL", REAL),
        ("INTEGER", INTEGER),
        ("STRING", STRING),
        ("FIXED_STRING", FIXED_STRING),
        ("GENARRAY", GENARRAY),
        ("PACKAGE", PACKAGE),
        ("PACKED", PACKED),
        ("LOGIC", LOGIC),
        ("LOGIC_ARRAY", LOGIC_ARRAY),
        ("OBJECTS", OBJECTS),
        ("DRIVERS", DRIVERS),
        ("LOADS", LOADS),
        ("VALUE_CHANGE", VALUE_CHANGE),
        ("RISING", RISING),
        ("FALLING", FALLING),
        ("RANGE_DOWN", RANGE_DOWN),
        ("RANGE_NO_DIR", RANGE_NO_DIR),
        ("RANGE_UP", RANGE_UP),
    ):
        setattr(mod, k, v)

    mod.sim_callback = sim_callback
    mod.sim_obj_iterator = sim_obj_iterator
    mod.sim_obj = sim_obj
    mod.cpp_clock = cpp_clock

    mod.get_precision = lambda: -15
    mod.get_root_handle = backend.get_root_handle
    mod.root_iterate = backend.root_iterate
    mod.get_sim_time = backend.get_sim_time
    mod.get_simulator_product = lambda: "Forkline"
    mod.get_simulator_version = lambda: "0.1.0"
    mod.get_simulator_args = lambda: list(backend.argv)
    mod.is_running = lambda: backend.running
    mod.set_gpi_log_level = lambda _level: None
    mod.package_iterate = lambda: sim_obj_iterator([])
    mod.register_timed_callback = backend.register_timed_callback
    mod.register_value_change_callback = backend.register_value_change_callback
    mod.register_rwsynch_callback = backend.register_rwsynch_callback
    mod.register_readonly_callback = backend.register_readonly_callback
    mod.register_nextstep_callback = backend.register_nextstep_callback
    mod.clock_create = lambda hdl: cpp_clock(backend, hdl)
    mod.initialize_logger = lambda _log_func, _get_logger: None

    def _stop_simulator() -> None:
        backend.running = False
        backend.lib.vpi_control(67)  # VPI_FINISH

    def _set_sim_event_callback(cb: Callable[[], object]) -> None:
        backend._sim_event_cb = cb

    mod.stop_simulator = _stop_simulator
    mod.set_sim_event_callback = _set_sim_event_callback
    return mod


def snapshot(tag: str) -> None:
    """Save a Forkline CoW timeline snapshot from inside an active `@cocotb.test()`."""
    if _ACTIVE_BACKEND is None:
        raise RuntimeError("No active Forkline cocotb simulation session")
    _ACTIVE_BACKEND.snapshot(tag)


def restore(tag: str) -> None:
    """Restore a Forkline CoW timeline snapshot from inside an active `@cocotb.test()`."""
    if _ACTIVE_BACKEND is None:
        raise RuntimeError("No active Forkline cocotb simulation session")
    _ACTIVE_BACKEND.restore(tag)


def run_cocotb_tests(
    sources: Iterable[str | Path],
    hdl_toplevel: str,
    test_module: str,
    *,
    generics: Optional[dict[str, Any]] = None,
    plusargs: Optional[list[str]] = None,
    seed: Optional[int] = None,
    test_filter: Optional[str] = None,
    results_xml: Optional[str | Path] = None,
    max_fs: int = 10_000_000_000_000,
    enable_coverage: bool = False,
    vpi_lib: Optional[str | Path] = None,
    quiet_vhdl: bool = True,
) -> dict[str, Any]:
    """Run standard unmodified `@cocotb.test()` coroutines directly on Forkline.

    Returns a dictionary with `passed`, `failed`, `skipped`, `total`, and `now_fs`.
    Raises `RuntimeError` if any cocotb test fails.
    """
    global _ACTIVE_BACKEND

    backend = _ForklineGpiBackend(
        sources=sources,
        top=hdl_toplevel,
        generics=generics,
        enable_coverage=enable_coverage,
        plusargs=plusargs,
        vpi_lib=vpi_lib,
        quiet=quiet_vhdl,
    )
    _ACTIVE_BACKEND = backend

    env_keys = (
        "COCOTB_TEST_MODULES",
        "COCOTB_TOPLEVEL",
        "COCOTB_RANDOM_SEED",
        "COCOTB_TEST_FILTER",
        "COCOTB_RESULTS_FILE",
    )
    saved_env = {k: os.environ.get(k) for k in env_keys}

    try:
        # Configure environment expected by cocotb 2.x before loading pygpi entry points
        os.environ["COCOTB_TEST_MODULES"] = test_module
        os.environ["COCOTB_TOPLEVEL"] = hdl_toplevel
        if seed is not None:
            os.environ["COCOTB_RANDOM_SEED"] = str(int(seed))
        else:
            os.environ.pop("COCOTB_RANDOM_SEED", None)
        if test_filter:
            os.environ["COCOTB_TEST_FILTER"] = test_filter
        else:
            os.environ.pop("COCOTB_TEST_FILTER", None)
        if results_xml:
            os.environ["COCOTB_RESULTS_FILE"] = str(results_xml)
        else:
            import tempfile

            os.environ["COCOTB_RESULTS_FILE"] = str(
                Path(tempfile.gettempdir()) / "forkline_cocotb_results.xml"
            )

        sim_mod = _build_simulator_module(backend)
        sys.modules["cocotb.simulator"] = sim_mod

        import cocotb
        import cocotb._init
        import cocotb.logging
        import cocotb.regression

        # Rebind any already-imported `cocotb.*` module that cached `from cocotb import simulator`
        for mod_name, mod_obj in list(sys.modules.items()):
            if mod_obj is not None and (mod_name == "cocotb" or mod_name.startswith("cocotb.")):
                if hasattr(mod_obj, "simulator"):
                    setattr(mod_obj, "simulator", sim_mod)

        # Clear cached handle singletons from any prior in-process run
        import cocotb.handle
        if hasattr(cocotb.handle, "_handle2obj"):
            cocotb.handle._handle2obj.clear()

        cocotb.logging._configure()
        cocotb._init.init_package_from_simulation()
        cocotb.regression._run_regression()

        backend.run_event_loop(max_fs=max_fs)

        mgr = cocotb.regression._manager_inst
        passed = int(getattr(mgr, "passed", 0))
        failed = int(getattr(mgr, "failures", 0))
        skipped = int(getattr(mgr, "skipped", 0))
        summary = {
            "total": passed + failed + skipped,
            "passed": passed,
            "failed": failed,
            "skipped": skipped,
            "now_fs": backend.now_fs(),
        }
    finally:
        _ACTIVE_BACKEND = None
        for k, prev_val in saved_env.items():
            if prev_val is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = prev_val

    if summary["failed"] > 0 or summary["total"] == 0:
        raise RuntimeError(
            f"cocotb regression failed on `{hdl_toplevel}` ({test_module}): {summary}"
        )
    return summary
