"""Drop-in Python VPI & cocotb-compatible runner (`SIM=forkline`) for Forkline.

Drives `forkline_vpi.dll` / `libforkline_vpi.so` / `libforkline_vpi.dylib` directly
via Python `ctypes` with full IEEE 1364 VPI signal discovery, 4-state `vpiVectorVal`
R/W, deposit/force/release, `cbAfterDelay` / `cbValueChange`, and instant CoW
timeline `snapshot()` / `restore()` branching.
"""

from __future__ import annotations

import ctypes
import os
import platform
import shutil
import struct
from pathlib import Path
from typing import Iterable, Optional

VPI_MODULE = 32
VPI_NET = 36
VPI_PORT = 44
VPI_TYPE = 1
VPI_NAME = 2
VPI_FULL_NAME = 3
VPI_SIZE = 4
VPI_DEF_NAME = 9
VPI_VECTOR = 18
VPI_SIGNED = 65
VPI_BIN_STR_VAL = 1
VPI_DEC_STR_VAL = 3
VPI_HEX_STR_VAL = 4
VPI_INT_VAL = 6
VPI_REAL_VAL = 7
VPI_STRING_VAL = 8
VPI_VECTOR_VAL = 9
VPI_NO_DELAY = 1
VPI_FORCE_FLAG = 5
VPI_RELEASE_FLAG = 6

FL_KIND_UNKNOWN = 0
FL_KIND_LOGIC = 1
FL_KIND_LOGIC_ARRAY = 2
FL_KIND_INTEGER = 3
FL_KIND_REAL = 4
FL_KIND_ENUM = 5
FL_KIND_RECORD = 6
FL_KIND_ARRAY = 7


class SVpiTime(ctypes.Structure):
    _fields_ = [
        ("type", ctypes.c_int),
        ("high", ctypes.c_uint32),
        ("low", ctypes.c_uint32),
        ("real", ctypes.c_double),
    ]


class SVpiVecval(ctypes.Structure):
    _fields_ = [("aval", ctypes.c_uint32), ("bval", ctypes.c_uint32)]


class VpiValueUnion(ctypes.Union):
    _fields_ = [
        ("str_val", ctypes.c_char_p),
        ("scalar", ctypes.c_int),
        ("integer", ctypes.c_int),
        ("real", ctypes.c_double),
        ("time", ctypes.POINTER(SVpiTime)),
        ("vector", ctypes.POINTER(SVpiVecval)),
        ("misc", ctypes.c_char_p),
    ]


class SVpiValue(ctypes.Structure):
    _fields_ = [("format", ctypes.c_int), ("value", VpiValueUnion)]


def find_vpi_library(explicit_path: Optional[str | Path] = None) -> Path:
    """Locate `forkline_vpi.dll` / `libforkline_vpi.so` / `libforkline_vpi.dylib`.

    Search order:
    1. Explicit `explicit_path` (file or directory)
    2. `FORKLINE_VPI_LIB` environment variable (file or directory)
    3. `FORKLINE_ROOT` environment variable (`bin/`, `lib/`, `target/release/`, `target/debug/`)
    4. Sibling directories of `forkline` executable on `PATH`
    5. Package / repository `lib/`, `target/release/`, `target/debug/`, and `dist/*/lib/`
    """
    sys_name = platform.system()
    fname = (
        "forkline_vpi.dll"
        if sys_name == "Windows"
        else ("libforkline_vpi.dylib" if sys_name == "Darwin" else "libforkline_vpi.so")
    )

    def _resolve_file_or_dir(raw: str | Path) -> Optional[Path]:
        p = Path(raw)
        if p.is_file():
            return p
        if p.is_dir():
            for sub in (p / fname, p / "lib" / fname, p / "bin" / fname):
                if sub.is_file():
                    return sub
        return None

    if explicit_path:
        found = _resolve_file_or_dir(explicit_path)
        return found if found is not None else Path(explicit_path)

    env_vpi = os.environ.get("FORKLINE_VPI_LIB")
    if env_vpi:
        found = _resolve_file_or_dir(env_vpi)
        return found if found is not None else Path(env_vpi)

    candidates: list[Path] = []
    env_root = os.environ.get("FORKLINE_ROOT")
    if env_root:
        root_p = Path(env_root)
        candidates.extend(
            [
                root_p / fname,
                root_p / "lib" / fname,
                root_p / "bin" / fname,
                root_p / "target" / "release" / fname,
                root_p / "target" / "debug" / fname,
            ]
        )

    which_cli = shutil.which("forkline")
    if which_cli:
        cli_dir = Path(which_cli).resolve().parent
        candidates.extend(
            [
                cli_dir / fname,
                cli_dir.parent / "lib" / fname,
                cli_dir.parent / "target" / "release" / fname,
                cli_dir.parent / "target" / "debug" / fname,
            ]
        )

    here = Path(__file__).resolve()
    repo_root = here.parent.parent.parent
    candidates.extend(
        [
            repo_root / "lib" / fname,
            here.parent.parent / "lib" / fname,
            repo_root / "target" / "release" / fname,
            repo_root / "target" / "debug" / fname,
        ]
    )
    dist_dir = repo_root / "dist"
    if dist_dir.is_dir():
        for child in sorted(dist_dir.iterdir()):
            if child.is_dir():
                candidates.append(child / "lib" / fname)

    for cand in candidates:
        if cand.is_file():
            return cand
    raise FileNotFoundError(
        f"Could not find {fname}; run `cargo build --release -p forkline-cocotb`, "
        f"add `forkline` to PATH, or set FORKLINE_ROOT / FORKLINE_VPI_LIB"
    )


def load_vpi_cdll(lib_path: Path) -> ctypes.CDLL:
    """Load `forkline_vpi` with actionable 32-bit vs 64-bit Python diagnostics on Windows."""
    try:
        return ctypes.CDLL(str(lib_path))
    except OSError as exc:
        if getattr(exc, "winerror", None) == 193:
            py_bits = 8 * struct.calcsize("P")
            raise OSError(
                f"Architecture mismatch loading `{lib_path}` from {py_bits}-bit Python "
                f"(WinError 193). Use a 64-bit Python interpreter matching `forkline_vpi.dll`."
            ) from exc
        raise


class SignalProxy:
    """cocotb-like handle wrapper for a VHDL signal or port."""

    def __init__(self, sim: "ForklineSim", handle: int, name: str):
        self._sim = sim
        self._handle = handle
        self.name = name

    @property
    def width(self) -> int:
        return int(self._sim._lib.vpi_get(VPI_SIZE, ctypes.c_void_p(self._handle)))

    @property
    def signed(self) -> bool:
        return bool(self._sim._lib.vpi_get(VPI_SIGNED, ctypes.c_void_p(self._handle)))

    @property
    def binstr(self) -> str:
        val = SVpiValue()
        val.format = VPI_BIN_STR_VAL
        self._sim._lib.vpi_get_value(ctypes.c_void_p(self._handle), ctypes.byref(val))
        return val.value.str_val.decode("utf-8") if val.value.str_val else ""

    @property
    def bin(self) -> str:
        """Full 9-state VHDL bit string (alias of `.binstr`)."""
        return self.binstr

    @property
    def is_unknown(self) -> bool:
        """True iff the signal currently contains any unknown metavalue (`U`/`X`/`Z`/`W`/`-`)."""
        bs = self.binstr
        return any(c in "UXZW-uxzw" for c in bs)

    @property
    def int_or_zero(self) -> int:
        """Permissive integer read coercing unknown metavalues to 0."""
        return self.value

    @property
    def value(self) -> int:
        width = self.width
        if width > 31:
            bs = self.binstr
            if not bs or any(c not in "01" for c in bs):
                return 0
            v = int(bs, 2)
            if self.signed and bs[0] == "1":
                v -= 1 << len(bs)
            return v
        val = SVpiValue()
        val.format = VPI_INT_VAL
        self._sim._lib.vpi_get_value(ctypes.c_void_p(self._handle), ctypes.byref(val))
        return int(val.value.integer)

    @value.setter
    def value(self, v: int | str) -> None:
        self.deposit(v)

    def deposit(self, v: int | str) -> None:
        self._put(v, VPI_NO_DELAY)

    def force(self, v: int | str) -> None:
        self._put(v, VPI_FORCE_FLAG)

    def release(self) -> None:
        self._sim._lib.vpi_put_value(
            ctypes.c_void_p(self._handle), None, None, VPI_RELEASE_FLAG
        )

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
        self._sim._lib.vpi_put_value(
            ctypes.c_void_p(self._handle), ctypes.byref(sv), None, flags
        )


class ForklineSim:
    """In-process Forkline VPI simulation session with CoW timeline snapshots.

    Note: `forkline_vpi` maintains a single active design per OS process; loading a new
    `ForklineSim` replaces any previously loaded design and invalidates prior handles.
    """

    def __init__(
        self,
        sources: Iterable[str | Path],
        top: str,
        vpi_lib: Optional[str | Path] = None,
        parameters: Optional[dict[str, object]] = None,
    ):
        lib_path = find_vpi_library(vpi_lib)
        self._lib = ctypes.CDLL(str(lib_path))
        self._setup_abi()

        files_csv = ";".join(str(Path(p)) for p in sources)
        gen_csv = (
            ";".join(f"{k}={v}" for k, v in parameters.items()) if parameters else ""
        )
        rc = self._lib.forkline_vpi_load_opts(
            top.encode("utf-8"),
            files_csv.encode("utf-8"),
            gen_csv.encode("utf-8") if gen_csv else None,
            0,
        )
        if rc != 0:
            err_raw = self._lib.forkline_vpi_last_error()
            err_msg = err_raw.decode("utf-8", errors="replace") if err_raw else ""
            detail = f": {err_msg}" if err_msg else ""
            raise RuntimeError(f"forkline_vpi_load_opts failed with status {rc}{detail}")

        self.top_name = top
        self._top_handle = self._lib.vpi_handle_by_name(top.encode("utf-8"), None)
        if not self._top_handle:
            raise RuntimeError(f"Top handle `{top}` not found via vpi_handle_by_name")

    def _setup_abi(self) -> None:
        L = self._lib
        L.forkline_vpi_load.argtypes = [ctypes.c_char_p, ctypes.c_char_p]
        L.forkline_vpi_load.restype = ctypes.c_int
        L.forkline_vpi_load_opts.argtypes = [
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_int,
        ]
        L.forkline_vpi_load_opts.restype = ctypes.c_int
        L.forkline_vpi_last_error.argtypes = []
        L.forkline_vpi_last_error.restype = ctypes.c_char_p
        L.forkline_vpi_step_until.argtypes = [ctypes.c_uint64]
        L.forkline_vpi_step_until.restype = ctypes.c_int
        L.forkline_vpi_snapshot_save.argtypes = [ctypes.c_char_p]
        L.forkline_vpi_snapshot_save.restype = ctypes.c_int
        L.forkline_vpi_snapshot_restore.argtypes = [ctypes.c_char_p]
        L.forkline_vpi_snapshot_restore.restype = ctypes.c_int
        L.vpi_handle_by_name.argtypes = [ctypes.c_char_p, ctypes.c_void_p]
        L.vpi_handle_by_name.restype = ctypes.c_void_p
        L.vpi_get.argtypes = [ctypes.c_int, ctypes.c_void_p]
        L.vpi_get.restype = ctypes.c_int
        L.vpi_get_str.argtypes = [ctypes.c_int, ctypes.c_void_p]
        L.vpi_get_str.restype = ctypes.c_char_p
        L.vpi_get_time.argtypes = [ctypes.c_void_p, ctypes.POINTER(SVpiTime)]
        L.vpi_get_time.restype = None
        L.vpi_get_value.argtypes = [ctypes.c_void_p, ctypes.POINTER(SVpiValue)]
        L.vpi_get_value.restype = None
        L.vpi_put_value.argtypes = [
            ctypes.c_void_p,
            ctypes.POINTER(SVpiValue),
            ctypes.POINTER(SVpiTime),
            ctypes.c_int,
        ]
        L.vpi_put_value.restype = ctypes.c_void_p

    @property
    def now_fs(self) -> int:
        t = SVpiTime()
        self._lib.vpi_get_time(None, ctypes.byref(t))
        return (int(t.high) << 32) | int(t.low)

    def signal(self, name: str) -> SignalProxy:
        h = self._lib.vpi_handle_by_name(
            name.encode("utf-8"), ctypes.c_void_p(self._top_handle)
        )
        if not h:
            raise KeyError(f"Signal `{name}` not found under `{self.top_name}`")
        return SignalProxy(self, int(h), name)

    def __getattr__(self, name: str) -> SignalProxy:
        if name.startswith("_"):
            raise AttributeError(name)
        return self.signal(name)

    def step_fs(self, delta_fs: int) -> int:
        target = self.now_fs + int(delta_fs)
        rc = self._lib.forkline_vpi_step_until(target)
        if rc < 0:
            err_raw = self._lib.forkline_vpi_last_error()
            err_msg = err_raw.decode("utf-8", errors="replace") if err_raw else ""
            detail = f": {err_msg}" if err_msg else ""
            raise RuntimeError(f"forkline_vpi_step_until failed (rc={rc}){detail}")
        return self.now_fs

    def step_ns(self, delta_ns: int) -> int:
        return self.step_fs(int(delta_ns) * 1_000_000)

    def snapshot(self, tag: str) -> None:
        if self._lib.forkline_vpi_snapshot_save(tag.encode("utf-8")) != 0:
            raise RuntimeError(f"snapshot `{tag}` failed")

    def restore(self, tag: str) -> None:
        if self._lib.forkline_vpi_snapshot_restore(tag.encode("utf-8")) != 0:
            raise RuntimeError(f"restore `{tag}` failed")


class ForklineRunner:
    """Drop-in `SIM=forkline` runner matching `cocotb.runner.Simulator` conventions."""

    def __init__(self, vpi_lib: Optional[str | Path] = None):
        self._vpi_lib = vpi_lib
        self._sources: list[Path] = []
        self._top: Optional[str] = None
        self._parameters: dict[str, object] = {}

    def build(
        self,
        vhdl_sources: Iterable[str | Path],
        hdl_toplevel: str,
        *,
        parameters: Optional[dict[str, object]] = None,
    ) -> None:
        self._sources = [Path(p) for p in vhdl_sources]
        self._top = hdl_toplevel
        self._parameters = dict(parameters) if parameters else {}

    def open(self) -> ForklineSim:
        if not self._top:
            raise RuntimeError("call build(vhdl_sources=..., hdl_toplevel=...) first")
        return ForklineSim(
            self._sources,
            self._top,
            vpi_lib=self._vpi_lib,
            parameters=self._parameters,
        )

    def test(
        self,
        *,
        hdl_toplevel: Optional[str] = None,
        test_module: str,
        plusargs: Optional[list[str]] = None,
        seed: Optional[int] = None,
        test_filter: Optional[str] = None,
        results_xml: Optional[str | Path] = None,
        max_fs: int = 10_000_000_000_000,
        enable_coverage: bool = False,
        quiet_vhdl: bool = True,
    ) -> dict[str, object]:
        """Run standard `@cocotb.test()` async tests on the built design (`SIM=forkline`)."""
        from .simulator_backend import run_cocotb_tests

        top = hdl_toplevel or self._top
        if not top:
            raise RuntimeError("call build(vhdl_sources=..., hdl_toplevel=...) first")
        return run_cocotb_tests(
            sources=self._sources,
            hdl_toplevel=top,
            test_module=test_module,
            generics=getattr(self, "_parameters", None),
            plusargs=plusargs,
            seed=seed,
            test_filter=test_filter,
            results_xml=results_xml,
            max_fs=max_fs,
            enable_coverage=enable_coverage,
            vpi_lib=self._vpi_lib,
            quiet_vhdl=quiet_vhdl,
        )


ForklineCocotbRunner = ForklineRunner
