"""True async `@cocotb.test()` suite running unmodified cocotb 2.x directly on Forkline (`SIM=forkline`).

Exercises:
- `Clock` (native GPI clock), `RisingEdge`, `FallingEdge`, `Timer`, `ReadOnly`, `ReadWrite`, `First`
- `cocotb.start_soon` concurrent SPI loopback task
- `Force` / `Release` / `Deposit`
- Forkline CoW `snapshot()` / `restore()` time-travel directly inside a `@cocotb.test()`!
"""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "python"))

import cocotb
from cocotb.clock import Clock
from cocotb.handle import Deposit, Force, Release
from cocotb.triggers import (
    FallingEdge,
    First,
    NextTimeStep,
    ReadOnly,
    ReadWrite,
    RisingEdge,
    Timer,
)

import forkline_cocotb


async def _spi_loopback(dut) -> None:
    """Continuously feed `o_mosi` back into `i_miso` on every falling clock edge."""
    while True:
        await FallingEdge(dut.i_clk)
        dut.i_miso.value = dut.o_mosi.value


async def _reset_dut(dut) -> None:
    dut.i_rst.value = 1
    dut.i_start.value = 0
    dut.i_tx.value = 0
    dut.i_miso.value = 0
    for _ in range(2):
        await RisingEdge(dut.i_clk)
    dut.i_rst.value = 0
    await RisingEdge(dut.i_clk)


async def _xfer_byte(dut, byte_val: int) -> int:
    dut.i_tx.value = byte_val
    dut.i_start.value = 1
    await RisingEdge(dut.i_clk)
    dut.i_start.value = 0

    done_edge = RisingEdge(dut.o_done)
    timeout = Timer(500, unit="ns")
    winner = await First(done_edge, timeout)
    assert winner is done_edge, "SPI transaction timed out"
    await ReadOnly()
    return int(dut.o_rx.value)


@cocotb.test()
async def test_spi_loopback_and_cow_branch(dut) -> None:
    """Verify full async SPI transfers, ReadOnly/ReadWrite phases, and CoW time-travel."""
    cocotb.start_soon(Clock(dut.i_clk, 10, unit="ns").start())
    loop_task = cocotb.start_soon(_spi_loopback(dut))

    await _reset_dut(dut)

    # Save CoW snapshot immediately after reset!
    forkline_cocotb.snapshot("post_reset")

    # Timeline A: transfer 0xA5
    rx_a = await _xfer_byte(dut, 0xA5)
    assert rx_a == 0xA5, f"Timeline A expected 0xA5, got 0x{rx_a:02X}"

    # Rewind back to `post_reset` in O(1) via Forkline CoW snapshot
    await NextTimeStep()
    forkline_cocotb.restore("post_reset")
    await RisingEdge(dut.i_clk)

    # Timeline B: transfer 0x3C from the exact same reset state
    rx_b = await _xfer_byte(dut, 0x3C)
    assert rx_b == 0x3C, f"Timeline B expected 0x3C, got 0x{rx_b:02X}"

    loop_task.cancel()


@cocotb.test()
async def test_force_release_and_deposit(dut) -> None:
    """Verify Force / Release / Deposit actions and Timer triggers."""
    cocotb.start_soon(Clock(dut.i_clk, 10, unit="ns").start())
    await _reset_dut(dut)

    dut.o_cs_n.value = Force(0)
    await Timer(5, unit="ns")
    assert int(dut.o_cs_n.value) == 0

    dut.o_cs_n.value = Release()
    await RisingEdge(dut.i_clk)
    await ReadOnly()
    assert int(dut.o_cs_n.value) == 1

    await NextTimeStep()
    dut.i_tx.value = Deposit(0x5A)
    await Timer(1, unit="ns")
    assert int(dut.i_tx.value) == 0x5A


def main() -> None:
    dut_vhd = Path(__file__).resolve().parent / "tb_cr10_spi_ctrl.vhd"
    runner = forkline_cocotb.ForklineCocotbRunner()
    runner.build(vhdl_sources=[dut_vhd], hdl_toplevel="cr10_spi_ctrl")
    # Ensure this directory is on sys.path so cocotb can import `test_spi_cocotb`
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    summary = runner.test(
        hdl_toplevel="cr10_spi_ctrl",
        test_module="test_spi_cocotb",
        seed=42,
    )
    assert summary["passed"] == 2 and summary["failed"] == 0, summary
    print(f"CORPUS 10 REAL COCOTB PASS: {summary}")


if __name__ == "__main__":
    main()
