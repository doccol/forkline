"""Clean-room corpus 10 Python VPI E2E test for `cr10_spi_ctrl` (with CoW snapshot check)."""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "python"))

from forkline_cocotb import ForklineRunner  # noqa: E402


def main() -> None:
    src = Path(__file__).resolve().parent / "tb_cr10_spi_ctrl.vhd"
    runner = ForklineRunner()
    runner.build([src], "cr10_spi_ctrl")
    sim = runner.open()

    def tick() -> None:
        sim.i_clk.value = "0"
        sim.step_ns(5)
        # Feed MOSI back into MISO (SPI loopback driven from Python)
        sim.i_miso.value = sim.o_mosi.binstr
        sim.i_clk.value = "1"
        sim.step_ns(5)

    sim.i_rst.value = "1"
    sim.i_start.value = "0"
    sim.i_tx.value = "10100101"
    sim.i_miso.value = "0"
    tick()
    sim.i_rst.value = "0"
    sim.snapshot("post_reset")

    # Transaction 1: loopback 0xA5
    sim.i_start.value = "1"
    tick()
    sim.i_start.value = "0"
    saw_done = False
    for _ in range(20):
        tick()
        if sim.o_done.binstr == "1":
            saw_done = True
            break
    assert saw_done, "SPI transaction 1 never asserted o_done"
    assert sim.o_rx.value == 0xA5, f"expected 0xA5, got 0x{sim.o_rx.value:02X}"

    # CoW restore to post_reset and run Transaction 2 with 0x3C
    sim.restore("post_reset")
    sim.i_tx.value = "00111100"
    sim.i_start.value = "1"
    tick()
    sim.i_start.value = "0"
    saw_done = False
    for _ in range(20):
        tick()
        if sim.o_done.binstr == "1":
            saw_done = True
            break
    assert saw_done, "SPI transaction 2 never asserted o_done"
    assert sim.o_rx.value == 0x3C, f"expected 0x3C, got 0x{sim.o_rx.value:02X}"
    print("CORPUS 10 PYTHON VPI PASS: 0xA5 & CoW-branched 0x3C")


if __name__ == "__main__":
    main()
