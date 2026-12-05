"""Custom TB Python SDK (`forkline_tb`) E2E verification on clean-room SPI DUT.

Exercises zero-event-loop-overhead driving, `with sim.branch():` CoW branching,
`inject_bit_flip`, `xguard`, live statement/branch/FSM/toggle `coverage()`, and
`force` / `release`.
"""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "python"))

from forkline_tb import Session


def xfer_loopback(sim: Session, byte_val: int) -> int:
    sim.i_tx.value = byte_val
    sim.i_start.value = 1
    sim.tick_clock("i_clk", 1)
    sim.i_start.value = 0

    for _ in range(40):
        sim.i_clk.deposit("0")
        sim.step_ns(5)
        sim.i_miso.deposit(sim.o_mosi.binstr)
        sim.i_clk.deposit("1")
        sim.step_ns(5)
        if sim.o_done.value == 1:
            return sim.o_rx.value
    raise AssertionError("SPI transfer did not complete")


def main() -> None:
    dut_vhd = Path(__file__).resolve().parent / "tb_cr10_spi_ctrl.vhd"
    sim = Session([dut_vhd], "cr10_spi_ctrl", enable_coverage=True)

    # Reset
    sim.i_rst.value = 1
    sim.i_start.value = 0
    sim.i_tx.value = 0
    sim.i_miso.value = 0
    sim.tick_clock("i_clk", 2)
    sim.i_rst.value = 0
    sim.tick_clock("i_clk", 1)

    # Zero X/U signals after reset
    assert sim.xguard() == [], f"unexpected X/U after reset: {sim.xguard()}"

    # CoW timeline branch A (auto-restored on context exit!)
    with sim.branch("golden_post_reset"):
        rx_a = xfer_loopback(sim, 0xA5)
        assert rx_a == 0xA5, f"expected 0xA5, got 0x{rx_a:02X}"
        # Inject an SEU bit flip into r_rx bit 0 and confirm o_rx reflects it
        sim.signal("r_rx").inject_bit_flip(0)
        sim.settle()
        assert sim.o_rx.value == 0xA4, f"expected 0xA4 after bit flip, got 0x{sim.o_rx.value:02X}"

    # After branch exit, we are cleanly back at post-reset state
    assert sim.o_rx.value == 0x00

    # Branch B: transfer 0x5C and check live coverage
    rx_b = xfer_loopback(sim, 0x5C)
    assert rx_b == 0x5C, f"expected 0x5C, got 0x{rx_b:02X}"

    cov = sim.coverage()
    assert cov is not None and cov["summary"]["statements"]["hit"] > 0, cov
    assert cov["summary"]["branches"]["hit"] > 0, cov
    assert cov["summary"]["fsm_edges"]["hit"] > 0, cov

    # Force & release check
    sim.o_cs_n.force(0)
    sim.settle()
    assert sim.o_cs_n.value == 0
    sim.o_cs_n.release()
    sim.settle()
    assert sim.o_cs_n.value == 1

    print(
        f"CORPUS 10 CUSTOM TB SDK PASS: 0xA5/0x5C, SEU=0xA4, "
        f"stmts={cov['summary']['statements']['hit']}/{cov['summary']['statements']['total']}, "
        f"fsm_edges={cov['summary']['fsm_edges']['hit']}/{cov['summary']['fsm_edges']['total']}"
    )


if __name__ == "__main__":
    main()
