#!/usr/bin/env python3
"""Replay the archived non-Wilson-Majorana calculations in isolated Python processes."""

from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent

ARCHIVED_CALCULATIONS = (
    "native_25_26/winding_density/verify_windings.py",
    "native_25_26/compact_reflection/uniform_kernel.py",
    "native_25_26/compact_reflection/check_separated_pole.py",
    "native_25_26/compact_reflection/check_magnetic_zero_mode.py",
    "native_25_26/based_one_loop/verify_based_response.py",
    "later_targets/mssm/invariants.py",
    "later_targets/mssm/higgs_mass.py",
    "later_targets/n4/ward.py",
    "later_targets/n4/exact_q_regulator.py",
    "later_targets/n4/auxiliary_shift.py",
)


def main() -> int:
    for calculation in ARCHIVED_CALCULATIONS:
        print(f"\narchive/dormant_routes/{calculation}", flush=True)
        subprocess.run([sys.executable, "-I", "-B", str(HERE / calculation)], check=True)
    print(f"\n{len(ARCHIVED_CALCULATIONS)} archived calculations passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
