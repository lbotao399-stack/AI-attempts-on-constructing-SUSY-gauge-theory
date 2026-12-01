"""Replay exact controls of the isolated quantum-existence contribution."""

from pathlib import Path
import subprocess
import sys


def main():
    directory = Path(__file__).resolve().parent
    calculations = (
        "compact_lattice.py",
        "independent_matrix_audit.py",
        "compact_link_checks.py",
        "one_loop_blocking.py",
        "trace_sector_checks.py",
    )
    for calculation in calculations:
        print("\n" + calculation, flush=True)
        subprocess.run([sys.executable, "-I", "-B", str(directory / calculation)], check=True)
    print(f"\n{len(calculations)} isolated calculations passed.")


if __name__ == "__main__":
    main()
