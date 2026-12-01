"""Replay the isolated classical quartic contribution, with exact arithmetic."""

from pathlib import Path
import subprocess
import sys


def main():
    directory = Path(__file__).resolve().parent
    calculations = (
        "fixed_action_four_gluino.py",
        "sym_quartic.py",
        "independent_fourpoint.py",
        "independent_components.py",
        "closure_replay.py",
        "bv_sign_control.py",
    )
    for calculation in calculations:
        print(f"\n{calculation}", flush=True)
        subprocess.run([sys.executable, "-I", "-B", str(directory / calculation)], check=True)
    print(f"\n{len(calculations)} isolated calculations passed.")


if __name__ == "__main__":
    main()
