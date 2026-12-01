"""Replay the exact calculations for the target continuum research notes.

This verifies algebraic certificates, not a four-dimensional existence
theorem. The analytic statements and their hypotheses are in the notes.
"""

from pathlib import Path
import json
import subprocess
import sys

import sympy


def main():
    directory = Path(__file__).resolve().parent
    calculations = (
        "native_transfer.py",
        "verify_native_covariance.py",
        "verify_character_calculation.py",
        "verify_transfer.py",
        "symmetry_certificate.py",
        "chiral_selection.py",
        "lift_certificate.py",
        "verify_wilson_majorana_reflection.py",
    )
    print("Python:", sys.version.split()[0], flush=True)
    print("SymPy:", sympy.__version__, flush=True)
    for name in calculations:
        print("\n" + name, flush=True)
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(directory / name)],
            check=True, text=True, capture_output=True,
        )
        print(result.stdout, end="", flush=True)
        if result.stderr:
            print(result.stderr, file=sys.stderr, end="", flush=True)
        recorded = (directory / name).with_suffix(".json")
        if recorded.exists():
            assert json.loads(result.stdout) == json.loads(recorded.read_text())
            print("Recorded exact JSON matches replay.", flush=True)
    print("\n{} exact calculations passed.".format(len(calculations)), flush=True)
    print("Continuum existence, a uniform Ward remainder, and critical mass "
          "are not certified by these calculations.", flush=True)


if __name__ == "__main__":
    main()
