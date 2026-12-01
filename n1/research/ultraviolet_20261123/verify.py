"""Run the exact certificates for the additional ultraviolet research."""

import json
from pathlib import Path
import platform
import subprocess
import sys

import sympy


ROOT = Path(__file__).resolve().parent
SCRIPTS = [
    "fermion_fifth_remainder.py",
    "verify_dyadic_majorana_normalization.py",
    "audit_majorana.py",
]


def main():
    print("Python:", platform.python_version())
    print("SymPy:", sympy.__version__)
    for script in SCRIPTS:
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(ROOT / script)],
            cwd=ROOT,
            text=True,
            capture_output=True,
        )
        print("\n" + script)
        print(result.stdout, end="")
        if result.stderr:
            print(result.stderr, file=sys.stderr, end="")
        if result.returncode:
            raise SystemExit(result.returncode)
        if script == "verify_dyadic_majorana_normalization.py":
            observed = json.loads(result.stdout)
            expected = json.loads(
                (ROOT / "dyadic_normalization_certificate.json").read_text()
            )
            assert observed == expected, "Committed certificate differs from replay."
            print("Committed exact certificate matches the replay.")
    print("\nAll 3 exact scripts passed.")
    print("Continuum supersymmetric Yang-Mills existence proved: false.")


if __name__ == "__main__":
    main()
