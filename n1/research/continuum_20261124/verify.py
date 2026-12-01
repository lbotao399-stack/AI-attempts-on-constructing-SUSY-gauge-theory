"""Reproduce the three exact certificates for the 24 November results."""

import json
from pathlib import Path
import subprocess
import sys


def main():
    here = Path(__file__).resolve().parent
    pairs = (
        ("verify_background_locality.py", "background_locality_certificate.json"),
        ("verify_all_slabs.py", "all_slabs_certificate.json"),
        ("audit_coherent_transfer.py", "audit_coherent_transfer_certificate.json"),
    )
    for script, certificate in pairs:
        completed = subprocess.run(
            [sys.executable, "-I", "-B", str(here / script)],
            check=True, capture_output=True, text=True,
        )
        # The independent replay also prints its three completed temporal words.
        output = completed.stdout
        first_brace = output.find("{")
        if first_brace < 0:
            raise AssertionError("No structured certificate from " + script)
        actual = json.loads(output[first_brace:])
        expected = json.loads((here / certificate).read_text())
        if actual != expected:
            raise AssertionError("Recorded certificate differs from " + script)
        print("PASS " + script + ": exact recorded certificate reproduced", flush=True)
    print("All three certificate programs passed. Analytic hypotheses and proofs are in the notes.")


if __name__ == "__main__":
    main()
