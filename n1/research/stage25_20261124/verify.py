#!/usr/bin/env python3
"""Replay the exact stage-25 certificates; this is not a proof assistant."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
PAIRS = (
    ("verify_physical_sources.py", "physical_sources_certificate.json"),
    ("verify_source_signs.py", "source_signs_certificate.json"),
    ("verify_full_native_determinant.py", "full_native_determinant_certificate.json"),
    ("verify_native_sources.py", "native_sources_certificate.json"),
)


def main():
    manifest = json.loads((HERE / "manifest.json").read_text())
    for name, expected in manifest["sha256"].items():
        observed = hashlib.sha256((HERE / name).read_bytes()).hexdigest()
        if observed != expected:
            raise RuntimeError("Manifest mismatch: " + name)
    print("PASS: all stage-25 file fingerprints", flush=True)

    for script, certificate in PAIRS:
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(HERE / script)],
            cwd=str(HERE),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=False,
        )
        if result.returncode:
            raise RuntimeError(script + " failed:\n" + result.stderr)
        generated = json.loads(result.stdout)
        expected = json.loads((HERE / certificate).read_text())
        if generated != expected:
            raise RuntimeError("Certificate mismatch: " + certificate)
        print("PASS: " + script + " reproduces " + certificate, flush=True)

    print("PASS: four exact certificate suites; analytic proofs require separate review.")


if __name__ == "__main__":
    main()
