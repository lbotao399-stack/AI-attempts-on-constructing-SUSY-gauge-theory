#!/usr/bin/env python3
"""Replay the four declared finite controls without overwriting their evidence."""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CHECKS = (
    ("odd_ratio", "verify_odd_ratio_tube.py", "odd_ratio_tube_certificate.json"),
    ("conditional_gauge", "body_gauge/verify_conditional_gauge_derivatives.py",
     "body_gauge/conditional_gauge_certificate.json"),
    ("local_pfaffian", "determinant_gauge/verify_local_pfaffian_reweight.py",
     "determinant_gauge/local_pfaffian_reweight_certificate.json"),
    ("open_covariance", "operator/verify_open_covariance.py",
     "operator/open_covariance_certificate.json"),
)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        help="Optional replay receipt; author certificates are not overwritten.")
    args = parser.parse_args()
    results = []
    with tempfile.TemporaryDirectory(prefix="october-conditional-replay-") as directory:
        for name, script, expected in CHECKS:
            output = Path(directory) / (name + ".json")
            command = [sys.executable, "-I", "-B", str(ROOT/script),
                       "--output", str(output)]
            completed = subprocess.run(command, capture_output=True, text=True)
            if completed.returncode:
                print(completed.stdout, end="")
                print(completed.stderr, file=sys.stderr, end="")
                raise SystemExit(completed.returncode)
            actual = output.read_bytes()
            evidence = (ROOT/expected).read_bytes()
            if actual != evidence:
                raise AssertionError("Replay differs from frozen certificate: " + name)
            record = {
                "check": name,
                "script": script,
                "certificate": expected,
                "exit_code": completed.returncode,
                "certificate_byte_identical": True,
                "certificate_sha256": hashlib.sha256(actual).hexdigest(),
                "stdout": completed.stdout.strip(),
            }
            results.append(record)
            print(json.dumps({"check": name, "exit_code": 0,
                              "certificate_byte_identical": True}), flush=True)
    import sympy
    receipt = {
        "schema_version": 1,
        "status": "PASS",
        "input_main": "8a3955f7e378c1e7779e4e9123f4a83a8ce63e84",
        "python": platform.python_version(),
        "sympy": sympy.__version__,
        "checks": results,
        "scope": "Independent invocation of the frozen finite verifiers only; no full physical invoice, later-input, continuum or Lean certification.",
    }
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": "PASS", "checks": len(results),
                      "all_certificates_byte_identical": True}))

if __name__ == "__main__":
    main()

