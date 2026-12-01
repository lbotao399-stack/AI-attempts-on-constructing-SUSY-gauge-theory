#!/usr/bin/env python3
"""Hash and replay the separately scoped Cliff40 02/06/13 packet."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def main():
    manifest = json.loads((HERE / "verification_manifest.json").read_text())
    for entry in manifest["artifacts"]:
        path = ROOT / entry["path"]
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if digest != entry["sha256"]:
            raise SystemExit("FAIL: artifact hash differs: " + entry["path"])
    print("PASS: " + str(len(manifest["artifacts"])) + " pinned packet artifacts")
    base = Path("n1/research/cliff40_20261126")
    with tempfile.TemporaryDirectory(prefix="cliff40-review-") as temporary:
        output = Path(temporary) / "centered.json"
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(base / "02/verify_centered_obstruction.py"),
             "--output", str(output)], cwd=ROOT, capture_output=True, text=True,
            timeout=120)
        if result.returncode:
            raise SystemExit(result.stdout + result.stderr)
        original = ROOT / base / "02/centered_obstruction_certificate.json"
        if output.read_bytes() != original.read_bytes():
            raise SystemExit("FAIL: centered certificate differs")
        print("PASS: complete centered paths, seam/spin actions and tensor controls")
    for script in ("02/verify_thermal_winding_bound.py",
                   "06/verify_determinant_curvature.py",
                   "13/verify_coupled_response.py"):
        result = subprocess.run([sys.executable, "-I", "-B", str(base / script), "--check"],
                                cwd=ROOT, capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise SystemExit(result.stdout + result.stderr)
        print(result.stdout.strip())
    print("PASS: four exact verifiers; analytic hypotheses retain their declared scope")


if __name__ == "__main__":
    main()
