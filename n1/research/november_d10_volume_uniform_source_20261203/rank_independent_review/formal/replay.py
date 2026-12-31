"""Compile every review module anew with Lean and inspect each axiom audit.

After lake update and lake exe cache get, run python3 replay.py.
An existing mathlib-aware Lean command can be supplied as positional arguments.
The command must preserve caller-supplied LEAN_PATH entries.
"""

from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = (
    "D10Rank", "D10Spectral", "D10Stability", "D10Path", "D10MatrixPath",
    "D10MassWindow", "D10OneShot",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    if len(sys.argv) == 1:
        # Resolve the package environment first so fresh interface files take
        # precedence over any earlier Lake build in this project.
        return subprocess.call(["lake", "env", sys.executable, "-I", "-B",
                                str(Path(__file__).resolve()), "lean"], cwd=ROOT)
    command = sys.argv[1:]
    version = subprocess.check_output(command + ["--version"], cwd=ROOT, text=True)
    print(version.strip(), flush=True)
    total = 0
    with tempfile.TemporaryDirectory(prefix="d10-lean-") as build_dir:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [build_dir, env.get("LEAN_PATH")]))
        for module in MODULES:
            source = ROOT / f"{module}.lean"
            args = ["-DwarningAsError=true", "-o", f"{build_dir}/{module}.olean", source.name]
            print(f"\n{source.name}  SHA256 {sha256(source.read_bytes()).hexdigest()}", flush=True)
            print("$", " ".join(command + args), flush=True)
            result = subprocess.run(command + args, cwd=ROOT, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            audits = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
            expected = source.read_text().count("#print axioms")
            if not expected or len(audits) != expected:
                raise SystemExit(f"{module}: expected {expected} axiom audits, found {len(audits)}")
            for audit in audits:
                axioms = {part.strip() for part in audit.split(",") if part.strip()}
                if not axioms <= ALLOWED:
                    raise SystemExit(f"{module}: unexpected axioms {axioms - ALLOWED}")
            total += len(audits)
    print(f"\nPASS: {len(MODULES)} modules, {total} axiom audits, all compiler exits 0.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
