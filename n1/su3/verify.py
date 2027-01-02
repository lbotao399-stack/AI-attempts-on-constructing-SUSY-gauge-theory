"""Replay the SU(3) accounting and finite checks in fresh Python processes."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
env = dict(os.environ, OPENBLAS_NUM_THREADS="2", OMP_NUM_THREADS="2")
env.pop("PYTHONOPTIMIZE", None)

def run(*args):
    print("+", *args, flush=True)
    subprocess.run([sys.executable, "-B", *args], cwd=root, env=env, check=True)

if __name__ == "__main__":
    run("-I", "score.py", "--baseline")
    run("-I", "score.py")
    run("-I", "audit.py")
    run("-I", "checks/test_score.py")
    digest = sha256((root / "checks/extraction.py").read_bytes()).hexdigest()
    if digest not in (root / "proofs/extraction.md").read_text():
        raise SystemExit("C13 arithmetic has changed since the evidence was signed")
    for path in sorted((root / "checks").glob("*.py")):
        if path.name != "test_score.py":
            run(str(path.relative_to(root)))
