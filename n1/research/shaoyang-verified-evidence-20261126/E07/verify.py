"""Verify exact Stage30 blob provenance, then replay E07 controls offline."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PIN = "8a3955f7e378c1e7779e4e9123f4a83a8ce63e84"
BASE = "n1/research/stage30_20261124/wilson/"
SOURCES = (
    ("exact_blocking.md", "exact_blocking.md", "e002bf79664cbee709479407f7ae9a9728935fc1", 10334),
    ("current_and_ward.md", "ward/current_and_ward.md", "05529a8a27a14f7d99d927dc5f1daac5a51e85f5", 17273),
    ("source_link_derivative.md", "ward/source_link_derivative.md", "8261e7faf6e091ec349537aafd12b888e89cb17b", 11249),
)

def blob_sha(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--upstream-checkout", type=Path, help="also compare local Git objects at the exact pinned commit (no remote commands)")
    p.add_argument("--source-only", action="store_true", help="validate vendored bytes without NumPy/SciPy or expensive replay")
    p.add_argument("--with-isotropic", action="store_true", help="also replay the preceding isotropic comparison")
    a = p.parse_args()
    for vendored, suffix, sha, size in SOURCES:
        raw = (ROOT / "vendor" / vendored).read_bytes()
        if len(raw) != size or blob_sha(raw) != sha:
            sys.exit("source pin mismatch: " + vendored)
        if a.upstream_checkout:
            path = BASE + suffix
            canonical = subprocess.check_output(
                ["git", "-C", str(a.upstream_checkout.resolve()), "show", PIN + ":" + path],
                stderr=subprocess.PIPE,
            )
            if canonical != raw:
                sys.exit("checkout mismatch: "+path)
        print(json.dumps({"pin": PIN, "source": BASE+suffix, "blob": sha, "bytes": size}), flush=True)
    if a.source_only:
        return
    # Thread cap is local to the replay process; preserve explicitly set values.
    env = dict(os.environ)
    env.setdefault("OPENBLAS_NUM_THREADS", "1")
    env.setdefault("OMP_NUM_THREADS", "1")
    scripts = ["e07_stage30_linkbox.py"]
    if a.with_isotropic:
        scripts.append("e07_stage30_small_ball.py")
    for script in scripts:
        subprocess.run([sys.executable, str(ROOT/script)], cwd=ROOT, env=env, check=True)

if __name__ == "__main__":
    main()
