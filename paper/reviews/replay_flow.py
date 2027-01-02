#!/usr/bin/env python3
"""Replay the RG steps with the normal Lean compiler in an isolated checkout.

From a fresh checkout, with WORK on a volume with sufficient free space:

    git apply paper/reviews/flow-replay.patch
    sh formal/setup.sh "$WORK"
    THREADS=2 python3 -I -B paper/reviews/replay_flow.py "$WORK"

For the same source and build directory resume with just the Python command.
Do not use a project built with FastVar. Only formal/receipt.py writes a
receipt. None of the cache counts reported here count towards the score.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def sweep(build):
    """Remove only completed Lake invocations' ephemeral --setup inputs."""
    ir = build / "ir"
    lib = build / "lib/lean"
    freed = 0
    for setup in ir.rglob("*.setup.json"):
        prefix = lib / str(setup.relative_to(ir)).removesuffix(".setup.json")
        trace = Path(str(prefix) + ".trace")
        olean = Path(str(prefix) + ".olean")
        try:
            info = setup.stat()
            if not (info.st_mtime_ns <= olean.stat().st_mtime_ns <= trace.stat().st_mtime_ns):
                continue
            record = json.loads(trace.read_bytes())
            if record.get("synthetic") is not False or not record.get("outputs", {}).get("o"):
                continue
            setup.unlink()
            freed += info.st_size
        except (FileNotFoundError, json.JSONDecodeError):
            # The compiler may still be writing its outputs.
            continue
    return freed


def run(cmd, work, env):
    build = work / "project/.lake/build"
    freed = 0
    with subprocess.Popen(cmd, cwd=work / "project", env=env) as job:
        while True:
            try:
                result = job.wait(timeout=60)
                if result:
                    raise SystemExit(result)
                return
            except subprocess.TimeoutExpired:
                freed += sweep(build)
                count = sum(1 for _ in (build / "lib/lean").rglob("*.olean"))
                print(f"{count} local oleans, {freed} setup bytes released, "
                      f"{shutil.disk_usage(work).free} bytes free", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    work = parser.parse_args().work.resolve(strict=True)
    env = dict(os.environ, ELAN_HOME=str(work / "elan"),
               PATH=f"{work / 'elan/bin'}:{os.environ['PATH']}",
               LEAN_NUM_THREADS=os.environ.get("THREADS", "2"))
    # Build the large common closure before importing the full Mathlib target.
    run(["lake", "build", "Paper.Step13", "Paper.Step09", "Paper.Step12"], work, env)
    python = [sys.executable, "-I", "-B"]
    run(python + [str(ROOT / "formal/receipt.py"), str(work)], work,
        dict(env, THREADS="1", LEAN_NUM_THREADS="1"))
    score = python + [str(ROOT / "paper/score.py")]
    subprocess.run(score, check=True, cwd=ROOT)
    subprocess.run(score + ["--check"], check=True, cwd=ROOT)


if __name__ == "__main__":
    main()
