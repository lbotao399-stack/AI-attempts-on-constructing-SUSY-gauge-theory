#!/usr/bin/env python3
"""Rebuild Step 2, trace the proof, and replay the referenced November modules in Lean.

Run python3 -I -B paper/check_november.py DIRECTORY after formal/setup.sh.
This is a scoped check in Lean's kernel, not the second-kernel test in V3.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "formal"
REQUIRED = ("YM.CF.Operator.Gap", "YM.CF.Lattice.Frame",
           "YM.CF.Lattice.Overlap", "YM.CF.Lattice.Local")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args])


def pinned(directory, revision):
    require(git(directory, "rev-parse", "HEAD").decode().strip() == revision,
            f"unexpected revision in {directory}")
    require(not git(directory, "status", "--porcelain", "-uno"),
            f"tracked changes in {directory}")


def prepare(root):
    """Verify the pins and assembly and return a diagnostic-checking runner."""
    pin = json.loads((FORMAL / "upstream.json").read_text())
    project, upstream = root / "project", root / "upstream"
    pinned(upstream, pin["commit"])
    manifest = json.loads((project / "lake-manifest.json").read_text())
    packages = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(packages["mathlib"] == pin["mathlib"], "wrong Mathlib pin")
    for name, rev in packages.items():
        pinned(project / ".lake/packages" / name, rev)
    require((project / "lean-toolchain").read_text().strip() == pin["lean"],
            "wrong toolchain pin")

    # Also reject local changes in the port. The four modules alone would not
    # determine the SU(2) definitions or the instantiation of the hypotheses.
    sys.path.insert(0, str(FORMAL))
    import receipt
    different = receipt.same_tree(root)
    require(not different, f"project differs from fresh port: {different[:5]}")
    env = dict(os.environ, ELAN_HOME=str(root / "elan"),
               PATH=f"{root / 'elan/bin'}:{os.environ['PATH']}",
               LEAN_NUM_THREADS=os.environ.get("THREADS", "1"))

    def command(*args, capture=False, data=None):
        result = subprocess.run(args, cwd=project, env=env, text=True, input=data,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        bad = any(marker in result.stdout for marker in
                  ("PANIC", "declaration uses `sorry`", "uncaught exception"))
        if not capture or result.returncode or bad:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        require(not bad, f"invalid diagnostic from {args[0]}")
        return result.stdout

    version = command("lake", "env", "lean", "--version", capture=True)
    require(f"version {pin['lean'].split(':v')[1]}," in version, version)
    print(version.strip(), flush=True)
    return pin, command


def run(root):
    pin, command = prepare(root)
    upstream, project = root / "upstream", root / "project"
    command("lake", "build", "Paper.Step02")
    report = command("lake", "env", "lean", str(HERE / "November.lean"), capture=True)
    modules = {line.split()[1] for line in report.splitlines() if line.startswith("MODULE ")}
    checks = [line for line in report.splitlines() if line.startswith("CHECK ")]
    require(set(REQUIRED) <= modules and len(checks) == 10, "incomplete proof trace")
    for name in sorted(modules):
        relative = name.replace(".", "/") + ".lean"
        original = git(upstream, "show", f"{pin['commit']}:{relative}")
        require(original == (project / relative).read_bytes(),
                f"Step 2 uses an edited November module: {name}")
    print(f"{len(modules)} referenced YM modules identical to {pin['commit']}")
    for check in checks:
        print(check, flush=True)
    replay = sorted(modules | {"Paper.Step01", "Paper.Step02"})
    command("lake", "env", "leanchecker", "-v", *replay)
    print(f"PASS Step 2 proof inputs and {len(replay)} module replays")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    run(parser.parse_args().directory.resolve())
