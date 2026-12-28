"""Replay #1119 on its extended parent after a score or aggregate update.

Only three metadata files come from history. Every Lean module in this
graph, its source pin and all extension checkers come from the checkout.
Run the active verify.py separately for scoring and new parent modules.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
BASE = REPO / "lean"
FIELDS = HERE / "PhysicalFields"
BOUNDS = HERE / "LocalBounds"
SNAPSHOT = "f1b7f485d01a3095e0da8b4bd8fd6dcefec9ce3e"
HISTORY = {
    "evidence.json": "9a9f417fe479d05bf6609b7edc621281465bdf9511b6f6fbba122b2bf05843da",
    "XuGap.lean": "57e35f0bed86b14b5bae962f6e60d43362182c554805afaf0baaa8f2f45821b9",
    "verify.py": "6c482bd29b882f11acca4ff10faccc16f8edd394fd9e472b2cf37e5e14383ab6",
}
CHECKER = "a9838f4ee77672847043c9ef5bcb065a8682e1ad5d614d34d6f026b9a55a8b58"


def unique(items):
    d = dict(items)
    if len(d) != len(items):
        raise ValueError("duplicate JSON key")
    return d


def copy(src, stage):
    if src.resolve() != src or not src.is_file():
        raise ValueError(f"expected regular source without links: {src}")
    dst = stage / src.relative_to(REPO)
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(src.read_bytes())
    return dst


def prepare(stage):
    root = stage / HERE.relative_to(REPO)
    root.mkdir(parents=True)
    for name, expected in HISTORY.items():
        target = f"{SNAPSHOT}:{HERE.relative_to(REPO).as_posix()}/{name}"
        data = subprocess.check_output(["git", "cat-file", "blob", target], cwd=REPO)
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(target)
        (root / name).write_bytes(data)

    live = json.loads((HERE / "evidence.json").read_bytes(), object_pairs_hook=unique)["modules"]
    for k, h in json.loads((root / "evidence.json").read_bytes())["modules"].items():
        if live.get(k) != h:
            raise ValueError(f"live module pin mismatch: {k}")
        base = HERE if k.startswith("XuGap.") else BASE
        copy(base / Path(*k.split(".")).with_suffix(".lean"), stage)

    # verify_fields.py checks the other two scripts before executing them,
    # both extension indices, all 688 sources, toolchain and manifest.
    for f in (BASE / "verify_lean_suite.py", HERE / "lean-toolchain", HERE / "lake-manifest.json",
              BOUNDS / "verify_bounds.py", BOUNDS / "ProofSources.sha256", FIELDS / "Sources.sha256"):
        copy(f, stage)
    for directory in (BOUNDS, FIELDS / "LocalBounds"):
        for f in directory.glob("*.lean"):
            copy(f, stage)
    checker = copy(FIELDS / "verify_fields.py", stage)
    if hashlib.sha256(checker.read_bytes()).hexdigest() != CHECKER:
        raise ValueError("field checker changed")
    return checker


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output path")
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1 or args.threads < 1:
        parser.error("enable assertions and use positive concurrency")
    # Resolve relative Lake entries in the caller's directory. Omit the
    # active project build. The checker rejects project objects elsewhere.
    build = (HERE / ".lake/build/lib/lean").resolve()
    entries = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in entries if p != build))
    with tempfile.TemporaryDirectory() as tmp:
        checker = prepare(Path(tmp).resolve())
        print(f"Historical field graph {SNAPSHOT}. No scoring.", flush=True)
        cmd = [sys.executable, "-I", "-B", "-W", "error", "-u", str(checker),
               str(args.directory.resolve()), "--jobs", str(args.jobs), "--threads", str(args.threads)]
        if args.sources_only:
            cmd.append("--sources-only")
        subprocess.run(cmd, cwd=checker.parent.parent, env=env, check=True)


if __name__ == "__main__":
    main()
