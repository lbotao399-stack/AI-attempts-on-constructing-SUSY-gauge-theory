"""Verify the additions independently of the E10.2 source roster."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
BASE = "06b14efa980faaa708fbd9d832a030f02084ffa6"
SOURCES = "bdb1b6ef9fc6b051947f2c2f2ab70fb90c73f9fcca6438372419f0dd1f18d83a"
REPLAY = "2f7b40f1dd61a8c180b3459fb3d211d6e8c7470b2e56fb4d55838a54e2ee9e2e"
LEAN = {
    "MeasuredRuns": "432a56740d9ac11a886f21fdd5aa7fd35317e56f5eddb88372c1feeaa5d83955",
    "MeasuredDifferences": "3b0db69c891cb16236f7f1a48fdfbe81152811fff3d2a49930d1711ca803cc56",
}


def checked(path, pin):
    data = path.read_bytes()
    if sha256(data).hexdigest() != pin:
        raise ValueError(f"SHA-256 mismatch in {path}")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git", action="store_true")
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    sources, replay = (HERE.parent / n for n in ("check_sources.py", "replay.py"))
    checked(sources, SOURCES)
    checked(replay, REPLAY)
    runpy.run_path(str(sources))["check_notes"](HERE, BASE, args.git)
    if {p.stem for p in HERE.glob("*.lean")} != set(LEAN):
        raise ValueError("incomplete Lean inventory")
    modules = {n: checked(HERE / f"{n}.lean", pin) for n, pin in LEAN.items()}
    if args.sources_only:
        return
    api = runpy.run_path(str(replay))
    paths = api["verify_packages"]()
    seen = set()
    with tempfile.TemporaryDirectory(prefix="measured-comparison-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]), LEAN_NUM_THREADS="1")
        for mod, data in modules.items():
            code = data.decode()
            if any(not dep.startswith("Mathlib.") for dep in re.findall(r"^import (\S+)$", code, re.M)):
                raise ValueError(f"unexpected dependency in {mod}")
            name = mod + ".lean"
            (work / name).write_bytes(data)
            out = api["run"]("lean", "-j1", "--trust=0", "-R", tmp, "-o", mod + ".olean", name,
                             cwd=work, env=env)
            current = api["audit"](mod, code, out)
            if seen & current:
                raise ValueError("duplicate report")
            seen.update(current)
            print(f"PASS {mod}, {len(current)} reports", flush=True)
    if len(seen) != 12:
        raise ValueError("expected 12 reports")
    print("PASS 2 modules, 12 reports, standard axioms only")


if __name__ == "__main__":
    main()
