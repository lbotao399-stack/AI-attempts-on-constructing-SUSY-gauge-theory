#!/usr/bin/env python3
"""Replay the original finite measure and occupied-source proofs in a fresh overlay."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = HERE.parent / "mass_gap_u02_finite_measure_20261228"
PROJECT = HERE.parent / "mass_gap_formal_20261227"
VERIFIER = "b0459d688825cd3919fe1ba56908c2a5c24e6966"
PINS = "e6b942ad953d89d0814ee77536a0735abf3e9979"
TOTAL = (135, 690)


def read_inputs():
    import hashlib
    checker = BASE / "verify.py"
    code = checker.read_bytes()
    if hashlib.sha1(b"blob " + str(len(code)).encode() + b"\0" + code).hexdigest() != VERIFIER:
        raise ValueError("Changed prior checker")
    base = runpy.run_path(str(checker))
    sources = base["read_inputs"]()
    seen = {name for _, names in sources.values() for name in names}
    if (len(sources), len(seen)) != (115, 751):
        raise ValueError("Finite-measure inventory")
    scanner = runpy.run_path(str(base["PRIOR"] / "verify.py"))["audit_names"]
    records = json.loads(base["pinned"](HERE / "PINNED_AUDIT.json", PINS))
    files = {p.name for p in HERE.glob("*.lean")}
    if {row["file"] for row in records} != files or len(records) != len(files):
        raise ValueError("Occupied-source module inventory")
    for row in records:
        name = row["file"]
        if not re.fullmatch(r"[A-Za-z0-9]+\.lean", name) or name in sources:
            raise ValueError(name)
        data = base["pinned"](HERE / name, row["blob"])
        code = data.decode()
        for dep in re.findall(r"^import (\S+)$", code, re.M):
            if dep.startswith("Mathlib."):
                continue
            if not dep.startswith("XuGap.") or dep[6:] + ".lean" not in sources:
                raise ValueError(f"Unknown or forward import {dep} in {name}")
        names = scanner(code)
        if not names or sorted(names) != row["theorems"] or names & seen:
            raise ValueError(f"Invalid theorem inventory {name}")
        sources[name] = data, names
        seen.update(names)
    if (len(records), len(seen) - 751) != TOTAL:
        raise ValueError("Occupied-source inventory")
    return base, sources


def replay(base, sources, project):
    packages = base["dependencies"](project)
    with tempfile.TemporaryDirectory(prefix="occupied-sources-") as tmp:
        folder = Path(tmp) / "XuGap"
        folder.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *packages]), LEAN_NUM_THREADS="1")
        for filename, (code, names) in sources.items():
            path = folder / filename
            path.write_bytes(code)
            output = base["command"](project, "lean", "-j1", "--trust=0", "-R", tmp,
                                     "-o", str(path.with_suffix(".olean")), str(path), env=env)
            base["reports"](output, names)
            print(f"{filename} {len(names)} checked", flush=True)
    print(f"PASS {len(sources)} fresh modules, {751 + TOTAL[1]} trust-zero reports, standard axioms only.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, default=PROJECT)
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    base, sources = read_inputs()
    print(f"PASS base 115 modules, 751 reports. Occupied {TOTAL[0]} modules, {TOTAL[1]} reports.", flush=True)
    if not args.sources_only:
        replay(base, sources, args.project.resolve())


if __name__ == "__main__":
    main()
