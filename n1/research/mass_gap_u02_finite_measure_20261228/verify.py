#!/usr/bin/env python3
"""Rebuild the finite U01 and U02 modules in an empty Lean overlay."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PRIOR = HERE.parent / "mass_gap_u01_admitted_spectral_20261228"
DEFAULT = HERE.parent / "mass_gap_formal_20261227"
PRIOR_CHECKER = "0d62352b139d612aa9c416b7d33b423a04f3e778"
PRIOR_PINS = "88d10d1bc6bdc067f392342ad207e12461c18f6d"
MANIFEST = "992fa4b3e9e3b4ee008c8173c3991546f34f9683"
PINS = "d40eb48d0fe0df56a9e28d5c18bbf07e63f46ceb"
TOTAL = (96, 524)
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def command(cwd, *args, env=None):
    proc = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True,
                          timeout=int(os.environ.get("LEAN_REPLAY_TIMEOUT", "1800")))
    if proc.returncode or proc.stderr.strip():
        raise RuntimeError(f"{args} exited {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout


def pinned(path, blob):
    if command(ROOT, "git", "hash-object", "--no-filters", str(path)).strip() != blob:
        raise ValueError(f"Changed bytes in {path.name}")
    return path.read_bytes()


def reports(stdout, expected):
    found = set()
    for line in re.sub(r"\n[ \t]+", " ", stdout).splitlines():
        match = REPORT.fullmatch(line)
        if not match:
            raise ValueError(f"Unexpected compiler output {line}")
        name, axioms = match.groups()
        if name in found or not set(axioms.split(", ") if axioms else []) <= TRUSTED:
            raise ValueError(line)
        found.add(name)
    if found != expected:
        raise ValueError(f"Report mismatch {found ^ expected}")


def read_inputs():
    pinned(PRIOR / "verify.py", PRIOR_CHECKER)
    pinned(PRIOR / "PINNED_AUDIT.json", PRIOR_PINS)
    prior = runpy.run_path(str(PRIOR / "verify.py"))
    sources = prior["source_inputs"](ROOT)
    seen = {name for _, names in sources.values() for name in names}
    if (len(sources), len(seen)) != (19, 227):
        raise ValueError("U01 scope")
    records = json.loads(pinned(HERE / "PINNED_AUDIT.json", PINS))
    files = {p.name for p in HERE.glob("*.lean")}
    if {item["file"] for item in records} != files or len(records) != len(files):
        raise ValueError("U02 module inventory")
    for item in records:
        filename = item["file"]
        if not re.fullmatch(r"[A-Za-z0-9]+\.lean", filename) or filename in sources:
            raise ValueError(filename)
        data = pinned(HERE / filename, item["blob"])
        code = data.decode()
        for name in re.findall(r"^import (\S+)$", code, re.M):
            if name.startswith("Mathlib."):
                continue
            if not name.startswith("XuGap.") or name[6:] + ".lean" not in sources:
                raise ValueError(f"Unknown or forward import {name} in {filename}")
        names = prior["audit_names"](code)
        if not names or sorted(names) != item["theorems"] or (seen & names):
            raise ValueError(f"Invalid theorem inventory {filename}")
        seen.update(names)
        sources[filename] = (data, names)
    if (len(records), len(seen) - 227) != TOTAL:
        raise ValueError("U02 scope")
    return sources


def dependencies(project):
    manifest = json.loads(pinned(project / "lake-manifest.json", MANIFEST))
    if "version 4.19.0," not in command(project, "lean", "--version"):
        raise ValueError("Lean version")
    paths = []
    for entry in manifest["packages"]:
        package = project / ".lake/packages" / entry["name"]
        if command(package, "git", "rev-parse", "HEAD").strip() != entry["rev"]:
            raise ValueError(f"Dependency revision {package.name}")
        paths.append(str(package / ".lake/build/lib/lean"))
    return paths


def replay(sources, project):
    paths = dependencies(project)
    with tempfile.TemporaryDirectory(prefix="finite-measure-") as tmp:
        folder = Path(tmp) / "XuGap"
        folder.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]), LEAN_NUM_THREADS="1")
        for filename, (code, names) in sources.items():
            source = folder / filename
            source.write_bytes(code)
            out = command(project, "lean", "-j1", "--trust=0", "-R", tmp,
                          "-o", str(source.with_suffix(".olean")), str(source), env=env)
            reports(out, names)
            print(f"{filename} {len(names)} checked", flush=True)
    print(f"PASS {len(sources)} fresh modules, {227 + TOTAL[1]} trust-zero reports, standard axioms only.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, default=DEFAULT)
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    sources = read_inputs()
    print(f"PASS U01 19 modules, 227 reports. U02 {TOTAL[0]} modules, {TOTAL[1]} reports.", flush=True)
    if not args.sources_only:
        replay(sources, args.project.resolve())


if __name__ == "__main__":
    main()
