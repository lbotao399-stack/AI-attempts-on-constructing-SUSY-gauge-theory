#!/usr/bin/env python3
"""Replay original-law dependencies and the low-mode obstruction together."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LAW = HERE.parent / "ResidualLaw"
RESEARCH = HERE.parents[1]
ROOT = RESEARCH.parents[1]
PROJECT = RESEARCH / "mass_gap_formal_20261227"
BASE = "c9b41ba2ac9a16b97d8711921e12447e6b2fc44d"
ROSTER = "6cbbe8589d942919a8dc565c332b120270b65ef64b05e118d505611df51bb31f"
ROOTS = {"VisibleModes.VisibleTransfer", "ResidualLaw.SeaRateLimit", "ResidualLaw.SeaWindowPair"}
EXTERNAL = {
    RESEARCH / "mass_gap_u02_finite_measure_20261228/verify.py": "b0459d688825cd3919fe1ba56908c2a5c24e6966",
    HERE.parent / "PositiveHistory/verify.py": "ceb109fb9b1a0a1d9473709da5faf1af222bc3ea",
}


def require(test, description):
    if not test:
        raise ValueError(description)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def sources():
    tree = subprocess.check_output(["git", "ls-tree", "-r", BASE, "n1/research"], cwd=ROOT)
    pins = {ROOT / p: h for _, _, h, p in (line.split(None, 3) for line in tree.decode().splitlines())}
    drivers = {**EXTERNAL, LAW / "verify.py": "10f82a5cafb509327a505e9c9951f6e924cc0cae",
               LAW / "modules.json": "d5795df264f75118df9b333c788be5846c7cebc5"}
    for path, expected in drivers.items():
        require(pins[path] == expected == blob(path.read_bytes()), str(path))
    donor = runpy.run_path(str(LAW / "verify.py"))
    modules, deps, seen = donor["sources"]()
    for rec in json.loads((LAW / "modules.json").read_bytes()):
        path = (LAW if rec["module"].startswith("ResidualLaw.") else ROOT) / rec["file"]
        require(pins[path] == rec["blob"], "Donor at input " + rec["module"])
    roster = (HERE / "modules.json").read_bytes()
    require(digest(roster) == ROSTER, "Local module inventory changed")
    local, count = set(), 0
    for rec in json.loads(roster):
        name, path, names = rec["module"], rec["file"], rec["reports"]
        require(name not in modules and re.fullmatch(r"VisibleModes\.Visible\w+", name), name)
        require(path == name.split(".")[1] + ".lean", path)
        source = (HERE / path).read_bytes()
        require(digest(source) == rec["sha256"], "Bytes " + name)
        deps[name] = {x.decode() for x in donor["IMPORT"].findall(source) if not x.startswith(b"Mathlib.")}
        require(deps[name] <= modules.keys(), f"Dependency list {name} {deps[name] - modules.keys()}")
        requests = re.findall(r"^#print axioms\s+([\w.']+)\s*$", source.decode(), re.M)
        require(names and requests == names and not seen.intersection(names), name)
        require(len(set(names)) == len(names), "Duplicate " + name)
        donor["check_local"](name, source, names)
        local.add(path)
        count += len(names)
        modules[name] = source, set(names)
        seen.update(names)
    require(local == {p.name for p in HERE.glob("*.lean")}, "Unhandled file")
    require(modules.keys() - set().union(*deps.values()) == ROOTS, "Joint roots")
    require((len(modules), len(seen), len(local), count) == (425, 2438, 33, 136), "Counts")
    print(f"PASS {len(modules)} modules / {len(seen)} reports, "
          f"{len(local)} local / {count} local reports. Inventory {ROSTER}", flush=True)
    return modules, deps, seen


def replay(project, jobs, modules, deps, seen):
    checker, history = (runpy.run_path(str(p)) for p in EXTERNAL)
    paths = checker["dependencies"](project)
    command = checker["command"]
    require(blob((project / "lean-toolchain").read_bytes()) == "7aca1d8a939cc24c413eddd793671cdce7070b74",
            "Toolchain file")
    for folder in paths:
        for stem in ("VisibleModes", "ResidualLaw", "PositiveHistory", "XuGap"):
            require(not (Path(folder) / stem).exists(), "Nonempty research search path")
    with tempfile.TemporaryDirectory(prefix="visible-modes-") as tmp:
        dest = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]), LEAN_NUM_THREADS="1")
        history["complete_mathlib"](project, dest, env, modules, command)

        def run(name, data, expected):
            path = dest.joinpath(*name.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            output = command(project, "lean", "-j1", "--trust=0", "-DwarningAsError=true",
                             "-R", str(dest), "-o", str(path.with_suffix(".olean")), str(path), env=env)
            receipt = digest(output.encode())
            if name == "XuGap.ActualU2GWAlgebra":
                # This pinned input emits exactly one informational tactic hint.
                require(receipt == "d648fd4882b4ecd0b2ba3d5630724783ed12e7c8bad6d7fcff081899f4b26bf3",
                        "Algebra diagnostic changed")
                output = output.removeprefix("Try this: abel_nf\n")
            checker["reports"](output, expected)
            return receipt

        pending, running, done = dict(modules), {}, {}
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            while pending or running:
                for name in list(pending):
                    if len(running) >= jobs:
                        break
                    if deps[name] <= done.keys():
                        running[pool.submit(run, name, *pending.pop(name))] = name
                require(running, "Dependency cycle")
                for task in wait(running, return_when=FIRST_COMPLETED).done:
                    name = running.pop(task)
                    done[name] = task.result()
                    print(f"{len(done)}/{len(modules)} {name} {len(modules[name][1])}", flush=True)
        log = "".join(f"{name} {done[name]}\n" for name in modules)
        print("Individual diagnostics", digest(log.encode()), flush=True)
        joint = "".join(f"import {name}\n" for name in sorted(ROOTS))
        joint += "".join(f"#print axioms {name}\n" for name in sorted(seen))
        print("Single import", run("VisibleModesAudit", joint.encode(), seen), flush=True)
        print(f"PASS {len(modules)} rebuilt, {len(seen)} per-module and {len(seen)} joint reports. "
              "Standard axioms only.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, default=PROJECT)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3, 4), default=1)
    args = parser.parse_args()
    inputs = sources()
    if not args.sources_only:
        replay(args.project.resolve(), args.jobs, *inputs)
