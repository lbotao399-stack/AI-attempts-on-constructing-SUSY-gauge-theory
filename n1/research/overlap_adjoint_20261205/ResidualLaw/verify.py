#!/usr/bin/env python3
"""Rebuild the exact original-law closure in an empty overlay."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[1]
ROOT = RESEARCH.parents[1]
PROJECT = RESEARCH / "mass_gap_formal_20261227"
BASE = "1a226944e8b074811350af4694e75e5d7d5790e5"
ROSTER = "bf2632ff1305cde9f5a27e1c95622d090837cef962960d692fd94253e53e5204"
IMPORT = re.compile(rb"^import ([\w.]+)$", re.M)
ROOTS = {"ResidualLaw.SeaInnerLimit", "ResidualLaw.SeaRateLimit", "ResidualLaw.SeaWindowPair"}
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


def history_import(match):
    name = match[1]
    return match[0] if name.startswith((b"XuGap.", b"Mathlib.")) else b"import PositiveHistory." + name


def check_local(name, source, names):
    # Every named local declaration is reported, including data definitions.
    code = re.sub(r"/-.*?-/|--[^\n]*", "", source.decode(), flags=re.S)
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|"
                          r"run_cmd|opaque|extern|implemented_by)\b", code), name)
    declared = re.findall(r"^(?:def|theorem|structure|abbrev|lemma) ([\w.']+)", code, re.M)
    require(["XuGap." + n for n in declared] == names, "Declaration inventory " + name)


def sources():
    roster = (HERE / "modules.json").read_bytes()
    require(digest(roster) == ROSTER, "Module inventory changed")
    tree = subprocess.check_output(["git", "ls-tree", "-r", BASE, "n1/research"], cwd=ROOT)
    pins = {path: oid for _, _, oid, path in (line.split(None, 3) for line in tree.decode().splitlines())}
    for path, expected in EXTERNAL.items():
        require(pins[path.relative_to(ROOT).as_posix()] == expected == blob(path.read_bytes()), str(path))
    modules, deps, local_files, seen = {}, {}, set(), set()
    local_count = 0
    for entry in json.loads(roster):
        name, path, reports = entry["module"], entry["file"], entry["reports"]
        require(name not in modules and reports, name)
        new = name.startswith("ResidualLaw.")
        if new:
            require(path == name.split(".")[1] + ".lean", path)
            local_files.add(path)
            local_count += len(reports)
        else:
            require(pins[path] == entry["blob"], "Donor revision " + name)
        source = ((HERE if new else ROOT) / path).read_bytes()
        require(blob(source) == entry["blob"], "Blob " + path)
        if name.startswith("PositiveHistory."):
            source = IMPORT.sub(history_import, source)
        require(digest(source) == entry["sha256"], "Replay bytes " + name)
        deps[name] = {x.decode() for x in IMPORT.findall(source) if not x.startswith(b"Mathlib.")}
        require(deps[name] <= modules.keys(), f"Dependency list {name} {deps[name] - modules.keys()}")
        requested = re.findall(r"^#print axioms\s+([\w.']+)\s*$", source.decode(), re.M)
        require(len(requested) == len(reports) == len(set(reports)) and not seen.intersection(reports), name)
        require(all(a == b or a.endswith("." + b) for a, b in zip(reports, requested)), "Reports " + name)
        if new:
            check_local(name, source, reports)
        modules[name] = source, set(reports)
        seen.update(reports)
    require(local_files == {p.name for p in HERE.glob("*.lean")}, "Local Lean files")
    require(modules.keys() - set().union(*deps.values()) == ROOTS, "Unreachable module or missing root")
    require((len(modules), len(seen), len(local_files), local_count) == (392, 2302, 68, 368), "Counts")
    print(f"PASS {len(modules)} modules / {len(seen)} reports, "
          f"{len(local_files)} local / {local_count} local reports. Inventory {ROSTER}", flush=True)
    return modules, deps, seen


def replay(project, jobs, modules, deps, seen):
    checker, history = (runpy.run_path(str(p)) for p in EXTERNAL)
    paths = checker["dependencies"](project)
    command = checker["command"]
    require(blob((project / "lean-toolchain").read_bytes()) == "7aca1d8a939cc24c413eddd793671cdce7070b74",
            "Toolchain file")
    for folder in paths:
        for stem in ("ResidualLaw", "PositiveHistory", "XuGap"):
            require(not (Path(folder) / stem).exists(), "Nonempty research search path")
    with tempfile.TemporaryDirectory(prefix="residual-law-") as tmp:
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
        print("Single import", run("ResidualLawAudit", joint.encode(), seen), flush=True)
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
