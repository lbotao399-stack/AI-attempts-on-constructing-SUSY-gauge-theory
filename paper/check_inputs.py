#!/usr/bin/env python3
"""Identify the project files and the outside theorems used by each Lean step.

Run after the closure build. Pass --names to print each theorem used directly
by a Paper declaration. This is source analysis, not a kernel replay.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_closure import CHECKED
from check_imports import ASSUMPTION
from check_november import prepare, require
from check_release import closure, import_graph
from provenance import Origins
from receipt import select_steps, sources


def report(output, goals, modules, origins, names=False):
    data = {key: {p: {"modules": set(), "theorems": set()} for p in ("TYPE", "ALL")} for key in goals}
    finished = []
    for line in output.splitlines():
        fields = line.split("\t")
        if fields[0] == "DONE":
            finished.append(fields[1])
            continue
        key, theorem, part, mod, *tail = fields
        require(mod in modules, f"project source missing for {mod}")
        entry = data[theorem][part]
        if key == "MODULE" and not tail:
            entry["modules"].add(modules[mod])
        elif key == "INPUT" and len(tail) == 1:
            entry["theorems"].add((mod, tail[0]))
        else:
            raise ValueError(f"bad trace line: {line}")
    require(finished == list(goals), "incomplete trace")
    for n, home in goals.items():
        types, full = data[n]["TYPE"], data[n]["ALL"]
        files = full["modules"]
        require(modules[home] in types["modules"] and types["modules"] <= files and
                types["theorems"] <= full["theorems"], f"missing type dependencies of {n}")
        require(files <= closure(origins.graph, modules[home]), f"file outside imports of {n}")
        require(not files & origins.stripped and modules[ASSUMPTION] not in files,
                f"unverified file in {n}")
        require(all(modules[m] in files for m, _ in full["theorems"]), "missing theorem source")
        print(n, "statement", len(types["modules"]), "whole", len(files),
              "outside theorems", len(full["theorems"]))
        print("  Source files:", origins.counts(files))
        if names:
            for m, t in sorted(full["theorems"]):
                mode = "type" if (m, t) in types["theorems"] else "proof"
                print(" ", mode, origins.kind(modules[m]), m, t)
    print("PASS named sources located. Kernel replay is a separate check.")


def run(root, names):
    prepare(root)
    claims = json.loads((HERE / "claims.json").read_text())
    goals = {t: s["lean"]["module"] for s in select_steps(claims, CHECKED)
             for t in s["lean"]["theorems"]}
    project = root / "project"
    env = dict(os.environ, ELAN_HOME=str(root / "elan"),
               PATH=f"{root / 'elan/bin'}:{os.environ['PATH']}",
               LEAN_NUM_THREADS=os.environ.get("THREADS", "1"), LEAN_ABORT_ON_PANIC="1")
    modules, edges = import_graph(project, (p for p in sources(project) if p.endswith(".lean")), env)
    origins = Origins(root, edges)
    cmd = ["lake", "env", "lean", "--run", HERE / "StepInputs.lean",
           *(f"{m}:{n}" for n, m in goals.items())]
    out = subprocess.check_output(cmd, cwd=project, env=env, text=True,
                                  input="".join(m+"\n" for m in sorted(modules)))
    report(out, goals, modules, origins, names)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--names", action="store_true")
    args = parser.parse_args()
    run(args.directory.resolve(), args.names)
