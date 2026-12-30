#!/usr/bin/env python3
"""Verify the pinned November SU(5) archive, including its two import graphs.

python3 -I -B paper/check_release.py DIRECTORY
Use a directory from formal/setup.sh. This reads source files and the published
record. No external proof module is loaded or trusted in this check.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
THEOREM = "ChiralSU5.exists_interacting_three_generation_theory_with_exact_running"
LEAN_COMMIT = "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def manifest(root, commit):
    def git(*args):
        return subprocess.check_output(["git", "-C", root, *args])

    require(git("rev-parse", "HEAD").decode().strip() == commit, "wrong SU(5) revision")
    # Use the committed inventory even if the local manifest or index has changed.
    data = git("show", f"{commit}:SHA256SUMS")
    require(data == (root / "SHA256SUMS").read_bytes(), "changed manifest")
    tracked = set(git("ls-tree", "-r", "-z", "--name-only", commit).decode().split("\0")[:-1])
    names = {}
    for line in data.decode().splitlines():
        digest, name = line.split("  ", 1)
        require(name in tracked and name not in names, f"invalid manifest entry {name}")
        path = root / name
        require(path.resolve() == path and path.is_file(), f"missing or redirected {name}")
        names[name] = sha(path.read_bytes())
        require(names[name] == digest, f"changed {name}")
    require(tracked == set(names) | {"SHA256SUMS"}, "manifest misses a tracked file")
    print(f"PASS {len(names)} file digests at {commit}")
    return {p: v for p, v in names.items() if p.endswith(".lean")}


def record(root, sources, pin):
    log = (root / "verification/comparison.log").read_bytes()
    report = json.loads((root / "verification/acceptance.json").read_bytes())
    config = json.loads((root / "comparator.json").read_bytes())
    roster = (json.dumps(sources, sort_keys=True, separators=(",", ":")) + "\n").encode()
    require(report["checked_project_sources"] == len(sources) and
            report["project_source_roster_sha256"] == sha(roster), "source roster mismatch")
    require(report["comparison_log_sha256"] == sha(log), "log digest mismatch")
    require(config["theorem_names"] == [THEOREM] and report["target"] == THEOREM, "wrong theorem")
    require(config["permitted_axioms"] == report["permitted_axioms"] == AXIOMS, "wrong axioms")
    require(report["source_lean_version"] == pin["lean"].split(":v")[1], "wrong source version")
    require((root / "lean-toolchain").read_text().strip() == pin["lean"], "wrong toolchain")
    lock = json.loads((root / "lake-manifest.json").read_bytes())
    require([p["rev"] for p in lock["packages"] if p["name"] == "mathlib"] ==
            [pin["mathlib"]], "wrong Mathlib revision")
    require(report["native_comparator_exit"] == 0 and report["status"] == "accepted",
            "no recorded acceptance")
    require(report["public_controls"] == {n: {"verified": True, "exit": code} for n, code in
            [("positive", 0), ("negative", 1), ("containment", 0)]}, "control records differ")
    lines = log.decode().splitlines()
    for line in lines:
        if line.startswith("WARNING"):
            print("Published log:", line)
    checks = ["con-ron kernel accepts the solution", "Lean default kernel accepts the solution",
              "Your solution is okay!"]
    require([s for s in lines if s in checks] == checks and lines[-1] == checks[-1], "log differs")
    print(f"PASS recorded roster of {len(sources)} Lean sources, comparator target and log")
    return config


def closure(deps, entry):
    seen, todo = set(), [entry]
    while todo:
        filename = todo.pop()
        if filename not in seen:
            seen.add(filename)
            todo.extend(deps[filename])
    return seen


def import_graph(root, sources, env):
    """Parse the complete local module graph without importing proof objects."""
    sources = sorted(sources)
    def lean(*args, data=None):
        return subprocess.check_output(["lean", *args], cwd=root, env=env, input=data, text=True)
    require(lean("--githash").strip() == LEAN_COMMIT, "wrong header parser revision")
    output = lean("--run", HERE / "Release.lean", root, data="".join(f+"\n" for f in sources))
    modules = {p[:-5].replace("/", "."): p for p in sources}
    require(len(modules) == len(sources), "module name collision")
    deps = {}
    for line in output.splitlines():
        path, *imports = line.split("\t")
        require(path in sources and path not in deps, f"bad parser result {path}")
        deps[path] = set()
        for mod in imports:
            if mod in modules:
                deps[path].add(modules[mod])
            else:
                require(mod.split(".")[0] in ("Init", "Mathlib"), f"unresolved import {mod}")
    require(deps.keys() == set(sources), "missing module header")
    return modules, deps


def graphs(root, sources, config, env):
    modules, deps = import_graph(root, sources, env)
    sets = []
    for key, side in (("challenge_module", "reference"), ("solution_module", "solution")):
        file = modules[config[key]]
        names = (root / (side+"-files.txt")).read_text().splitlines()
        actual = closure(deps, file)
        require(len(names) == len(actual) and set(names) == actual, f"{side} list differs")
        sets.append(actual)
        print(f"PASS {side} import closure: {len(actual)} project modules")
    a, b = sets
    require(a | b == sources.keys(), "unused source in roster")
    require(a - b == {"SU5ExactJointChallenge.lean"}, "reference is not isolated")
    require("SU5ExactJointSolution.lean" in b - a, "solution is not isolated")
    require("SU5ExactJointTarget.lean" in a & b, "no common target module")
    print(f"PASS shared {len(a & b)}, reference only {len(a-b)}, solution only {len(b-a)}")
    print("No export was regenerated and no kernel verdict was rerun by this check.")


def run(directory):
    root = directory / "upstream"
    pin = json.loads((HERE.parent / "formal/upstream.json").read_bytes())
    sources = manifest(root, pin["commit"])
    config = record(root, sources, pin)
    env = dict(os.environ, ELAN_HOME=str(directory / "elan"),
               PATH=f"{directory / 'elan/bin'}:{os.environ['PATH']}")
    graphs(root, sources, config, env)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    run(parser.parse_args().directory.resolve())
