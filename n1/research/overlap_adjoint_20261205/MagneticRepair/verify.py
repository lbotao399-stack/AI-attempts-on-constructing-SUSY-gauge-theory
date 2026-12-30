"""Replay the fixed-list repair proof in a fresh directory with only Mathlib.

Python >=3.12. The Git object for REV must be available locally.
--sources-only checks the declarations and transitive source closure.
"""
from __future__ import annotations

import argparse
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
REV = "953e1c88fb66a36c0d3bf277df2e40d42eef8581"
MANIFEST = "46432981cdcdc25d4c7158c6085103a45ed1a87c939cb783e7114c3ae0426815"
FAMILY = "XuGap.MagneticGrid.FixedNet."
END = "NetJoint"
TESTS = ["rectangular_deck", "actual_read", "recover_first", "square_from_fit"]
IMPORT = re.compile(r"(?m)^import ([\w.]+) *$")
PRINT = re.compile(r"(?m)^#print axioms ([\w'.]+) *$")
REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
FORBIDDEN = re.compile(r"\b(?:axiom|sorry|sorryAx|admit|native_decide|unsafe|opaque|"
                       r"run_tac|run_cmd|implemented_by|extern|elab|macro|initialize)\b")


def check(ok, message):
    if not ok:
        raise ValueError(str(message))


def digest(b):
    return hashlib.sha256(b).hexdigest()


def sha(p):
    return digest(p.read_bytes())


def save(p, x):
    p.write_text(json.dumps(x, sort_keys=True, indent=2) + "\n")


def reports(name, text, wanted):
    found = REPORT.findall(text)
    check(not REPORT.sub("", text).strip() and len(found) == len(wanted), name)
    for (key, ax), expect in zip(found, wanted, strict=True):
        key = re.sub(r"^_private\." + re.escape(name) + r"\.\d+\.", "", key)
        check(key == expect or key.endswith("." + expect), (key, expect))
        items = {i.strip() for i in ax.split(",")} if ax else set()
        check(items <= {"propext", "Classical.choice", "Quot.sound"}, (name, items))
    return [key for key, _ in found]


def pinned(out):
    pin = HERE / "PINNED_AUDIT.json"
    check(not pin.is_symlink() and sha(pin) == MANIFEST, "manifest")
    spec = json.loads(pin.read_bytes())
    check(spec["input"] == REV, REV)
    rows = spec["modules"]
    own = {k for k in rows if k.startswith("Net")}
    check(own == {x.stem for x in HERE.glob("*.lean")}, "local files")
    check(len(rows) - len(own) == 46 and len(own) == 13, "module count")
    src = out / "src"
    (src / "XuGap").mkdir(parents=True)
    graph, stated = {}, {}
    for k, row in rows.items():
        path = row["source"]
        check(re.fullmatch(r"(?:XuGap\.)?[A-Za-z]\w*", k), k)
        if k in own:
            check(path == k + ".lean" and not (HERE / path).is_symlink(), path)
            data = (HERE / path).read_bytes()
        else:
            check(re.fullmatch(r"n1/research/[\w/-]+/" + k.split(".")[-1] + r"\.lean", path), path)
            data = subprocess.check_output(["git", "show", REV + ":" + path], cwd=ROOT)
        check(digest(data) == row["sha256"], (k, "source"))
        (src / Path(*k.split(".")).with_suffix(".lean")).write_bytes(data)
        code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", data.decode(), flags=re.S))
        check(not FORBIDDEN.search(code), k)
        imports = IMPORT.findall(code)
        check(len(imports) == len(re.findall(r"(?m)^\s*import\b", code)), k)
        check(all(i in rows or i.split(".")[0] == "Mathlib" for i in imports), (k, imports))
        graph[k] = sorted(rows.keys() & set(imports))
        names = stated[k] = PRINT.findall(code)
        check(len(names) == row["reports"] == len(set(names)) > 0, k)
        if k in own:
            dec = re.findall(r"(?m)^(?:@\[[^\]]+\] )?(?:theorem|lemma) ([\w'.]+)", code)
            check(names == [FAMILY + n for n in dec], (k, dec))
    check(set(graph) - {i for v in graph.values() for i in v} == {END}, "joint import")
    order = list(graphlib.TopologicalSorter(graph).static_order())
    printed = [n for k in own for n in stated[k]]
    check(len(printed) == len(set(printed)) == 101, "local reports")
    check(sum(len(stated[k]) for k in rows.keys() - own) == 301, "donor reports")
    checks = stated["AllMagneticRepair"] = [FAMILY + t for t in TESTS]
    check(set(checks) <= set(printed), checks)
    joint = src / "AllMagneticRepair.lean"
    joint.write_text("import " + END + "\n" + "".join("#print axioms " + t + "\n" for t in checks))
    save(out / "sources.json", {k: [rows[k]["sha256"], graph[k], stated[k]] for k in order})
    print("repair sources", len(rows), sha(out / "sources.json"), flush=True)
    return rows, order, stated, joint


def run(options):
    out = options.directory.resolve()
    out.mkdir(parents=True)
    rows, order, stated, joint = pinned(out)
    if options.sources_only:
        return
    lean = shutil.which("lean")
    check(lean, "lean missing")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    check("version 4.19.0," in version and "commit 6caaee842e94" in version, version)
    deps = [Path(p).resolve() for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
    check(sum((p / "Mathlib.olean").is_file() for p in deps) == 1, "one full Mathlib")
    for p in deps:
        check(not (p / "XuGap").exists() and not (p / "XuGap.olean").exists(), p)
        check(not any((p / (k + ".olean")).exists() for k in stated), p)
    build = out / "build"
    (build / "XuGap").mkdir(parents=True)
    (out / "logs").mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [build, *deps])))
    audit = {}
    for k in order + [joint.stem]:
        rel = Path(*k.split("."))
        src = out / "src" / rel.with_suffix(".lean")
        obj = build / rel.with_suffix(".olean")
        log = out / "logs" / (k + ".txt")
        check(not obj.exists(), obj)
        result = subprocess.run([lean, "-j1", "-DwarningAsError=true", "--trust=0", "-R",
                                 str(out / "src"), "-o", str(obj), str(src)], cwd=ROOT,
                                capture_output=True, env=env, timeout=2400)
        log.write_bytes(result.stdout + result.stderr)
        check(not result.returncode and not result.stderr and obj.is_file(), (k, log.read_text()[-1400:]))
        names = reports(k, result.stdout.decode(), stated[k])
        if k in rows:
            check(sha(log) == rows[k]["log"] and sha(src) == rows[k]["sha256"], (k, "pins"))
        audit[k] = [sha(src), sha(log), names]
        print(len(audit), k, len(names), flush=True)
    save(out / "audit.json", audit)
    stats = dict(version=version, revision=REV, inputs=sha(out / "sources.json"),
                 audit=sha(out / "audit.json"), modules=len(rows),
                 reports=sum(len(stated[k]) for k in rows), joint_reports=len(TESTS),
                 joint=sha(joint), manifest=MANIFEST)
    save(out / "verified.json", stats)
    print("PASS", json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--sources-only", action="store_true")
    check(__debug__ and sys.version_info >= (3, 12), "requires Python >= 3.12")
    run(parser.parse_args())
