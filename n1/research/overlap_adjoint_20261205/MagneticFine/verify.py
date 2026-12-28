"""Verify the magnetic Wilson sign, ordered sources and fine operator comparison.

Requires the pinned Xu toolchain, Mathlib (including the full Mathlib
umbrella), Git objects and Python 3.12+. Use a fresh output directory.
The default rebuilds everything. --fields accepts only a trusted complete
output of the pinned physical-fields verifier.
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
REV = "99ecea6e408823e980c67cb95b7ef365a24b5ebb"
MANIFEST = "78f70ec18f1ad3ec3d66818a63066d278c35f76873388e1ddb2cff7bfe79dd61"
DRIVER = "0ff639c2173a4ce6e72b5ec61579e2c6b99d0b19d8cdc53adda796a94bc8fc65"
TEST_INPUTS = "01f7532b6671a23cb37592b8a447278df0f9289673f41e2bc59fdee490ad9aaf"
TEST_AUDIT = "a9888dceb055db26b7ff96de2ef1a289c9784072b63574e01b8d327dc6fe4ec1"
TEST_MANIFEST = "b72e6b2fcabb9a96bc8c6ebdd2a443abd0d2af9fef992aebbec33699112a29a2"
IMPORT = re.compile(r"(?m)^import ([\w.]+) *$")
PRINT = re.compile(r"(?m)^#print axioms ([\w'.]+) *$")
REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
FORBIDDEN = re.compile(r"\b(?:axiom|sorry|sorryAx|admit|native_decide|unsafe|opaque|"
                       r"run_tac|run_cmd|implemented_by|extern|elab|macro|initialize)\b")
ENDS = {"WilsonBand"}


def check(ok, message):
    if not ok:
        raise ValueError(str(message))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    return digest(path.read_bytes())


def save(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def reports(name, data, wanted):
    text = data.decode()
    found = REPORT.findall(text)
    check(not REPORT.sub("", text).strip() and len(found) == len(wanted), name)
    for (key, ax), expect in zip(found, wanted, strict=True):
        key = re.sub(r"^_private\." + re.escape(name) + r"\.\d+\.", "", key)
        check(key == expect or key.endswith("." + expect), (key, expect))
        items = {i.strip() for i in ax.split(",")} if ax else set()
        check(items, key)
        check(items <= {"propext", "Classical.choice", "Quot.sound"}, (name, items))
    return [key for key, _ in found]


def pinned_sources(out):
    source_pin = HERE.parent / "MagneticTest/PINNED_AUDIT.json"
    check(not source_pin.is_symlink() and sha(source_pin) == TEST_MANIFEST, "source manifest")
    parents = set(json.loads(source_pin.read_bytes())["modules"])
    source = HERE.parent / "MagneticSource/PINNED_AUDIT.json"
    check(sha(source) == "70ec2f2ca7c045b791ca30ab07209dca79cd76a9d34158c4217a15adfc43e695", source)
    parents.update(json.loads(source.read_bytes())["modules"])
    native = HERE.parent / "NativeGrid/PINNED_AUDIT.json"
    check(sha(native) == "559abd7f251e79b5efd2a0a32538c7f7ef60f9fded0c17d03d68f5502ccec0fc", native)
    parents.update(json.loads(native.read_bytes())["modules"])
    grid = HERE.parent / "MagneticGrid/PINNED_AUDIT.json"
    check(sha(grid) == "5792a48a7c1323b188c0e0a0355481cd941644c873b1f5a73cb029e1cb2ec448", grid)
    parents.update(json.loads(grid.read_bytes())["modules"])
    pin = HERE / "PINNED_AUDIT.json"
    check(not pin.is_symlink() and sha(pin) == MANIFEST, "source and log manifest")
    spec = json.loads(pin.read_bytes())
    check(spec["input"] == REV, REV)
    rows = spec["modules"]
    local = {k for k in rows if not k.startswith("XuGap.")}
    check(local == {x.stem for x in HERE.glob("*.lean")}, "local files")
    check(len(rows) == 214 and len(local) == 44, "module counts")
    check(not rows.keys() & parents, "name collision")
    printouts, graph = {}, {}
    (out / "src/XuGap").mkdir(parents=True)
    for name, entry in rows.items():
        check(re.fullmatch(r"(?:XuGap\.)?[A-Za-z]\w*", name), name)
        path = entry["source"]
        if name in local:
            src = HERE / path
            check(path == name + ".lean" and not src.is_symlink(), path)
            data = src.read_bytes()
        else:
            check(re.fullmatch(r"n1/research/mass_gap_u0[12]_\w+_20261228/" +
                               re.escape(name[6:]) + r"\.lean", path), path)
            data = subprocess.check_output(["git", "show", REV + ":" + path], cwd=ROOT)
        check(digest(data) == entry["sha256"], name)
        dest = out / "src" / Path(*name.split(".")).with_suffix(".lean")
        dest.write_bytes(data)
        code = re.sub(r"/-.*?-/", "", data.decode(), flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        check(not FORBIDDEN.search(code), name)
        imports = IMPORT.findall(code)
        check(len(imports) == len(re.findall(r"(?m)^\s*import\b", code)), name)
        check(all(k in rows or k in parents or k == "Mathlib" or k.startswith("Mathlib.")
                  for k in imports), (name, imports))
        graph[name] = sorted(rows.keys() & set(imports))
        stated = printouts[name] = PRINT.findall(code)
        check(len(stated) == entry["reports"] == len(set(stated)) > 0, name)
        if name in local:
            names = re.findall(r"(?m)^(?:private )?(?:theorem|lemma) ([\w'.]+)", code)
            check(sorted("XuGap.MagneticGrid." + a for a in names) == sorted(stated), name)
    check(set(graph) - {k for v in graph.values() for k in v} == ENDS, "endpoint coverage")
    check("XuGap.MagneticGrid.original_limits" in printouts["FineStage"], "source limits")
    check("XuGap.MagneticGrid.fine_wilson_spectrum" in printouts["FineGap"], "Wilson gap")
    check("XuGap.MagneticGrid.fine_comparison" in printouts["WilsonAction"], "transport")
    check("XuGap.MagneticGrid.fine_graph" in printouts["WilsonBand"], "graph")
    check(sum(len(printouts[k]) for k in rows.keys() - local) == 1025, "imported reports")
    order = list(graphlib.TopologicalSorter(graph).static_order())
    check(sum(len(printouts[k]) for k in local) == 221, "own reports")
    save(out / "sources.json", {k: [rows[k]["sha256"], graph[k], printouts[k]] for k in order})
    print("fine sign and sources", len(rows), sha(out / "sources.json"), flush=True)
    return rows, order, printouts


def run(args):
    out = args.directory.resolve()
    out.mkdir(parents=True)
    rows, order, printouts = pinned_sources(out)
    parent = HERE.parent / "MagneticTest/verify.py"
    check(not parent.is_symlink() and sha(parent) == DRIVER, "parent driver")
    source = out / "test"
    native = source / "source/native"
    op = native / "grid" / "operators"
    cmd = [sys.executable, "-I", "-B", "-W", "error", "-u", str(parent), str(source)]
    if args.sources_only:
        cmd.append("--sources-only")
    if args.fields:
        cmd.extend(["--fields", str(args.fields.resolve())])
    if not args.sources_only:
        lean = shutil.which("lean")
        check(lean, "lean missing")
        deps = [Path(p).resolve() for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
        check(sum((p / "Mathlib.olean").is_file() for p in deps) == 1, "one full Mathlib")
        for p in deps:
            check(not any((p / k).exists() for k in ("XuGap", "XuGap.olean", "LocalBounds",
                      "AllOperatorTransfer.olean", "AllMagneticGrid.olean", "AllNativeGrid.olean",
                      "AllMagneticSource.olean", "AllMagneticTest.olean", "AllMagneticFine.olean")), p)
            check(not any((p / (k + ".olean")).exists() for k in rows), p)
    subprocess.run(cmd, cwd=ROOT, check=True)
    check(sha(source / "sources.json") == TEST_INPUTS, "test inputs")
    if args.sources_only:
        return
    fields = (args.fields or op / "fields").resolve()
    parent_stats = json.loads((source / "verified.json").read_bytes())
    check(sha(source / "audit.json") == parent_stats["audit"] == TEST_AUDIT, "test audit")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    check(version == parent_stats["version"] and "commit 6caaee842e94" in version, version)
    build = out / "build"
    build.mkdir()
    (out / "logs").mkdir()
    prior = source / "build"
    shutil.copytree(prior / "XuGap", build / "XuGap")
    shutil.copyfile(prior / "XuGap.olean", build / "XuGap.olean")
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, [build, prior, source / "source/build", native / "build",
                        native / "grid/build", op, fields, *deps])))
    audit = {}

    def compile_module(name):
        rel = Path(*name.split("."))
        src = out / "src" / rel.with_suffix(".lean")
        obj = build / rel.with_suffix(".olean")
        check(not obj.exists(), obj)
        result = subprocess.run([lean, "-j1", "--trust=0", "-R", str(out / "src"),
                                 "-o", str(obj), str(src)], cwd=ROOT, capture_output=True,
                                env=env, timeout=2400)
        log = out / "logs" / (name + ".txt")
        log.write_bytes(result.stdout + result.stderr)
        check(not result.returncode and not result.stderr and obj.is_file(),
              (name, log.read_text()[-1200:]))
        if name in rows:
            names = reports(name, result.stdout, printouts[name])
            check(sha(log) == rows[name]["log"] and sha(src) == rows[name]["sha256"], name)
            audit[name] = [sha(src), sha(log), names]
            print(len(audit), name, len(names), flush=True)
        else:
            check(not result.stdout, "joint environment")

    for k in order:
        compile_module(k)
    joint = out / "src/AllMagneticFine.lean"
    joint.write_text("import AllMagneticTest\n" +
                     "".join("import " + k + "\n" for k in sorted(ENDS)))
    compile_module(joint.stem)
    save(out / "audit.json", audit)
    stats = dict(version=version, revision=REV, inputs=sha(out / "sources.json"),
                 audit=sha(out / "audit.json"), test_audit=TEST_AUDIT,
                 modules=len(audit), reports=sum(len(row[2]) for row in audit.values()),
                 joint=sha(joint), manifest=MANIFEST)
    save(out / "verified.json", stats)
    print("PASS", json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--fields", type=Path, help="trusted 690-module physical fields output")
    parser.add_argument("--sources-only", action="store_true")
    options = parser.parse_args()
    check(__debug__ and sys.version_info >= (3, 12), "requires assertions and Python >=3.12")
    run(options)
