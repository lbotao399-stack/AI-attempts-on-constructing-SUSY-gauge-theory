"""Verify the local columns, rotation tests and conditional sector threshold.

Requires the pinned Xu toolchain, Mathlib (including the full Mathlib
umbrella), Git objects and Python 3.12+. Use a fresh output directory.
The default rebuilds everything. --fields accepts only a trusted complete
output of the pinned physical-fields verifier. The optional paired --limit
and --sector arguments reuse the exact parent and grandparent objects
in the recorded author replay. --registration adds the pinned parent build.
"""
from __future__ import annotations

import argparse
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
REV = "bce718c60d71b846f010c6109ba862bd52e1c756"
MANIFEST = "187d0e7cbe83d2d04868deac8a85eee71c912390bb2657b72540cb3374c757ac"
DRIVER = "68d027e350c36f1d2025ae45d9ec84cb4f247092557c48a7405e8f3d7e8c2a3d"
LIMIT_INPUTS = "04d6ec0a2f63c51dcd9245d1ddedecd94c527b7afcc7fd8f36d8628a3a216026"
LIMIT_AUDIT = "79f587b49df8f700bc8404b329eb04947897d0393e2256bf65b202215309237c"
LIMIT_MANIFEST = "0e94b14291491450df9464a2f4e258aba9eae2c93873fb6fe69558620b097c92"
IMPORT = re.compile(r"(?m)^import ([\w.]+) *$")
PRINT = re.compile(r"(?m)^#print axioms ([\w'.]+) *$")
REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
FORBIDDEN = re.compile(r"\b(?:axiom|sorry|sorryAx|admit|native_decide|unsafe|opaque|"
                       r"run_tac|run_cmd|implemented_by|extern|elab|macro|initialize)\b")
ENDS = {"LocalGap"}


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
    source_pin = HERE.parent / "MagneticLimit/PINNED_AUDIT.json"
    check(not source_pin.is_symlink() and sha(source_pin) == LIMIT_MANIFEST, "source manifest")
    parents = set(json.loads(source_pin.read_bytes())["modules"])
    sector = HERE.parent / "MagneticSector/PINNED_AUDIT.json"
    check(sha(sector) == "1a28796f8959c06a0492c6dabbf2b49186550ab8a87673256150e587883fd65c", sector)
    parents.update(json.loads(sector.read_bytes())["modules"])
    fine = HERE.parent / "MagneticFine/PINNED_AUDIT.json"
    check(sha(fine) == "78f70ec18f1ad3ec3d66818a63066d278c35f76873388e1ddb2cff7bfe79dd61", fine)
    parents.update(json.loads(fine.read_bytes())["modules"])
    test = HERE.parent / "MagneticTest/PINNED_AUDIT.json"
    check(sha(test) == "b72e6b2fcabb9a96bc8c6ebdd2a443abd0d2af9fef992aebbec33699112a29a2", test)
    parents.update(json.loads(test.read_bytes())["modules"])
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
    check(len(rows) == len(local) == 16, "module counts")
    check(not rows.keys() & parents, "name collision")
    printouts, graph = {}, {}
    (out / "src/XuGap").mkdir(parents=True)
    # The registered rows include both histories and regularity. Use the source
    # verifier, then replay the union in a single module search path.
    branches = spec["branches"]
    check(set(branches) == {"MagneticRegistration"}, "parent")
    inherited, packages = {}, {}
    for key, expected in branches.items():
        base = HERE.parent / key
        driver = base / "verify.py"
        check(not driver.is_symlink() and sha(driver) == expected["driver"], key)
        check(sha(base / "PINNED_AUDIT.json") == expected["manifest"], key)
        api = runpy.run_path(str(driver))
        check(api["DRIVER"] == DRIVER and api["LIMIT_MANIFEST"] == LIMIT_MANIFEST and
              api["LIMIT_INPUTS"] == LIMIT_INPUTS and api["LIMIT_AUDIT"] == LIMIT_AUDIT, key)
        target = out / key
        files, _, requests, _, _ = api["pinned_sources"](target)
        check(sha(target / "sources.json") == expected["inputs"], key)
        check(len(files) == expected["modules"] and
              sum(map(len, requests.values())) == expected["reports"], key)
        check(not files.keys() & (parents | rows.keys()), key)
        packages[key] = sorted(files)
        parents.update(files)
        inherited.update(files)
        printouts.update(requests)
        deps = json.loads((target / "sources.json").read_bytes())
        for name in files:
            rel = Path(*name.split(".")).with_suffix(".lean")
            shutil.copyfile(target / "src" / rel, out / "src" / rel)
            graph[name] = deps[name][1]
    for name, entry in rows.items():
        check(re.fullmatch(r"(?:XuGap\.)?[A-Za-z]\w*", name), name)
        path = entry["source"]
        src = HERE / path
        check(path == name + ".lean" and not src.is_symlink(), path)
        data = src.read_bytes()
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
        graph[name] = sorted((rows.keys() | inherited.keys()) & set(imports))
        stated = printouts[name] = PRINT.findall(code)
        check(len(stated) == entry["reports"] == len(set(stated)) > 0, name)
        names = re.findall(r"(?m)^(?:private )?(?:theorem|lemma) ([\w'.]+)", code)
        ns = "XuGap.EnergyUnits." if name == "LocalGap" else "XuGap.MagneticGrid."
        check(sorted(ns + a for a in names) == sorted(stated), name)
    check(set(graph) - {k for v in graph.values() for k in v} == ENDS, "endpoint coverage")
    for module, declaration in (("MeshColumn", "mesh_quotient"),
                                ("MeshColumn", "mesh_exclusion"),
                                ("MeshDelay", "mesh_delay"),
                                ("MeshError", "mesh_partial"),
                                ("ExactBonds", "HistoryBonds.forward_loss"),
                                ("StableChoice", "stable_mesh"),
                                ("MeshReading", "atMesh.lower"),
                                ("MeshMatch", "HistoryBonds.mesh_equality"),
                                ("MeshMatch", "TaylorHistory.mesh_integral"),
                                ("MeshQuotient", "meshExpansion.bound"),
                                ("FiniteOrbit", "finite_orbit"),
                                ("OrbitWeights", "OrbitIdentity.error"),
                                ("OrbitRows", "OrbitRows.close"),
                                ("OrbitLimit", "choose_orbit"),
                                ("MeshMass", "floor_scaling"),
                                ("MeshScalar", "localTest.scalar"),
                                ("MeshOrder", "localTest.original"),
                                ("LocalGap", "gap_of_mesh_fields")):
        ns = "XuGap.EnergyUnits." if module == "LocalGap" else "XuGap.MagneticGrid."
        check(ns + declaration in printouts[module], declaration)
    order = list(graphlib.TopologicalSorter(graph).static_order())
    check(sum(len(printouts[k]) for k in local) == 50, "own reports")
    rows.update(inherited)
    save(out / "sources.json", {k: [rows[k]["sha256"], graph[k], printouts[k]] for k in order})
    print("local magnetic pair", len(rows), sha(out / "sources.json"), flush=True)
    return rows, order, printouts, packages, branches


def image_stamp(directory, sector, fields):
    # Bind every reusable Lean module in the author's completed replay.
    # A fresh replay with different object bytes uses the default path.
    result = hashlib.sha256()
    for root in (directory, sector, fields):
        for name in sorted(root.rglob("*.olean")):
            check(name.is_file() and not name.is_symlink(), name)
            result.update(name.relative_to(root).as_posix().encode() + b"\\0")
            result.update(sha(name).encode() + b"\\n")
        result.update(b"\\0")
    return result.hexdigest()


def check_registration(cache, expected):
    # The optional replay cache includes XuGap objects copied by the parent.
    stats = json.loads((cache / "verified.json").read_bytes())
    for name in ("audit", "inputs", "manifest", "modules", "reports"):
        check(stats[name] == expected[name], "cached " + name)
    check(sha(cache / "sources.json") == expected["inputs"], "cached sources")
    check(sha(cache / "audit.json") == expected["audit"], "cached audit")
    root = cache / "build"
    result = hashlib.sha256()
    for name in sorted(root.rglob("*.olean")):
        check(name.is_file() and not name.is_symlink(), name)
        result.update(name.relative_to(root).as_posix().encode() + b"\0")
        result.update(sha(name).encode() + b"\n")
    check(result.hexdigest() == "b7ce2aad8ec928550e5681368d329621eff29098891511ab674e42d92983a2cc",
          "omit --registration to rebuild the registered rows")


def run(args):
    out = args.directory.resolve()
    out.mkdir(parents=True)
    rows, order, printouts, packages, branches = pinned_sources(out)
    parent = HERE.parent / "MagneticLimit/verify.py"
    check(not parent.is_symlink() and sha(parent) == DRIVER, "parent driver")
    target = out / "limit"
    source = args.limit.resolve() if args.limit else target
    sector = args.sector.resolve() if args.sector else source / "sector"
    native = sector / "fine/test/source/native"
    op = native / "grid" / "operators"
    cmd = [sys.executable, "-I", "-B", "-W", "error", "-u", str(parent), str(target)]
    if args.sources_only or args.sector:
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
                      "AllMagneticSource.olean", "AllMagneticTest.olean", "AllMagneticFine.olean",
                      "AllMagneticSector.olean", "AllMagneticLimit.olean", "AllMagneticLocal.olean")), p)
            check(not any((p / (k + ".olean")).exists() for k in rows), p)
    subprocess.run(cmd, cwd=ROOT, check=True)
    check(sha(source / "sources.json") == LIMIT_INPUTS, "limit inputs")
    if args.sources_only:
        return
    fields = (args.fields or op / "fields").resolve()
    if args.sector:
        check(sha(target / "sources.json") == LIMIT_INPUTS, "fresh limit sources")
        check(image_stamp(source, sector, fields) == "fac1eb31a0fe0f20c6eb8c525c6b8805c62fd8959af58c35e04a5f694cc30875",
              "cached objects differ, omit --limit and --sector to rebuild")
    parent_stats = json.loads((source / "verified.json").read_bytes())
    check(sha(source / "audit.json") == parent_stats["audit"] == LIMIT_AUDIT, "limit audit")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    check(version == parent_stats["version"] and "commit 6caaee842e94" in version, version)
    build = out / "build"
    (out / "logs").mkdir()
    prior = source / "build"
    cached = set()
    if args.registration:
        cache = args.registration.resolve()
        check_registration(cache, branches["MagneticRegistration"])
        cached.update(packages["MagneticRegistration"])
        shutil.copytree(cache / "build", build)
    else:
        build.mkdir()
        shutil.copytree(prior / "XuGap", build / "XuGap")
        shutil.copyfile(prior / "XuGap.olean", build / "XuGap.olean")
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, [build, prior, sector / "build", sector / "fine/build",
                        sector / "fine/test/build", sector / "fine/test/source/build", native / "build",
                        native / "grid/build", op, fields, *deps])))
    audit = {}

    def compile_module(name):
        rel = Path(*name.split("."))
        src = out / "src" / rel.with_suffix(".lean")
        obj = build / rel.with_suffix(".olean")
        if name in cached:
            log = out / "logs" / (name + ".txt")
            shutil.copyfile(cache / "logs" / log.name, log)
            names = reports(name, log.read_bytes(), printouts[name])
            check(obj.is_file() and sha(log) == rows[name]["log"] and
                  sha(src) == rows[name]["sha256"], name)
            audit[name] = [sha(src), sha(log), names]
            return
        check(not obj.exists(), obj)
        result = subprocess.run([lean, "-j1", "-DwarningAsError=true", "--trust=0", "-R", str(out / "src"),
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
    for key, names in packages.items():
        target = out / key / "audit.json"
        save(target, {k: audit[k] for k in names})
        check(sha(target) == branches[key]["audit"], key + " audit")
    joint = out / "src/AllMagneticLocal.lean"
    joint.write_text("import AllMagneticLimit\n" +
                     "".join("import " + k + "\n" for k in sorted(ENDS)))
    compile_module(joint.stem)
    save(out / "audit.json", audit)
    stats = dict(version=version, revision=REV, inputs=sha(out / "sources.json"),
                 audit=sha(out / "audit.json"), limit_audit=LIMIT_AUDIT,
                 modules=len(audit), reports=sum(len(row[2]) for row in audit.values()),
                 joint=sha(joint), manifest=MANIFEST)
    save(out / "verified.json", stats)
    print("PASS", len(cached), "cached modules", json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--fields", type=Path, help="trusted 690-module physical fields output")
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--sector", type=Path, help="pinned completed sector run with --fields")
    parser.add_argument("--limit", type=Path, help="pinned completed limit run with --sector and --fields")
    parser.add_argument("--registration", type=Path, help="pinned registration output with --limit")
    options = parser.parse_args()
    if options.registration and not options.limit:
        parser.error("--registration also requires --limit, --sector and --fields")
    if bool(options.sector) != bool(options.limit):
        parser.error("--limit and --sector must be supplied together")
    if options.sector and (not options.fields or options.sources_only):
        parser.error("--sector and --limit require --fields and a full replay")
    check(__debug__ and sys.version_info >= (3, 12), "requires assertions and Python >=3.12")
    run(options)
