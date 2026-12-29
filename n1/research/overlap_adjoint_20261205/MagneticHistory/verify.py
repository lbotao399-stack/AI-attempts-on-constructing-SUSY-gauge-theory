"""Verify the stationary history and its magnetic four-mode reading.

Requires the pinned Xu toolchain, Mathlib (including the full Mathlib
umbrella), Git objects and Python 3.12+. Use a fresh output directory.
The default rebuilds everything. --fields accepts only a trusted complete
output of the pinned physical-fields verifier. The optional paired --limit
and --sector arguments reuse the exact parent and grandparent objects
in the recorded author replay.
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
REV = "6ee5a2038812bce0b781bab5b3d7a113ee52cf5d"
MANIFEST = "97e15e39779c630867445574b6683e9219c544a30b24b988393ce05975fd6b46"
DONORS = {
    "XuGap.ActualStationaryAxialChain948": "n1/research/mass_gap_u03_actual_curved_stationary_countable_roster_20261229/ActualStationaryAxialChain948.lean",
    "XuGap.ActualStationaryCountableNative948": "n1/research/mass_gap_u03_actual_stationary_primary_hessian_20261229/ActualStationaryCountableNative948.lean",
    "XuGap.ActualStationaryCountableRows948": "n1/research/mass_gap_u03_actual_stationary_primary_hessian_20261229/ActualStationaryCountableRows948.lean",
    "XuGap.ActualStationaryGraphReality948": "n1/research/mass_gap_u03_actual_stationary_primary_hessian_20261229/ActualStationaryGraphReality948.lean",
    "XuGap.ActualStationaryHistoryProvider948": "n1/research/mass_gap_u03_actual_stationary_primary_hessian_20261229/ActualStationaryHistoryProvider948.lean",
    "XuGap.ActualStationaryHistoryRead948": "n1/research/mass_gap_u03_actual_stationary_primary_hessian_20261229/ActualStationaryHistoryRead948.lean",
    "XuGap.NativeStationaryGraphHistory947": "n1/research/mass_gap_u03_actual_stationary_primary_hessian_20261229/NativeStationaryGraphHistory947.lean",
    "XuGap.NativeStationaryInheritanceSum947": "n1/research/mass_gap_u03_actual_stationary_primary_hessian_20261229/NativeStationaryInheritanceSum947.lean",
    "XuGap.NativeStationaryInheritanceWeight947": "n1/research/mass_gap_u03_actual_stationary_primary_hessian_20261229/NativeStationaryInheritanceWeight947.lean",
    "XuGap.NativeStationaryWindingReserve947": "n1/research/mass_gap_u03_actual_stationary_primary_hessian_20261229/NativeStationaryWindingReserve947.lean"
}
DRIVER = "68d027e350c36f1d2025ae45d9ec84cb4f247092557c48a7405e8f3d7e8c2a3d"
LIMIT_INPUTS = "04d6ec0a2f63c51dcd9245d1ddedecd94c527b7afcc7fd8f36d8628a3a216026"
LIMIT_AUDIT = "79f587b49df8f700bc8404b329eb04947897d0393e2256bf65b202215309237c"
LIMIT_MANIFEST = "0e94b14291491450df9464a2f4e258aba9eae2c93873fb6fe69558620b097c92"
IMPORT = re.compile(r"(?m)^import ([\w.]+) *$")
PRINT = re.compile(r"(?m)^#print axioms ([\w'.]+) *$")
REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
FORBIDDEN = re.compile(r"\b(?:axiom|sorry|sorryAx|admit|native_decide|unsafe|opaque|"
                       r"run_tac|run_cmd|implemented_by|extern|elab|macro|initialize)\b")
ENDS = {"FittedMagneticPatch"}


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
    check(len(rows) == 36 and len(local) == 26, "module counts")
    check(rows.keys() - local == set(DONORS), "donor coverage")
    check(not rows.keys() & parents, "name collision")
    printouts, graph = {}, {}
    (out / "src/XuGap").mkdir(parents=True)
    for name, entry in rows.items():
        check(re.fullmatch(r"(?:XuGap\.)?[A-Za-z]\w*", name), name)
        path = entry["source"]
        if name.startswith("XuGap."):
            check(path == DONORS[name], "stationary source")
            data = subprocess.check_output(["git", "show", REV + ":" + path], cwd=ROOT)
            check(digest(data) == entry["original"], "pinned source " + name)
            if entry["extra"]:
                data += b"\n"
                for key in entry["extra"]:
                    check(re.fullmatch(r"[a-zA-Z0-9_.']+", key) and key.startswith(name + "."), key)
                    data += b"#print axioms " + key.encode() + b"\n"
        else:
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
        graph[name] = sorted(rows.keys() & set(imports))
        stated = printouts[name] = PRINT.findall(code)
        check(len(stated) == entry["reports"] == len(set(stated)) > 0, name)
        names = re.findall(r"(?m)^(?:private )?(?:theorem|lemma) ([\w'.]+)", code)
        ns = "XuGap.MagneticGrid." if name in local else name + "."
        check(sorted(ns + a for a in names) == sorted(stated), name)
    check(set(graph) - {k for v in graph.values() for k in v} == ENDS, "endpoint coverage")
    for module, declaration in (("StationaryIntake", "history_raw_witness"),
                                ("RootedHistory", "RootedExpansion.entries"),
                                ("EndpointCosts", "BlockInputs.contract"),
                                ("AxialExpansion", "exact_axial"),
                                ("GeneratedCosts", "linkBound.generate"),
                                ("GraphIteration", "choose_scale"),
                                ("GraphIteration", "Blocking.raw_at"),
                                ("HistoryReadout", "blocking_chart"),
                                ("PeriodResponse", "BlockRows.unwound"),
                                ("ColorRestoration", "BlockRows.taylor"),
                                ("RegisteredHistory", "PrimaryHistory.both"),
                                ("OrderedDerivatives", "rowBudget.derivative"),
                                ("GaugeContinuation", "realBlind.continueComplex"),
                                ("RectangularLimit", "Splits.secant"),
                                ("MovingInverse", "range_inverse_limit"),
                                ("FreeCompressionLimit", "Curved.ends"),
                                ("ProjectedMatching", "Curved.fit"),
                                ("QuadraticCancellation", "quadraticResidual.cancel"),
                                ("StationaryTaylor", "OriginalTaylor.second_fit"),
                                ("FittedMagneticPatch", "TaylorHistory.fitted"),
                                ("FittedMagneticPatch", "fitted_terminal"),
                                ("FittedMagneticPatch", "fitted_patch")):
        check("XuGap.MagneticGrid." + declaration in printouts[module], declaration)
    order = list(graphlib.TopologicalSorter(graph).static_order())
    check(sum(len(printouts[k]) for k in local) == 305, "own reports")
    save(out / "sources.json", {k: [rows[k]["sha256"], graph[k], printouts[k]] for k in order})
    print("magnetic history", len(rows), sha(out / "sources.json"), flush=True)
    return rows, order, printouts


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


def run(args):
    out = args.directory.resolve()
    out.mkdir(parents=True)
    rows, order, printouts = pinned_sources(out)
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
                      "AllMagneticSector.olean", "AllMagneticLimit.olean", "AllMagneticHistory.olean")), p)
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
    build.mkdir()
    (out / "logs").mkdir()
    prior = source / "build"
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
    joint = out / "src/AllMagneticHistory.lean"
    joint.write_text("import AllMagneticLimit\n" +
                     "".join("import " + k + "\n" for k in sorted(ENDS)))
    compile_module(joint.stem)
    save(out / "audit.json", audit)
    stats = dict(version=version, revision=REV, inputs=sha(out / "sources.json"),
                 audit=sha(out / "audit.json"), limit_audit=LIMIT_AUDIT,
                 modules=len(audit), reports=sum(len(row[2]) for row in audit.values()),
                 joint=sha(joint), manifest=MANIFEST)
    save(out / "verified.json", stats)
    print("PASS", json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--fields", type=Path, help="trusted 690-module physical fields output")
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--sector", type=Path, help="pinned completed sector run with --fields")
    parser.add_argument("--limit", type=Path, help="pinned completed limit run with --sector and --fields")
    options = parser.parse_args()
    if bool(options.sector) != bool(options.limit):
        parser.error("--limit and --sector must be supplied together")
    if options.sector and (not options.fields or options.sources_only):
        parser.error("--sector and --limit require --fields and a full replay")
    check(__debug__ and sys.version_info >= (3, 12), "requires assertions and Python >=3.12")
    run(options)
