"""Check the physical transfer proof and its pinned Xu inputs at trust zero.

Use the locked Lean 4.19.0 and Mathlib environment from the Xu package.
Default: replay the entire parent first. --fields accepts only a trusted
local output of the pinned verify_fields.py with matching logs and objects.
"""
from __future__ import annotations

import argparse
import graphlib
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
PARENT = "7b72523421c6cbf519dd818ef1742df0d329fef5"
PACKAGE = "n1/research/mass_gap_formal_20261227"
DRIVER = "a9838f4ee77672847043c9ef5bcb065a8682e1ad5d614d34d6f026b9a55a8b58"
INPUTS = "bc596a8b2ac56e80474012ba7913e028eb5f489dcfeab2d268bd57f9e098fc99"
AUDIT = "ab7ffa1f91d370fc4f75d6caae9e666a30cebcdb4497203421fda6f71f49478b"
PINS = "be240973821dd260599d52f6ecf6169f21e237a7f962bf1be37f2e75fff3119e"
COMPARISON = "c64fdd67b1bfc5b361c241775dc2191dfd01babb"
ENDPOINT = "MagneticGap"


def check(ok, message):
    if not ok:
        raise ValueError(str(message))


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def parent(out):
    data = subprocess.check_output(
        ["git", "archive", "--format=tar", PARENT, "--", "lean", PACKAGE], cwd=HERE.parents[3])
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as files:
        files.extractall(out / "parent", filter="data")
    root = out / "parent" / PACKAGE
    driver = root / "PhysicalFields" / "verify_fields.py"
    check(sha(driver) == DRIVER, "parent verifier")
    upstream = runpy.run_path(str(driver))
    pre = out / "checked"
    pre.mkdir()
    tools, v, _, _, info = upstream["plan"](pre)
    check(sha(pre / "inputs.json") == INPUTS, "parent source graph")
    return root, upstream, tools, v, info


def comparison(out, tools, v, info):
    """Extract the neutral comparison and verify the shared source boundary."""
    data = subprocess.check_output(
        ["git", "archive", "--format=tar", COMPARISON, "--",
         f"{PACKAGE}/XuGap", f"{PACKAGE}/evidence.json"], cwd=HERE.parents[3])
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as files:
        files.extractall(out / "comparison", filter="data")
    base = out / "comparison" / PACKAGE
    pins = json.loads((base / "evidence.json").read_bytes())["modules"]
    todo, seen, result = ["XuGap.MagneticComparison"], set(), {}
    while todo:
        k = todo.pop()
        if k in seen or k.startswith("Mathlib."):
            continue
        seen.add(k)
        if k in ("ChiralRootDescent", "MassGapBootstrap"):
            check(k in info and pins[k] == parent_blob(out, k), k)
            continue
        check(re.fullmatch(r"XuGap\.\w+", k), k)
        src = base / Path(*k.split(".")).with_suffix(".lean")
        check(src.is_file() and not src.is_symlink() and blob(src) == pins[k], k)
        text = v["CLEAN"](src.read_text())
        todo.extend(tools["IMP"].findall(text))
        if k in info:
            check(sha(src) == info[k]["source"], f"comparison overlap {k}")
        else:
            result[k] = src
    check(len(result) == 39, "comparison dependency count")
    return result


def blob(src):
    data = src.read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def parent_blob(out, k):
    return blob(out / "parent" / "lean" / (k + ".lean"))


def sources(out, tools, v, info):
    pins = HERE / "Sources.sha256"
    check(sha(pins) == PINS, "operator source manifest")
    paths = {}
    for line in pins.read_text().splitlines():
        digest, file = line.split("  ")
        check(re.fullmatch(r"[A-Za-z]\w*\.lean", file), file)
        p = HERE / file
        check(p.is_file() and not p.is_symlink() and sha(p) == digest, file)
        check(p.stem not in paths and p.stem not in info, p.stem)
        paths[p.stem] = p
    check(set(paths.values()) == set(HERE.glob("*.lean")), "operator source list")
    paths.update(comparison(out, tools, v, info))
    names = {n for row in info.values() for n in row["names"]}
    graph, code, pack = {}, {}, {}
    for k, p in paths.items():
        text = code[k] = v["CLEAN"](p.read_text())
        check(not v["CORE"]["FORBIDDEN_TOKENS"].search(text), k)
        check(not v["EXTRA"].search(re.sub(r"#print\s+axioms", "", text)), k)
        imports = tools["IMP"].findall(text)
        check(len(imports) == len(re.findall(r"(?m)^ *import\s+", text)), k)
        check(all(i in paths or i in info or i.startswith("Mathlib.") for i in imports), k)
        graph[k] = sorted(paths.keys() & set(imports))
        ds = tools["theorem_names"](v, text, k)
        printed = tools["PRINT"].findall(text)
        check(ds and ds == set(printed) and len(ds) == len(printed), k)
        check(ds.isdisjoint(names), k)
        names.update(ds)
        pack[k] = dict(source=sha(p), imports=imports, names=sorted(ds))
    seen, todo = set(), [ENDPOINT]
    while todo:
        k = todo.pop()
        if k not in seen:
            seen.add(k)
            todo.extend(graph[k])
    check(seen == graph.keys(), "proof outside endpoint closure")
    check({"XuGap.EnergyUnits.from_physical_trace", "XuGap.EnergyUnits.gap_from_single_fields",
           "XuGap.EnergyUnits.gap_of_single_fields", "XuGap.EnergyUnits.gap_of_centered_fields",
           "XuGap.EnergyUnits.gap_of_compact_fields", "XuGap.EnergyUnits.gap_of_magnetic_fields"}
          <= names, "missing gap theorem")
    tools["write"](out / "inputs.json", pack)
    return list(graphlib.TopologicalSorter(graph).static_order()), code, pack, paths


def check_fields(cache, info, version):
    check(sha(cache / "inputs.json") == INPUTS, "cache inputs")
    check(sha(cache / "audit.json") == AUDIT, "cache audit")
    meta = json.loads((cache / "verified.json").read_bytes())
    check(meta["version"] == version and meta["audit"] == AUDIT and meta["inputs"] == INPUTS,
          "parent Lean or proof mismatch")
    expected = json.loads((cache / "audit.json").read_bytes())
    rows = [json.loads(x) for x in (cache / "records.jsonl").read_text().splitlines()]
    check(len(rows) == len(info) and {r["module"] for r in rows} == info.keys(), "cache coverage")
    objects = set()
    for row in rows:
        k = row["module"]
        obj = cache / Path(*k.split(".")).with_suffix(".olean")
        check(obj.is_file() and not obj.is_symlink() and sha(obj) == row["olean"], obj)
        objects.add(obj)
        log = cache / (k + ".log")
        check(expected[k] == [info[k]["source"], sha(log), info[k]["names"]], log)
    check(objects == set(cache.rglob("*.olean")), "unexpected parent objects")


def run(args):
    out = args.directory.resolve()
    out.mkdir(parents=True)
    root, upstream, tools, v, info = parent(out)
    order, code, pack, paths = sources(out, tools, v, info)
    count = sum(len(row["names"]) for row in pack.values())
    print("extension", len(pack), count, sha(out / "inputs.json"), flush=True)
    if args.sources_only:
        return
    lean = shutil.which("lean")
    check(lean, "lean missing")
    version = subprocess.check_output([lean, "--version"], cwd=root, text=True).strip()
    check("version 4.19.0," in version and "commit 6caaee842e94" in version, version)
    deps = []
    for entry in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if not entry:
            continue
        path = Path(entry).resolve()
        check(not any((path / p).exists() for p in
                      ("XuGap", "XuGap.olean", "LocalBounds", "AllPhysicalFields.olean",
                       "MassGapBootstrap.olean", "ChiralRootDescent.olean")), path)
        check(not any((path / (k + ".olean")).exists() for k in pack), path)
        deps.append(path)
    if args.fields:
        cache = args.fields.resolve()
    else:
        cache = out / "fields"
        cache.mkdir()
        upstream["run"](cache, args.jobs, 1, False)
    check_fields(cache, info, version)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, cache, *deps])),
               LEAN_NUM_THREADS="1")
    # Lean resolves the XuGap prefix in its first directory. Keep the checked
    # upstream objects there, leaving the parent cache untouched.
    shutil.copytree(cache / "XuGap", out / "XuGap")
    shutil.copyfile(cache / "XuGap.olean", out / "XuGap.olean")
    audit = {}

    def build(k, src, base):
        obj = out / Path(*k.split(".")).with_suffix(".olean")
        check(not obj.exists(), f"unexpected preexisting object {k}")
        log = out / (k + ".log")
        result = subprocess.run(
            [lean, "-j1", "--trust=0", "-R", str(base), "-o", str(obj), str(src)],
            cwd=root, env=env, capture_output=True, text=True, timeout=2400)
        log.write_text(result.stdout + result.stderr)
        check(not result.returncode and not result.stderr and obj.is_file(),
              f"{k}: {log.read_text()[-1400:]}")
        return result.stdout.strip(), sha(log)

    for k in order:
        src = paths[k]
        base = src.parent.parent if k.startswith("XuGap.") else HERE
        output, digest = build(k, src, base)
        names = sorted(tools["extra_reports"](v, output, code[k], k))
        check(names == pack[k]["names"] and sha(src) == pack[k]["source"], k)
        audit[k] = [sha(src), digest, names]
        print(len(audit), k, len(names), flush=True)
    joint = out / "AllOperatorTransfer.lean"
    joint.write_text(f"import AllPhysicalFields\nimport {ENDPOINT}\n")
    report, _ = build(joint.stem, joint, out)
    check(not report, "joint environment")
    tools["write"](out / "audit.json", audit)
    extra = [k for k in audit if k.startswith("XuGap.")]
    stats = dict(modules=len(audit), theorems=count, parent=PARENT, parent_audit=AUDIT,
                 comparison=COMPARISON, comparison_modules=len(extra),
                 comparison_theorems=sum(len(audit[k][2]) for k in extra),
                 inputs=sha(out / "inputs.json"), audit=sha(out / "audit.json"), version=version)
    tools["write"](out / "verified.json", stats)
    print("PASS", json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="a fresh output directory")
    parser.add_argument("--fields", type=Path, help="trusted local parent replay")
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=2, help="jobs for the fresh parent replay")
    options = parser.parse_args()
    check(__debug__ and options.jobs > 0, "enable assertions and use a positive job count")
    run(options)
