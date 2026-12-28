"""Check the common physical multiplet and the joint invariant-gap implication.

Use the locked Mathlib dependencies of mass_gap_formal_20261227 on LEAN_PATH.
The default is a clean source replay. Only pass --union for an audited, trusted
local replay. A locally generated object manifest cannot certify its own origin.
"""
from __future__ import annotations

import argparse
import graphlib
import hashlib
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
DRIVER = "f7c51ed5d006546d5651757643c521323a9fd13a0a2150269aabda747dba4b82"
SOURCES = "8693e087ea3d161b317ade063702c366d21e9c87c06e6d8fa2fe916a968323eb"
INPUTS = "9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0"
AUDIT = "45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf"
ENDPOINT = "ReflectedGap"
GOAL = "XuGap.EnergyUnits.gap_of_reflected_fields"


def check(ok, why):
    if not ok:
        raise ValueError(str(why))


def sha(p):
    check(p.is_file() and not p.is_symlink(), p)
    return hashlib.sha256(p.read_bytes()).hexdigest()


def driver():
    source = HERE / "verify_union.py"
    check(sha(source) == DRIVER, "union verifier")
    return runpy.run_path(str(source))


def plan(out, shared):
    pre = out / "plan"
    pre.mkdir()
    transfer = shared["parent"](pre)
    root, tools, v, *_, inputs = shared["plan"](pre, transfer)
    check(sha(pre / "inputs.json") == INPUTS, "union plan")
    manifest = HERE / "Sources.sha256"
    check(sha(manifest) == SOURCES, "matching sources")
    files = {}
    for line in manifest.read_text().splitlines():
        digest, name = line.split("  ")
        check(re.fullmatch(r"[A-Za-z]\w*\.lean", name), name)
        src = HERE / name
        check(digest == sha(src) and src.stem not in files and src.stem not in inputs, name)
        files[src.stem] = src
    check(set(files.values()) == set(HERE.rglob("*.lean")), "module list")
    known = {n for m in inputs.values() for n in m["names"]}
    graph, units, info = {}, {}, {}
    for k, f in files.items():
        code, imports = shared["checked_code"](v, tools, f)
        check(all(i in inputs or i in files or i.startswith("Mathlib.") for i in imports), k)
        graph[k] = files.keys() & set(imports)
        ds = tools["theorem_names"](v, code, k)
        reports = tools["PRINT"].findall(code)
        check(ds and ds.isdisjoint(known) and set(reports) == ds and len(reports) == len(ds), k)
        check(all(n.startswith("XuGap.EnergyUnits.") for n in ds), k)
        known.update(ds)
        info[k] = dict(source=sha(f), imports=imports, names=sorted(ds))
        units[k] = (f, code)
    list(graphlib.TopologicalSorter(graph).static_order())
    check(GOAL in info[ENDPOINT]["names"], "endpoint")
    seen, todo = set(), [ENDPOINT]
    while todo:
        k = todo.pop()
        if k not in seen:
            seen.add(k)
            todo.extend(graph[k])
    check(seen == files.keys(), f"outside endpoint closure: {sorted(files.keys() - seen)}")
    shared["save"](out / "inputs.json", info)
    return root, tools, v, inputs, info, units, graph


def check_union(shared, union, inputs, version):
    check(sha(union / "inputs.json") == INPUTS and sha(union / "audit.json") == AUDIT,
          "union inputs or proof digest")
    summary = shared["json_read"](union / "verified.json")
    objects = shared["json_read"](union / "objects.json")
    audit = shared["json_read"](union / "audit.json")
    check(summary == dict(modules=len(inputs), reports=sum(len(x["names"]) for x in inputs.values()),
                          version=version, inputs=INPUTS, audit=AUDIT,
                          objects=sha(union / "objects.json"), transfer=shared["TRANSFER"],
                          spin=shared["SPIN"]), "local replay metadata")
    check(audit.keys() == inputs.keys() and objects.keys() ==
          inputs.keys() | {"AllUnified", "AllOperatorTransfer"}, "union coverage")
    for k, row in inputs.items():
        check(audit[k][0] == row["source"] and audit[k][2] == row["names"], k)
    lib = union / "lib"
    check(lib.is_dir() and not lib.is_symlink(), lib)
    expected = set()
    for k, digest in objects.items():
        obj = lib / shared["rel"](k)
        check(sha(obj) == digest, obj)
        expected.add(obj)
    for path in lib.rglob("*"):
        check(not path.is_symlink() and (path.is_dir() or path in expected or
              path.suffix == ".log" or path == lib / "AllUnified.lean"), path)
    return lib


def run(out, union, jobs, dry):
    check(__debug__ and jobs > 0, "enable assertions and pass a positive job count")
    out.mkdir(parents=True)
    shared = driver()
    root, tools, v, inputs, info, units, graph = plan(out, shared)
    count = sum(len(e["names"]) for e in info.values())
    print("matching sources", len(info), count, sha(out / "inputs.json"), flush=True)
    if dry:
        return
    lean, version, dirs = shared["context"]({*inputs, *info, "AllMatched"}, root)
    if union is None:
        union = out / "union"
        shared["run"](union, None, jobs)
    lib = check_union(shared, union.resolve(), inputs, version)
    dest = out / "lib"
    dest.mkdir()

    def compile_module(k, src, base):
        return shared["compile_one"](lean, [dest, lib, *dirs], root, dest, k, src, base)

    def build(k):
        src, code = units[k]
        report, digest = compile_module(k, src, HERE)
        names = sorted(tools["extra_reports"](v, report, code, k))
        check(names == info[k]["names"] and sha(src) == info[k]["source"], k)
        return [sha(src), digest, names]

    audit = shared["replay"](graph, jobs, build)
    check(audit.keys() == info.keys(), "incomplete matching graph")
    joint = dest / "AllMatched.lean"
    joint.write_text(f"import AllUnified\nimport {ENDPOINT}\n#print axioms {GOAL}\n")
    report, _ = compile_module(joint.stem, joint, dest)
    match = v["AUDIT"].fullmatch(re.sub(r"\n[ \t]+", " ", report))
    check(match and match[1] == GOAL and set((match[2] or "").split(", ")) ==
          shared["AXIOMS"], f"joint proof: {report}")
    shared["save"](out / "audit.json", audit)
    summary = dict(modules=len(info), reports=count, parent_modules=len(inputs),
                   parent_reports=sum(len(row["names"]) for row in inputs.values()),
                   parent_audit=AUDIT, version=version, inputs=sha(out / "inputs.json"),
                   audit=sha(out / "audit.json"), goal=GOAL, axiom_report=report)
    shared["save"](out / "verified.json", summary)
    print("PASS", json.dumps(summary, sort_keys=True), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="fresh output directory")
    parser.add_argument("--union", type=Path, help="trusted output of verify_union.py")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    run(args.directory.resolve(), args.union, args.jobs, args.sources_only)
