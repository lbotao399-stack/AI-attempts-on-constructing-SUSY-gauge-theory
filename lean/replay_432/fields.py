"""Compile the physical field modules over a checked ball and lift build.

Run with Python 3.10 or later. The 4.19 run uses original sources. The 4.32
run stages exact compatibility edits and checks the same public declarations.
Both runs import all results together and audit the imported environment.
With --supplement, use a completed physical-field output as --base and
check the extended XuGap tree in the same environment.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
FIELDS = HERE.parents[1] / "n1/research/mass_gap_formal_20261227/PhysicalFields"
RAW = "db3d79d2bbf8863250edc19992619811fa96100fc0d8f4a4ebecae5194ea232e"
SUPPLEMENT = "05fff6cb87b6d9a438fc2db1f9f5557abee32c051f6ba609ab90059d26001a6a"
PUBLIC = "3408f4516d2399262db15cf76a574391caf8c702214d483afbc36bb7a3fc5e0c"
EXTENDED = "6fc559855689bed7e16e455a93dc73d21e72b54a46a89cb8d927b1ca8080df18"
PINS = {
    HERE / "Audit.in": "df3ce7d962ca8a8c2d44933f776012e6a925636958c5518f69920f62b706c136",
    HERE / "Audit419.in": "41de99f9ee13520b14f2f004551233a62764919af33aea6bfa82ef6d12142882",
    HERE / "native_audit.py": "179068b7eda81c68041f768c97ae366ef2772b2511f9203dfc252102284a725a",
    HERE / "contracts.py": "f0f2cf02b89c1de73779431c6a4a3ef988094704f9215ff3d7298c1f81596e2b",
    HERE / "region_client.py": "1c2f60280c449468b86406f9b3c2a78fd21ac6fbd320a1bcc98efda733d653cf",
    HERE / "regions.py": "7e110cfe95be7cb7fe2e07b63ffb96713eccf3f62ed2dc0f78cfc793babec7b9",
    HERE / "replay.py": "a0311b3e8aa1c2c28ac08659eef8e07cec4c4dafce00b5d228ec58dc17495d2a",
    FIELDS / "verify_fields.py": "3140a241158011f3061901a8160af46d1a6d907044ce885475bc82c5baec976b",
}


def require(test, msg):
    if not test:
        raise ValueError(msg)


def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def field_parent(base, client, info, banner, mode):
    """Reconcile a previous run with the new graph before reusing any module."""
    note = json.loads((base / "verified.json").read_text())
    require(note["compiler"] == banner and note["inputs"] == RAW, "physical-field parent")
    require(note["parent"] == client["INPUTS"][mode] and note["public"] == PUBLIC, "parent provenance")
    for stem in ("public", "inputs", "audit", "adapted", "records", "reuse"):
        suffix = ".jsonl" if stem in {"records", "audit"} else ".json"
        require(sha(base / (stem + suffix)) == note[stem], stem)
    old = json.loads((base / "reuse.json").read_text())
    prior = json.loads((base / "inputs.json").read_text())
    public = json.loads((base / "public.json").read_text())
    adapted = json.loads((base / "adapted.json").read_text())
    require(len(old) == 358 and old.keys().isdisjoint(adapted), "reused modules")
    path = client["inc"]["path"]
    for row in map(json.loads, (base / "records.jsonl").read_text().splitlines()):
        k = row["module"]
        require(k not in old and row["source"] == adapted[k], k)
        require(sha(base / "src" / path(k, ".lean")) == row["source"], k)
        log = base / "logs" / (k+".log")
        require(sha(log) == row["log"] and client["inc"]["reports"](log) == row["reports"], k)
        require(sorted(row["reports"]) == prior[k]["names"], k)
        require(all(public[n] == ax for n, ax in row["reports"].items()), k)
        old[k] = row["olean"]
    require(len(adapted) == 564 and old.keys() == prior.keys(), "incomplete parent")
    del old["AllPhysicalFields"]
    require(all(prior[k] == info[k] for k in old), "retained module changed")
    return old, public


def modifications(mode, allowed, supplement):
    if mode == "419":
        return {}
    if supplement:
        file = HERE / "supplement_edits.jsonl"
        pin = "b6a7a1118e191b41db7c7b2926d7b1a29ba686d88b5e304051ded2bccde88f5d"
    else:
        file = HERE / "field_edits.jsonl"
        pin = "59829b17a07a77e12e30f09fa9d83b15988aa86e7957de116af0fe295301ca84"
    require(sha(file) == pin, "compatibility changes")
    edits = {}
    for k, n, before, after in map(json.loads, file.read_text().splitlines()):
        require(k in allowed and isinstance(n, int) and n > 0, (k, n))
        edits.setdefault(k, []).append((n - 1, before, after))
    return edits


def run(args):
    start = time.monotonic()
    for f, h in PINS.items():
        require(sha(f) == h, f)
    client = runpy.run_path(str(HERE / "region_client.py"))
    reg, api = client["inc"], client["api"]
    write, path = reg["write"], reg["path"]
    out = args.out.resolve()
    out.mkdir(parents=True)
    objects, src, logs = out / "objects", out / "src", out / "logs"
    for d in (objects, src, logs):
        d.mkdir()
    plan = runpy.run_path(str(FIELDS / "verify_fields.py"))["plan"]
    _, _, _, units, info = plan(out)
    expected = SUPPLEMENT if args.supplement else RAW
    require(sha(out / "inputs.json") == expected, "wrong project snapshot or mode")
    co, banner, env = reg["compiler"](args)
    base = args.base.resolve()
    if args.supplement:
        old, public = field_parent(base, client, info, banner, args.mode)
        count, extra, target = 921, 116, 5250
        parent, exported, parent_names = RAW, EXTENDED, PUBLIC
    else:
        old, public = client["read_base"](base, args.mode, banner)
        del old["AllBounds"]
        count, extra, target = 358, 564, 4611
        parent, exported, parent_names = client["INPUTS"][args.mode], PUBLIC, client["PUBLIC"]
    require(old.keys() <= info.keys() and len(old) == count, "parent modules")
    require({n for k in old for n in info[k]["names"]} == public.keys(), "parent names")
    require(all(set(info[k]["deps"]) <= old.keys() for k in old), "parent closure")
    pending = info.keys() - old.keys()
    require(len(pending) == extra and "AllPhysicalFields" in pending, "extension set")
    edits = modifications(args.mode, pending, args.supplement)
    for root in env["LEAN_PATH"].split(os.pathsep):
        for n in {k.split(".")[0] for k in info} | {"Joined"}:
            require(not (Path(root)/n).exists() and not (Path(root)/(n+".olean")).exists(), (root, n))
    env["LEAN_PATH"] = str(objects) + os.pathsep + env["LEAN_PATH"]
    for k, h in old.items():
        p = path(k, ".olean")
        dst = objects / p
        dst.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(base / "objects" / p, dst)
        require(sha(dst) == h, k)
    write(out / "reuse.json", old)
    adapted = {}
    for k in sorted(pending):
        source = units[k][0]
        require(sha(source) == info[k]["source"], k)
        raw = source.read_text()
        code = api["apply_edits"](k, raw, edits)
        # Normalize only these import paths for the surface check before
        # comparing declarations and the two supplement adjustments.
        compared = code
        if args.mode == "432" and k == 'LocalBounds.WilsonWidth':
            old_import = 'import Mathlib.Analysis.NormedSpace.HahnBanach.Extension\n'
            new_import = 'import Mathlib.Analysis.LocallyConvex.HahnBanach\n'
            require(raw.count(old_import) == 1 and code.count(new_import) == 1, k)
            compared = code.replace(new_import, old_import)
        if args.mode == "432" and k == 'LocalBounds.GraphDamping':
            old_import = 'import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness\n'
            new_import = 'import Mathlib.Analysis.Normed.Operator.Extend\n'
            require(raw.count(old_import) == 1 and code.count(new_import) == 1, k)
            compared = code.replace(new_import, old_import)
        if args.mode == "432" and k == "LocalBounds.RotationEigen":
            old_import = "import Mathlib.LinearAlgebra.Matrix.Spectrum\n"
            new_import = "import Mathlib.Analysis.Matrix.Spectrum\n"
            require(raw.count(old_import) == 1 and code.count(new_import) == 1, k)
            compared = code.replace(new_import, old_import)
        if args.supplement and args.mode == "432":
            if k == "XuGap.DenseInverse":
                compared = code.replace("import Mathlib.Analysis.Normed.Operator.Extend\n", "")
            if k == "XuGap.TimeChainRule":
                compared = code.replace("XuGap.partial432", "SchwartzMap.pderivCLM ℂ")
        surface = r"(?m)^(?:import |#|theorem |def |abbrev |instance |structure |inductive ).*$"
        require(re.findall(surface, compared) == re.findall(surface, raw), k)
        f = src / path(k, ".lean")
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(code)
        adapted[k] = sha(f)
    write(out / "adapted.json", adapted)
    print(banner, "verified parent", len(old), "compile", len(pending), flush=True)

    def compile_one(k):
        f = path(k, ".lean")
        o, log = objects / path(k, ".olean"), logs / (k + ".log")
        o.parent.mkdir(parents=True, exist_ok=True)
        flags = ["-Dbackward.isDefEq.respectTransparency=false"] if args.mode == "432" else []
        cmd = [co, "--trust=0", f"-j{args.threads}", *flags, "-R", ".", "-o", o, f]
        began = time.monotonic()
        with log.open("xb") as fp:
            rc = subprocess.run(cmd, cwd=src, env=env, stdin=subprocess.DEVNULL,
                                stdout=fp, stderr=subprocess.STDOUT).returncode
        require(rc == 0 and o.is_file(), f"Lean failed, see {log}")
        found = reg["reports"](log)
        require(sorted(found) == info[k]["names"] and sha(src / f) == adapted[k], k)
        return dict(module=k, source=adapted[k], olean=sha(o), log=sha(log), reports=found,
                    warnings=log.read_text().count("warning:"), seconds=round(time.monotonic()-began, 3))

    seq = list(graphlib.TopologicalSorter({k: v["deps"] for k, v in info.items()}).static_order())
    depth = dict.fromkeys(seq, 0)
    for k in reversed(seq):
        for dep in info[k]["deps"]:
            depth[dep] = max(depth[dep], depth[k] + 1)
    live, done, errors = {}, {}, {}
    with (out / "records.jsonl").open("x") as fd, ThreadPoolExecutor(args.jobs) as pool:
        while pending or live:
            ready = sorted((k for k in pending if set(info[k]["deps"]) <= old.keys() | done.keys()),
                           key=lambda k: (-depth[k], k))
            for k in ready[:args.jobs - len(live)]:
                pending.remove(k)
                live[pool.submit(compile_one, k)] = k
            if not live:
                break
            for f in wait(live, return_when=FIRST_COMPLETED).done:
                k = live.pop(f)
                try:
                    row = f.result()
                except Exception as e:
                    errors[k] = str(e)
                    print("FAILED", k, str(e), flush=True)
                    continue
                require(not public.keys() & row["reports"].keys(), k)
                public.update(row["reports"])
                done[k] = row
                print(json.dumps(row, sort_keys=True), file=fd, flush=True)
                print(len(done), k, row["seconds"], flush=True)
    require(not pending and not errors, (errors, sorted(pending)))
    require(len(public) == target and "XuGap.Compose.gap_from_radial_estimates" in public, "missing public names")
    write(out / "public.json", public)
    require(sha(out / "public.json") == exported, "public declarations and their axiom sets")
    if args.mode == "419":
        # The original native scanner expects a module named Joined.
        joined = src / "Joined.lean"
        joined.write_text("import AllPhysicalFields\n")
        subprocess.run([co, "--trust=0", "-j1", "-o", objects/"Joined.olean", joined.name],
                       cwd=src, env=env, stdin=subprocess.DEVNULL, check=True)
        scan = runpy.run_path(str(HERE / "native_audit.py"))["audit"]
        totals, decls = scan(out, info, co, dict(env, LEAN_NUM_THREADS="1"), args.native_jobs)
    else:
        totals, decls = api["kernel_audit"](out, info, co, env, args.threads)
    checked = {}
    for k, (name, deps) in map(json.loads, (out / "audit.jsonl").read_text().splitlines()):
        if name in public:
            require(name not in checked and name in decls[k] and name in info[k]["names"], name)
            checked[name] = sorted(deps)
    require(checked == public and totals.keys() == info.keys(), "environment mismatch")
    for k, unit in info.items():
        require(sha(units[k][0]) == unit["source"], k)
        require(sha(objects / path(k, ".olean")) == (old[k] if k in old else done[k]["olean"]), k)
        if k in done:
            require(sha(logs / (k+".log")) == done[k]["log"] and
                    sha(src / path(k, ".lean")) == done[k]["source"], k)
    require(sha(base / "public.json") == parent_names, "parent recheck")
    note = dict(compiler=banner, modules=len(info), reused=len(old), rebuilt=len(done),
                constants=sum(n for n, _ in totals.values()), theorems=sum(n for _, n in totals.values()),
                reports=len(public), parent=parent, inputs=sha(out/"inputs.json"),
                warnings=sum(r["warnings"] for r in done.values()),
                elapsed=round(time.monotonic()-start, 3))
    for f in ("public.json", "audit.jsonl", "records.jsonl", "reuse.json", "adapted.json"):
        note[f.split(".")[0]] = sha(out / f)
    write(out / "verified.json", note)
    print("PASS", json.dumps(note, sort_keys=True), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("base", "out", "mathlib", "lean"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--supplement", action="store_true")
    parser.add_argument("--mode", choices=("419", "432"), required=True)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--native-jobs", type=int, default=4)
    a = parser.parse_args()
    require(min(a.jobs, a.threads, a.native_jobs) > 0 and __debug__, "positive concurrency")
    run(a)
