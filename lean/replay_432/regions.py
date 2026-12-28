"""Recheck the complete dependency closure affected by the two new XuGap imports."""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
api = runpy.run_path(str(HERE / "replay.py"))
require, sha, pin, write = (api[k] for k in ("require", "sha", "pin", "write"))
BASE = {
    "419": "00a71779ed7950004ae89835b7915ff6df9960514ed22d7efcc497e3fc894743",
    "432": "5883ef5ede89ca6fe3d0f33fff8ebfcc4f73b2495d19beb9738ada3623654f2f",
}
DELTA = {
    "419": "2ecb882ab4a09bff4971853c4e3122390280198332aa2293588e946b1919a0a6",
    "432": "d921cfbc2dc90ae78e1c8e0b5683c4d94196dbde0e163c2fa404e97539f6752c",
}
PRINT = re.compile(r"'([\w'.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def reports(log):
    text = log.read_text()
    require(not re.search(r"error[:(]|sorryAx|declaration uses .sorry.", text), log)
    matches = PRINT.findall(text)
    seen = {}
    for name, ax in matches:
        # Pretty printing inside an open Classical namespace can shorten
        # Classical.choice. The 4.32 environment audit uses full constant names.
        deps = sorted("Classical.choice" if a == "choice" else a
                      for a in ax.replace(",", " ").split())
        require(set(deps) <= ALLOWED and name not in seen, (log, name, deps))
        seen[name] = deps
    require(len(seen) == text.count("depends on axioms:") + text.count("does not depend on any axioms"), log)
    return seen


def path(k, suffix):
    require(re.fullmatch(r"\w+(?:\.\w+)*", k), k)
    return Path(k.replace(".", "/") + suffix)


def compiler(args):
    if args.mode == "432":
        return api["compiler"](args)
    co = args.lean.resolve()
    banner = subprocess.check_output([co, "--version"], text=True).strip()
    require("version 4.19.0," in banner and "commit 6caaee842e94" in banner, banner)
    lake = args.mathlib.resolve() / ".lake"
    roots = [lake / "build/lib/lean", *sorted(lake.glob("packages/*/.lake/build/lib/lean"))]
    require((roots[0] / "Mathlib").is_dir(), "missing 4.19 Mathlib build")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS=str(args.threads),
               PATH=str(co.parent) + os.pathsep + os.environ["PATH"], CUDA_VISIBLE_DEVICES="")
    env.pop("LEAN_SRC_PATH", None)
    return co, banner, env


def previous(args, banner):
    base = args.base.resolve()
    note = json.loads((base / "verified.json").read_text())
    modern = args.mode == "432"
    require(note["compiler" if modern else "lean"] == banner, "different base compiler")
    require(sha(base / "inputs.json") == BASE[args.mode] == note["inputs"], "base inputs")
    inputs = json.loads((base / "inputs.json").read_text())
    records = base / "records.jsonl"
    if modern:
        require(sha(records) == note["records"] and sha(base / "audit.jsonl") == note["audit"], records)
        data = inputs
    else:
        require(sha(base / "audit.json") == note["audit"], "base audit")
        audit = json.loads((base / "audit.json").read_text())
        data = {k: [r["source"], r["requires"]] for k, r in inputs.items()}
    logs = base / "logs" if modern else base
    obj = base / "objects" if modern else base
    public, old = {}, {}
    for row in map(json.loads, records.read_text().splitlines()):
        k = row["module"]
        log, f = logs / (k + ".log"), obj / path(k, ".olean")
        require(k not in old and sha(log) == row["log"] and sha(f) == row["olean"], k)
        require(data[k][0] == row["source"], k)
        seen = reports(log)
        if modern:
            require(len(seen) == row["reports"], k)
        else:
            require(audit[k] == [row["source"], row["log"], sorted(seen)], k)
        require(not seen.keys() & public.keys(), k)
        public.update(seen)
        old[k] = row
    require(len(public) == 2603 and old.keys() == data.keys(), "base audit coverage")
    return data, old, obj, public


def stage(args, out, data, old, obj):
    inc = args.parent.resolve()
    paths = [inc / "XuGap.lean"]
    for prefix in ("Ball", "Graph", "Lift"):
        paths.extend((inc / "XuGap").glob(prefix + "*.lean"))
    additions = {p.relative_to(inc).with_suffix("").as_posix().replace("/", "."): p for p in paths}
    require(pin({k: sha(p) for k, p in additions.items()}) == (43, DELTA["419"]), "parent inputs")
    changes = api["adaptations"]()
    for line in (HERE / "region_edits.jsonl").read_text().splitlines():
        k, i, a, b = json.loads(line)
        require(k in additions, k)
        changes.setdefault(k, []).append((i - 1, a, b))
    dirty = {"XuGap"}
    while True:
        more = {k for k, (_, deps) in data.items() if dirty.intersection(deps)} - dirty
        if not more:
            break
        dirty.update(more)
    dirty.discard("AllBounds")
    affected = dirty - {"XuGap"}
    require(len(affected) == 85 and all(k.startswith("LocalBounds.") for k in affected), "import closure")
    reuse = data.keys() - dirty - {"AllBounds"}
    require(len(reuse) == 230 and not reuse.intersection(additions), "unexpected overlap")
    src, objects = out / "src", out / "objects"
    for k in sorted(reuse):
        f = path(k, ".olean")
        dst = objects / f
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(obj / f, dst)
        require(sha(dst) == old[k]["olean"], k)
    sources = {}
    for k in sorted(affected | additions.keys()):
        f = additions[k] if k in additions else args.bounds / (k.split(".")[1] + ".lean")
        raw = f.read_text()
        text = raw if args.mode == "419" else api["apply_edits"](k, raw, changes)
        p = src / path(k, ".lean")
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
        sources[k] = p
        if k in affected:
            require(sha(p) == data[k][0], k)
        else:
            queries = re.compile(r"(?m)^[ \t]*#(?:guard_msgs|print axioms).*")
            require(queries.findall(raw) == queries.findall(text), k)
    require(pin({k: sha(sources[k]) for k in additions}) == (43, DELTA[args.mode]), "effective inputs")
    bounds = sorted(k for k in data if k.startswith("LocalBounds."))
    require(len(bounds) == 98, "missing LocalBounds imports")
    entry = src / "AllBounds.lean"
    entry.write_text("import XuGap\n" + "".join("import " + k + "\n" for k in bounds))
    sources["AllBounds"] = entry
    deps = {}
    for k, f in sources.items():
        names = set(api["IMPORT"].findall(f.read_text()))
        for dep in names - reuse - sources.keys():
            require(dep.split(".")[0] in {"Mathlib", "Lean", "Std", "Init", "Batteries", "Qq", "Aesop"}, (k, dep))
        deps[k] = names.intersection(sources)
    return sources, deps, reuse


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for f in ("lean", "mathlib", "base", "parent", "out"):
        p.add_argument("--" + f, type=Path, required=True)
    p.add_argument("--bounds", type=Path, default=api["ROOT"] / api["GAP"] / "LocalBounds")
    p.add_argument("--mode", choices=BASE, required=True)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--threads", type=int, default=2)
    args = p.parse_args()
    require(min(args.jobs, args.threads) > 0, "positive concurrency required")
    co, banner, env = compiler(args)
    data, old, obj, public = previous(args, banner)
    out = args.out.resolve()
    out.mkdir(parents=True)
    logs, objects = out / "logs", out / "objects"
    logs.mkdir()
    sources, deps, reuse = stage(args, out, data, old, obj)
    for d in env["LEAN_PATH"].split(os.pathsep):
        for key in ("XuGap", "AllBounds", "LocalBounds", "MassGapBootstrap", "ChiralRootDescent"):
            require(not (Path(d) / key).exists() and not (Path(d) / (key + ".olean")).exists(), (d, key))
    env["LEAN_PATH"] = str(objects) + os.pathsep + env["LEAN_PATH"]
    pins = {k: sha(f) for k, f in sources.items()}
    inputs = {k: [pins[k], sorted(deps[k])] for k in pins}
    write(out / "inputs.json", inputs)
    cached = {k: old[k]["olean"] for k in sorted(reuse)}
    write(out / "reuse.json", cached)
    print(banner, "reused", len(reuse), "rebuild", len(sources), flush=True)

    def build(k):
        o = objects / path(k, ".olean")
        o.parent.mkdir(parents=True, exist_ok=True)
        log = logs / (k + ".log")
        flags = ["-Dbackward.isDefEq.respectTransparency=false"] if args.mode == "432" else []
        cmd = [co, "--trust=0", f"-j{args.threads}", *flags, "-R", ".", "-o", o, path(k, ".lean")]
        start = time.monotonic()
        with log.open("xb") as fp:
            r = subprocess.run(cmd, cwd=out / "src", env=env, stdin=subprocess.DEVNULL,
                               stdout=fp, stderr=subprocess.STDOUT)
        require(r.returncode == 0 and o.is_file(), f"Lean failed, see {log}")
        names = reports(log)
        requested = re.findall(r"(?m)^#print axioms ([\w'.]+)$", sources[k].read_text())
        require(sorted(names) == sorted(requested) and sha(sources[k]) == pins[k], k)
        if k.startswith("LocalBounds."):
            require(all(public.get(name) == a for name, a in names.items()), k)
        return dict(module=k, source=pins[k], olean=sha(o), log=sha(log), reports=names,
                    seconds=round(time.monotonic() - start, 3))

    done, live, pending = {}, {}, set(sources)
    failures, found = [], {}
    with (out / "records.jsonl").open("x") as records, ThreadPoolExecutor(args.jobs) as pool:
        while pending or live:
            ready = sorted(k for k in pending if deps[k] <= done.keys())
            for k in ready[:args.jobs - len(live)]:
                pending.remove(k)
                live[pool.submit(build, k)] = k
            if not live:
                break
            for fut in wait(live, return_when=FIRST_COMPLETED).done:
                k = live.pop(fut)
                try:
                    row = fut.result()
                except Exception as err:
                    print(k, str(err), flush=True)
                    failures.append(k)
                    continue
                require(not found.keys() & row["reports"].keys(), k)
                found.update(row["reports"])
                done[k] = row
                print(json.dumps(row, sort_keys=True), file=records, flush=True)
                print(len(done), k, row["seconds"], flush=True)
    require(not failures and not pending, (sorted(failures), sorted(pending)))
    require(len(found) == 1220 and len(found.keys() & public.keys()) == 1055, "statement coverage")
    public.update(found)
    require(len(public) == 2768, "joint reports")
    write(out / "public.json", public)
    note = dict(compiler=banner, base=BASE[args.mode], rebuilt=len(done), reused=len(cached),
                reports=len(public), inputs=sha(out / "inputs.json"), records=sha(out / "records.jsonl"),
                reuse=sha(out / "reuse.json"), public=sha(out / "public.json"))
    if args.mode == "432":
        all_modules = {**sources, **{k: None for k in reuse}}
        totals, declarations = api["kernel_audit"](out, all_modules, co, env, args.threads)
        require(set(public) <= set().union(*declarations.values()), "missing public theorems")
        checked = {}
        for k, (name, axioms) in map(json.loads, (out / "audit.jsonl").read_text().splitlines()):
            if name in public:
                require(name not in checked and name in declarations.get(k, set()), name)
                checked[name] = sorted(axioms)
        require(checked == public, "public reports disagree with the environment")
        note.update(constants=sum(x for x, _ in totals.values()), theorems=sum(y for _, y in totals.values()),
                    audit=sha(out / "audit.jsonl"))
    for k, h in {**cached, **{k: r["olean"] for k, r in done.items()}}.items():
        require(sha(objects / path(k, ".olean")) == h, k)
    for k, r in done.items():
        require(sha(sources[k]) == pins[k] and sha(logs / (k + ".log")) == r["log"], k)
    write(out / "verified.json", note)
    print(note, flush=True)


if __name__ == "__main__":
    main()
