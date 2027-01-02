"""Replay the physical-field extension using the upstream and local-bounds audits.

Run with Python 3.10+ inside the parent project's pinned Lake environment.
No previously compiled project module is used. Both source sets and their
dependency graph are checked before compilation. See README.md for commands.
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
ROOT = HERE.parent
LOW = ROOT / "LocalBounds"
BASE = ROOT.parents[2] / "lean"
PARENTS = {
    ("1085f6109c29cb85e8952d73c2c2f1ba06917a4cc0b423bb8c9e31082c78af63",
     "5c5aa7bcf3eeb2ab639c279ddb6d638246a49d1d456e36af12f13579bc7106c2"):
        "3854b445723dc42df7d2602ccdbc5ff6c3feaca7",
    ("9a9f417fe479d05bf6609b7edc621281465bdf9511b6f6fbba122b2bf05843da",
     "57e35f0bed86b14b5bae962f6e60d43362182c554805afaf0baaa8f2f45821b9"):
        "a726649c896765f332f6d4f447f0c0ca4ac64dc9",
    ("15f7cbf927c794d2ef5f7715bac9d4fcff65f7810501ad5bd053743a672094bd",
     "b8fd44ab3dd2edb0d67e56d5249ccf52e5d5894de5e3c1dacffc68de6216ef61"):
        "3f3877b758b0e6fb4d3ba88ab20580d445d37749",
}
H1_PARENT = "3f3877b758b0e6fb4d3ba88ab20580d445d37749"
H1_VERIFIER = "e57ccb5272e74c03f211ca1e802e14a1c53eec5d4f2c413e8c5d95b38604617d"
AGGREGATES = ("XuGap", "AllPhysicalFields")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def files(index, folder, count):
    pins = {}
    for line in index.read_text().splitlines():
        h, f = line.split("  ")
        src = index.parent / f
        k = "LocalBounds." + src.stem
        require(src.parent == folder and k not in pins and re.fullmatch(r"\w+\.lean", src.name), line)
        require(src.is_file() and not src.is_symlink() and sha(src) == h, f)
        pins[k] = (src, folder.parent)
    require(len(pins) == count and {p for p, _ in pins.values()} == set(folder.glob("*.lean")),
            f"module set in {folder}")
    return pins


def plan(out):
    verifier = LOW / "verify_bounds.py"
    require(sha(verifier) == "890f7f02728cdda7d02d1277df12d605fec7f3c0762c73b9a51afc3f34434f36",
            "wrong bounds verifier")
    require(sha(LOW / "ProofSources.sha256") ==
            "cc8d215529d04c34bdd2f77fe8f6a345426db42c236eb6865667eca87a7c2c37", "bounds pins")
    verify = runpy.run_path(str(verifier))
    parent = (sha(ROOT / "evidence.json"), sha(ROOT / "XuGap.lean"))
    require(parent in PARENTS, "unrecognized parent files")
    for src, h in verify["PINS"].items():
        if PARENTS[parent] == H1_PARENT and src == ROOT / "verify.py":
            h = H1_VERIFIER
        require(sha(src) == h, src)
    v = runpy.run_path(str(ROOT / "verify.py"))
    require(v["CORE"]["ALLOWED_AXIOMS"] == {"propext", "Classical.choice", "Quot.sound"},
            "changed axioms")
    lib = json.loads((ROOT / "evidence.json").read_bytes())["modules"]
    low = files(LOW / "ProofSources.sha256", LOW, 98)
    require(sha(HERE / "Sources.sha256") ==
            "efb62b3942ff19dee188c611b398ccd21913b898edfcd09051bd16209df4444e", "extension pins")
    new = files(HERE / "Sources.sha256", HERE / "LocalBounds", 563)
    require(not (lib.keys() & (low.keys() | new.keys()) or low.keys() & new.keys()), "module collision")
    require({"XuGap." + f.stem for f in (ROOT / "XuGap").glob("*.lean")} ==
            {k for k in lib if k.startswith("XuGap.")}, "basis module set")
    paths = {}
    for k, h in lib.items():
        base = ROOT if k.startswith("XuGap.") else BASE
        src = base / Path(*k.split(".")).with_suffix(".lean")
        require(verify["blob"](src) == h, k)
        paths[k] = (src, base)
    paths.update(low)
    paths.update(new)
    # Six original modules import XuGap. Freeze that import surface so new
    # unqualified names in the extended parent do not shadow their bindings.
    entry = ROOT / "XuGap.lean"
    extra = ""
    if len(lib) != 259:
        whole = entry.read_text().splitlines(keepends=True)
        extra = "".join(whole[19:])
        entry = out / "XuGap.lean"
        entry.write_text("".join(whole[:19]))
        require(sha(entry) == "5c5aa7bcf3eeb2ab639c279ddb6d638246a49d1d456e36af12f13579bc7106c2",
                "shared root")
    paths["XuGap"] = (entry, entry.parent)
    aggregate = out / "AllPhysicalFields.lean"
    aggregate.write_text("import XuGap\n" + extra + "".join(
        f"import {k}\n" for k in sorted(low.keys() | new.keys())))
    paths["AllPhysicalFields"] = (aggregate, out)
    units = {}
    all_names = set()
    for k, (src, base) in sorted(paths.items()):
        code = v["CLEAN"](src.read_text())
        require(not v["CORE"]["FORBIDDEN_TOKENS"].search(code), f"forbidden code in {k}")
        require(not v["EXTRA"].search(re.sub(r"#print\s+axioms", "", code)), f"trust in {k}")
        imports = verify["IMP"].findall(code)
        require(len(imports) == len(re.findall(r"(?m)^ *import\s+", code)), f"imports in {k}")
        require(all(a in paths or a.split(".")[0] in {"Mathlib", "Std", "Lean", "Batteries"}
                    for a in imports), f"missing import in {k}: {imports}")
        deps = sorted(set(imports) & paths.keys())
        if k in AGGREGATES:
            require(not verify["IMP"].sub("", code).strip() and len(deps) == len(imports) > 0, k)
            names = []
        elif k in lib:
            names = [k.split(".")[0] + "." + n for n in v["DECL"].findall(code)]
        else:
            declared = verify["theorem_names"](v, code, k)
            if k == "LocalBounds.Small":
                code1 = re.sub(r"(?m)^#guard_msgs in\n#print axioms ([\w'.]+)$", "", code)
            else:
                code1 = code
            names = verify["PRINT"].findall(code1)
            require(declared == set(names) and names,
                    f"additional theorem coverage in {k}: {sorted(set(names) ^ declared)}")
        require(len(names)==len(set(names)) and not set(names) & all_names, f"name collision in {k}")
        all_names.update(names)
        units[k] = (src, base, code, deps, sorted(names))
    require({"XuGap.Compose.gap_from_weights", "XuGap.Compose.gap_from_tensors",
             "XuGap.Compose.gap_from_radial_estimates"} <= all_names,
            "missing entry point")
    closure = {"AllPhysicalFields"}
    todo = list(closure)
    while todo:
        for dep in units[todo.pop()][3]:
            if dep not in closure:
                todo.append(dep)
                closure.add(dep)
    require(closure == units.keys(), "disconnected import graph")
    info = {k: dict(source=sha(p), deps=d, names=n) for k, (p, _, _, d, n) in units.items()}
    verify["write"](out / "inputs.json", info)
    print(f"parent={PARENTS[parent]} base={len(lib)} bounds={len(low)} fields={len(new)}",
          f"modules={len(units)} theorems={len(all_names)} inputs={sha(out / 'inputs.json')}", flush=True)
    return verify, v, lib, units, info


def run(out, jobs, threads, dry):
    start = time.monotonic()
    verify, v, lib, work, info = plan(out)
    seq = list(graphlib.TopologicalSorter({k: p[3] for k,p in work.items()}).static_order())
    depth = dict.fromkeys(seq, 0)
    for k in reversed(seq):
        for d in work[k][3]:
            depth[d] = max(depth[d], depth[k]+1)
    require(len(depth) == len(work), "import outside module set")
    if dry:
        print("source checks only", max(depth.values()), "edges on longest path")
        return
    lean = shutil.which("lean")
    require(lean, "lean not found")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require("version 4.19.0," in version and "commit 6caaee842e94" in version, version)
    dirs = [str(out)]
    for entry in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if not entry:
            continue
        p = Path(entry).resolve()
        if p == (ROOT / ".lake/build/lib/lean").resolve():
            continue
        require(not any((p / k).exists() for k in ("XuGap", "XuGap.olean", "LocalBounds",
                     "ChiralRootDescent.olean", "MassGapBootstrap.olean")), f"project objects in {p}")
        dirs.append(str(p))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(dirs), LEAN_NUM_THREADS=str(threads))
    print(version, "jobs", jobs, "threads", threads, flush=True)

    def build(k):
        f, base, code, _, requested = work[k]
        obj = out / Path(*k.split(".")).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        log = out / (k + ".log")
        began = time.monotonic()
        c = [lean, f"-j{threads}", "--trust=0", "-R", str(base), "-o", str(obj), str(f)]
        r = subprocess.run(c, env=env, cwd=ROOT, capture_output=True, text=True, timeout=2400)
        log.write_text(r.stdout + r.stderr)
        require(r.returncode == 0 and not r.stderr and obj.is_file(),
                f"{k} exit {r.returncode}\n{log.read_text()[-1300:]}")
        require(sha(f) == info[k]["source"], k)
        if k in AGGREGATES:
            require(not r.stdout.strip(), f"unexpected aggregate output in {k}")
            names = []
        elif k in lib:
            names = sorted(v["audit"](r.stdout.strip(), code, k))
        else:
            names = sorted(verify["extra_reports"](v, r.stdout.strip(), code, k))
        require(names == requested, f"compiler names in {k}")
        return dict(module=k, names=names, source=sha(f), olean=sha(obj),
                    log=sha(log), seconds=round(time.monotonic()-began,3))

    active, pending, done = {}, set(work), {}
    with (out / "records.jsonl").open("x") as fd, ThreadPoolExecutor(max_workers=jobs) as pool:
        while active or pending:
            ready = sorted((k for k in pending if set(work[k][3]) <= done.keys()),
                           key=lambda k: (-depth[k], k))
            for k in ready[:jobs-len(active)]:
                active[pool.submit(build,k)] = k
                pending.remove(k)
            require(active, "import cycle")
            for task in wait(active,return_when=FIRST_COMPLETED).done:
                k = active.pop(task)
                entry = task.result()
                done[k] = entry
                print(json.dumps(entry,sort_keys=True),file=fd,flush=True)
                print(len(done),k,len(entry["names"]),entry["seconds"],flush=True)
    require(set(done)==set(work), "missing modules")
    audit = {k:[done[k][u] for u in ("source","log","names")] for k in sorted(done)}
    verify["write"](out / "audit.json", audit)
    counts = {kind: sum(len(done[k]["names"]) for k in subset) for kind, subset in (
        ("base", lib),
        ("local_bounds", (k for k in done if work[k][0].parent == LOW)),
        ("physical_fields", (k for k in done if work[k][1] == HERE)))}
    require(sum(counts.values()) == sum(len(r["names"]) for r in done.values()), "total coverage")
    stats = dict(modules=len(done), theorems=sum(counts.values()), groups=counts, version=version,
                 inputs=sha(out/"inputs.json"),audit=sha(out/"audit.json"),
                 elapsed=round(time.monotonic()-start,3))
    verify["write"](out / "verified.json", stats)
    print("PASS", json.dumps(stats,sort_keys=True))


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path, help="a new, empty output path")
    ap.add_argument("--jobs", type=int,default=4)
    ap.add_argument("--threads", type=int,default=1)
    ap.add_argument("--sources-only", action="store_true")
    args=ap.parse_args()
    require(args.jobs>0 and args.threads>0 and __debug__, "positive concurrency and enabled assertions")
    folder=args.directory.resolve()
    folder.mkdir(parents=True)
    run(folder,args.jobs,args.threads,args.sources_only)
