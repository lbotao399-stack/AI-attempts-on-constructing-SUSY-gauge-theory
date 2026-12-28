"""Check the small-region comparison and all ten conditional interfaces together."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
inc = runpy.run_path(str(HERE / "regions.py"))
api = inc["api"]
require, sha, write = (inc[k] for k in ("require", "sha", "write"))
contracts = runpy.run_path(str(HERE / "contracts.py"))
INPUTS = {
    "419": "83b6937e3db42c5d9162159836e8426aaa5a89f3105e3da249d904e739856633",
    "432": "f87d54b4aea8aa0203244281fbbd3b22595f7b5810c58503cf5e701dc52e0dbd",
}
PUBLIC = "8d912a92021c91539189af336300c27069bf9b8caf586a7302a2c0716a0a8180"
CLIENTS = {
    "SmallRegion": "efde7cf67bf63ef4644bb2a5ff98db785102a7d8765a0e1227be13d4f07bfa12",
    "BallMotion": "b4359db6bc27272b451e66aae5102f7cce36b70a4e68b839f4a432eddeab2010",
    "BallMesh": "aa607d177dfaec101bc0d7402e553a2ca375af883dac7fbde9794435d01ea72d",
    "BallWords": "23d8427e2a1d55494cb7606336adeb8a141ed13b4e9af494a803eb6055e99896",
    "BallDensity": "f7537cdc1eeec0950dc2932df501b51197dfefa6a2c434ac57888e389b5c110c",
}


def read_base(base, mode, banner):
    note = json.loads((base / "verified.json").read_text())
    require(note["compiler"] == banner and note["base"] == inc["BASE"][mode], "different parent")
    require(note["inputs"] == INPUTS[mode] and note["public"] == PUBLIC, "different corrections")
    for k, name in (("public", "public.json"), ("inputs", "inputs.json"),
                    ("reuse", "reuse.json"), ("records", "records.jsonl")):
        require(sha(base / name) == note[k], name)
    if mode == "432":
        require(sha(base / "audit.jsonl") == note["audit"], "environment audit")
    inputs = json.loads((base / "inputs.json").read_text())
    public = json.loads((base / "public.json").read_text())
    objects = json.loads((base / "reuse.json").read_text())
    require(len(public) == note["reports"] == 2768 and len(objects) == note["reused"] == 230, note)
    require(len(inputs) == note["rebuilt"] == 129 and not objects.keys() & inputs.keys(), note)
    for row in map(json.loads, (base / "records.jsonl").read_text().splitlines()):
        k = row["module"]
        require(k in inputs and k not in objects, k)
        src = base / "src" / inc["path"](k, ".lean")
        log = base / "logs" / (k + ".log")
        require(sha(src) == row["source"] == inputs[k][0] and sha(log) == row["log"], k)
        require(inc["reports"](log) == row["reports"], k)
        require(all(public[name] == deps for name, deps in row["reports"].items()), k)
        objects[k] = row["olean"]
    require(len(objects) == 359, "incomplete base")
    root = base / "objects"
    expected = {inc["path"](k, ".olean"): h for k, h in objects.items()}
    require({p.relative_to(root) for p in root.rglob("*.olean")} == expected.keys(), "object inventory")
    for p, digest in expected.items():
        require(sha(root / p) == digest, p)
    return objects, public


def materialize(bounds):
    sources = {}
    for k, h in CLIENTS.items():
        f = HERE / (k + ".lean.in")
        require(sha(f) == h, k)
        s = f.read_text().strip() + "\n"
        names = re.findall(r"(?m)^theorem ([\w']+)\b", s)
        require(len(names) == len(set(names)), k)
        sources[k] = s + "\n" + "".join("#print axioms XuGap.BallComparison." + t + "\n" for t in names)
    joined = contracts["client"](bounds)
    require(api["digest"](joined.encode()) == contracts["CHECKSUM"], "changed interfaces")
    sources["Joined"] = joined.replace("import LocalBounds.A2Gap", "import AllBounds\nimport BallDensity", 1)
    return sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ("lean", "mathlib", "base", "out"):
        parser.add_argument("--" + k, type=Path, required=True)
    parser.add_argument("--bounds", type=Path, default=contracts["ROOT"])
    parser.add_argument("--mode", choices=INPUTS, required=True)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--native-jobs", type=int, default=4,
                        help="independent, single-threaded audit processes for 4.19")
    args = parser.parse_args()
    require(min(args.threads, args.native_jobs) > 0, "positive thread count required")
    co, banner, env = inc["compiler"](args)
    base, out = args.base.resolve(), args.out.resolve()
    objects, public = read_base(base, args.mode, banner)
    sources = materialize(args.bounds)
    out.mkdir(parents=True)
    for root in env["LEAN_PATH"].split(os.pathsep):
        for k in {s.split(".")[0] for s in objects} | sources.keys():
            require(not (Path(root) / k).exists() and not (Path(root) / (k + ".olean")).exists(), k)
    env["LEAN_PATH"] = os.pathsep.join([str(out), str(base / "objects"), env["LEAN_PATH"]])
    start = set(public)
    records, expected = {}, set()
    for tag, _ in contracts["TARGETS"].values():
        for prefix in ("from_", "gap_of_"):
            expected.add("XuGap.Compose." + prefix + tag)
    require(len(expected) == 10, expected)
    for k, code in sources.items():
        src, obj, log = (out / (k + suffix) for suffix in (".lean", ".olean", ".log"))
        src.write_text(code)
        cmd = [co, "--trust=0", f"-j{args.threads}", "-R", ".", "-o", obj, src.name]
        with log.open("xb") as stream:
            rc = subprocess.run(cmd, cwd=out, env=env, stdin=subprocess.DEVNULL,
                                stdout=stream, stderr=subprocess.STDOUT).returncode
        require(rc == 0 and obj.is_file(), f"Lean failed, see {log}")
        found = inc["reports"](log)
        require(sorted(found) == sorted(re.findall(r"(?m)^#print axioms ([\w'.]+)$", code)), k)
        require(not public.keys() & found.keys(), k)
        public.update(found)
        if k == "Joined":
            passed = re.findall(r"(?m)^PASS (\S+)$", log.read_text())
            require(sorted(passed) == sorted(expected), "endpoint coverage")
        records[k] = dict(source=sha(src), olean=sha(obj), log=sha(log), reports=len(found))
        print(k, records[k], flush=True)

    # Import all objects in one environment, including the regenerated entry and
    # the ten type tests. This also checks constants without a #print command.
    modules = set(objects) | sources.keys()
    if args.mode == "419":
        run = runpy.run_path(str(HERE / "native_audit.py"))["audit"]
        totals, declarations = run(out, modules, co, dict(env, LEAN_NUM_THREADS="1"), args.native_jobs)
    else:
        totals, declarations = api["kernel_audit"](out, modules, co, env, args.threads)
    verified = {}
    for k, (name, deps) in map(json.loads, (out / "audit.jsonl").read_text().splitlines()):
        if name in public:
            require(name in declarations.get(k, set()) and name not in verified, name)
            verified[name] = sorted(deps)
    require(verified == public, "joint environment and printed axioms differ")
    require(len(public.keys() - start) == 111, "comparison theorem count")
    require((objects, {k: public[k] for k in start}) == read_base(base, args.mode, banner), "base changed")
    for k, row in records.items():
        for part, ext in (("source", ".lean"), ("olean", ".olean"), ("log", ".log")):
            require(sha(out / (k + ext)) == row[part], k)
    write(out / "client.json", {k: public[k] for k in public.keys() - start})
    write(out / "records.json", records)
    summary = dict(compiler=banner, inputs=INPUTS[args.mode], parent=PUBLIC,
                   modules=len(modules), reports=len(public), contracts=len(expected),
                   constants=sum(a for a, _ in totals.values()), theorems=sum(b for _, b in totals.values()),
                   client=sha(out / "client.json"), records=sha(out / "records.json"),
                   audit=sha(out / "audit.jsonl"))
    if args.mode == "419":
        summary.update(native=sha(out / "native.jsonl"), shards=args.native_jobs)
    write(out / "verified.json", summary)
    print("PASS", summary)


if __name__ == "__main__":
    main()
