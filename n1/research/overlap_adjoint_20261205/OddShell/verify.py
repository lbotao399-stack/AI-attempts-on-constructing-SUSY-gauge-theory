"""Rebuild the combined Xu, D4Bridge and OddShell import tree using Lean 4.19.0."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TRANSFER = HERE.parents[1] / "mass_gap_h1_native_point_transfer_20261228"
PROJECT = HERE.parents[1] / "mass_gap_formal_20261227"
DONORS = (
    "XuGap.OddCurlFromCircles", "D4Bridge.SlotMeasurements", "D4Bridge.StationaryZero",
    "D4Bridge.TestSplit", "XuGap.NativeOriginalB7LinesFromReferencePacket948",
)
ENTRY = "OddShell.OriginalGap"
DONOR_HASH = "a6ff818a2a6f0ce09cf01e11de352cf234b76969d9a12dc29e5c15c7a09119d9"
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b")


def pinned(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"invalid pin {path}")
    return data


def verifier(path, digest):
    pinned(path, digest)
    return runpy.run_path(str(path))


core = verifier(HERE.parent / "FieldMatch/verify_union.py",
                "f7c51ed5d006546d5651757643c521323a9fd13a0a2150269aabda747dba4b82")
d4 = verifier(TRANSFER / "verify.py",
              "3249c6ff263d7e5a92df80c9eb821cd33101d12ffceca9c3edc2d2e5ec33a549")
check, sha, save, rel = map(core.get, ("check", "sha", "save", "rel"))


def closure(roots, records):
    needed = set()
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name not in needed:
            needed.add(name)
            todo.extend(records[name]["imports"])
    return needed


def donors(out):
    pinned(PROJECT / "lake-manifest.json", d4["MANIFEST"])
    base = json.loads(pinned(TRANSFER / "sources.json", d4["LOCK"]))
    extra = json.loads(pinned(HERE / "supplement.json",
        "939b713596666a921383436613db26b197a0cc114b9ab8d84387b24a917b0e5e"))
    check(not base.keys() & extra.keys(), "duplicate donor")
    base.update(extra)
    selected = closure(DONORS, base)
    check(extra.keys() <= selected, "unreachable supplement")
    # The independent odd estimate cannot use the original shell bound.
    ratio = closure(["D4Bridge.RatioOdd"], base)
    check(len(ratio) == 1183 and not ratio.intersection(extra), "independent graph")
    spec = {name: base[name] for name in selected}
    save(out / "donors.json", spec)
    pinned(out / "donors.json", DONOR_HASH)
    return spec


def inspect(data, name, path, local):
    code = data.decode()
    plain = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
    check(not FORBIDDEN.search(plain), path)
    imports = [v.strip() for v in re.findall(r"(?m)^[ \t]*import\b([^\n]*)", plain)]
    check(all(re.fullmatch(r"[\w.]+", v) for v in imports), path)
    imports = [v for v in imports if v.partition(".")[0] not in {"Mathlib", "Lean", "Init", "Batteries"}]
    prints = d4["PRINT"].findall(code)
    names = {v if "." in v else name + "." + v for v in prints}
    check(0 < len(prints) == len(names), f"duplicate or absent report {name}")
    if local:
        visible = re.findall(
            r"(?m)^(?:noncomputable )?(?:def|theorem|lemma|abbrev|structure) ([\w'.]+)", plain)
        check({"XuGap.NativeSchwartz." + v for v in visible} == names, name)
        check(not re.search(r"(?m)^(?:private|elab|macro|syntax|instance|#(?!print axioms))", plain), name)
    return dict(path=str(path.relative_to(ROOT)), sha256=hashlib.sha256(data).hexdigest(),
                imports=imports, prints=len(names)), names


def stage(out, donors_only):
    tree = out / "lib"
    tree.mkdir()
    old = donors(out)
    files = {n: ROOT / v["path"] for n, v in old.items()}
    if not donors_only:
        files.update({"OddShell." + f.stem: f for f in HERE.glob("*.lean")})
    reports, records, seen = {}, {}, set()
    for n, path in sorted(files.items()):
        data = path.read_bytes()
        item, names = inspect(data, n, path, n not in old)
        check(n not in old or item == old[n], f"source changed {n}")
        check(not names & seen, f"duplicate report {n}")
        seen.update(names)
        reports[n], records[n] = names, item
        dst = tree / rel(n).with_suffix(".lean")
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_bytes(data)
    if not donors_only:
        check(closure([ENTRY], records) == records.keys(), "unreachable source")
    save(out / "inputs.json", records)
    print("Plan", len(records), len(seen), sha(out / "inputs.json"), flush=True)
    return tree, records, reports


def build(out, tree, records, reports, jobs, donors_only):
    (out / "lean-toolchain").write_bytes((PROJECT / "lean-toolchain").read_bytes())
    lean, version, libraries = core["context"](records, out)
    check(libraries, "set LEAN_PATH to Lean and Mathlib package libraries only")
    check(all(p.is_dir() for p in libraries), "missing library")
    print(version, flush=True)

    def audit(n):
        src = tree / rel(n).with_suffix(".lean")
        output, digest = core["compile_one"](lean, [tree, *libraries], out, tree, n, src, tree)
        # The pinned donor emits two informational ring suggestions before its four reports.
        if n == "XuGap.NativeOriginalB7PhysicalParts948":
            check(digest == "f2b4ca5f8494e3b3dc4d86535c9ea3c14005397f6519d2266d0594e677441115",
                  "unexpected physical parts report")
            output = output.removeprefix("Try this: ring_nf\n" * 2)
        d4["check_report"](output, reports[n], n)
        return [records[n]["sha256"], digest, sorted(reports[n])]

    graph = {n: set(v["imports"]) for n, v in records.items()}
    proof = core["replay"](graph, jobs, audit)
    save(out / "audit.json", proof)
    done = dict(lean=version, inputs=sha(out / "inputs.json"), audit=sha(out / "audit.json"),
                modules=len(proof), reports=sum(map(len, reports.values())))
    if not donors_only:
        names = set().union(*(s for n, s in reports.items() if n.startswith("OddShell.")))
        src = tree / "SingleImport.lean"
        src.write_text(f"import {ENTRY}\n" + "".join(f"#print axioms {x}\n" for x in sorted(names)))
        output, digest = core["compile_one"](lean, [tree, *libraries], out, tree,
                                              "SingleImport", src, tree)
        d4["check_report"](output, names, "SingleImport")
        done.update(single_import=digest, new_reports=len(names))
    save(out / "verified.json", done)
    print("Verified", json.dumps(done, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="new output directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--donors-only", action="store_true")
    args = parser.parse_args()
    check(args.jobs > 0, "invalid parallelism")
    out = args.out.resolve()
    out.mkdir()
    tree, records, reports = stage(out, args.donors_only)
    if not args.sources_only:
        build(out, tree, records, reports, args.jobs, args.donors_only)


if __name__ == "__main__":
    main()
