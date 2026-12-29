"""Check the single-import physical origin, curl, periodic and gap proof with Lean 4.19."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PARENT = HERE.parent / "OddShell/verify.py"
ENTRY = "CommonRing.SelectedGap"
IMPORTS = (
    "D4Bridge.FaithfulAnchors",
    "D4Bridge.PointAction",
    "D4Bridge.ScalarMotion",
    "OddShell.OriginalGap",
    "XuGap.ActualCommonParityProject",
    "XuGap.ActualCommonRNU18Registry",
    "XuGap.ActualFZAnchorsFromCommonClasses",
    "XuGap.NativeActualChiralScalarPoint947",
    "XuGap.NativeFunctionalAQuotient947",
    "XuGap.NativeGWActualPair9OrderedSharedHistory947",
    "XuGap.NativeRingNeutralRank947",
)
ODD_REVISION = "89caeff8a0edae4f752cef3e6a947e020567005c"


def parent(out):
    """Use the original two D4 control files even after the shared ledger advances.

    All Lean files still come from this checkout and must match their source
    records. OddShell verifies the two historic files before use.
    """
    root = out / "drivers"
    target = root / PARENT.relative_to(ROOT)
    transfer = root / "n1/research/mass_gap_h1_native_point_transfer_20261228"
    transfer.mkdir(parents=True)
    for name in ("verify.py", "sources.json"):
        path = transfer / name
        data = subprocess.check_output(
            ["git", "show", f"{ODD_REVISION}:{path.relative_to(root)}"], cwd=ROOT)
        path.write_bytes(data)
    for src in (PARENT, PARENT.with_name("supplement.json"),
                HERE.parent / "FieldMatch/verify_union.py",
                *PARENT.parent.glob("*.lean")):
        dst = root / src.relative_to(ROOT)
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_bytes(src.read_bytes())
    if hashlib.sha256(target.read_bytes()).hexdigest() != (
            "7cee7ed66f01867013626b8b36d242d8c43405d905c7891b67b20a93c83637a5"):
        raise ValueError("changed OddShell verifier")
    odd = runpy.run_path(str(target))
    odd["PROJECT"].mkdir(exist_ok=True, parents=True)
    for name in ("lean-toolchain", "lake-manifest.json"):
        path = odd["PROJECT"] / name
        path.write_bytes((ROOT / path.relative_to(root)).read_bytes())
    for item in odd["donors"](out).values():
        path = root / item["path"]
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes((ROOT / item["path"]).read_bytes())
    # One new donor emits an informational tactic suggestion. Pin the
    # whole transcript before removing that single leading line. The
    # historical report checker still validates all names and axioms.
    original = odd["d4"]["check_report"]

    def check_report(output, expected, label):
        if label == "XuGap.ActualSectorsPolarization":
            transcript = (output + "\n").encode()
            if hashlib.sha256(transcript).hexdigest() != (
                    "74a9965cd2d518124d2c908fe02185a65b4f93537fed5efdd23c675de4c27d93"):
                raise ValueError("unexpected polarization report")
            output = output.removeprefix("Try this: ring_nf\n")
        original(output, expected, label)

    odd["d4"]["check_report"] = check_report
    return odd


def stage(out, donors_only, odd):
    core = odd["core"]
    check, save, sha, rel = (core[k] for k in ("check", "save", "sha", "rel"))
    pinned, closure = odd["pinned"], odd["closure"]
    tree, records, reports = odd["stage"](out, False)
    pinned(out / "inputs.json", "06e8a442490401f3f6baa2e1a17d6da39236ce48d1faa31879ce9bfeb7c228dd")
    extra = json.loads(pinned(HERE / "supplement.json",
        "ee09cf821a699edf0194a7a51e91b320023175e34adb734bd759999c0e9701fc"))
    check(not records.keys() & extra.keys(), "parent name collision")
    files = {n: ROOT / entry["path"] for n, entry in extra.items()}
    repairs = {p.resolve() for p in (HERE / "XuGap").glob("*.lean")}
    check(repairs == {p.resolve() for p in files.values() if HERE in p.parents},
          "unregistered import repair")
    if not donors_only:
        files.update({"CommonRing." + p.stem: p for p in HERE.glob("*.lean")})
    seen = set().union(*reports.values())
    for name, path in sorted(files.items()):
        data = path.read_bytes()
        source = odd["ROOT"] / path.relative_to(ROOT)
        item, names = odd["inspect"](data, name, source, name not in extra)
        check(name not in extra or item == extra[name], f"source changed {name}")
        check(not seen & names, f"duplicate report {name}")
        seen.update(names)
        records[name], reports[name] = item, names
        dst = tree / rel(name).with_suffix(".lean")
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_bytes(data)
    base = {n: records[n] for n in closure(IMPORTS, records)}
    save(out / "parent.json", base)
    pinned(out / "parent.json", "bcdd46fbbffe55856ab90486edc1261a7c8dd69c9722df7ed2c18855424c65f4")
    required = base.keys() if donors_only else closure([ENTRY], records)
    check(required == records.keys(), f"unreachable input {sorted(records.keys() - required)}")
    save(out / "inputs.json", records)
    print("CommonRing", len(records), len(seen), sha(out / "inputs.json"), flush=True)
    return tree, records, reports


def single(out, tree, records, reports, odd):
    core, d4 = odd["core"], odd["d4"]
    save = core["save"]
    lean, _, libraries = core["context"](records, out)
    names = set().union(*(v for k, v in reports.items()
                          if k.startswith("CommonRing.") or "/CommonRing/XuGap/" in records[k]["path"]))
    path = tree / "SingleImport.lean"
    path.write_text(f"import {ENTRY}\n" + "".join(f"#print axioms {x}\n" for x in sorted(names)))
    output, digest = core["compile_one"](lean, [tree, *libraries], out, tree,
                                         "SingleImport", path, tree)
    d4["check_report"](output, names, "SingleImport")
    done = json.loads((out / "verified.json").read_bytes())
    done.update(single_import=digest, new_reports=len(names))
    save(out / "single.json", done)
    print("Single import", json.dumps(done, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--donors-only", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("invalid jobs")
    out = args.out.resolve()
    out.mkdir()
    odd = parent(out)
    tree, records, reports = stage(out, args.donors_only, odd)
    if not args.sources_only:
        odd["build"](out, tree, records, reports, args.jobs, True)
        if not args.donors_only:
            single(out, tree, records, reports, odd)


if __name__ == "__main__":
    main()
