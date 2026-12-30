"""Audit native sea-row sources or build them in an isolated Lean root. Python >= 3.9."""
import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HELPER = HERE.parent / "mass_gap_h1_native_point_transfer_20261228" / "verify.py"
PARENT = "b28a57f1b7c5b5129cc742301b12580613c143301178e5212132a6f553992da1"
LOCK = "ccb1d3e376a75ac26fac2096b67f39bc05e0c325e8af030b7e277ec115429f49"
ENTRY = "SeaRows.Window"
NS = "XuGap.SeaRows."


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit_inputs():
    check(digest(HELPER) == PARENT, "audit helper mismatch")
    helper = runpy.run_path(str(HELPER))
    check(digest(helper["PROJECT"] / "lake-manifest.json") == helper["MANIFEST"],
          "mathlib pin mismatch")
    check(digest(HERE / "inputs.json") == LOCK, "native sources lock mismatch")
    native = json.loads((HERE / "inputs.json").read_bytes())
    files = sorted((HERE / "SeaRows").glob("*.lean"))
    check((HERE / "SHA256SUMS").read_text().splitlines() ==
          [f"{digest(p)}  SeaRows/{p.name}" for p in files], "local source lock mismatch")
    sources = {k: ROOT / row["path"] for k, row in native.items()}
    local = {"SeaRows." + p.stem: p for p in files}
    sources.update(local)
    labels, deps = {}, {}
    theorems = 0
    for key, path in sources.items():
        text = path.read_text()
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        imports = re.findall(r"(?m)^import +([\w.]+)", plain)
        deps[key] = [v for v in imports if v.partition(".")[0] not in
                     ("Mathlib", "Lean", "Batteries", "Init")]
        check(set(deps[key]) <= sources.keys(), f"unresolved import in {key}")
        names = helper["PRINT"].findall(plain)
        labels[key] = helper["printed_names"](key, plain, names)
        if key in native:
            row = native[key]
            check(digest(path) == row["sha256"] and row["imports"] == deps[key] and
                  len(names) == row["prints"], f"native input mismatch for {key}")
        else:
            check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                                plain), f"prohibited token in {key}")
            declared = re.findall(r"(?m)^(def|abbrev|theorem) ([\w']+)", plain)
            theorems += sum(t == "theorem" for t, _ in declared)
            check(labels[key] == {NS + d for _, d in declared} and
                  len(labels[key]) == len(declared), f"declaration list in {key}")
    order = tuple(TopologicalSorter(deps).static_order())
    reached = {ENTRY}
    for key in reversed(order):
        if key in reached:
            reached.update(deps[key])
    check(set(order) == reached == set(sources), "incorrect source closure")
    fresh = set().union(*(labels[k] for k in local))
    check(sum(len(labels[k]) for k in local) == len(fresh), "duplicate local names")
    print(f"Native inputs {len(native)} modules, {sum(len(labels[k]) for k in native)} queries")
    print(f"New sources {len(local)} modules, {theorems} theorems, {len(fresh)} declarations")
    return helper, order, sources, labels, fresh


def report(helper, key, text, expected):
    # This upstream file contains one successful 'abel?' suggestion.
    if key == "XuGap.ActualU2GWAlgebra":
        text = text.removeprefix("Try this: abel_nf\n")
    helper["check_report"](text, expected, key)


def build(args, dest, helper, order, sources, labels, fresh):
    libs = helper["library_paths"](args.lean, args.library)
    check(libs, "no library path")
    for lib in libs:
        for name in ("XuGap", "SeaRows", "XuGap.olean", "SeaRows.olean"):
            check(not (Path(lib) / name).exists(), f"unexpected project modules in {lib}")
    root = args.recorded.resolve(strict=True) if args.recorded else dest
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(root), *libs]),
               CUDA_VISIBLE_DEVICES="", LEAN_NUM_THREADS="1")
    receipt = ["module\tsource_sha256\tobject_sha256\treport_sha256\tqueries"]
    for key in order:
        rel = Path(*key.split(".")).with_suffix(".lean")
        src = root / rel
        obj = src.with_suffix(".olean")
        log = (root / "previous" / (key + ".log") if key.startswith("XuGap.")
               else root / (src.stem + ".log"))
        if not args.recorded:
            src.parent.mkdir(exist_ok=True)
            log.parent.mkdir(exist_ok=True)
            shutil.copyfile(sources[key], src)
            text = helper["command"]([args.lean, "-j1", "--trust=0", "-o",
                                      str(obj.relative_to(root)), str(rel)], root, env)
            log.write_text(text + "\n")
        check(src.read_bytes() == sources[key].read_bytes() and obj.is_file(), key)
        report(helper, key, log.read_text(), labels[key])
        receipt.append(f"{key}\t{digest(src)}\t{digest(obj)}\t{digest(log)}\t{len(labels[key])}")
    (dest / "objects.tsv").write_text("\n".join(receipt) + "\n")
    if args.recorded:
        print("Matched prior sources and recorded reports. Reused objects for the import.")
    q = dest / "Audit.lean"
    q.write_text(f"import {ENTRY}\n" + "".join(f"#print axioms {x}\n" for x in sorted(fresh)))
    output = helper["command"]([args.lean, "-j1", "--trust=0", q.name], dest, env)
    (dest / "Audit.log").write_text(output + "\n")
    report(helper, q.name, output, fresh)
    print(f"PASS joint import, {len(fresh)} local queries, standard axioms only")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="compile from source")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--library", action="append", type=Path)
    parser.add_argument("--out", type=Path, help="new directory for the build or import audit")
    parser.add_argument("--recorded", type=Path, help="existing driver build with sources and logs")
    args = parser.parse_args()
    inputs = audit_inputs()
    if not (args.build or args.recorded):
        check(not (args.out or args.library), "choose --build or --recorded")
        return
    check(not (args.build and args.recorded), "choose one verification mode")
    with tempfile.TemporaryDirectory() as temp:
        dest = args.out.resolve() if args.out else Path(temp)
        if args.out:
            dest.mkdir()
        build(args, dest, *inputs)


if __name__ == "__main__":
    main()
