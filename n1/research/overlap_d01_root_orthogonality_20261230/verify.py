"""Audit gauge rotation and path sources or build them in an isolated Lean root. Python >= 3.9."""
import argparse
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile


HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "overlap_d01_projected_sea_rows_20261230"
PARENT = "284bb7cf3124c99df8f8e83de53684333d475d597864316007a5deaeca1da6dd"
LOCK = "4a8be45a78b3d197fff4c04efdd6f4547bc399f456e88bbdccd4364dad2eff1c"
ENTRY = "SeaRoots.Application"
NS = "XuGap.SeaRoots."


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit_inputs():
    check(digest(BASE / "verify.py") == PARENT, "sea-row verifier version")
    check(digest(BASE / "SHA256SUMS") == LOCK, "sea-row source version")
    previous = runpy.run_path(str(BASE / "verify.py"))
    helper, old, sources, labels, _ = previous["audit_inputs"]()
    files = sorted((HERE / "SeaRoots").glob("*.lean"))
    check((HERE / "SHA256SUMS").read_text().splitlines() ==
          [f"{digest(p)}  SeaRoots/{p.name}" for p in files], "local source lock mismatch")
    local = {"SeaRoots." + p.stem: p for p in files}
    sources.update(local)
    deps = {}
    theorems = 0
    for key, path in sources.items():
        text = path.read_text()
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        imports = re.findall(r"(?m)^import +([\w.]+)", plain)
        deps[key] = [v for v in imports if v.partition(".")[0] not in
                     ("Mathlib", "Lean", "Batteries", "Init")]
        check(set(deps[key]) <= sources.keys(), f"unresolved import in {key}")
        if key in local:
            names = helper["PRINT"].findall(plain)
            labels[key] = helper["printed_names"](key, plain, names)
            check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                                plain), f"prohibited token in {key}")
            declared = re.findall(r"(?m)^(def|abbrev|structure|inductive|theorem) ([\w']+)", plain)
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
    print(f"Sea-row closure {len(old)} modules, {sum(len(labels[k]) for k in old)} queries")
    print(f"SeaRoots {len(local)} modules, {theorems} theorems, {len(fresh)} declarations")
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
        for name in ("XuGap", "SeaRows", "XuGap.olean", "SeaRows.olean", "SeaRoots", "SeaRoots.olean"):
            check(not (Path(lib) / name).exists(), f"unexpected project modules in {lib}")
    root = args.recorded.resolve(strict=True) if args.recorded else dest
    cache = args.cache.resolve(strict=True) if args.cache else root
    if cache != root:
        for d, names in [(root, ("XuGap", "SeaRows")), (cache, ("SeaRoots",))]:
            for name in names:
                check(not any((d / (name + ext)).exists() for ext in ("", ".olean")),
                      f"unexpected shadow package {name}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(root), str(cache), *libs]),
               CUDA_VISIBLE_DEVICES="", LEAN_NUM_THREADS="1")
    receipt = ["module\tsource_sha256\tobject_sha256\treport_sha256\tqueries"]
    for key in order:
        rel = Path(*key.split(".")).with_suffix(".lean")
        base = root if key.startswith("SeaRoots.") else cache
        src = base / rel
        obj = src.with_suffix(".olean")
        if key.startswith("XuGap."):
            log = base / "previous" / (key + ".log")
        elif key.startswith("SeaRows.") and cache == root:
            log = base / "SeaRows" / (src.stem + ".log")
        else:
            log = base / (src.stem + ".log")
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
    if args.receipt:
        prior = args.receipt.read_text().splitlines()
        check(prior[0] == receipt[0] and
              sorted(prior[1:]) == sorted(x for x in receipt[1:] if not x.startswith("SeaRoots.")),
              "mismatched sea-row object receipt")
        print("All upstream modules, sources, objects and axiom logs match the supplied receipt.")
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
    parser.add_argument("--cache", type=Path, help="separate recorded SeaRows driver root")
    parser.add_argument("--receipt", type=Path, help="expected upstream objects.tsv")
    args = parser.parse_args()
    check(args.recorded or not (args.cache or args.receipt), "cache arguments require --recorded")
    check(bool(args.cache) == bool(args.receipt), "use --cache and --receipt together")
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
