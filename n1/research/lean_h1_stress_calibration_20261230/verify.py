"""Check the stress calibration supplement against all four upstream source locks."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
UP = HERE.parent / "lean_h1_vacuum_stress_20261230"
NS = "XuGap.Calibration."
PARENT = "59a01c25ed5f9675ff6a310a47cd0442bc1d18512a6aa5e7caf7101d71f4c291"
PINS = "92ed3e4036d3ad2377b5d6dee2f571f8e7bb577419dd5b185a1704649dc6011a"
ENTRY = "Calibration.Gap"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def inputs():
    check(digest(UP / "verify.py") == PARENT, "unexpected upstream driver")
    previous = runpy.run_path(str(UP / "verify.py"))
    check(digest(UP / "SHA256SUMS") == PINS, "unexpected parent lock")
    sampling, up, native, roots, base, mid, stress, prior, reports, old = previous["inputs"]()
    lock = (HERE / "SHA256SUMS").read_text().splitlines()
    files = sorted((HERE / "Calibration").glob("*.lean"))
    check(lock == [f"{digest(p)}  Calibration/{p.name}" for p in files], "local source lock")
    sources, names, deps = {}, {}, {}
    count = 0
    for file in files:
        key = "Calibration." + file.stem
        sources[key] = file
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", file.read_text(), flags=re.S)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                            plain), f"unexpected token in {file}")
        imports = re.findall(r"(?m)^import +([\w.]+)$", plain)
        deps[key] = [v for v in imports if v.startswith("Calibration.")]
        for v in imports:
            if v not in prior and v not in deps[key] and not v.startswith("Mathlib."):
                check(v in native, f"missing native dependency {v}")
                roots.add(v)
        declared = re.findall(r"(?m)^(def|abbrev|theorem|structure) ([\w']+)", plain)
        count += sum(kind == "theorem" for kind, _ in declared)
        labels = {NS + label for _, label in declared}
        prints = up["PRINT"].findall(plain)
        check(set(prints) == labels and len(prints) == len(labels) == len(declared),
              f"{key} declaration audit")
        names[key] = labels
    order = tuple(TopologicalSorter(deps).static_order())
    reached = {ENTRY}
    for key in reversed(order):
        if key in reached:
            reached.update(deps[key])
    union = set().union(*names.values())
    check(set(order) == reached == set(sources), "local import graph")
    check(sum(map(len, names.values())) == len(union), "non-unique audit labels")
    print(f"{len(order)} modules, {count} theorems, {len(union)} declarations")
    check(not old.intersection(union), "repeated declaration")
    return (sampling, up, native, roots, base, mid, stress, order, {**prior, **sources},
            {**reports, **names}, old | union)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, help="prior successful native verify.py --out tree")
    parser.add_argument("--sampling", type=Path, help="prior successful sampling tree")
    parser.add_argument("--vacuum", type=Path, help="prior successful vacuum identification tree")
    parser.add_argument("--stress", type=Path, help="prior successful vacuum stress tree")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--library", action="append", type=Path)
    parser.add_argument("--out", type=Path, help="empty destination, created by the checker")
    parser.add_argument("--recorded", type=Path, help="audit the individual logs of this existing build")
    args = parser.parse_args()
    previous, up, native, roots, base, mid, stress, order, sources, names, union = inputs()
    if not args.cache:
        check(not (args.out or args.recorded or args.library or args.sampling or args.vacuum or args.stress), "missing --cache")
        return
    cache = args.cache.resolve(strict=True)
    previous["verify_cache"](up, native, roots, cache)
    check(not args.recorded or args.stress, "recorded audits require --stress")
    check(not args.stress or args.vacuum, "reused stress trees require --vacuum")
    check(not args.vacuum or args.sampling, "reused vacuum trees require --sampling")
    libs = up["library_paths"](args.lean, args.library)
    check(libs, "missing Lean libraries")
    for lib in libs:
        for name in ("Calibration", "VacuumStress", "VacuumTests", "H1Sampling", "D4Bridge", "XuGap", "LocalBounds", "XuGap.olean"):
            check(not (Path(lib) / name).exists(), f"project objects in {lib}")
    with tempfile.TemporaryDirectory() as tmp:
        dest = args.out.resolve() if args.out else Path(tmp)
        if args.out:
            dest.mkdir()
        build = args.recorded.resolve(strict=True) if args.recorded else dest
        sampling = args.sampling.resolve(strict=True) if args.sampling else dest
        vacuum = args.vacuum.resolve(strict=True) if args.vacuum else dest
        stress_build = args.stress.resolve(strict=True) if args.stress else dest
        trees = {**dict.fromkeys(base, sampling), **dict.fromkeys(mid, vacuum),
                 **dict.fromkeys(stress, stress_build), **dict.fromkeys(order, build)}
        existing = set().union(base if args.sampling else (), mid if args.vacuum else (),
                               stress if args.stress else (), order if args.recorded else ())
        paths = [str(build), str(stress_build), str(vacuum), str(sampling), str(cache), *libs]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths),
                   CUDA_VISIBLE_DEVICES="", LEAN_NUM_THREADS="1")
        receipts = ["module\tsource_sha256\tobject_sha256\treport_sha256\tqueries"]
        for key in base + mid + stress + order:
            rel = Path(*key.split(".")).with_suffix(".lean")
            tree = trees[key]
            obj = rel.with_suffix(".olean")
            for other in set(trees.values()) | {cache}:
                check(other == tree or not (other / obj).exists(), f"shadowed object {key}")
            if key in existing:
                check((tree / rel).read_bytes() == sources[key].read_bytes(), key)
                check((tree / rel.with_suffix(".olean")).is_file(), key)
                log = tree / (key + ".log")
                log = log if log.is_file() else tree / (rel.stem + ".log")
                result = log.read_text()
            else:
                (dest / rel.parent).mkdir(exist_ok=True)
                shutil.copyfile(sources[key], dest / rel)
                result = up["command"]([args.lean, "-j1", "--trust=0", "-o",
                                        str(rel.with_suffix(".olean")), str(rel)], dest, env)
                log = dest / (key + ".log")
                log.write_text(result + "\n")
            up["check_report"](result, names[key], key)
            receipts.append(f"{key}\t{digest(tree/rel)}\t{digest(tree/obj)}\t{digest(log)}\t{len(names[key])}")
        (dest / "objects.tsv").write_text("\n".join(receipts) + "\n")
        q = dest / "Audit.lean"
        q.write_text(f"import {ENTRY}\n" + "".join(f"#print axioms {n}\n" for n in sorted(union)))
        result = up["command"]([args.lean, "-j1", "--trust=0", q.name], dest, env)
        up["check_report"](result, union, q.name)
        (dest / "Audit.log").write_text(result + "\n")
        print(f"PASS single import and {len(union)} declarations, standard axioms only")


if __name__ == "__main__":
    main()
