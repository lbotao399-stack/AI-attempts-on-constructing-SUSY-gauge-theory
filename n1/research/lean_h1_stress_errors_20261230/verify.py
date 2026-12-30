"""Check noisy stress recognition against five upstream source locks."""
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
UP = HERE.parent / "lean_h1_stress_calibration_20261230"
NS = "XuGap.StressNoise."
PARENT = "0edcb5ff520ab1e8b4e61d46a4300d67b88f128d02680e18fe910d289fcb8880"
PINS = "94fd44e82b8db84528dba5751c6929e35b511f24ac35e52cc824752e351433de"
ENTRY = "StressNoise.Result"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def inputs():
    check(digest(UP / "verify.py") == PARENT, "unexpected upstream driver")
    previous = runpy.run_path(str(UP / "verify.py"))
    check(digest(UP / "SHA256SUMS") == PINS, "unexpected parent lock")
    sampling, up, native, roots, base, mid, stress, calibration, prior, reports, old = previous["inputs"]()
    lock = (HERE / "SHA256SUMS").read_text().splitlines()
    files = sorted((HERE / "StressNoise").glob("*.lean"))
    check(lock == [f"{digest(p)}  StressNoise/{p.name}" for p in files], "local source lock")
    sources, names, deps = {}, {}, {}
    count = 0
    for file in files:
        key = "StressNoise." + file.stem
        sources[key] = file
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", file.read_text(), flags=re.S)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                            plain), f"unexpected token in {file}")
        imports = re.findall(r"(?m)^import +([\w.]+)$", plain)
        deps[key] = [v for v in imports if v.startswith("StressNoise.")]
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
    return (sampling, up, native, roots, base, mid, stress, calibration, order, {**prior, **sources},
            {**reports, **names}, old | union)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, help="prior successful native verify.py --out tree")
    parser.add_argument("--sampling", type=Path, help="prior successful sampling tree")
    parser.add_argument("--vacuum", type=Path, help="prior successful vacuum identification tree")
    parser.add_argument("--stress", type=Path, help="prior successful vacuum stress tree")
    parser.add_argument("--calibration", type=Path, help="prior successful calibration tree")
    parser.add_argument("--parent-objects", type=Path, help="expected objects.tsv for the four prior supplements")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--library", action="append", type=Path)
    parser.add_argument("--out", type=Path, help="empty destination, created by the checker")
    parser.add_argument("--recorded", type=Path, help="audit the individual logs of this existing build")
    args = parser.parse_args()
    previous, up, native, roots, base, mid, stress, calibration, order, sources, names, union = inputs()
    if not args.cache:
        check(not (args.out or args.recorded or args.library or args.sampling or args.vacuum or args.stress or args.calibration or args.parent_objects), "missing --cache")
        return
    cache = args.cache.resolve(strict=True)
    previous["verify_cache"](up, native, roots, cache)
    check(not args.recorded or args.calibration, "recorded audits require --calibration")
    check(not args.calibration or args.stress, "reused calibration tree requires --stress")
    check(not args.parent_objects or args.calibration, "parent manifest requires --calibration")
    check(not args.stress or args.vacuum, "reused stress trees require --vacuum")
    check(not args.vacuum or args.sampling, "reused vacuum trees require --sampling")
    libs = up["library_paths"](args.lean, args.library)
    check(libs, "missing Lean libraries")
    for lib in libs:
        for name in ("StressNoise", "Calibration", "VacuumStress", "VacuumTests", "H1Sampling", "D4Bridge", "XuGap", "LocalBounds", "XuGap.olean"):
            check(not (Path(lib) / name).exists(), f"project objects in {lib}")
    with tempfile.TemporaryDirectory() as tmp:
        dest = args.out.resolve() if args.out else Path(tmp)
        if args.out:
            dest.mkdir()
        build = args.recorded.resolve(strict=True) if args.recorded else dest
        sampling = args.sampling.resolve(strict=True) if args.sampling else dest
        vacuum = args.vacuum.resolve(strict=True) if args.vacuum else dest
        stress_build = args.stress.resolve(strict=True) if args.stress else dest
        calib = args.calibration.resolve(strict=True) if args.calibration else dest
        trees = {**dict.fromkeys(base, sampling), **dict.fromkeys(mid, vacuum),
                 **dict.fromkeys(stress, stress_build), **dict.fromkeys(calibration, calib),
                 **dict.fromkeys(order, build)}
        existing = set().union(base if args.sampling else (), mid if args.vacuum else (),
                               stress if args.stress else (), calibration if args.calibration else (),
                               order if args.recorded else ())
        paths = [str(build), str(calib), str(stress_build), str(vacuum), str(sampling), str(cache), *libs]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths),
                   CUDA_VISIBLE_DEVICES="", LEAN_NUM_THREADS="1")
        receipts = ["module\tsource_sha256\tobject_sha256\treport_sha256\tqueries"]
        for key in base + mid + stress + calibration + order:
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
        if args.parent_objects:
            previous_rows = args.parent_objects.read_text().splitlines()
            check(previous_rows == receipts[:1 + len(sources) - len(order)], "parent object manifest")
            print(f"Matched all {len(previous_rows)-1} parent objects, reports and source digests.")
        (dest / "objects.tsv").write_text("\n".join(receipts) + "\n")
        local = set().union(*(names[key] for key in order))
        q = dest / "Audit.lean"
        q.write_text(f"import {ENTRY}\n" + "".join(f"#print axioms {n}\n" for n in sorted(local)))
        result = up["command"]([args.lean, "-j1", "--trust=0", q.name], dest, env)
        up["check_report"](result, local, q.name)
        (dest / "Audit.log").write_text(result + "\n")
        print(f"PASS single import and {len(local)} new declarations, standard axioms only")


if __name__ == "__main__":
    main()
