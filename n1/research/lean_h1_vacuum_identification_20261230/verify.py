"""Check the vacuum identification supplement against the sampling and native locks."""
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
UP = HERE.parent / "lean_h1_local_stress_sampling_20261230"
NS = "XuGap.VacuumTests."
PARENT = "aeda655592b7e14763f882f103e19f6ac8173d50d9eed4a828bfce484c36716d"
ENTRY = "VacuumTests.Gap"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def inputs():
    check(digest(UP / "verify.py") == PARENT, "unexpected upstream driver")
    previous = runpy.run_path(str(UP / "verify.py"))
    up, native, roots, base, prior, reports, old = previous["inputs"]()
    lock = (HERE / "SHA256SUMS").read_text().splitlines()
    files = sorted((HERE / "VacuumTests").glob("*.lean"))
    check(lock == [f"{digest(p)}  VacuumTests/{p.name}" for p in files], "local source lock")
    sources, names, deps = {}, {}, {}
    count = 0
    for file in files:
        key = "VacuumTests." + file.stem
        sources[key] = file
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", file.read_text(), flags=re.S)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                            plain), f"unexpected token in {file}")
        imports = re.findall(r"(?m)^import +([\w.]+)$", plain)
        deps[key] = [v for v in imports if v.startswith("VacuumTests.")]
        for v in imports:
            if v not in prior and v not in deps[key] and not v.startswith("Mathlib."):
                check(v in native, f"missing native dependency {v}")
                roots.add(v)
        declared = re.findall(r"(?m)^(def|abbrev|theorem) ([\w']+)", plain)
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
    return (previous, up, native, roots, base, order, {**prior, **sources},
            {**reports, **names}, old | union)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, help="prior successful native verify.py --out tree")
    parser.add_argument("--sampling", type=Path, help="prior successful sampling tree")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--library", action="append", type=Path)
    parser.add_argument("--out", type=Path, help="empty destination, created by the checker")
    parser.add_argument("--recorded", type=Path, help="audit the individual logs of this existing build")
    args = parser.parse_args()
    previous, up, native, roots, base, order, sources, names, union = inputs()
    if not args.cache:
        check(not (args.out or args.recorded or args.library or args.sampling), "missing --cache")
        return
    cache = args.cache.resolve(strict=True)
    previous["verify_cache"](up, native, roots, cache)
    check(not args.recorded or args.sampling, "recorded audits require --sampling")
    libs = up["library_paths"](args.lean, args.library)
    check(libs, "missing Lean libraries")
    for lib in libs:
        for name in ("VacuumTests", "H1Sampling", "D4Bridge", "XuGap", "LocalBounds", "XuGap.olean"):
            check(not (Path(lib) / name).exists(), f"project objects in {lib}")
    with tempfile.TemporaryDirectory() as tmp:
        dest = args.out.resolve() if args.out else Path(tmp)
        if args.out:
            dest.mkdir()
        build = args.recorded.resolve(strict=True) if args.recorded else dest
        sampling = args.sampling.resolve(strict=True) if args.sampling else dest
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), str(sampling), str(cache), *libs]),
                   CUDA_VISIBLE_DEVICES="", LEAN_NUM_THREADS="1")
        for key in base + order:
            rel = Path(*key.split(".")).with_suffix(".lean")
            if (key in base and args.sampling) or (key in order and args.recorded):
                tree = sampling if key in base else build
                check((tree / rel).read_bytes() == sources[key].read_bytes(), key)
                check((tree / rel.with_suffix(".olean")).is_file(), key)
                log = tree / (key + ".log")
                result = (log if log.is_file() else tree / (rel.stem + ".log")).read_text()
            else:
                (dest / rel.parent).mkdir(exist_ok=True)
                shutil.copyfile(sources[key], dest / rel)
                result = up["command"]([args.lean, "-j1", "--trust=0", "-o",
                                        str(rel.with_suffix(".olean")), str(rel)], dest, env)
                (dest / (key + ".log")).write_text(result + "\n")
            up["check_report"](result, names[key], key)
        q = dest / "Audit.lean"
        q.write_text(f"import {ENTRY}\n" + "".join(f"#print axioms {n}\n" for n in sorted(union)))
        result = up["command"]([args.lean, "-j1", "--trust=0", q.name], dest, env)
        up["check_report"](result, union, q.name)
        (dest / "Audit.log").write_text(result + "\n")
        print(f"PASS single import and {len(union)} declarations, standard axioms only")


if __name__ == "__main__":
    main()
