"""Check the local stress sampling supplement against the public native source lock."""
import argparse
import hashlib
import os
from pathlib import Path
import json
import re
import runpy
import shutil
import tempfile
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
UP = HERE.parent / "mass_gap_h1_native_point_transfer_20261228"
NS = "XuGap.NativeSchwartz."
PARENT = "b28a57f1b7c5b5129cc742301b12580613c143301178e5212132a6f553992da1"
ENTRY = "H1Sampling.Gap"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def inputs():
    check(digest(UP / "verify.py") == PARENT, "unexpected upstream driver")
    up = runpy.run_path(str(UP / "verify.py"))
    check(digest(UP / "sources.json") == up["LOCK"], "unexpected native closure")
    check(digest(up["PROJECT"] / "lake-manifest.json") == up["MANIFEST"], "mathlib manifest")
    native = json.loads((UP / "sources.json").read_bytes())
    lock = (HERE / "SHA256SUMS").read_text().splitlines()
    files = sorted((HERE / "H1Sampling").glob("*.lean"))
    check(lock == [f"{digest(p)}  H1Sampling/{p.name}" for p in files], "local source lock")
    sources, names, deps, roots = {}, {}, {}, set()
    count = 0
    for file in files:
        key = "H1Sampling." + file.stem
        sources[key] = file
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", file.read_text(), flags=re.S)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                            plain), f"unexpected token in {file}")
        imports = re.findall(r"(?m)^import +([\w.]+)$", plain)
        deps[key] = [v for v in imports if v.startswith("H1Sampling.")]
        for v in imports:
            if v not in deps[key] and not v.startswith("Mathlib."):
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
    return up, native, roots, order, sources, names, union


def verify_cache(up, native, todo, cache):
    # Walk the staged import graph, including the pinned historical imports.
    done = set()
    while todo:
        key = todo.pop()
        if key in done:
            continue
        done.add(key)
        info = native[key]
        path = up["ROOT"] / info["path"]
        check(digest(path) == info["sha256"], f"wrong revision for {key}")
        staged = up["build_input"](key, path.read_bytes())
        src = cache.joinpath(*key.split(".")).with_suffix(".lean")
        check(src.read_bytes() == staged and src.with_suffix(".olean").is_file(), key)
        labels = up["printed_names"](key, path.read_text(), up["PRINT"].findall(path.read_text()))
        up["check_report"]((cache / "reports" / (key + ".log")).read_text(), labels, key)
        todo.update(i for i in re.findall(r"(?m)^import\s+([\w.]+)", staged.decode())
                    if i.partition(".")[0] not in ("Mathlib", "Lean", "Init", "Batteries"))
    print(f"Matched staged sources and recorded audits for {len(done)} dependencies", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, help="prior successful native verify.py --out tree")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--library", action="append", type=Path)
    parser.add_argument("--out", type=Path, help="empty destination, created by the checker")
    parser.add_argument("--recorded", type=Path, help="audit the individual logs of this existing build")
    args = parser.parse_args()
    up, native, roots, order, sources, names, union = inputs()
    if not args.cache:
        check(not (args.out or args.recorded or args.library), "missing --cache")
        return
    cache = args.cache.resolve(strict=True)
    verify_cache(up, native, roots, cache)
    libs = up["library_paths"](args.lean, args.library)
    check(libs, "missing Lean libraries")
    for lib in libs:
        for name in ("H1Sampling", "D4Bridge", "XuGap", "LocalBounds", "XuGap.olean"):
            check(not (Path(lib) / name).exists(), f"project objects in {lib}")
    with tempfile.TemporaryDirectory() as tmp:
        dest = args.out.resolve() if args.out else Path(tmp)
        if args.out:
            dest.mkdir()
        build = args.recorded.resolve(strict=True) if args.recorded else dest
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), str(cache), *libs]),
                   CUDA_VISIBLE_DEVICES="", LEAN_NUM_THREADS="1")
        for key in order:
            rel = Path(*key.split(".")).with_suffix(".lean")
            if args.recorded:
                check((build / rel).read_bytes() == sources[key].read_bytes(), key)
                check((build / rel.with_suffix(".olean")).is_file(), key)
                result = (build / (rel.stem + ".log")).read_text()
            else:
                (dest / rel.parent).mkdir(exist_ok=True)
                shutil.copyfile(sources[key], dest / rel)
                result = up["command"]([args.lean, "-j1", "--trust=0", "-o",
                                        str(rel.with_suffix(".olean")), str(rel)], dest, env)
                (dest / (rel.stem + ".log")).write_text(result + "\n")
            up["check_report"](result, names[key], key)
        q = dest / "Audit.lean"
        q.write_text(f"import {ENTRY}\n" + "".join(f"#print axioms {n}\n" for n in sorted(union)))
        result = up["command"]([args.lean, "-j1", "--trust=0", q.name], dest, env)
        up["check_report"](result, union, q.name)
        (dest / "Audit.log").write_text(result + "\n")
        print("PASS single import and complete declaration list, standard axioms only")


if __name__ == "__main__":
    main()
