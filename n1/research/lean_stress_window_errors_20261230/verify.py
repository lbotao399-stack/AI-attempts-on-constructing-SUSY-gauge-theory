"""Audit the finite lattice menus and their error thresholds with Lean 4.19.0 and Python >= 3.9."""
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
BASE = HERE.parent / "lean_stress_local_words_20261230"
PARENT = "b7585b73934a63cec6d4aa52cb9e27487c48893ee9afe250ea44c66e66e75213"
LOCK = "ae8fd8b5c15af8f54d3224b72fe175d85defde66a5162a5d6a26792eab5c577c"
ENTRY = "StressSamples.Result"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check_sources(parent_root=None):
    check(digest(BASE / "verify.py") == PARENT and digest(BASE / "SHA256SUMS") == LOCK,
          "stress translation package drift")
    prior = runpy.run_path(str(BASE / "verify.py"))
    helper, old, sources, _, _ = previous = prior["check_sources"](parent_root)
    sources = dict(sources)
    local = sorted((HERE / "StressSamples").glob("*.lean"))
    check((HERE / "SHA256SUMS").read_text().splitlines() ==
          [f"{digest(f)}  StressSamples/{f.name}" for f in local], "local source lock")
    deps, reports = {}, {}
    theorems = 0
    for f in local:
        name = "StressSamples." + f.stem
        sources[name] = f
        plain = re.sub(r"/-.*?-/|--[^\n]*", " ", f.read_text(), flags=re.S)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b", plain),
              f"unexpected token in {name}")
        imports = re.findall(r"(?m)^import\s+([\w.']+)", plain)
        check(all(m == prior["ENTRY"] or m.startswith("StressSamples.") for m in imports), name)
        deps[name] = imports
        decl = re.findall(r"(?m)^(def|abbrev|structure|instance|theorem) ([\w']+)", plain)
        theorems += sum(t == "theorem" for t, _ in decl)
        names = helper["PRINT"].findall(plain)
        reports[name] = set(names)
        check(len(names) == len(decl) == len(set(names)) and
              reports[name] == {"StressSamples." + d for _, d in decl}, f"query list in {name}")
    order = tuple(TopologicalSorter(deps).static_order())
    reachable = {ENTRY}
    for key in reversed(order):
        if key in reachable:
            reachable.update(deps.get(key, []))
    check(set(order) == reachable == reports.keys() | {prior["ENTRY"]}, "local source closure")
    fresh = set().union(*reports.values())
    check(len(fresh) == sum(map(len, reports.values())), "duplicate declarations")
    print(f"StressSamples {len(local)} modules, {theorems} theorems, {len(fresh)} direct queries")
    return prior, previous, tuple(k for k in order if k in reports), sources, reports, fresh


def build(args, out, prior, previous, order, sources, reports, fresh):
    helper, old, _, _, _ = previous
    root = args.recorded.resolve(strict=True) if args.recorded else out
    cache = args.parents.resolve(strict=True) if args.parents else root
    if args.build:
        prior["build"](args, out, *previous)
        for name in ("Audit.lean", "Audit.log", "parents.tsv", "local.tsv"):
            (out / name).rename(out / ("prior-" + name))
    else:
        check(not (cache / "StressSamples").exists() or cache == root, "local module shadow")
    pins = []
    for key in old:
        path = cache / prior["file"](key)
        check(path.read_bytes() == sources[key].read_bytes(), key)
        pins.append(f"{key}\t{digest(path)}\t{digest(path.with_suffix('.olean'))}")
    (out / "parents.tsv").write_text("\n".join(sorted(pins)) + "\n")
    if args.receipt:
        check((out / "parents.tsv").read_bytes() == args.receipt.read_bytes(),
              "parent inventory drift")
        print(f"Verified {len(old)} parent source and object pairs.")
    libs = helper["library_paths"](args.lean, args.library)
    check(libs, "empty library path")
    for top in {k.partition(".")[0] for k in sources}:
        for p in libs:
            check(not (Path(p) / top).exists() and not (Path(p) / (top + ".olean")).exists(),
                  f"project files in library {p}")
        if cache != root and top != "StressSamples":
            check(not (root / top).exists() and not (root / (top + ".olean")).exists(), top)
    roots = [root, cache] if cache != root else [root]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([*map(str, roots), *libs]),
               CUDA_VISIBLE_DEVICES="", LEAN_NUM_THREADS="1")
    receipt = []
    for key in order:
        rel = prior["file"](key)
        src = root / rel
        obj, log = src.with_suffix(".olean"), src.with_suffix(".log")
        if args.build:
            src.parent.mkdir(exist_ok=True)
            shutil.copyfile(sources[key], src)
            result = helper["command"]([args.lean, "-j1", "--trust=0", "-o",
                                        str(obj.relative_to(root)), str(rel)], root, env)
            log.write_text(result + "\n")
        elif not log.is_file():
            log = root / (src.stem + ".log")
        check(src.read_bytes() == sources[key].read_bytes(), key)
        helper["check_report"](log.read_text(), reports[key], key)
        receipt.append(f"{key}\t{digest(src)}\t{digest(obj)}\t{digest(log)}\t{len(reports[key])}")
    (out / "local.tsv").write_text("\n".join(sorted(receipt)) + "\n")
    q = out / "Audit.lean"
    q.write_text(f"import {ENTRY}\n" + "".join(f"#print axioms {x}\n" for x in sorted(fresh)))
    output = helper["command"]([args.lean, "-j1", "--trust=0", q.name], out, env)
    (out / "Audit.log").write_text(output + "\n")
    helper["check_report"](output, fresh, q.name)
    print(f"PASS joint import, {len(fresh)} local queries, standard axioms only")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="build the whole closure from source")
    parser.add_argument("--lean", default="lean", help="Lean executable on PATH or an absolute path")
    parser.add_argument("--library", action="append", type=Path)
    parser.add_argument("--out", type=Path, help="new directory for outputs")
    parser.add_argument("--recorded", type=Path, help="audit an existing build and reimport it")
    parser.add_argument("--parents", type=Path, help="separate parent root with sources and objects")
    parser.add_argument("--receipt", type=Path, help="previously pinned parents.tsv")
    args = parser.parse_args()
    check(not (args.build and args.recorded), "choose one mode")
    check(not args.parents or (args.recorded and args.receipt), "separate parents need a receipt")
    check(not args.recorded or args.receipt, "a recorded run needs a parent receipt")
    check(not args.receipt or args.recorded, "use --receipt only with --recorded")
    inputs = check_sources(args.parents)
    if not (args.build or args.recorded):
        check(not (args.out or args.library), "choose --build or --recorded")
        return
    with tempfile.TemporaryDirectory() as temp:
        out = args.out.resolve() if args.out else Path(temp)
        if args.out:
            out.mkdir()
        build(args, out, *inputs)


if __name__ == "__main__":
    main()
