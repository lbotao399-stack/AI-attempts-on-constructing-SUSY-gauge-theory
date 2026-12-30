"""Check the stress translation tests or rebuild their exact source closure. Python >= 3.9."""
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
RESEARCH = HERE.parent
ROOT = HERE.parents[2]
BRIDGE = RESEARCH / "mass_gap_h1_native_point_transfer_20261228"
ENTRY = "StressReadings.Result"
EXTERNAL = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq"}
HELPER = "b28a57f1b7c5b5129cc742301b12580613c143301178e5212132a6f553992da1"
PARENTS = "0ffa1515e2f626570fe2912e9570b58cbdcb2fd07b8dd9dce8955099269d7da0"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def file(name):
    return Path(*name.split(".")).with_suffix(".lean")


def resolver():
    dag = RESEARCH / "lattice_gap_dag_20261229"
    original = RESEARCH / "mass_gap_u01_finite_input_20261228"
    lock = json.loads((BRIDGE / "sources.json").read_bytes())
    roots = {}
    for line in (dag / "modules.txt").read_text().split():
        path = Path(line)
        folder = path.parent.name
        prefix = "" if folder.startswith("overlap_") else (
            "CommonRing." if folder == "CommonRing" else "XuGap.")
        roots[prefix + path.stem] = RESEARCH / path
    roots.update(("XuGap." + p.stem, p) for p in (dag / "Shims").glob("*.lean"))

    def resolve(name):
        if name in roots:
            return roots[name]
        top, _, sub = name.partition(".")
        if top in ("GoT", "WardDag", "WardLib", "WardProof", "GapOfTheory"):
            return RESEARCH / "gap_of_theory_20261227" / file(name)
        if top == "LatticeDag":
            return dag / file(name)
        if top in ("LatticeGap", "Map"):
            return RESEARCH / "lattice_gap_statement_20261229" / file(name)
        if top == "XuGap" and (original / (sub + ".lean")).is_file():
            return original / (sub + ".lean")
        return ROOT / lock[name]["path"]

    return resolve


def check_sources(parent_root=None):
    check(digest(BRIDGE / "verify.py") == HELPER, "audit helper version")
    helper = runpy.run_path(str(BRIDGE / "verify.py"))
    resolve = (lambda name: parent_root / file(name)) if parent_root else resolver()
    local = {"StressReadings." + p.stem: p for p in sorted((HERE / "StressReadings").glob("*.lean"))}
    check((HERE / "SHA256SUMS").read_text().splitlines() ==
          [f"{digest(p)}  StressReadings/{p.name}" for p in local.values()], "local source lock")
    sources, deps, reports = {}, {}, {}
    pending = [ENTRY]
    theorems = 0
    while pending:
        key = pending.pop()
        if key in sources:
            continue
        check(re.fullmatch(r"[\w']+(?:\.[\w']+)*", key), key)
        path = local[key] if key in local else resolve(key)
        sources[key] = path
        plain = re.sub(r"/-.*?-/|--[^\n]*", " ", path.read_text(), flags=re.S)
        imports = re.findall(r"(?m)^import\s+([\w.']+)", plain)
        deps[key] = [m for m in imports if m.partition(".")[0] not in EXTERNAL]
        pending.extend(deps[key])
        if key not in local:
            continue
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b", plain),
              f"unexpected token in {key}")
        decl = re.findall(r"(?m)^(def|abbrev|structure|instance|theorem) ([\w']+)", plain)
        theorems += sum(t == "theorem" for t, _ in decl)
        names = helper["PRINT"].findall(plain)
        reports[key] = set(names)
        check(len(names) == len(decl) == len(set(names)) and
              reports[key] == {"StressReadings." + d for _, d in decl}, f"query coverage in {key}")
    order = tuple(TopologicalSorter(deps).static_order())
    check(set(local) == set(reports), "disconnected module")
    inventory = {k: digest(sources[k]) for k in sorted(order) if k not in local}
    text = "".join(f"{k}\t{h}\n" for k, h in inventory.items())
    check(hashlib.sha256(text.encode()).hexdigest() == PARENTS, "upstream module or source drift")
    fresh = set().union(*reports.values())
    check(len(fresh) == sum(map(len, reports.values())), "duplicate declarations")
    print(f"Parent closure {len(inventory)} pinned modules")
    print(f"StressReadings {len(local)} modules, {theorems} theorems, {len(fresh)} direct queries")
    return helper, order, sources, reports, fresh


def build(args, out, helper, order, sources, reports, fresh):
    libs = helper["library_paths"](args.lean, args.library)
    check(libs, "no Mathlib roots")
    for lib in libs:
        for top in {k.partition(".")[0] for k in order}:
            check(not (Path(lib) / top).exists() and not (Path(lib) / (top + ".olean")).exists(),
                  f"project module in library {lib} under {top}")
    root = args.recorded.resolve(strict=True) if args.recorded else out
    parents = args.parents.resolve(strict=True) if args.parents else None
    roots = [root]
    if parents:
        roots.append(parents)
        check(not (parents / "StressReadings").exists(), "shadowed local modules")
        for k in set(order) - reports.keys():
            top = k.partition(".")[0]
            check(not (root / top).exists() and not (root / (top + ".olean")).exists(),
                  f"upstream objects in the local root {top}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([*map(str, roots), *libs]),
               CUDA_VISIBLE_DEVICES="", LEAN_NUM_THREADS="1")
    pins, receipt = [], []
    for k in order:
        base = parents if parents and k not in reports else root
        src = base / file(k)
        obj = src.with_suffix(".olean")
        log = src.with_suffix(".log")
        if args.recorded:
            if k in reports and not log.is_file():
                log = root / (src.stem + ".log")
        else:
            src.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(sources[k], src)
            result = helper["command"]([args.lean, "-j1", "--trust=0", "-o",
                                        str(obj.relative_to(root)), str(file(k))], root, env)
            log.write_text(result + "\n")
        check(src.read_bytes() == sources[k].read_bytes() and obj.is_file(), k)
        pin = f"{k}\t{digest(src)}\t{digest(obj)}"
        if k not in reports:
            pins.append(pin)
            continue
        helper["check_report"](log.read_text(), reports[k], k)
        receipt.append(f"{pin}\t{digest(log)}\t{len(reports[k])}")
    (out / "parents.tsv").write_text("\n".join(sorted(pins)) + "\n")
    if args.receipt:
        check((out / "parents.tsv").read_bytes() == args.receipt.read_bytes(),
              "parent source or object receipt mismatch")
        print("All parent sources and objects matched the supplied receipt.")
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
