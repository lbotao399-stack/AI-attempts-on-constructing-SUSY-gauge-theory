"""Audit massless fixed-regulator neighbour response proofs or build them in an isolated Lean root. Python >= 3.9."""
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
BASE = HERE.parent / "overlap_d01_spectral_response_20261231"
PARENT = "f1e857d083e8f24a3d5763468bcc1a030b44a6a457ccf3d3e7261b598dff7341"
LOCK = "c92539b0b448e710fd0e084b54e264899979d1e20f4f66fdebff50bf46df416d"
ENTRY = "SeaZero.Result"
NS = "XuGap.SeaZero."
POSITIVITY = HERE.parent / "mass_gap_u02_original_denominator_20261228"
INPUTS = """73ec4266a6f7c174eb0f7cbccd2f7c96374edd80ce4805adda93e3ce3c4c6e94  ActualU2APShiftPower.lean
0e36fd4830123fe4485e3190259ab4b272c1ed7fd16cd8a9481c14b6197ff3a0  ActualU2FlatKinetic.lean
474bda368ce1b761bec643804dcb6f8182b4782ff7fc164b98df80bdd4f84e62  ActualU2FlatInvertibility.lean
825b0714bf978c9ec36276e95ca5af803707542385afe5535f91b777ae39de30  ActualU2DenominatorBridge.lean
1049c593b8e3451f9d5479e651adcddf305d6a11e6419c73ae87dedf542f8627  ActualU2EndpointBridge.lean
886b2fcce6bc0fca579d32773b6bf5359cc2928068976db67d55999e316b8758  ActualU2OriginalDenominator.lean"""
EXTRA = {"XuGap." + Path(n).stem: (POSITIVITY / n, d)
         for d, n in (line.split() for line in INPUTS.splitlines())}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit_inputs():
    check(digest(BASE / "verify.py") == PARENT, "parent verifier version")
    check(digest(BASE / "SHA256SUMS") == LOCK, "parent source version")
    previous = runpy.run_path(str(BASE / "verify.py"))
    helper, old, sources, labels, _ = previous["audit_inputs"]()
    for key, (p, d) in EXTRA.items():
        check(key not in sources and digest(p) == d, f"denominator source mismatch {p.name}")
        sources[key] = p
    files = sorted((HERE / "SeaZero").glob("*.lean"))
    check((HERE / "SHA256SUMS").read_text().splitlines() ==
          [f"{digest(p)}  SeaZero/{p.name}" for p in files], "local source lock mismatch")
    local = {"SeaZero." + p.stem: p for p in files}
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
        if key in local or key in EXTRA:
            names = helper["PRINT"].findall(plain)
            labels[key] = helper["printed_names"](key, plain, names)
            check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                                plain), f"prohibited token in {key}")
        if key in local:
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
    print(f"Parent closure {len(old)} modules, {sum(len(labels[k]) for k in old)} queries")
    print(f"Additional U02 sources {len(EXTRA)} modules, {sum(len(labels[k]) for k in EXTRA)} queries")
    print(f"SeaZero {len(local)} modules, {theorems} theorems, {len(fresh)} declarations")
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
        for name in ("XuGap", "SeaRows", "XuGap.olean", "SeaRows.olean", "SeaRoots", "SeaRoots.olean",
                     "SeaGeometry", "SeaGeometry.olean", "SeaWidths", "SeaWidths.olean",
                     "SeaSpectator", "SeaSpectator.olean", "SeaRecords", "SeaRecords.olean",
                     "SeaFrames", "SeaFrames.olean", "SeaFloor", "SeaFloor.olean",
                     "SeaEndpoint", "SeaEndpoint.olean", "SeaHopping", "SeaHopping.olean",
                     "SeaTranslations", "SeaTranslations.olean", "SeaFilter", "SeaFilter.olean",
                     "SeaZero", "SeaZero.olean"):
            check(not (Path(lib) / name).exists(), f"unexpected project modules in {lib}")
    root = args.recorded.resolve(strict=True) if args.recorded else dest
    caches = [p.resolve(strict=True) for p in args.cache or []]
    if args.build and caches:
        (root / "SeaZero").mkdir()
    paths = [root, *caches]
    owners = {}
    for namespace in {k.partition(".")[0] for k in order}:
        if args.build and not caches:
            owners[namespace] = root
            continue
        found = [p for p in paths if (p / namespace).is_dir()]
        check(len(found) == 1 and all(not (p / f"{namespace}.olean").exists() for p in paths),
              f"missing or shadowed namespace {namespace}")
        check((found[0] == root) == (namespace == "SeaZero" or not caches),
              f"misplaced namespace {namespace}")
        owners[namespace] = found[0]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([*map(str, paths), *libs]),
               CUDA_VISIBLE_DEVICES="", LEAN_NUM_THREADS="1")
    receipt = ["module\tsource_sha256\tobject_sha256\treport_sha256\tqueries"]
    local = [key for key in order if key.startswith("SeaZero.")]
    extra = [key for key in order if key in EXTRA]
    parent = [key for key in order if key not in EXTRA and not key.startswith("SeaZero.")]
    # Check the entire prior 409-module receipt before touching the six extra sources.
    for key in parent + extra + local:
        if key == extra[0] and args.receipt:
            prior = args.receipt.read_text().splitlines()
            check(prior and prior[0] == receipt[0] and sorted(prior[1:]) == sorted(receipt[1:]),
                  "mismatched parent object receipt")
            print("All upstream modules, sources, objects and axiom logs match the supplied receipt.")
            if args.build:
                # Lean resolves each namespace in a single directory. Extend only the
                # temporary copy of the authenticated XuGap subset, leaving caches intact.
                (root / "XuGap").mkdir()
                (root / "previous").mkdir()
                for k in parent:
                    if k.startswith("XuGap."):
                        stem = Path(*k.split("."))
                        for ext in (".lean", ".olean"):
                            p = stem.with_suffix(ext)
                            shutil.copyfile(owners["XuGap"] / p, root / p)
                        p = Path("previous") / (k + ".log")
                        shutil.copyfile(owners["XuGap"] / p, root / p)
                owners["XuGap"] = root
        rel = Path(*key.split(".")).with_suffix(".lean")
        base = owners[key.partition(".")[0]]
        src = base / rel
        obj = src.with_suffix(".olean")
        if key.startswith("XuGap."):
            log = base / "previous" / (key + ".log")
        else:
            log = src.with_suffix(".log")
            if (args.recorded or base != root) and not log.is_file():
                log = base / (src.stem + ".log")
        if args.build and base == root:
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
    parser.add_argument("--cache", type=Path, action="append", help="upstream build root, repeatable")
    parser.add_argument("--receipt", type=Path, help="expected upstream objects.tsv")
    args = parser.parse_args()
    check(args.build or args.recorded or not args.cache, "cache arguments need --build or --recorded")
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
