"""Audit the original sea-mass comparison proofs or build them in an isolated Lean root. Python >= 3.9."""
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
BASE = HERE.parent / "overlap_d01_fixed_zero_20261231"
PARENT = "52f1ea65996d494a9a0ec02ac0c89d5229ab8ecfbd731bc20dc9ff77d8131989"
LOCK = "466c3c4be8b81783a6cc10fb60d1c447455f72dc63644c8923e835b3da1775fd"
ENTRY = "SeaRatio.Result"
NS = "XuGap.SeaRatio."
INPUTS = """86246310eecbdbbdcf015d754ac75df31749d53a17eaa7c27454192a0a2eed09  mass_gap_u02_finite_measure_20261228/FirstWord.lean
89d4952dd7089c30a6c5e4ba91b2883598ef3205a9ce7da121cf979f9dfd6e77  mass_gap_u02_finite_measure_20261228/KernelRows.lean
aea14737933c1580f4f779f88f4f7b55cbf36e6a93b378432430c32570549a0d  mass_gap_u02_finite_measure_20261228/LastRows.lean
84e5a56b9a5f299a71051d64ea1c2f6f6e54e071058051087b2f2a27024ba3d0  mass_gap_u02_finite_measure_20261228/PairRecurrence.lean
ae9158f2261ac8c51991ec43a348965031ffa2094a0a769c53b6f001aad42488  mass_gap_u02_finite_measure_20261228/FrameDeterminant.lean
f58b7002f46360867aff9df378dda7d67c498daf60bf2ae557987ffb25e9cd5c  mass_gap_u02_finite_measure_20261228/ChangedRows.lean
127a046d8339815fb3261931f711e556a709d01f6aa6c275ac7a004f55da0f6c  mass_gap_u02_finite_measure_20261228/WordCongruence.lean
bf8c19a1619411d20cf5ee2f9cf80146d928c416440e1705b1063456033457c4  mass_gap_u02_finite_measure_20261228/PhysicalCongruence.lean
8c0c7457c0df76ef26f2d2261a94f31b761b0128ed74734a2c71ec38c3b4e4e2  mass_gap_u04_actual_ward_gram_20261230/WardGramForm.lean
9d2f28e486b2c052f3ba324e29e8b556457ae16bae4c71ef74e3fddc096871bc  mass_gap_u04_actual_ward_gram_20261230/WardGramChange.lean
94983c0cc6f744a0a8355387902656fb56ab0f6d1e84ebe7a3acb7980f892657  mass_gap_u04_actual_ward_gram_20261230/WardGramShear.lean
6eee066121009b292109cb1b46ff022f2726d06043195f45903aba6536a5c545  mass_gap_u04_actual_ward_gram_20261230/WardGramLast.lean
9bda277a74cf2d18aaa5b93ff25faa67eb7438d9580f630fb34f1b6647fbac3c  mass_gap_u04_actual_ward_gram_20261230/WardGramPivot.lean
f98009fcf3b4daece63c89e9bf5470812120aa4d5446f05340bb608249347fd9  mass_gap_u04_actual_ward_gram_20261230/WardGramDrop.lean
62d52b13a91f99615d96d4d793ea8fa9443123ddc73ad2b3a64916ab32a2b53c  mass_gap_u04_actual_ward_gram_20261230/WardGramIdentity.lean
60cc42f8d62a6c4c3e74db85b128bf21ae686ea368409b80098c3503e9612905  mass_gap_u04_actual_ward_gram_20261230/WardGramPfaffian.lean"""
EXTRA = {"XuGap." + Path(n).stem: (HERE.parent / n, d)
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
        check(key not in sources and digest(p) == d, f"Pfaffian source mismatch {p.name}")
        sources[key] = p
    files = sorted((HERE / "SeaRatio").glob("*.lean"))
    check((HERE / "SHA256SUMS").read_text().splitlines() ==
          [f"{digest(p)}  SeaRatio/{p.name}" for p in files], "local source lock mismatch")
    local = {"SeaRatio." + p.stem: p for p in files}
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
    print(f"Additional U02/U04 sources {len(EXTRA)} modules, {sum(len(labels[k]) for k in EXTRA)} queries")
    print(f"SeaRatio {len(local)} modules, {theorems} theorems, {len(fresh)} declarations")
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
                     "SeaZero", "SeaZero.olean", "SeaRatio", "SeaRatio.olean"):
            check(not (Path(lib) / name).exists(), f"unexpected project modules in {lib}")
    root = args.recorded.resolve(strict=True) if args.recorded else dest
    caches = [p.resolve(strict=True) for p in args.cache or []]
    if args.build and caches:
        (root / "SeaRatio").mkdir()
    paths = [root, *caches]
    owners = {}
    for namespace in {k.partition(".")[0] for k in order}:
        if args.build and not caches:
            owners[namespace] = root
            continue
        found = [p for p in paths if (p / namespace).is_dir()]
        check(len(found) == 1 and all(not (p / f"{namespace}.olean").exists() for p in paths),
              f"missing or shadowed namespace {namespace}")
        check((found[0] == root) == (namespace == "SeaRatio" or not caches),
              f"misplaced namespace {namespace}")
        owners[namespace] = found[0]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([*map(str, paths), *libs]),
               CUDA_VISIBLE_DEVICES="", LEAN_NUM_THREADS="1")
    receipt = ["module\tsource_sha256\tobject_sha256\treport_sha256\tqueries"]
    local = [key for key in order if key.startswith("SeaRatio.")]
    extra = [key for key in order if key in EXTRA]
    parent = [key for key in order if key not in EXTRA and not key.startswith("SeaRatio.")]
    # Check the entire prior 447-module receipt before touching the sixteen extra sources.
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
