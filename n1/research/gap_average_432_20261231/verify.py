"""Compile this package, the roots of `../target_reconstruction_20261230` named in `CHECK`, and everything below them in Lean 4.32 from source; check the types and the axioms.  Python >= 3.9.

    python3 n1/research/gap_average_432_20261231/verify.py --paper DIR [--paper DIR ...] --library DIR [--library DIR ...] [--objects DIR ...] [--lean LEAN] [--jobs 24] [--out NEWDIR]

Sources: this directory, `../gap_from_target_432_20261230` (with its `merged/`), `../gap_theorem_432_20261230`, `../target_reconstruction_20261230` and its `donors/`, `../overlap_actual_source_20261231/translation`,
and one file of `../overlap_step16_lean_20261230`. The directories of `--paper` hold the objects of #1639 (`Paper/*.olean` and its library `YM`); the library directories hold the compiled Mathlib and its dependencies.
Without `--objects` everything else is compiled here with `--trust=0`. Lean 4.32 reports for an imported theorem the axioms that were stored when it was compiled, so only this run is a complete check.
With `--objects` the modules of the other packages are taken from these directories, if all their objects are there, and only this directory is compiled; the last line says so.
"""
import argparse, hashlib, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
JOIN, GAP, TARGET = HERE.parent / "gap_from_target_432_20261230", HERE.parent / "gap_theorem_432_20261230", HERE.parent / "target_reconstruction_20261230"
OTHER = {"Step16Prep.DiagonalSequence": HERE.parent / "overlap_step16_lean_20261230/interface/DiagonalSequence.lean"}
TRANSLATION = HERE.parent / "overlap_actual_source_20261231/translation"
UPSTREAM = [HERE.parent / f"native_referee_source_packet{n}_20261230" for n in (108, 109, 110, 112)]
PRODUCTS = [HERE.parent / f"target_{x}_20261231" for x in ("uniform_order", "product_readings", "product_periods")]
LIBRARIES = {"Mathlib", "Batteries", "Paper"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|debug\.skipKernelTC)\b")
CHECK = """import GapAverage.Open
import GapAverage.Products
import GapAverage.Floor
import GapAverage.Real
import GapAverage.Family
import GapAverage.OneInputs
import TargetReconstruction.Auxiliary.Root
import TargetReconstruction.Auxiliary.Words
import TargetReconstruction.Twisted.Positive
import TargetReconstruction.Twisted.FromTwo
import TargetReconstruction.Recursion.Bound
import TargetReconstruction.Recursion.Solution
import TargetReconstruction.EnergyFloor
import TargetReconstruction.EnergyReal
import TargetReconstruction.EnergyFamily
import TargetReconstruction.OneInputs
universe u
example : GapAverage.Port.SectorExpansion := GapAverage.sectorExpansion
example : GapAverage.GapFromAverage := GapAverage.gapFromAverage
example : GapAverage.GapAverageInputs → GapFromTarget.SuperYangMillsWithGap := GapAverage.superYangMillsWithGap_of_averageInputs
example : GapAverage.FourInSectors := GapAverage.fourInSectors
example : GapAverage.GapFromAllAverage := GapAverage.gapFromAllAverage
example : GapAverage.GapFromPeriods := GapAverage.gapFromPeriods
example : GapAverage.GapFromWords := GapAverage.gapFromWords
example : GapAverage.GapFromOpen := GapAverage.gapFromOpen
example : GapAverage.GapFromProducts := GapAverage.gapFromProducts
example : GapAverage.GapFromFloor := GapAverage.gapFromFloor
example : GapAverage.GapFromReal := GapAverage.gapFromReal
example : Nonempty (TargetReconstruction.RealInputs fun a => a.Products ∧ GapAverage.Gap a) → GapFromTarget.SuperYangMillsWithGap := GapAverage.superYangMillsWithGap_of_real
example : Nonempty (TargetReconstruction.FamilyInputs fun a => a.Products ∧ GapAverage.Gap a) → GapFromTarget.SuperYangMillsWithGap := GapAverage.superYangMillsWithGap_of_family
example : GapAverage.GapFromOne := GapAverage.gapFromOne
example : Nonempty (TargetReconstruction.OneInputs fun a => a.Products ∧ a.Gap) → GapFromTarget.SuperYangMillsWithGap := GapAverage.superYangMillsWithGap_of_one
example : TargetReconstruction.AuxiliaryPositive := TargetReconstruction.Step05.auxiliaryPositive
example : Nonempty TargetReconstruction.RemainingInputs → Paper.SuperYangMills := TargetReconstruction.superYangMills_of_remaining
example : TargetReconstruction.WordsFromFields := TargetReconstruction.wordsFromFields
example : TargetReconstruction.ReflectionFromWords := TargetReconstruction.reflectionFromWords
example : TargetReconstruction.AuxiliaryTwist := TargetReconstruction.auxiliaryTwist
example : TargetReconstruction.Energy.TwistFromTwo := TargetReconstruction.Energy.twistFromTwo
example : TargetReconstruction.Recursion.ExactStep.{u} := TargetReconstruction.Recursion.exactStep
example : TargetReconstruction.Recursion.RecursionExists.{u} := TargetReconstruction.Recursion.recursionExists
example : TargetReconstruction.Recursion.SourceRecursion.{u} := TargetReconstruction.Recursion.sourceRecursion
example : TargetReconstruction.Energy.SelectionFloor := TargetReconstruction.Energy.Floor.selectionFloor
example : TargetReconstruction.RootFromFloor := TargetReconstruction.rootFromFloor
example : TargetReconstruction.Energy.SelectionReal := TargetReconstruction.Energy.selectionReal
example : TargetReconstruction.Energy.QuotientSmooth := TargetReconstruction.Energy.quotientSmooth
example : TargetReconstruction.RealAsksNoMore := TargetReconstruction.realAsksNoMore
example : TargetReconstruction.RootFromReal := TargetReconstruction.rootFromReal
example : Nonempty (TargetReconstruction.RealInputs fun a => a.Products) → Paper.SuperYangMills := TargetReconstruction.superYangMills_of_real
example : TargetReconstruction.Energy.SelectionFamily := TargetReconstruction.Energy.selectionFamily
example : TargetReconstruction.FamilyAsksNoMore := TargetReconstruction.familyAsksNoMore
example : TargetReconstruction.RootFromFamily := TargetReconstruction.rootFromFamily
example : Nonempty (TargetReconstruction.FamilyInputs fun a => a.Products) → Paper.SuperYangMills := TargetReconstruction.superYangMills_of_family
example : TargetReconstruction.RootFromOne := TargetReconstruction.rootFromOne
example : TargetReconstruction.OneAsksNoMore := TargetReconstruction.oneAsksNoMore
example : Nonempty (TargetReconstruction.OneInputs fun a => a.Products) → Paper.SuperYangMills := TargetReconstruction.superYangMills_of_one
"""
THEOREMS = ["GapAverage.sectorExpansion", "GapAverage.gapFromAverage", "GapAverage.superYangMillsWithGap_of_averageInputs", "GapAverage.fourInSectors",
            "GapAverage.gapFromAllAverage", "GapAverage.gapFromPeriods", "GapAverage.gapFromWords", "GapAverage.gapFromOpen", "GapAverage.gapFromProducts",
            "GapAverage.gapFromFloor", "GapAverage.gapFromReal", "GapAverage.superYangMillsWithGap_of_real",
            "GapAverage.superYangMillsWithGap_of_family", "GapAverage.gapFromOne", "GapAverage.superYangMillsWithGap_of_one",
            *("TargetReconstruction." + x for x in (
                "Step05.auxiliaryPositive", "superYangMills_of_remaining", "wordsFromFields", "reflectionFromWords", "auxiliaryTwist",
                "Energy.twistFromTwo", "Recursion.exactStep", "Recursion.recursionExists", "Recursion.sourceRecursion",
                "Energy.Floor.selectionFloor", "rootFromFloor", "Energy.selectionReal", "Energy.quotientSmooth", "realAsksNoMore", "rootFromReal",
                "superYangMills_of_real", "Energy.selectionFamily", "familyAsksNoMore", "rootFromFamily", "superYangMills_of_family",
                "rootFromOne", "oneAsksNoMore", "superYangMills_of_one"))]


def fail(text):
    sys.exit("FAIL " + text)


def strip(text):
    """Remove comments (nested ones too)."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif not depth and text.startswith("--", i):
            i = text.find("\n", i) if "\n" in text[i:] else len(text)
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


def modules(root):
    skip = {root / "donors", root / "merged", root / "Compare.lean"}
    return {".".join(p.relative_to(root).with_suffix("").parts): p for p in root.rglob("*.lean") if p not in skip and not skip & set(p.parents)}


def sources():
    """All modules: one file for each name; the copies of the merged ones must be the files that were merged."""
    merged, files = modules(JOIN / "merged"), dict(OTHER)
    rows = [r.split("\t") for r in (JOIN / "merged/SOURCES.tsv").read_text().splitlines()[1:]]
    if {r[0] for r in rows} != set(merged):
        fail("merged/SOURCES.tsv does not list the files of merged/")
    for _, path, digest in ((r[0], *x) for r in rows for x in (r[1:3], r[3:5])):
        if path != "-" and hashlib.sha256((HERE.parent / path).read_bytes()).hexdigest() != digest:
            fail(f"{path} has changed since it was merged")
    for root in (HERE, JOIN, GAP, TARGET, TARGET / "donors", TRANSLATION):
        for m, p in modules(root).items():
            if m in files and m not in merged and files[m].read_bytes() != p.read_bytes():
                fail(f"two sources for {m}: {files[m]} and {p}")
            files[m] = p
    for root in (*UPSTREAM, *PRODUCTS):
        for m, p in modules(root).items():
            files.setdefault(m, p)
    return {**files, **merged}


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--library", action="append", type=Path, required=True)
    a.add_argument("--paper", action="append", type=Path, required=True)
    a.add_argument("--objects", action="append", type=Path, default=[])
    a.add_argument("--lean", default="lean")
    a.add_argument("--jobs", type=int, default=24)
    a.add_argument("--out", type=Path)
    a = a.parse_args()
    version = subprocess.run([a.lean, "--version"], capture_output=True, text=True).stdout
    if "version 4.32.0" not in version:
        fail(f"Lean 4.32.0 is needed, not {version!r}")
    files, deps = sources(), {}
    own = set(modules(HERE))
    todo = sorted(own | set(re.findall(r"^import (\S+)", CHECK, re.M)))  # also roots of `TargetReconstruction` that no module here imports
    while todo:
        m = todo.pop()
        if m in deps:
            continue
        text = strip(files[m].read_text())
        bad = FORBIDDEN.search(text)
        if bad:
            fail(f"{m}: forbidden word {bad[0]}")
        imports = re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", text, re.M)
        for x in imports:
            if x not in files and x.split(".")[0] not in LIBRARIES:
                fail(f"{m}: no source for {x}")
        deps[m] = [x for x in imports if x in files]
        todo += deps[m]
    found = [m for m in deps if m not in own] if a.objects else []
    missing = [m for m in found if not any((d / Path(*m.split("."))).with_suffix(".olean").exists() for d in a.objects)]
    if missing:
        fail("no object for " + " ".join(missing[:20]))
    deps = {m: [x for x in d if x not in found] for m, d in deps.items() if m not in found}
    with tempfile.TemporaryDirectory() as tmp:
        out = a.out.resolve() if a.out else Path(tmp)
        if a.out:
            out.mkdir(parents=True)  # must be new: no old object can be used
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        env.update(LEAN_PATH=os.pathsep.join(map(str, [out, *(x.resolve() for x in [*a.objects, *a.paper, *a.library])])), LEAN_NUM_THREADS="1")

        def lean(*args):
            r = subprocess.run([a.lean, "-j1", "--trust=0", *map(str, args)], cwd=out, env=env, capture_output=True, text=True)
            return r.returncode, r.stdout + r.stderr

        def build(m):
            src = out / Path(*m.split(".")).with_suffix(".lean")
            src.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(files[m], src)
            code, text = lean("--root=" + str(out), "-o", src.with_suffix(".olean"), src)
            return m, None if code == 0 and "declaration uses" not in text else text[-3000:]

        graph, running, done, errors = TopologicalSorter(deps), set(), 0, []
        graph.prepare()
        with ThreadPoolExecutor(a.jobs) as pool:
            while graph.is_active():
                running |= {pool.submit(build, m) for m in graph.get_ready()}
                if not running:
                    break
                ready, running = wait(running, return_when=FIRST_COMPLETED)
                for f in ready:
                    m, error = f.result()
                    done += 1
                    if error is not None:  # go on with the modules that do not need this one
                        errors.append(m)
                        print(f"ERROR {m}\n{error}", flush=True)
                        continue
                    graph.done(m)
                    print(f"{done}/{len(deps)} {m}", flush=True)
        if errors:
            fail("modules: " + " ".join(errors))
        (out / "Check.lean").write_text(CHECK + "".join(f"#print axioms {t}\n" for t in THEOREMS))
        code, text = lean(out / "Check.lean")
        if code:
            fail("types\n" + text)
        used = {n: {x.strip() for x in s.split(",")} for n, s in re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", text)}
        if set(used) != set(THEOREMS) or any(not s <= AXIOMS for s in used.values()):
            fail("axioms\n" + text)
        taken = f", {len(found)} objects of the other packages taken from --objects" if found else ""
        print(f"PASS {done} modules compiled with Lean 4.32.0 from source{taken}; types as stated; axioms {', '.join(sorted(set().union(*used.values())))}.")


main()
