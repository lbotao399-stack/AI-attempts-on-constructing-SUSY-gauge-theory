"""Compile `gapRoot`, its version with the flux and everything below it in Lean 4.32 from source; check the types and the axioms.  Python >= 3.9.

    python3 n1/research/gap_from_target_432_20261230/verify.py --paper DIR [--paper DIR ...] --library DIR [--library DIR ...] [--lean LEAN] [--jobs 24] [--out NEWDIR]

Sources: this directory, `../gap_theorem_432_20261230`, `../target_reconstruction_20261230` and its `donors/`. A module in `merged/` replaces the copies in
the other two packages. `OneSequence` needs one more file, `../overlap_step16_lean_20261230/interface/DiagonalSequence.lean` of Renko6626. If one of these copies is no longer the file that was merged (`merged/SOURCES.tsv`), the check fails.
The directories of `--paper` hold the objects of #1639 (`Paper/*.olean` and its library `YM`); the library directories hold the compiled Mathlib and its dependencies.
Everything else is compiled here with `--trust=0`. Lean 4.32 reports for an imported theorem the axioms that were stored when it was compiled; so
the lists below are right only because nothing is taken from an older build.
"""
import argparse, hashlib, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
GAP, TARGET = HERE.parent / "gap_theorem_432_20261230", HERE.parent / "target_reconstruction_20261230"
OTHER = {"Step16Prep.DiagonalSequence": HERE.parent / "overlap_step16_lean_20261230/interface/DiagonalSequence.lean"}
LIBRARIES = {"Mathlib", "Paper"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|debug\.skipKernelTC)\b")
CHECK = """import GapOfTheory
import GapFromTarget.Flux
open GapFromTarget
example : ∀ T : GoT.Theory, GoT.Core T → GoT.MassGap T := GoT.gapOfCore
example : ∀ T : GoT.Theory, GoT.SYM T → GoT.MassGap T := GoT.gapOfTheory
example : ∀ T : GoT.Theory, Target T → Steps T → Extra T → ∃ rb, GoT.Core (LatticeDag.Action.withNumbers T T.a T.r rb) := fun _ => joins
example : ∀ T : GoT.Theory, Target T → Steps T → Extra T → GoT.MassGap T := fun _ => gap
example : TargetReconstruction.Inputs → Paper.SuperYangMills := TargetReconstruction.superYangMills_of_inputs
example : Nonempty GapInputs → SuperYangMillsWithGap := gapRoot
example : GapInputs → SuperYangMillsWithGap := superYangMillsWithGap_of_inputs
example : SuperYangMillsWithGap → Paper.SuperYangMills := SuperYangMillsWithGap.target
example : TargetReconstruction.FluxInputs → Paper.SuperYangMills := TargetReconstruction.superYangMills_of_fluxInputs
example : ∀ X : GapFluxInputs, X.Charge := gapFromFlux
example : GapFluxInputs → SuperYangMillsWithGap := superYangMillsWithGap_of_fluxInputs
"""
THEOREMS = ["GoT.gapOfCore", "GoT.gapOfTheory", "GapFromTarget.joins", "GapFromTarget.gap", "TargetReconstruction.superYangMills_of_inputs", "GapFromTarget.gapRoot",
            "TargetReconstruction.superYangMills_of_fluxInputs", "GapFromTarget.superYangMillsWithGap_of_fluxInputs"]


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
    """All modules: one file for each name; two copies must be equal, and the copies of the
    merged ones must be the files that were merged."""
    merged, files = modules(HERE / "merged"), dict(OTHER)
    rows = [r.split("\t") for r in (HERE / "merged/SOURCES.tsv").read_text().splitlines()[1:]]
    if {r[0] for r in rows} != set(merged):
        fail("merged/SOURCES.tsv does not list the files of merged/")
    for _, path, digest in ((r[0], *x) for r in rows for x in (r[1:3], r[3:5])):
        if path != "-" and hashlib.sha256((HERE.parent / path).read_bytes()).hexdigest() != digest:
            fail(f"{path} has changed since it was merged")
    for root in (HERE, GAP, TARGET, TARGET / "donors"):
        for m, p in modules(root).items():
            if m in files and m not in merged:
                if files[m].read_bytes() != p.read_bytes():
                    fail(f"two sources for {m}: {files[m]} and {p}")
                continue  # the same file in two packages: the first copy counts
            files[m] = p
    return {**files, **merged}


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--library", action="append", type=Path, required=True)
    a.add_argument("--paper", action="append", type=Path, required=True)
    a.add_argument("--lean", default="lean")
    a.add_argument("--jobs", type=int, default=24)
    a.add_argument("--out", type=Path)
    a = a.parse_args()
    version = subprocess.run([a.lean, "--version"], capture_output=True, text=True).stdout
    if "version 4.32.0" not in version:
        fail(f"Lean 4.32.0 is needed, not {version!r}")
    files, deps = sources(), {}
    todo = [m for r in (HERE, GAP) for m in modules(r)] + ["TargetReconstruction.Root", "TargetReconstruction.ChargeExtension"]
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
    with tempfile.TemporaryDirectory() as tmp:
        out = a.out.resolve() if a.out else Path(tmp)
        if a.out:
            out.mkdir(parents=True)  # must be new: no old object can be used
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        env.update(LEAN_PATH=os.pathsep.join(map(str, [out, *(x.resolve() for x in [*a.paper, *a.library])])), LEAN_NUM_THREADS="1")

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
        print(f"PASS {done} modules compiled with Lean 4.32.0 from source; types as stated; axioms {', '.join(sorted(set().union(*used.values())))}.")


main()
