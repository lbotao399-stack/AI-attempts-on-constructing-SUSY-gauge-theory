"""Compile the statement, the checks and the composition.  Python >= 3.9, Lean 4.19.0.

    python3 n1/research/lattice_gap_statement_20261229/verify.py --objects DIR [--jobs 8]

DIR holds the compiled modules of GoT.gapOfTheory. It is the directory of an earlier
`n1/research/gap_of_theory_20261227/verify.py --out DIR`. That run is the check of gapOfTheory; here its
objects are taken as given. The five U01 modules and all modules here are compiled from source with
`--trust=0`. The script then checks the axioms of the listed theorems.

`--map` also compiles the applications of upstream's theorems in `Map/`, with the upstream modules listed in
`Map/modules.txt`.
"""
import argparse, concurrent.futures as futures, os, re, shutil, subprocess, sys, tempfile
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "gap_of_theory_20261227"))
sys.dont_write_bytecode = True
import verify as got  # noqa: E402  compiler(), libraries()

U01 = HERE.parent / "mass_gap_u01_finite_input_20261228"
THEOREMS = """final_of_existence FinalMassless.final FinalAE.final Final.vacuum existence_of_nodes final_of_nodes valueSquared Xi.xi_of_nodes Xi.final_of_split_nodes
expect_rows Trajectory.sites_unbounded Trajectory.not_repeated trajectory_massless renormalization_nonempty labelDim_finite
Magnetic.plus_contact pointwise_of_sets sectorExpansion_of_rem
wickDefect_wedge wickDefect_values not_nonfree_of_numbers LogRunning.not_majoranaPair LogRunning.not_canonical FinalNonfree.final finalNonfree_of_nodes
bilinear null_strict mean_corr_unique corr_unique excited_of_good not_zero not_limit_zero not_ren_zero""".split()
MAP = """vacuumNonzero compactness_countable center_inputs base commutant_commutative dim_mono dim_finite dim_top
LatticeGap.U05.vacuumEnergyZero LatticeGap.U11.charges LatticeGap.U13.stressCharge LatticeGap.U13curl.curlExact
LatticeGap.U16.periodic_extraction LatticeGap.U17.auxiliaryTransfer""".split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main(doc=__doc__, more=None):
    """`more`: (files, theorem names) of a package that builds on this one."""
    a = argparse.ArgumentParser(description=doc, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--objects", type=Path, required=True)
    a.add_argument("--jobs", type=int, default=4)
    a.add_argument("--lean", default="lean")
    a.add_argument("--library", action="append", type=Path, default=[])
    a.add_argument("--map", action="store_true")
    a = a.parse_args()
    lean, libs, given = got.compiler(a.lean), got.libraries(a.library), a.objects.resolve()
    got.ensure((given / "GapOfTheory.olean").exists(), "no GapOfTheory.olean in --objects")
    files = {"XuGap." + p.stem: p for p in U01.glob("*.lean")}
    files |= {".".join(p.relative_to(HERE).with_suffix("").parts): p for p in (HERE / "LatticeGap").rglob("*.lean")}
    names = [f"LatticeGap.{t}" for t in THEOREMS]
    if a.map:
        files |= {("CommonRing." if "/CommonRing/" in x else "XuGap.") + Path(x).stem: HERE.parent / x for x in (HERE / "Map/modules.txt").read_text().split()}
        files |= {"Map." + p.stem: p for p in (HERE / "Map").glob("*.lean")}
        names += [t if t.startswith("LatticeGap.") else f"LatticeMap.{t}" for t in MAP]
    if more:
        files |= more[0]
        names += more[1]
    deps = {m: [x for x in re.findall(r"^import (\S+)", p.read_text(), re.M) if x in files] for m, p in files.items()}
    for m, p in files.items():
        got.ensure(m.startswith(("XuGap.", "CommonRing.")) or not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",
                   re.sub(r"/-.*?-/|--[^\n]*", " ", p.read_text(), flags=re.S)), f"forbidden word in {m}")
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for top in given.iterdir():  # one root for each top-level name, as Lean requires
            if top.is_dir() and top.name == "XuGap":
                (stage / "XuGap").mkdir()
                for x in top.iterdir():
                    if "XuGap." + x.stem not in files:
                        (stage / "XuGap" / x.name).symlink_to(x)
            elif (top.is_dir() or top.suffix == ".olean") and top.name != "LatticeGap":
                (stage / top.name).symlink_to(top)
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        env.update(LEAN_PATH=os.pathsep.join(map(str, [stage, *libs])), LEAN_NUM_THREADS="1")

        def build(m):
            src = Path(*m.split(".")).with_suffix(".lean")
            (stage / src).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(files[m], stage / src)
            code, out = got.run([lean, "-j1", "--trust=0", "-o", src.with_suffix(".olean"), src], stage, env)
            got.ensure(code == 0 and "declaration uses 'sorry'" not in out, f"{m}\n{out[-3000:]}")

        graph, tasks = TopologicalSorter(deps), {}
        graph.prepare()
        with futures.ThreadPoolExecutor(a.jobs) as pool:
            while graph.is_active():
                tasks |= {pool.submit(build, m): m for m in graph.get_ready()}
                for t in futures.wait(tasks, return_when=futures.FIRST_COMPLETED)[0]:
                    t.result()
                    graph.done(tasks.pop(t))
        (stage / "Axioms.lean").write_text("".join(f"import {m}\n" for m in files if not m.startswith(("XuGap.", "CommonRing."))) +
                                           "".join(f"#print axioms {t}\n" for t in names))
        code, out = got.run([lean, "-j1", "--trust=0", "Axioms.lean"], stage, env)
        got.ensure(code == 0, out)
        lists = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
        free = out.count("does not depend on any axioms")
        got.ensure(len(lists) + free == len(names), out)
        used = {x.strip() for y in lists for x in y.split(",")}
        got.ensure(used <= AXIOMS, f"axioms {used - AXIOMS}")
    print(f"PASS {len(files)} modules compiled; {len(names)} theorems use only {', '.join(sorted(used))}.")


if __name__ == "__main__":
    main()
