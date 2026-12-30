"""Compile this package from source; check the type and the axioms of each theorem.  Python >= 3.9, Lean 4.19.0.

    python3 n1/research/ward_real_time_20261230/verify.py --objects DIR [--jobs 8] [--lean LEAN] [--library DIR ...]

DIR holds the compiled modules of `n1/research/gap_of_theory_20261227/verify.py --out DIR`; those objects are taken as
given. All other modules below ours (LatticeGap, LatticeDag, SchwartzKernel, Recon, RealFlux, ...) are compiled again with `--trust=0`.
If the DAG package contains the leaf `WardAtRealTime` (since #1952), the script also compiles `example : leaf := theorem`.
"""
import argparse, concurrent.futures as futures, importlib.util, os, re, shutil, sys, tempfile
from graphlib import TopologicalSorter
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
DAG, GAP = HERE.parent / "lattice_gap_dag_20261229", HERE.parent / "lattice_gap_statement_20261229"
KERNEL, RECON, FLUX = (HERE.parent / f"{x}_20261230" for x in ("schwartz_kernel", "reconstruction_leaves", "flux_real_time"))
THEOREMS = "deriv_of_axis jmp_bound flux_jump ward_point ext_continuous charge_of element perp_words wardAtRealTime".split()
LEAF = ("LatticeDag.ChargeWitness.WardAtRealTime", "LatticeDag.Witness.Root", "wardAtRealTime")  # type, module, theorem
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PLAIN = {f"overlap_{x}_20261230" for x in ("stress_translation", "current_conservation", "spinor_trace_recovery", "translation_core",
                                           "odd_locality", "vacuum_recovery", "spectrum_condition")}  # their modules have no prefix


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sources(gap):
    """Module name -> file, as in the verify.py of the two packages below."""
    files = {"XuGap." + p.stem: p for p in gap.U01.glob("*.lean")}
    for listing in (GAP / "Map/modules.txt", DAG / "modules.txt", RECON / "modules.txt"):
        for x in listing.read_text().split():
            top = "" if Path(x).parent.name in PLAIN else "CommonRing." if "/CommonRing/" in "/" + x else "XuGap."
            files[top + Path(x).stem] = HERE.parent / x
    files.update(("XuGap." + p.stem, p) for p in (DAG / "Shims").glob("*.lean"))
    for root in (GAP, DAG, KERNEL, RECON, FLUX, HERE):
        for p in root.rglob("*.lean"):
            files.setdefault(".".join(p.relative_to(root).with_suffix("").parts), p)
    return files


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--objects", type=Path, required=True)
    a.add_argument("--jobs", type=int, default=4)
    a.add_argument("--lean", default="lean")
    a.add_argument("--library", action="append", type=Path, default=[])
    a = a.parse_args()
    gap = load("statement", GAP / "verify.py")
    got, given = gap.got, a.objects.resolve()
    lean, libs, files = got.compiler(a.lean), got.libraries(a.library), sources(gap)
    got.ensure((given / "GapOfTheory.olean").exists(), "no GapOfTheory.olean in --objects")
    ours = [".".join(p.relative_to(HERE).with_suffix("").parts) for p in sorted((HERE / "WardReal").glob("*.lean"))]
    named = LEAF[1] in files and re.search(r"def WardAtRealTime\b", files[LEAF[1]].read_text()) is not None
    roots = ours + [LEAF[1]] * named
    deps, todo = {}, list(roots)
    while todo:
        m = todo.pop()
        if m not in deps:
            imports = re.findall(r"^import (\S+)", files[m].read_text(), re.M)
            deps[m] = [x for x in imports if x in files]
            for x in imports:
                got.ensure(x in files or x.split(".")[0] == "Mathlib" or (given / Path(*x.split("."))).with_suffix(".olean").exists(),
                           f"{m}: no source or object for {x}")
            todo += deps[m]
    for m in ours:
        text = re.sub(r"/-.*?-/|--[^\n]*", " ", files[m].read_text(), flags=re.S)
        got.ensure(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|set_option)\b", text), f"forbidden word in {m}")
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for top in given.iterdir():  # one root for each top-level name, as Lean requires
            if top.is_dir() and top.name in ("XuGap", "CommonRing"):
                (stage / top.name).mkdir()
                for x in top.iterdir():
                    if f"{top.name}.{x.stem}" not in deps:
                        (stage / top.name / x.name).symlink_to(x)
            elif (top.is_dir() or top.suffix == ".olean") and top.name not in ("LatticeGap", "LatticeDag", "SchwartzKernel", "Recon", "RealFlux", "WardReal"):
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
                    print("compiled", tasks[t], flush=True)
                    graph.done(tasks.pop(t))
        (stage / "Check.lean").write_text("".join(f"import {m}\n" for m in roots) + f"example : {LEAF[0]} := WardReal.{LEAF[2]}\n" * named +
            "".join(f"#print axioms WardReal.{t}\n" for t in THEOREMS))
        code, out = got.run([lean, "-j1", "--trust=0", "Check.lean"], stage, env)
        got.ensure(code == 0, out)
        lists = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
        got.ensure(len(lists) + out.count("does not depend on any axioms") == len(THEOREMS), out)
        used = {x.strip() for y in lists for x in y.split(",")}
        got.ensure(used <= AXIOMS, f"axioms {used - AXIOMS}")
    print(f"PASS {len(deps)} modules compiled, {len(ours)} of them here; {len(THEOREMS)} theorems use only {', '.join(sorted(used))}; "
          + ("the leaf has its exact type." if named else "the DAG package has no leaf WardAtRealTime yet, so only our written-out text is checked."))


if __name__ == "__main__":
    main()
