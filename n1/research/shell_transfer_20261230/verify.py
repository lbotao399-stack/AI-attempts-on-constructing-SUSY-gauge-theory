"""Compile this package from source and check its axioms.  Python >= 3.9, Lean 4.19.0.

    python3 n1/research/shell_transfer_20261230/verify.py [--objects DIR] [--jobs 8] [--lean LEAN] [--library DIR ...]

Without `--objects` only `Smear.lean`, `Finite.lean` and the files of `schwartz_kernel_20261230` below them are compiled; that
part needs Mathlib only. With `--objects` also the words and the leaves, and the three
theorems are checked against the statements of the leaves and the node. DIR holds the compiled modules of
`n1/research/gap_of_theory_20261227/verify.py --out DIR`; those objects are taken as given, and all other modules below ours
(LatticeGap, LatticeDag, ...) are compiled again with `--trust=0`.
"""
import argparse, concurrent.futures as futures, importlib.util, os, re, shutil, sys, tempfile
from graphlib import TopologicalSorter
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
DAG, GAP = HERE.parent / "lattice_gap_dag_20261229", HERE.parent / "lattice_gap_statement_20261229"
KERNEL, TORUS = HERE.parent / "schwartz_kernel_20261230", HERE.parent / "torus_ward_sum_20261230"
LIBRARY = "Loc.conv_bound Loc.conv_limit pair_limit small_of_separating".split()
LEAVES = "small_of_van Shells.rot_van Shells.ch_van Shells.closed_van Probe.flux_fade Probe.total_limit shellLimit localWard auxiliaryTransfer".split()
MATHLIB = ("Smear", "Finite")
TYPES = {"LatticeDag.Xi.ShellLimit": "Shell.shellLimit", "LatticeDag.Xi.LocalWard": "Shell.localWard",
         "LatticeGap.Xi.AuxiliaryTransfer": "Shell.auxiliaryTransfer"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sources(gap):
    """Module name -> file, as in the two verify.py of the packages below."""
    files = {"XuGap." + p.stem: p for p in gap.U01.glob("*.lean")}
    for x in (GAP / "Map/modules.txt").read_text().split():
        files[("CommonRing." if "/CommonRing/" in x else "XuGap.") + Path(x).stem] = HERE.parent / x
    plain = ("overlap_stress_translation_20261230", "overlap_current_conservation_20261230", "overlap_spinor_trace_recovery_20261230",
             "overlap_translation_core_20261230", "overlap_odd_locality_20261230", "overlap_vacuum_recovery_20261230")
    for x in (DAG / "modules.txt").read_text().split():
        top = Path(x).parent.name
        files[("" if top in plain else "CommonRing." if top == "CommonRing" else "XuGap.") + Path(x).stem] = HERE.parent / x
    files.update(("XuGap." + p.stem, p) for p in (DAG / "Shims").glob("*.lean"))
    for root in (GAP, DAG, KERNEL, TORUS, HERE):
        for p in root.rglob("*.lean"):
            files.setdefault(".".join(p.relative_to(root).with_suffix("").parts), p)
    return files


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--objects", type=Path)
    a.add_argument("--jobs", type=int, default=4)
    a.add_argument("--lean", default="lean")
    a.add_argument("--library", action="append", type=Path, default=[])
    a = a.parse_args()
    gap = load("statement", GAP / "verify.py")
    got, given = gap.got, a.objects and a.objects.resolve()
    lean, libs, files = got.compiler(a.lean), got.libraries(a.library), sources(gap)
    ours = ["Shell." + p.stem for p in sorted((HERE / "Shell").glob("*.lean")) if given or p.stem in MATHLIB]
    theorems = LIBRARY + (LEAVES if given else [])
    deps, todo = {}, list(ours)
    while todo:
        m = todo.pop()
        if m not in deps:
            imports = re.findall(r"^import (\S+)", files[m].read_text(), re.M)
            deps[m] = [x for x in imports if x in files]
            for x in imports:
                got.ensure(x in files or x.split(".")[0] == "Mathlib" or given and (given / Path(*x.split("."))).with_suffix(".olean").exists(),
                           f"{m}: no source or object for {x}")
            todo += deps[m]
    for m in ours:
        text = re.sub(r"/-.*?-/|--[^\n]*", " ", files[m].read_text(), flags=re.S)
        got.ensure(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|set_option)\b", text), f"forbidden word in {m}")
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for top in given.iterdir() if given else ():
            if top.is_dir() and top.name in ("XuGap", "CommonRing"):
                (stage / top.name).mkdir()
                for x in top.iterdir():
                    if f"{top.name}.{x.stem}" not in deps:
                        (stage / top.name / x.name).symlink_to(x)
            elif (top.is_dir() or top.suffix == ".olean") and top.name not in ("LatticeGap", "LatticeDag", "SchwartzKernel", "TorusSum", "Shell"):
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
        (stage / "Axioms.lean").write_text("".join(f"import {m}\n" for m in ours) +
            "".join(f"example : {t} := {p}\n" for t, p in TYPES.items() if given) + "".join(f"#print axioms Shell.{t}\n" for t in theorems))
        code, out = got.run([lean, "-j1", "--trust=0", "Axioms.lean"], stage, env)
        got.ensure(code == 0, out)
        lists = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
        got.ensure(len(lists) + out.count("does not depend on any axioms") == len(theorems), out)
        used = {x.strip() for y in lists for x in y.split(",")}
        got.ensure(used <= AXIOMS, f"axioms {used - AXIOMS}")
    print(f"PASS {len(deps)} modules compiled, {len(ours)} of them here; {len(theorems)} theorems use only {', '.join(sorted(used))}.")


if __name__ == "__main__":
    main()
