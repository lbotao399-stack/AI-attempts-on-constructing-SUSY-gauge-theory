"""Compile `GapFromTarget` and the modules below it; check the two types and the axioms.  Python >= 3.9, Lean 4.19.0.

    python3 n1/research/gap_from_target_20261230/verify.py --objects DIR [--jobs 8] [--lean LEAN] [--library DIR ...]

DIR holds the compiled modules of `n1/research/gap_of_theory_20261227/verify.py --out DIR`; they are taken as given. Everything else below the
three files is compiled again with `--trust=0`. File names, compiler and libraries are found by the scripts of the packages used.
"""
import argparse, concurrent.futures as futures, importlib.util, os, re, shutil, sys, tempfile
from graphlib import TopologicalSorter
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECK = """import GapFromTarget.Theorem
open GapFromTarget
example : ∀ T : GoT.Theory, Target T → Steps T → Extra T → ∃ rb, GoT.SYM (LatticeDag.Action.withNumbers T T.a T.r rb) := fun _ => joins
example : ∀ T : GoT.Theory, Target T → Steps T → Extra T → GoT.MassGap T := fun _ => gap
#print axioms joins
#print axioms gap
"""


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--objects", type=Path, required=True)
    a.add_argument("--jobs", type=int, default=4)
    a.add_argument("--lean", default="lean")
    a.add_argument("--library", action="append", type=Path, default=[])
    a = a.parse_args()
    spec = importlib.util.spec_from_file_location("open", HERE.parent / "lattice_gap_open_20261230/verify.py")
    base = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(base)
    gap = base.load("statement", base.GAP / "verify.py")
    got, given = gap.got, a.objects.resolve()
    lean, libs, files = got.compiler(a.lean), got.libraries(a.library), base.sources(gap)
    ours = {f"GapFromTarget.{p.stem}": p for p in (HERE / "GapFromTarget").glob("*.lean")}
    files.update(ours)
    for m, p in ours.items():
        text = re.sub(r"/-.*?-/|--[^\n]*", " ", p.read_text(), flags=re.S)
        got.ensure(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|set_option)\b", text), f"forbidden word in {m}")
    deps, todo = {}, list(ours)
    while todo:
        m = todo.pop()
        if m not in deps:
            imports = re.findall(r"^import (\S+)", files[m].read_text(), re.M)
            deps[m] = [x for x in imports if x in files]
            for x in imports:
                got.ensure(x in files or x.split(".")[0] == "Mathlib" or (given / Path(*x.split("."))).with_suffix(".olean").exists(),
                           f"{m}: no source or object for {x}")
            todo += deps[m]
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for d, _, names in os.walk(given, followlinks=True):  # one root for each top-level name, as Lean requires
            for x in (Path(d, n) for n in names if n.endswith(".olean")):
                r = x.relative_to(given)
                if ".".join(r.with_suffix("").parts) not in deps:
                    (stage / r).parent.mkdir(parents=True, exist_ok=True)
                    (stage / r).symlink_to(x)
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
        (stage / "Check.lean").write_text(CHECK)
        code, out = got.run([lean, "-j1", "--trust=0", "Check.lean"], stage, env)
        lists = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
        used = {x.strip() for y in lists for x in y.split(",")}
        got.ensure(code == 0 and len(lists) == 2 and used <= AXIOMS, out)
    print(f"PASS {len(deps)} modules compiled, {len(ours)} of them here; the two types are as stated; axioms {', '.join(sorted(used))}.")


if __name__ == "__main__":
    main()
