"""Compile the gap theorem in Lean 4.32 from source; check the statements, their types and the axioms.  Python >= 3.9.

    python3 n1/research/gap_theorem_432_20261230/verify.py --library DIR [--library DIR ...] [--lean LEAN] [--jobs 16] [--out NEWDIR]

LEAN is Lean 4.32.0; the library directories hold the compiled Mathlib and its dependencies (`.lake/packages/*/.lake/build/lib/lean`).
Every module of this directory is compiled with `--trust=0`; no object is taken as given except those of the libraries.
"""
import argparse, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|debug\.skipKernelTC)\b")
CHECK = """import GapOfTheory
example : ∀ T : GoT.Theory, GoT.Core T → GoT.MassGap T := GoT.gapOfCore
example : ∀ T : GoT.Theory, GoT.SYM T → GoT.Core T := fun _ h => h.core
example : ∀ T : GoT.Theory, GoT.SYM T → GoT.MassGap T := GoT.gapOfTheory
#print axioms GoT.gapOfCore
#print axioms GoT.gapOfTheory
"""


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


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--library", action="append", type=Path, required=True)
    a.add_argument("--lean", default="lean")
    a.add_argument("--jobs", type=int, default=16)
    a.add_argument("--out", type=Path)
    a = a.parse_args()
    version = subprocess.run([a.lean, "--version"], capture_output=True, text=True).stdout
    if "version 4.32.0" not in version:
        fail(f"Lean 4.32.0 is needed, not {version!r}")
    files = {".".join(p.relative_to(HERE).with_suffix("").parts): p for p in HERE.rglob("*.lean")}
    tops, deps = {m.split(".")[0] for m in files}, {}
    for m, p in files.items():
        text = strip(p.read_text())
        bad = FORBIDDEN.search(text)
        if bad:
            fail(f"{m}: forbidden word {bad[0]}")
        imports = re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", text, re.M)
        for x in imports:
            if x not in files and x.split(".")[0] in tops:
                fail(f"{m}: no source for {x}")
        deps[m] = [x for x in imports if x in files]
    with tempfile.TemporaryDirectory() as tmp:
        out = a.out.resolve() if a.out else Path(tmp)
        if a.out:
            out.mkdir(parents=True)  # must be new: no old object can be used
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        env.update(LEAN_PATH=os.pathsep.join(map(str, [out, *(x.resolve() for x in a.library)])), LEAN_NUM_THREADS="1")

        def lean(*args):
            r = subprocess.run([a.lean, "-j1", "--trust=0", *map(str, args)], cwd=out, env=env, capture_output=True, text=True)
            return r.returncode, r.stdout + r.stderr

        def build(m):
            src = out / Path(*m.split(".")).with_suffix(".lean")
            src.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(files[m], src)
            code, text = lean("--root=" + str(out), "-o", src.with_suffix(".olean"), src)
            return m, None if code == 0 and "declaration uses" not in text else text[-3000:]

        graph, running, done = TopologicalSorter(deps), set(), 0
        graph.prepare()
        with ThreadPoolExecutor(a.jobs) as pool:
            while graph.is_active():
                running |= {pool.submit(build, m) for m in graph.get_ready()}
                ready, running = wait(running, return_when=FIRST_COMPLETED)
                for f in ready:
                    m, error = f.result()
                    if error is not None:
                        for g in running:
                            g.cancel()
                        fail(f"{m}\n{error}")
                    graph.done(m)
                    done += 1
                    print(f"{done}/{len(files)} {m}", flush=True)
        (out / "Check.lean").write_text(CHECK)
        code, text = lean(out / "Check.lean")
        if code:
            fail("types\n" + text)
        lists = re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", text)
        used = {n: {x.strip() for x in s.split(",")} for n, s in lists}
        if set(used) != {"GoT.gapOfCore", "GoT.gapOfTheory"} or any(not s <= AXIOMS for s in used.values()):
            fail("axioms\n" + text)
        print(f"PASS {done} modules compiled with Lean 4.32.0; types as stated; axioms {', '.join(sorted(set().union(*used.values())))}.")


main()
