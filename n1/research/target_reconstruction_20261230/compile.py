"""Compile modules of this package and everything they import, in the order of the imports.

LEAN=<lean 4.32.0> LEAN_PATH=<Mathlib and its packages, and a directory with Paper/*.olean> python3 compile.py OUT [MODULE...]

Sources are `TargetReconstruction/` here, the ported library in `donors/`, and, beside this directory (read there, not copied), the lattice translations of Renko6626
in `overlap_actual_source_20261231/translation` and the lattice reflections and axis swaps in `native_referee_source_packet{108,109,110,112}_20261230`.
For `ProductInputs` also `target_{uniform_order,product_readings,product_periods}_20261231` (Guo Shaoyang, #2321 and #2358). Objects go to OUT, one log per module to OUT/log.
Without MODULE it compiles `TargetReconstruction.Reconstruction`. J is the number of processes (default 4).
A module whose object is newer than its source and its imports is not compiled again.
"""
import concurrent.futures as cf, os, pathlib, re, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
ROOTS = (HERE, HERE / "donors", HERE.parent / "overlap_actual_source_20261231" / "translation",
         *(HERE.parent / f"native_referee_source_packet{n}_20261230" for n in (108, 109, 110, 112)),
         *(HERE.parent / f"target_{n}_20261231" for n in ("uniform_order", "product_readings", "product_periods")))
OUT = pathlib.Path(sys.argv[1]).resolve()
LEAN = os.environ["LEAN"]
ENV = {**os.environ, "LEAN_PATH": f"{OUT}:{os.environ['LEAN_PATH']}"}


def source(m):
    f = m.replace(".", "/") + ".lean"
    return next((r / f for r in ROOTS if (r / f).exists()), None)


deps = {}


def visit(m):
    if m in deps or source(m) is None:
        return
    found = re.findall(r"^import\s+(\S+)", source(m).read_text(), re.M)
    for i in found:
        visit(i)
    deps[m] = [i for i in found if i in deps]


def build(m):
    obj = OUT / (m.replace(".", "/") + ".olean")
    needs = [source(m)] + [OUT / (d.replace(".", "/") + ".olean") for d in deps[m]]
    if obj.exists() and all(n.stat().st_mtime <= obj.stat().st_mtime for n in needs):
        return "same"
    obj.parent.mkdir(parents=True, exist_ok=True)
    root = next(r for r in ROOTS if (r / (m.replace(".", "/") + ".lean")).exists())
    r = subprocess.run([LEAN, "--trust=0", "-R", str(root), "-o", str(obj), str(source(m))], env=ENV, capture_output=True, text=True)
    (OUT / "log").mkdir(exist_ok=True)
    (OUT / "log" / m).write_text(r.stdout + r.stderr)
    if r.returncode:
        obj.unlink(missing_ok=True)
        return "FAIL"
    return "ok"


for m in sys.argv[2:] or ["TargetReconstruction.Reconstruction"]:
    visit(m)
todo, state, running = list(deps), {}, {}
with cf.ThreadPoolExecutor(int(os.environ.get("J", "4"))) as pool:
    while todo or running:
        for m in list(todo):
            s = [state.get(d) for d in deps[m]]
            if "FAIL" in s or "skipped" in s:
                state[m] = "skipped"
                todo.remove(m)
            elif None not in s:
                running[pool.submit(build, m)] = m
                todo.remove(m)
        if running:
            for f in cf.wait(running, return_when=cf.FIRST_COMPLETED)[0]:
                m = running.pop(f)
                state[m] = f.result()
                if state[m] == "FAIL":
                    print("FAIL", m, flush=True)
count = {s: list(state.values()).count(s) for s in sorted(set(state.values()))}
print(len(state), "modules:", count)
sys.exit(any(s in count for s in ("FAIL", "skipped")))
