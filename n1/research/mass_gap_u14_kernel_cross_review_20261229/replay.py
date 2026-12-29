"""Compile the second proof of the smooth magnetic kernel and everything it imports from this repository at trust zero.

Set LEAN_PATH to the pinned Mathlib and its packages (see mass_gap_formal_20261227).
  python3 -I -B replay.py --sources-only     compare every source with CLOSURE.sha256
  python3 -I -B replay.py OUT --jobs 32      compile in the fresh directory OUT
  python3 -I -B replay.py OUT --resume       keep objects in OUT whose import cone is unchanged

The root XuGap.lean is staged as its first 19 lines, as in PhysicalFields/verify_fields.py.
"""
import argparse, concurrent.futures as cf, functools, hashlib, os, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OUTSIDE = ("Mathlib", "Lean", "Init", "Std", "Batteries")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|run_tac)\b")
IMPORT = re.compile(r"(?m)^import\s+([\w.]+)")
REPORT = re.compile(r"'([^\s']+(?:'[^\s']*)*)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
sys.setrecursionlimit(20000)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    """Module name to staged text, after comparing the tracked file with the manifest."""
    text = {}
    for line in (HERE / "CLOSURE.sha256").read_text().splitlines():
        want, name, path = line.split("  ")
        data = (ROOT / path).read_bytes()
        if digest(data) != want:
            raise ValueError(f"{name} differs from CLOSURE.sha256")
        t = data.decode()
        if name == "XuGap":
            t = "".join(t.splitlines(keepends=True)[:19])
        text[name] = t
    deps = {}
    for name, t in text.items():
        found = [i for i in dict.fromkeys(IMPORT.findall(t)) if i.split(".")[0] not in OUTSIDE]
        if not set(found) <= text.keys():
            raise ValueError(f"{name}: {set(found) - text.keys()}")
        deps[name] = found
    return text, deps


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", nargs="?", type=Path)
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--sources-only", action="store_true")
    ap.add_argument("--resume", action="store_true")
    a = ap.parse_args()
    text, deps = sources()

    @functools.cache
    def key(m):
        return digest((text[m] + "|".join(key(i) for i in deps[m])).encode())

    for m in text:
        key(m)
    print(f"PASS {len(text)} sources", flush=True)
    if a.sources_only:
        return
    if a.out is None:
        ap.error("OUT is required to compile")
    a.out.mkdir(parents=True, exist_ok=a.resume)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(a.out.resolve()), os.environ["LEAN_PATH"]]))
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.19.0" not in version:
        raise ValueError(version)

    def build(m):
        local = m.replace(".", "/")
        base = a.out / local
        log, record = Path(f"{base}.log"), Path(f"{base}.key")
        if not (record.is_file() and record.read_text() == key(m)):
            base.parent.mkdir(parents=True, exist_ok=True)
            Path(f"{base}.lean").write_text(text[m])
            r = subprocess.run(["lean", "-t0", "-o", local + ".olean", local + ".lean"],
                               env=env, cwd=a.out, capture_output=True, text=True)
            log.write_text(r.stdout + r.stderr)
            if r.returncode:
                raise RuntimeError(f"{m}\n{r.stdout}{r.stderr}")
            record.write_text(key(m))
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", text[m], flags=re.S)
        if FORBIDDEN.search(plain):
            raise ValueError(f"forbidden token in {m}")
        reports = REPORT.findall(log.read_text())
        for name, used in reports:
            if not set(filter(None, re.split(r"[,\s]+", used))) <= AXIOMS:
                raise ValueError(f"{name}: {used}")
        return m, len(reports)

    waiting = {m: len(d) for m, d in deps.items()}
    users = {m: [] for m in deps}
    for m, d in deps.items():
        for i in d:
            users[i].append(m)
    done = total = 0
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        running = {pool.submit(build, m) for m, n in waiting.items() if n == 0}
        while running:
            finished, running = cf.wait(running, return_when=cf.FIRST_COMPLETED)
            for f in finished:
                m, n = f.result()
                done, total = done + 1, total + n
                for u in users[m]:
                    waiting[u] -= 1
                    if waiting[u] == 0:
                        running.add(pool.submit(build, u))
                if done % 100 == 0:
                    print(done, "of", len(text), flush=True)
    if done != len(text):
        raise ValueError("cyclic imports")
    print((a.out / "StatementCheck.log").read_text().strip())
    print(f"PASS {done} modules, {total} axiom reports, trust zero")


if __name__ == "__main__":
    main()
