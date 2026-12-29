"""Compile OddCurlFromCircles and everything it imports from this repository at trust zero.

Set LEAN_PATH to the pinned Mathlib and its packages (see mass_gap_formal_20261227).
  python3 -I -B replay.py --sources-only        compare the import closure with CLOSURE.sha256
  python3 -I -B replay.py OUT --jobs 16         compile in the fresh directory OUT
  python3 -I -B replay.py OUT --resume          keep objects in OUT whose recorded source hash matches
"""
import argparse, concurrent.futures as cf, hashlib, json, os, re, shutil, subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TARGET = "XuGap.OddCurlFromCircles"
NAMED = HERE.parent / "mass_gap_h1_native_point_transfer_20261228" / "sources.json"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|run_tac)\b")
REPORT = re.compile(r"'([^\s']+(?:'[^\s']*)*)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def closure():
    """Module name to tracked source, using the names fixed in sources.json first."""
    named = json.loads(NAMED.read_bytes())
    listed = subprocess.check_output(["git", "-C", str(ROOT), "ls-files", "*.lean"], text=True).split("\n")
    by = {}
    for f in filter(None, listed):
        by.setdefault(Path(f).stem, []).append(f)
    found, imports, todo = {}, {}, [TARGET]
    while todo:
        m = todo.pop()
        if m in found or m.split(".")[0] in ("Mathlib", "Lean", "Init", "Std", "Batteries"):
            continue
        if m == TARGET:
            path = HERE / "OddCurlFromCircles.lean"
        elif m in named:
            path = ROOT / named[m]["path"]
            if digest(path) != named[m]["sha256"]:
                raise ValueError(f"{m} differs from sources.json")
        else:
            options = by.get(m.split(".")[-1], [])
            if len({digest(ROOT / f) for f in options}) != 1:
                raise ValueError(f"{m}: {len(options)} different candidates")
            path = ROOT / min(options, key=len)
        found[m] = path
        imports[m] = re.findall(r"(?m)^import\s+([\w.]+)", path.read_text())
        todo.extend(imports[m])
    return found, {m: {i for i in v if i in found} for m, v in imports.items()}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", nargs="?", type=Path)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--sources-only", action="store_true")
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--write-manifest", action="store_true")
    a = ap.parse_args()
    found, deps = closure()
    hashes = {m: digest(p) for m, p in found.items()}
    text = "".join(f"{hashes[m]}  {m}  {found[m].relative_to(ROOT)}\n" for m in sorted(found))
    manifest = HERE / "CLOSURE.sha256"
    if a.write_manifest:
        manifest.write_text(text)
    if manifest.read_text() != text:
        raise ValueError("import closure differs from CLOSURE.sha256")
    print(f"PASS {len(found)} modules in the import closure", flush=True)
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
        base = a.out / m.replace(".", "/")
        log, record = base.with_suffix(".log"), base.with_suffix(".sha256")
        if not (record.is_file() and record.read_text() == hashes[m]):
            base.parent.mkdir(parents=True, exist_ok=True)
            local = m.replace(".", "/")
            shutil.copyfile(found[m], str(base) + ".lean")
            r = subprocess.run(["lean", "-t0", "-o", local + ".olean", local + ".lean"],
                               env=env, cwd=a.out, capture_output=True, text=True)
            log.write_text(r.stdout + r.stderr)
            if r.returncode:
                raise RuntimeError(f"{m}\n{r.stdout}{r.stderr}")
            record.write_text(hashes[m])
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", found[m].read_text(), flags=re.S)
        if FORBIDDEN.search(plain):
            raise ValueError(f"forbidden token in {m}")
        reports = REPORT.findall(log.read_text())
        for name, used in reports:
            if not set(filter(None, re.split(r"[,\s]+", used))) <= AXIOMS:
                raise ValueError(f"{name}: {used}")
        return m, len(reports)

    waiting = {m: len(d) for m, d in deps.items()}
    users = {m: [u for u in deps if m in deps[u]] for m in deps}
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
                    print(done, "of", len(found), flush=True)
    if done != len(found):
        raise ValueError("cyclic imports")
    print((a.out / (TARGET.replace(".", "/") + ".log")).read_text().strip())
    print(f"PASS {done} modules, {total} axiom reports, trust zero")


if __name__ == "__main__":
    main()
