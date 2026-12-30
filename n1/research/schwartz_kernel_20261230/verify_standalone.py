"""Rebuild the independent Schwartz analysis package from exact pinned source.

Requires Python >= 3.9, Lean 4.19.0 and built dependencies in the pinned
mass_gap_formal_20261227 Lake project. No physical sector modules, DAG,
Leaves.lean, branch ancestry, or precompiled SchwartzKernel are used.
"""
import argparse
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
PIN = json.loads((HERE / "standalone_manifest.json").read_text(encoding="utf-8"))
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULES = {"SchwartzKernel." + n for n in
           "Amb Atom Basic Compact Integral Jets Kernel Multi Points Reproduce Wave".split()}
TARGETS = ["integral_clm", "reproduce", "atoms_dense", "multi_integral",
           "products_dense", "exists_kernel"]


def need(ok, detail):
    if not ok:
        raise SystemExit("FAIL " + str(detail))


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def sources():
    expected = {m.replace(".", "/") + ".lean" for m in MODULES}
    need(set(PIN["proof_files"]) == expected, "exact source list mismatch")
    need(PIN["axiom_targets"] == TARGETS, "exact target list mismatch")
    need(PIN["lean"] == "4.19.0", "Lean version mismatch")
    texts, deps = {}, {}
    for path, want in PIN["proof_files"].items():
        data = (HERE / path).read_bytes()
        need(blob(data) == want, "exact source blob mismatch: " + path)
        name = path.removesuffix(".lean").replace("/", ".")
        content = data.decode("utf-8")
        names = re.findall(r"^import\s+(\S+)\s*$", content, flags=re.M)
        need(names, "no import in " + name)
        need(all(n == "Mathlib" or n in MODULES for n in names),
             "external project dependency in " + name)
        # The exact source pins above are the authority. This secondary check
        # also rejects obvious proof holes and proof-bypassing primitives.
        plain = re.sub(r"/-.*?-/|--[^\n]*", " ", content, flags=re.S)
        need(not re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|set_option)\b", plain),
             "forbidden token in " + name)
        texts[name] = data
        deps[name] = [n for n in names if n in MODULES]
    need(set(texts) == MODULES, "incomplete source set")
    # Also check acyclicity before proceeding.
    list(TopologicalSorter(deps).static_order())
    return texts, deps


def run(argv, cwd, env=None):
    p = subprocess.run([str(v) for v in argv], cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return p.returncode, p.stdout


def compiler_and_libs(args):
    project = args.project.resolve()
    manifest = (project / "lake-manifest.json").read_bytes()
    need(blob(manifest) == PIN["mathlib_project_manifest_git_blob"],
         "pinned Lake project manifest mismatch")
    program = shutil.which(args.lean)
    need(program, "Lean executable not found")
    program = os.path.abspath(program)
    code, prefix = run([program, "--print-prefix"], project)
    need(code == 0, prefix)
    lean = Path(prefix.strip()) / "bin" / "lean"
    code, version = run([lean, "--version"], project)
    need(code == 0 and "version 4.19.0," in version, version)
    print(version.strip(), flush=True)
    cfg = json.loads(manifest)
    libs = []
    for p in cfg["packages"]:
        directory = project / cfg["packagesDir"] / p["name"]
        code, rev = run(["git", "rev-parse", "HEAD"], directory)
        need(code == 0 and rev.strip() == p["rev"], "dependency revision mismatch: " + p["name"])
        lib = directory / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib.resolve())
    need(any((lib / "Mathlib.olean").exists() for lib in libs), "built Mathlib not found")
    for lib in libs:
        for top in ("SchwartzKernel", "LatticeDag", "LatticeGap", "XuGap", "GoT",
                    "WardDag", "WardLib", "WardProof", "D4Bridge", "GapOfTheory"):
            need(not (lib / top).exists() and not (lib / (top + ".olean")).exists(),
                 "project objects in library: " + str(lib / top))
    return lean, libs


def replay(lean, libs, texts, deps, jobs):
    with tempfile.TemporaryDirectory(prefix="schwartz-kernel-standalone-") as td:
        stage = Path(td)
        for m, data in texts.items():
            dst = stage.joinpath(*m.split(".")).with_suffix(".lean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(data)
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        env.update(LEAN_PATH=os.pathsep.join(map(str, [stage, *libs])), LEAN_NUM_THREADS="1")

        def build(m):
            src = Path(*m.split(".")).with_suffix(".lean")
            code, out = run([lean, "-j1", "--trust=0", "-o", src.with_suffix(".olean"), src], stage, env)
            need(code == 0 and "declaration uses 'sorry'" not in out, m + "\n" + out)
            if out.strip():
                print(m + ":\n" + out.strip(), flush=True)
            return m

        graph = TopologicalSorter(deps)
        graph.prepare()
        pending = {}
        with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            while graph.is_active():
                for name in graph.get_ready():
                    pending[pool.submit(build, name)] = name
                for result in futures.wait(pending, return_when=futures.FIRST_COMPLETED)[0]:
                    name = pending.pop(result)
                    need(result.result() == name, "unexpected completion")
                    graph.done(name)
                    print("compiled " + name, flush=True)
        check = "".join("import " + m + "\n" for m in sorted(MODULES))
        check += "".join("#print axioms SchwartzKernel." + t + "\n" for t in TARGETS)
        (stage / "Axioms.lean").write_text(check, encoding="utf-8")
        code, out = run([lean, "-j1", "--trust=0", "Axioms.lean"], stage, env)
        print(out.strip(), flush=True)
        need(code == 0, "axiom verification failed")
        for t in TARGETS:
            pattern = (r"'SchwartzKernel\." + re.escape(t) +
                       r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
            match = re.findall(pattern, out)
            need(len(match) == 1, "missing or duplicate axiom report: " + t)
            used = {x.strip() for x in match[0].split(",") if x.strip()}
            need(used <= AXIOMS, "unexpected axioms for " + t + ": " + str(used - AXIOMS))
    print("PASS 11 exact independent modules, six general-analysis targets, standard axioms only.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=HERE.parent / "mass_gap_formal_20261227")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    need(args.jobs >= 1, "jobs must be positive")
    texts, deps = sources()
    print("Verified 11 exact source blobs and independent import graph.", flush=True)
    if not args.sources_only:
        lean, libs = compiler_and_libs(args)
        replay(lean, libs, texts, deps, args.jobs)


if __name__ == "__main__":
    main()
