"""Rebuild the independent general-analysis extensions of #1849 and #1861.

The seven new exact proof files and the eleven previously archived general
Schwartz modules are the only project sources. No LatticeDag/SectorNodes
leaf, branch ancestry, or precompiled project module is supplied.
"""
import argparse
import concurrent.futures as futures
from graphlib import TopologicalSorter
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PIN = json.loads((HERE / "standalone_extensions_manifest.json").read_text())
NEW = {"SchwartzKernel." + n for n in
       "Avoid Flat Local Pieces Proportional Translate".split()} | {"PointForm.Decay"}
TARGETS = ["SchwartzKernel.Loc.shift", "SchwartzKernel.Loc.proportional",
           "SchwartzKernel.exists_corner", "SchwartzKernel.Flat.constant",
           "PointForm.Tame.decay", "PointForm.Shrinks.tendsto",
           "PointForm.Tame.exists_limit"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def need(ok, message):
    if not ok:
        raise SystemExit("FAIL " + str(message))


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def base_module():
    path = HERE / "verify_standalone.py"
    need(blob(path.read_bytes()) == PIN["base_wrapper_blob"], "base wrapper pin")
    need(blob((HERE / "standalone_manifest.json").read_bytes()) ==
         PIN["base_manifest_blob"], "base manifest pin")
    spec = importlib.util.spec_from_file_location("verified_base_standalone", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sources(base):
    texts, deps = base.sources()
    modules = set(texts) | NEW
    need(set(texts).isdisjoint(NEW), "duplicate sources")
    need(set(PIN["proof_files"]) == NEW, "new module list")
    need(PIN["axiom_targets"] == TARGETS, "new axiom target list")
    for name, entry in PIN["proof_files"].items():
        package = ("schwartz_kernel_20261230" if name.startswith("SchwartzKernel.")
                   else "point_forms_20261230")
        expected = package + "/" + name.replace(".", "/") + ".lean"
        need(entry["path"] == expected, "unexpected source path: " + name)
        data = (HERE.parent / expected).read_bytes()
        need(blob(data) == entry["blob"], "exact source blob mismatch: " + name)
        content = data.decode("utf-8")
        imports = re.findall(r"^import\s+(\S+)\s*$", content, flags=re.M)
        need(imports, "no imports: " + name)
        need(all(x == "Mathlib" or x.startswith("Mathlib.") or x in modules
                 for x in imports), "external project dependency: " + name)
        plain = re.sub(r"/-.*?-/|--[^\n]*", " ", content, flags=re.S)
        need(not re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|set_option)\b", plain),
             "forbidden proof token: " + name)
        texts[name] = data
        deps[name] = [x for x in imports if x in modules]
    need(set(texts) == modules and len(modules) == 18, "closed exact source set")
    list(TopologicalSorter(deps).static_order())
    return texts, deps


def replay(base, lean, libs, texts, deps, jobs):
    for lib in libs:
        need(not (lib / "PointForm").exists() and not (lib / "PointForm.olean").exists(),
             "precompiled PointForm in dependency library")
    targets = ["SchwartzKernel." + t for t in base.TARGETS] + TARGETS
    need(len(targets) == 13, "exact target count")
    with tempfile.TemporaryDirectory(prefix="general-analysis-extensions-") as td:
        stage = Path(td)
        for m, data in texts.items():
            dst = stage.joinpath(*m.split(".")).with_suffix(".lean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(data)
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        env.update(LEAN_PATH=os.pathsep.join(map(str, [stage, *libs])), LEAN_NUM_THREADS="1")

        def build(m):
            src = Path(*m.split(".")).with_suffix(".lean")
            code, out = base.run([lean, "-j1", "--trust=0", "-o",
                                  src.with_suffix(".olean"), src], stage, env)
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
        check = "".join("import " + m + "\n" for m in sorted(texts))
        check += "".join("#print axioms " + t + "\n" for t in targets)
        (stage / "Axioms.lean").write_text(check, encoding="utf-8")
        code, out = base.run([lean, "-j1", "--trust=0", "Axioms.lean"], stage, env)
        print(out.strip(), flush=True)
        need(code == 0, "axiom verification failed")
        for t in targets:
            pattern = (r"'" + re.escape(t) +
                       r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
            match = re.findall(pattern, out)
            need(len(match) == 1, "missing or duplicate axiom report: " + t)
            used = {x.strip() for x in match[0].split(",") if x.strip()}
            need(used <= AXIOMS, "unexpected axioms for " + t + ": " + str(used - AXIOMS))
    print("PASS 18 exact independent modules, 13 general-analysis targets, standard axioms only.",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=HERE.parent / "mass_gap_formal_20261227")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    need(args.jobs >= 1, "jobs must be positive")
    base = base_module()
    texts, deps = sources(base)
    print("Verified 18 exact source blobs (11 prior + 7 extensions) and independent import graph.",
          flush=True)
    if not args.sources_only:
        lean, libs = base.compiler_and_libs(args)
        replay(base, lean, libs, texts, deps, args.jobs)


if __name__ == "__main__":
    main()
