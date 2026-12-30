"""Fresh Lean 4.19 source build, individual and joint audits and kernel replay."""
import argparse
import concurrent.futures as futures
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PROJECT = HERE.parent / "mass_gap_formal_20261227"
REPLAY = HERE.parent / "gap_of_theory_20261227/Replay.lean"
DRAFT = "3d33ae40ba5152704ccb1af67692cca728fc53b7"
PROJECT_FILES = {
    "lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "lakefile.toml": "2027a486dc8f07ee072bb6ddbd7e7e6df828639df2db9a9710e2bd999b140b46",
    "lake-manifest.json": "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(test, detail):
    if not test:
        raise ValueError(detail)


def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args])


def pinned(data, digest, name):
    check(sha256(data).hexdigest() == digest, f"wrong input hash for {name}")
    return data


def sources(draft):
    files, checks = {}, {}
    for name, digest in PROJECT_FILES.items():
        pinned((PROJECT / name).read_bytes(), digest, name)
    for roster in ["UPSTREAM.tsv"] + (["DRAFT.tsv"] if draft else []):
        for line in (HERE / roster).read_text().splitlines():
            mod, digest, src = line.split("\t")
            check(mod not in files and Path(src).stem == mod.split(".")[-1], mod)
            data = (git(REPO, "show", f"{DRAFT}:{src}") if roster == "DRAFT.tsv"
                    else (REPO / src).read_bytes())
            files[mod] = pinned(data, digest, src)
    for path in sorted((HERE / "FittedCoupling").glob("*.lean")):
        files[f"FittedCoupling.{path.stem}"] = path.read_bytes()
    if draft:
        blocks = re.findall(r"```lean\n(.*?)```", (HERE / "DRAFT.md").read_text(), re.S)
        check(len(blocks) == 1, "expected a single draft client")
        files["FittedCoupling.Client"] = blocks[0].encode()
    deps, todo = {}, ["FittedCoupling.Trial"]
    if draft:
        todo.append("FittedCoupling.Client")
    while todo:
        name = todo.pop()
        if name in deps:
            continue
        text = files[name].decode()
        imports = re.findall(r"^import (\S+)", text, re.M)
        deps[name] = [m for m in imports if m.split(".")[0] != "Mathlib"]
        todo.extend(deps[name])
        if name.startswith("FittedCoupling."):
            code = re.sub(r"/-.*?-/|--[^\n]*", " ", text, flags=re.S)
            check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|set_option)\b", code), name)
            roots = ["FittedCoupling." + t for t in re.findall(r"^theorem (\w+)", text, re.M)]
            if name == "FittedCoupling.Client":
                roots.insert(0, "FittedCoupling.asCorrection")
            check(roots and roots == re.findall(r"^#print axioms (\S+)$", text, re.M), name)
            checks[name] = roots
    check(all(n in deps for n in files if n.startswith("FittedCoupling.")), "orphan module")
    roots = [t for n in sorted(checks) for t in checks[n]]
    check(len(roots) == len(set(roots)), "duplicate report")
    files["Joint"] = ("\n".join([f"import {n}" for n in sorted(checks)] +
                                [f"#print axioms {t}" for t in roots]) + "\n").encode()
    deps["Joint"], checks["Joint"] = sorted(checks), roots
    print(f"source closure {len(deps)-len(checks)} dependencies, {len(checks)-1} local modules, "
          f"{len(roots)} roots", flush=True)
    return files, deps, checks


def environment(stage):
    project = Path.cwd()
    for name, digest in PROJECT_FILES.items():
        pinned((project / name).read_bytes(), digest, name)
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    check("version 4.19.0," in version, version)
    libraries = []
    for pkg in json.loads((project / "lake-manifest.json").read_bytes())["packages"]:
        root = project / ".lake/packages" / pkg["name"]
        check(git(root, "rev-parse", "HEAD").decode().strip() == pkg["rev"], pkg["name"])
        library = (root / ".lake/build/lib/lean").resolve()
        if library.is_dir():
            libraries.append(library)
    check(any((p / "Mathlib.olean").is_file() for p in libraries), "build the pinned Mathlib first")
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [stage, *libraries])))
    return lean, libraries, env


def audit(out, names):
    pattern = r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    rows = re.findall(pattern, out)
    check([n for n, _ in rows] == names, out)
    report = {n: sorted(a.strip() for a in axioms.split(",") if a.strip()) for n, axioms in rows}
    check(all(set(items) <= AXIOMS for items in report.values()), report)
    return report


def build(lean, stage, env, files, deps, checks, jobs):
    def compile_one(name):
        path = Path(*name.split(".")).with_suffix(".lean")
        (stage / path).parent.mkdir(parents=True, exist_ok=True)
        (stage / path).write_bytes(files[name])
        args = [lean, "-j1", "--trust=0"]
        if name in checks:
            args.append("-DwarningAsError=true")
        obj = path.with_suffix(".olean")
        result = subprocess.run([*args, "-o", obj, path], cwd=stage, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = result.stdout
        check(result.returncode == 0 and (stage / obj).is_file() and "sorry" not in out,
              f"{name} exit {result.returncode}\n{out[-3500:]}")
        return audit(out, checks[name]) if name in checks else {}

    seen, pending = {}, {}
    graph = TopologicalSorter(deps)
    graph.prepare()
    with futures.ThreadPoolExecutor(jobs) as pool:
        while graph.is_active():
            for name in graph.get_ready():
                pending[pool.submit(compile_one, name)] = name
            for task in futures.wait(pending, return_when=futures.FIRST_COMPLETED)[0]:
                name = pending.pop(task)
                seen[name] = task.result()
                graph.done(name)
                print(f"{len(seen):3d} exit 0 {name}", flush=True)
    joint = seen.pop("Joint")
    check(joint == {k: v for report in seen.values() for k, v in report.items()}, "joint audit")
    for name, axioms in joint.items():
        print(name, axioms)
    print(f"PASS individual and joint {len(joint)}", flush=True)


def replay(lean, libraries, stage, deps, roots):
    # Keep the original loader and replay routines. Only the root selection changes.
    original = pinned(REPLAY.read_bytes(),
                      "3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9", REPLAY)
    prefix = original.decode().split("def main (args : List String)", 1)[0]
    with tempfile.TemporaryDirectory(prefix="readings-kernel-") as fresh:
        driver = Path(fresh)
        (driver / "Check.lean").write_text(prefix + (HERE / "ReplayDriver.lean.in").read_text())
        (driver / "modules.txt").write_text("\n".join(sorted(deps)) + "\n")
        (driver / "roots.txt").write_text("\n".join(roots) + "\n")
        core = lean.parent.parent / "lib/lean"
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        subprocess.run([lean, "--run", "Check.lean", stage, core, *libraries],
                       cwd=driver, env=env, check=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--draft", action="store_true", help="also compile the pinned draft client")
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--sources-only", action="store_true")
    opts = cli.parse_args()
    files, deps, checks = sources(opts.draft)
    if opts.sources_only:
        return
    with tempfile.TemporaryDirectory(prefix="trial-source-") as tmp:
        stage = Path(tmp).resolve()
        lean, libs, env = environment(stage)
        build(lean, stage, env, files, deps, checks, opts.jobs)
        replay(lean, libs, stage, deps, checks["Joint"])


if __name__ == "__main__":
    main()
