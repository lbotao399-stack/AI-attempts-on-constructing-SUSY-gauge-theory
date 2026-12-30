"""Build just the pinned source closure in a new Lean root. Python >= 3.9."""
import argparse
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROJECT = HERE.parent / "mass_gap_formal_20261227"
LOCK = "d0c0c859b3653529347e36b9745f5f1421e6952375d0fda6b900fac72273e12d"
MANIFEST = "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"
ENTRY = "XuGap.ConnectedChiralWindows"
PRINT = re.compile(r"(?m)^#print axioms\s+([\w.']+)\s*$")
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def ensure(condition, error):
    if not condition:
        raise ValueError(error)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def printed_names(name, code, printed):
    """Resolve the literal print commands at their declared namespace in this pinned tree."""
    private = set()
    stack, actual = [], []
    for line in code.splitlines():
        words = line.split()
        if len(words) < 2:
            continue
        if words[0] == "namespace":
            stack.append(words[1])
        elif words[0] == "end" and stack and words[1] == stack[-1]:
            stack.pop()
        elif len(words) >= 3 and words[0] == "private" and words[1] in ("theorem", "lemma", "def", "abbrev"):
            private.add(".".join([*stack, words[2]]))
        elif words[:2] == ["#print", "axioms"]:
            item = words[2]
            target = item if "." in item else ".".join([*stack, item])
            if target in private:
                target = "_private." + name + ".0." + target
            actual.append(target)
    if len(set(actual)) != len(actual) or len(actual) != len(printed):
        raise ValueError(f"inconsistent audit list for {name}")
    return set(actual)


def validate(spec, stage):
    expected = {}
    deps = {}
    for name, info in spec.items():
        src = (ROOT / info["path"]).resolve(strict=True)
        ensure(ROOT in src.parents, f"source outside tree {src}")
        data = src.read_bytes()
        ensure(digest(data) == info["sha256"], f"source mismatch for {src}")
        code = data.decode()
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        ensure(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                             plain), f"unexpected token in {src}")
        imports = [m for m in re.findall(r"(?m)^import\s+([\w.]+)", plain)
                   if m.partition(".")[0] not in ("Mathlib", "Lean", "Init", "Batteries")]
        ensure(imports == info["imports"], f"unexpected imports in {src}")
        ensure(all(x in spec for x in imports), f"missing dependency of {name}")
        deps[name] = imports
        printed = PRINT.findall(code)
        ensure(len(printed) == len(set(printed)) == info["prints"], f"print count in {src}")
        expected[name] = printed_names(name, code, printed)
        if HERE in src.parents:
            ensure(src == HERE.joinpath(*name.split(".")).with_suffix(".lean"), f"module path {name}")
            ensure(name == ENTRY or printed, f"unchecked module {name}")
            ensure(all("." in p for p in printed), f"unqualified audit command in {name}")
        ensure(all(x.isidentifier() for x in name.split(".")), f"invalid module name {name}")
        dst = stage.joinpath(*name.split(".")).with_suffix(".lean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
    reached = set()
    todo = [ENTRY]
    while todo:
        item = todo.pop()
        if item not in reached:
            reached.add(item)
            todo.extend(deps[item])
    names = set().union(*expected.values())
    ensure(reached == set(spec) and sum(map(len, expected.values())) == len(names),
           "unused module or duplicate audited name")
    ensure({ROOT / i["path"] for i in spec.values() if HERE in (ROOT / i["path"]).parents}
           == set(HERE.rglob("*.lean")), "untracked local source")
    return deps, expected


def check_report(output, expected, label):
    found = set()
    for line in re.sub(r"\n[ \t]+", " ", output.strip()).splitlines():
        match = AUDIT.fullmatch(line)
        ensure(match, f"{label} unexpected diagnostic {line}")
        name, axioms = match.groups()
        used = set(axioms.split(", ")) if axioms else set()
        ensure(used <= ALLOWED and name not in found, f"{label} invalid audit {line}")
        found.add(name)
    ensure(found == expected, f"{label} audit difference {sorted(found ^ expected)}")


def command(args, cwd, env=None):
    proc = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True, timeout=10800)
    if proc.returncode or proc.stderr.strip():
        raise RuntimeError(f"{args} exited {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout.strip()


def library_paths(lean_file, library):
    version = command([lean_file, "--version"], PROJECT)
    ensure("version 4.19.0," in version, version)
    print(version, flush=True)
    if library:
        return [str(p.resolve(strict=True)) for p in library]
    pins = json.loads((PROJECT / "lake-manifest.json").read_bytes())["packages"]
    for pkg in pins:
        directory = PROJECT / ".lake/packages" / pkg["name"]
        ensure(command(["git", "rev-parse", "HEAD"], directory) == pkg["rev"],
               f"package mismatch for {directory}")
    paths = command(["lake", "env", "printenv", "LEAN_PATH"], PROJECT)
    packages = (PROJECT / ".lake/packages").resolve()
    return [str(p) for v in paths.split(os.pathsep) if v
            for p in [(PROJECT / v).resolve()] if packages in p.parents and p.is_dir()]


def compile_all(args, stage, deps, expected, local):
    libraries = library_paths(args.lean, args.library)
    ensure(libraries, "supply a Mathlib 4.19 dependency tree")
    for p in libraries:
        for root in {s for m in deps for s in (m.split(".")[0], m.split(".")[0] + ".olean")}:
            ensure(not (Path(p) / root).exists(), f"project objects in external library {p}")
    (stage / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), *libraries]), LEAN_NUM_THREADS="1")
    logs = stage / "reports"
    logs.mkdir()

    def build(name, prints):
        src = Path(*name.split(".")).with_suffix(".lean")
        cmd = [args.lean, "-j1", "--trust=0", "-o", src.with_suffix(".olean"), src]
        out = command(cmd, stage, env)
        (logs / (name + ".log")).write_text(out + "\n")
        check_report(out, prints, name)

    graph = TopologicalSorter(deps)
    graph.prepare()
    tasks = {}
    completed = 0
    with futures.ThreadPoolExecutor(args.jobs) as pool:
        while graph.is_active():
            for name in graph.get_ready():
                tasks[pool.submit(build, name, expected[name])] = name
            done, _ = futures.wait(tasks, return_when=futures.FIRST_COMPLETED)
            for task in done:
                task.result()
                completed += 1
                name = tasks.pop(task)
                graph.done(name)
                if completed % 20 == 0 or name == ENTRY:
                    print(completed, name, flush=True)
    new = set().union(*(s for m, s in expected.items() if m in local))
    (stage / "PublicCheck.lean").write_text(
        f"import {ENTRY}\n" + "".join(f"#print axioms {s}\n" for s in sorted(new)))
    build("PublicCheck", new)
    print(f"PASS {completed} sources, {sum(map(len, expected.values()))} distinct checks, "
          f"{len(new)} package axiom queries rechecked from one import, standard axioms only.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--lean", default="lean", help="Lean 4.19 executable, preferably an absolute path")
    parser.add_argument("--library", action="append", type=Path,
                        help="explicit package build/lib/lean directory, repeat for each dependency")
    parser.add_argument("--out", type=Path, help="keep sources, objects and reports in a new directory")
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    ensure(args.jobs > 0, "invalid job count")
    data = (HERE / "sources.json").read_bytes()
    ensure(digest(data) == LOCK, "unexpected source lock")
    ensure(digest((PROJECT / "lake-manifest.json").read_bytes()) == MANIFEST, "dependency manifest")
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as scratch:
        stage = Path(scratch)
        if args.out:
            stage = args.out.resolve()
            stage.mkdir()
        deps, expected = validate(json.loads(data), stage)
        print(f"Sources verified, {len(deps)} modules. SHA-256 {LOCK}", flush=True)
        if not args.sources_only:
            local = {k for k, v in json.loads(data).items() if HERE in (ROOT / v["path"]).parents}
            compile_all(args, stage, deps, expected, local)
            print(f"Elapsed {time.monotonic() - start:.1f}s")


if __name__ == "__main__":
    main()
