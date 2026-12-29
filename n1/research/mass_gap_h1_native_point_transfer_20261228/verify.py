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
LOCK = "a1edf77fb7256aa8f386311cdea13a441f36e000a90a7fd4b78970ffbc9b365e"
MANIFEST = "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"
ENTRY = "D4Bridge.TailThreshold"
PRINT = re.compile(r"(?m)^#print axioms\s+([\w.']+)\s*$")
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


HELPERS = {
    "XuGap.NativeOriginalFreeSpectator947.freeProbePair_valid",
    "XuGap.NativeOriginalFreeSpectator947.freeProbe_valid_open",
    "XuGap.ActualNativeBandSpinReality.spinJ_neg_actual",
    "XuGap.ActualNativeBandInvolution.gamma5_norm",
    "XuGap.ActualNativeInverseSum.invRadius_nonneg",
    "XuGap.ActualNativeTorusWeight.torusLength_exists",
}


def ensure(condition, error):
    if not condition:
        raise ValueError(error)


def digest(data):
    return hashlib.sha256(data).hexdigest()


# LocalBounds names XuGap at 0dbd0f4fea2ca8d642bbb20ab43e0678c9dd2626.
# Its 13 imports are still present. Later extensions change unqualified resolution.
ORIGINAL_IMPORTS = b"""import XuGap.TensorGap
import XuGap.SimpleRoot
import XuGap.ChargeBounds
import XuGap.TransferPatch
import XuGap.CurlPrimitive
import XuGap.PointMultiplet
import XuGap.Initial
import XuGap.MainIdentity
import XuGap.OddBox
import XuGap.CompactProduct
import XuGap.CenteredBoost
import XuGap.SpinWeight
import XuGap.TimelikeCover
"""
IMPORT_USERS = {
    "LocalBounds.Displace": (
        "0249fb2dbe7e19857c5b6ed443e64e80baf41856969ac9aa8de3afa479a2e7e2",
        "e89655a7fbfd81d8269dc8c4569dd9811003d2bc699b0f7bda1371e2363c105e",
    ),
    "LocalBounds.Gradient": (
        "c0e9e1c7bcf2ddd7e5fa2126750df0b574b30cef538b153f57ac011ae36b4bc9",
        "7ae152555af29a120041054fb6fce27ea20a405fb46271a510f17977324be47b",
    ),
    "LocalBounds.Hook": (
        "fd5271a8c84e03298fc9c66918ed2bc2a51fb3a868fccf61917085160815ee61",
        "4a58d821d0eaf1b29c08c22828c566130f48dfcf42e4ebcb09734570e9984178",
    ),
    "LocalBounds.Null": (
        "ecab00f68aa19906e34d7599b58315bf5f92d6f6cf78cb0811c83686db6cc497",
        "9be8f582f5ec1d2e72ed36c8a4201bace75f78a48b51d088599f90f0bdb68659",
    ),
    "LocalBounds.Projection": (
        "f96bbe6e0aba2efeffe6835e74271185c6a461b6ec755bb0aa615fe4a7d4f0cf",
        "709941aec7267370806fabc938f89ceb9f3f7e5b5211a773834f93b0d14f7dc5",
    ),
    "LocalBounds.Timelike": (
        "82dc84ab35ce0836e66b9703de3752383cdb82b10095518e1309c6b6edc8817c",
        "2a6e2c8feaa08bbda89ab7dc950bf25c4cea8cf814abd84cdeedf8f5e97baf70",
    ),
}


def build_input(name, data):
    """Prepare the temporary build root while retaining every pinned source in the checkout."""
    if name in IMPORT_USERS:
        old, expected = IMPORT_USERS[name]
        ensure(digest(ORIGINAL_IMPORTS) == "12ca6ba738491d4fd6e5a584d3e054d8b214c6200278dff2b7e4d20efb54f5c0",
               "unexpected historical import list")
        ensure(digest(data) == old and data.count(b"import XuGap\n") == 1,
               f"unexpected LocalBounds input for {name}")
        data = data.replace(b"import XuGap\n", ORIGINAL_IMPORTS)
    elif name == "LocalBounds.Small":
        if hashlib.sha256(data).hexdigest() != "d1314e34ceb0ad6a4d805423c55a0bf9891070df9c02360d7c2e98c810fb5ab8":
            raise ValueError("unexpected guarded input")
        # Keep the original 72 guards, then expose exactly those reports to the external audit.
        lines = re.findall(rb"(?m)^#guard_msgs in\n(#print axioms [\w.]+)$", data)
        if len(lines) != 72:
            raise ValueError("unexpected guarded reports")
        data += b"\n" + b"\n".join(lines) + b"\n"
        expected = "2659b809872c7ae77b86afb9a891c4416549ce59a7d72b46792a896d44e15b27"
    else:
        return data
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError("staged source mismatch")
    return data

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
        src = ROOT / info["path"]
        data = src.read_bytes()
        ensure(digest(data) == info["sha256"], f"source mismatch for {src}")
        code = data.decode()
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        ensure(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                             plain), f"unexpected token in {src}")
        imports = [m for m in re.findall(r"(?m)^import\s+([\w.]+)", plain)
                   if m.partition(".")[0] not in ("Mathlib", "Lean", "Init", "Batteries")]
        ensure(imports == info["imports"], f"unexpected imports in {src}")
        staged = build_input(name, data)
        deps[name] = [m for m in re.findall(r"(?m)^import\s+([\w.]+)", staged.decode())
                      if m.partition(".")[0] not in ("Mathlib", "Lean", "Init", "Batteries")]
        ensure(all(m in spec for m in deps[name]), f"unknown staged dependency for {name}")
        printed = PRINT.findall(code)
        ensure(len(printed) == len(set(printed)) == info["prints"], f"print count in {src}")
        expected[name] = printed_names(name, code, printed)
        if name.startswith("D4Bridge."):
            public = re.findall(r"(?m)^(?:noncomputable )?(?:def|theorem|lemma|abbrev|structure) ([\w'.]+)", plain)
            ensure({"XuGap.NativeSchwartz." + n for n in public} == expected[name],
                   f"check every public statement in {src}")
        dst = stage.joinpath(*name.split(".")).with_suffix(".lean")
        dst.parent.mkdir(exist_ok=True)
        dst.write_bytes(staged)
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
    ensure(sum(n.startswith("D4Bridge.") for n in spec) == len(list(HERE.glob("*.lean"))),
           "untracked local source")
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


def compile_all(args, stage, deps, expected):
    libraries = library_paths(args.lean, args.library)
    ensure(libraries, "supply a Mathlib 4.19 dependency tree")
    for p in libraries:
        for root in ("XuGap", "XuGap.olean", "LocalBounds", "LocalBounds.olean",
                     "D4Bridge", "MassGapBootstrap.olean",
                     "ChiralRootDescent.olean"):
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
                if completed % 20 == 0 or name.startswith("D4Bridge."):
                    print(completed, name, flush=True)
    new = set().union(*(s for m, s in expected.items() if m.startswith("D4Bridge.")))
    (stage / "PublicCheck.lean").write_text(
        f"import {ENTRY}\n" + "".join(f"#print axioms {s}\n" for s in sorted(new)))
    build("PublicCheck", new)
    ensure(HELPERS.isdisjoint(set().union(*expected.values())), "duplicate helper")
    (stage / "HelperCheck.lean").write_text(
        f"import {ENTRY}\n" + "".join(f"#print axioms {s}\n" for s in sorted(HELPERS)))
    build("HelperCheck", HELPERS)
    print(f"Checked {len(HELPERS)} additional upstream lemmas separately.")
    print(f"PASS {completed} sources, {sum(map(len, expected.values()))} distinct checks, "
          f"{len(new)} new names rechecked from one import, standard axioms only.")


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
            compile_all(args, stage, deps, expected)
            print(f"Elapsed {time.monotonic() - start:.1f}s")


if __name__ == "__main__":
    main()
