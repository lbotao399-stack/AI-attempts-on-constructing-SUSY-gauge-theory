"""Check the spatial trace transfer and the accompanying finite tests."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROJECT = HERE.parent / "mass_gap_formal_20261227"
BASE = "9f0bddde854b762ff16a49ac9c7af0e36d6ed69d"
COLLISIONS = "22a23b717a4f72eef9d9e3f7983087f81140bb83"
COLLISION_DIR = "n1/research/mass_gap_d01_growing_rank_spatial_tests_20261229"
COLLISION_URL = "https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22a23b717a4f72eef9d9e3f7983087f81140bb83/n1/research/mass_gap_d01_growing_rank_spatial_tests_20261229/"
COLLISION_FILES = {
    "selection.md": "6eafe4fd90777c9fc3f9b7f12e663839d3338dbc",
    "hierarchy.md": "a67886472886befbe4fa2600257563a598daacaf",
    "endpoint.md": "d338979bca8d6820f3073d62f877bad8ffe2642a"
}
MODULES = ("ProfileRange", "Star", "Completed", "Pivot", "Prices", "Border", "Response")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([\w.']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def run(cwd, *args, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=1800)
    if p.returncode or p.stderr.strip():
        raise RuntimeError(f"{args}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()


def sources():
    table = {}
    for line in (HERE / "sources.txt").read_text().splitlines():
        sha, name = line.split()
        check(name not in table, name)
        table[name] = sha
        ref = BASE + ":n1/research/" + name
        check(run(ROOT, "git", "rev-parse", "--verify", ref) == sha, name)
        check(run(ROOT, "git", "cat-file", "-t", sha) == "blob", sha)
        if name.startswith(PROJECT.name + "/"):
            check(run(ROOT, "git", "hash-object", HERE.parent / name) == sha, name)
    for name, sha in COLLISION_FILES.items():
        ref = COLLISIONS + ":" + COLLISION_DIR + "/" + name
        check(run(ROOT, "git", "rev-parse", "--verify", ref) == sha, name)
        check(run(ROOT, "git", "cat-file", "-t", sha) == "blob", sha)
    used = set()
    for path in HERE.glob("*.md"):
        for link in re.findall(r"\]\(([^)]+)\)", path.read_text()):
            if link.startswith(COLLISION_URL):
                used.add(link[len(COLLISION_URL):].split("#")[0])
            if link.startswith("https://"):
                continue
            name = link.split("#")[0]
            if name.startswith("../"):
                check(name[3:] in table, (path, name))
            else:
                check((HERE / name).is_file(), (path, name))
    check(used == COLLISION_FILES.keys(), "collision proof inputs")
    print(f"PASS {len(table)+len(used)} pinned inputs", flush=True)


def finite(numerical):
    for test in ["compression", "top"] + (["quaternion"] if numerical else []):
        output = run(HERE, sys.executable, "-I", "-B", "-W", "error", "check_" + test + ".py")
        line = output.splitlines()[-1]
        check(line.startswith("PASS "), output)
        print(test, line, flush=True)


def stage(tmp):
    names = {}
    check({p.stem for p in HERE.glob("*.lean")} == set(MODULES), "unexpected module set")
    for module in MODULES:
        p = HERE / (module + ".lean")
        code = p.read_text()
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                            plain), f"unexpected trust in {module}")
        for dep in re.findall(r"(?m)^import\s+([\w.]+)", plain):
            check(dep in names or dep.startswith("Mathlib."), (module, dep))
        decl = re.findall(r"(?m)^(?:def|theorem|lemma|abbrev|structure) ([\w'.]+)", plain)
        reports = re.findall(r"(?m)^#print axioms\s+([\w.']+)\s*$", plain)
        names[module] = {"Overlap.Trace." + n for n in decl}
        check(names[module] == set(reports) and len(reports) == len(decl) == len(set(decl)),
              f"missing or duplicate axiom report in {module}")
        (tmp / p.name).write_text(code)
    public = set().union(*names.values())
    check(len(public) == sum(map(len, names.values())), "repeated name")
    (tmp / "PublicCheck.lean").write_text(
        "".join(f"import {n}\n" for n in MODULES) + "".join(f"#print axioms {n}\n" for n in sorted(public)))
    names["PublicCheck"] = public
    return names


def lean(tmp, names):
    (tmp / "lean-toolchain").write_bytes((PROJECT / "lean-toolchain").read_bytes())
    version = run(tmp, "lean", "--version")
    print(version, flush=True)
    check("version 4.19.0," in version and "6caaee842e94" in version, version)
    libraries = []
    for dep in json.loads((PROJECT / "lake-manifest.json").read_bytes())["packages"]:
        directory = PROJECT / ".lake" / "packages" / dep["name"]
        check(run(directory, "git", "rev-parse", "HEAD") == dep["rev"], dep["name"])
        lib = directory / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            for module in names:
                check(not (lib / (module + ".olean")).exists(), (dep["name"], module))
            libraries.append(str(lib.resolve()))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(tmp), *libraries]), LEAN_NUM_THREADS="1")
    for module, expected in names.items():
        out = run(tmp, "lean", "-j1", "--trust=0", "-o", module + ".olean",
                  module + ".lean", env=env)
        seen = set()
        for line in re.sub(r"\n[ \t]+", " ", out).splitlines():
            match = REPORT.fullmatch(line)
            check(match, f"unexpected diagnostic {module}: {line}")
            name, used = match.groups()
            check(not used or set(used.split(", ")) <= AXIOMS, line)
            check(name not in seen, name)
            seen.add(name)
        check(seen == expected, (module, seen ^ expected))
        print(module, len(seen), "checked", flush=True)
    print(f"PASS {len(MODULES)} modules, {len(names['PublicCheck'])} public reports repeated")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--sources-only", action="store_true")
    group.add_argument("--finite-only", action="store_true")
    group.add_argument("--lean-only", action="store_true")
    parser.add_argument("--numerical", action="store_true", help="include the optional NumPy image tests")
    args = parser.parse_args()
    if args.numerical and (args.lean_only or args.sources_only):
        parser.error("--numerical needs the finite checks")
    sources()
    with tempfile.TemporaryDirectory(prefix="spatial-words-") as tmp:
        names = stage(Path(tmp))
        if args.sources_only:
            return
        if not args.lean_only:
            finite(args.numerical)
        if not args.finite_only:
            lean(Path(tmp), names)


if __name__ == "__main__":
    main()
