"""Check the growing-rank spatial estimates and the accompanying finite tests."""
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
BASE = "6ddcdc68e20c63e2008bd77066dd2c03883ca6ce"
FRAMES = "78af5fb341f4d19ec50e471dd60a4ac25e429b6d"
FRAME_DIR = "n1/research/mass_gap_d01_separated_low_frames_20261229"
FRAME_URL = "https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/78af5fb341f4d19ec50e471dd60a4ac25e429b6d/n1/research/mass_gap_d01_separated_low_frames_20261229/"
FRAME_FILES = {
    "separated_probe.md": "12d19a1818d2e8e03c1680b518f75c679d95f063",
    "frames.md": "d80010e7180a2ed2a0f25e9f7c2e3a051110d526",
    "opposite.md": "1fc60a1f515ac158da6d76b1208c7e8acb539926",
}
MODULES = ("Nearest", "Widths", "RetainedTrace", "Slicing", "Peeling", "ImageBlock", "Spare",
           "Trees", "Summation")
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
    for name, sha in FRAME_FILES.items():
        ref = FRAMES + ":" + FRAME_DIR + "/" + name
        check(run(ROOT, "git", "rev-parse", "--verify", ref) == sha, name)
        check(run(ROOT, "git", "cat-file", "-t", sha) == "blob", sha)
    used = set()
    for path in HERE.glob("*.md"):
        for link in re.findall(r"\]\(([^)]+)\)", path.read_text()):
            if link.startswith(FRAME_URL):
                used.add(link[len(FRAME_URL):].split("#")[0])
            if link.startswith("https://"):
                continue
            name = link.split("#")[0]
            if name.startswith("../"):
                check(name[3:] in table, (path, name))
            else:
                check((HERE / name).is_file(), (path, name))
    check(used == FRAME_FILES.keys(), "frame proof inputs")
    print(f"PASS {len(table)+len(used)} pinned inputs", flush=True)


def finite(numerical):
    for test in ["hierarchy", "masks"] + (["image"] if numerical else []):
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
        names[module] = {"Overlap.Spatial." + n for n in decl}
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
