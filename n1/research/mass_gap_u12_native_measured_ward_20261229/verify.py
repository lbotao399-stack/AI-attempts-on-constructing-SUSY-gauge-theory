"""Check the measured Ward and signed spectral window package."""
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
MODULES = (
    "WardEuler", "WardIncidence", "WindowScale", "WardDerivative", "WardPacket",
    "WardPositions", "WindowBand", "WindowGrowth", "WardPassage", "WardShuffle",
    "WindowDecay", "WardOrder", "WardShuffleMark", "WardTower", "WardFusion",
    "WardFactors", "WindowScalar", "WardRecovery", "WardVariation", "WindowPrice",
    "WindowWick", "WardFrame", "WardFlow", "WindowShuffle", "WindowSlice",
    "WardMeasurement", "WardSpin", "WindowDraw", "WindowTelescope", "WardDomain",
    "WardMatrix", "WardGauge", "WindowIntegral", "WindowVariation", "WardDrift",
    "WardInsertion", "WindowCells", "WindowProduct", "WardJet", "WindowJoined",
    "WindowGrouped", "WardJetAction", "WindowCosts", "WardGaugeMatrix", "WindowStage",
    "WardMotion", "WindowTest", "WardMotionPacket", "WardMotionFrame",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([\w.']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
DECL = re.compile(r"^(namespace|end|theorem|lemma|def|structure|abbrev|inductive|instance) ([\w.']+)", re.M)


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def run(cwd, *args, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True,
                       timeout=int(os.environ.get("LEAN_REPLAY_TIMEOUT", "1800")))
    if p.returncode or p.stderr.strip():
        raise RuntimeError(f"{args}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()


def declarations(code):
    """Catalogue these flat named declarations. Lean checks every printed name."""
    current = None
    names = set()
    theorems = 0
    for kind, name in DECL.findall(code):
        if kind == "namespace":
            check(not current and name.startswith("XuGap.Measured"), name)
            current = name
        elif kind == "end":
            check(name == current, (current, name))
            current = None
        else:
            check(current and current + "." + name not in names, name)
            names.add(current + "." + name)
            theorems += kind in ("theorem", "lemma")
    check(names and not current, current)
    return names, theorems


def stage(tmp):
    directory = tmp / "XuGap"
    directory.mkdir()
    names = {}
    theorems = 0
    check({p.stem for p in HERE.glob("*.lean")} == set(MODULES), "unexpected module set")
    for module in MODULES:
        p = HERE / (module + ".lean")
        code = p.read_text(encoding="utf-8")
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                            plain), f"unexpected trust in {module}")
        for dep in re.findall(r"(?m)^import\s+([\w.]+)", plain):
            check(dep.removeprefix("XuGap.") in names or dep.startswith("Mathlib."), (module, dep))
        names[module], count = declarations(plain)
        theorems += count
        reports = re.findall(r"(?m)^#print axioms\s+([\w.']+)\s*$", plain)
        check(names[module] == set(reports) and len(reports) == len(set(reports)),
              f"missing or duplicate axiom report in {module}")
        (directory / p.name).write_bytes(p.read_bytes())
    public = set().union(*names.values())
    check(len(public) == sum(map(len, names.values())), "repeated name")
    check((len(MODULES), len(public), theorems) == (49, 369, 261), "unexpected inventory")
    (directory / "PublicCheck.lean").write_text(
        "".join(f"import XuGap.{n}\n" for n in MODULES) +
        "".join(f"#print axioms {n}\n" for n in sorted(public)), encoding="utf-8")
    names["PublicCheck"] = public
    print(f"Source inventory {len(MODULES)} modules, {theorems} theorems, {len(public)} reports",
          flush=True)
    return names


def reports(out, module, expected):
    seen = set()
    for line in re.sub(r"\n[ \t]+", " ", out).splitlines():
        match = REPORT.fullmatch(line)
        check(match, f"unexpected diagnostic {module}: {line}")
        name, used = match.groups()
        check(not used or set(used.split(", ")) <= AXIOMS, line)
        check(name not in seen, name)
        seen.add(name)
    check(seen == expected, (module, seen ^ expected))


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
            check(not (lib / "XuGap").exists(), dep["name"])
            libraries.append(str(lib.resolve()))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(tmp), *libraries]), LEAN_NUM_THREADS="1")
    for module, expected in names.items():
        prefix = "XuGap/" + module
        out = run(tmp, "lean", "-j1", "--trust=0", "-R", str(tmp), "-o", prefix + ".olean",
                  prefix + ".lean", env=env)
        reports(out, module, expected)
        print(module, len(expected), "checked", flush=True)
    print(f"PASS {len(MODULES)} modules, {len(names['PublicCheck'])} public reports repeated")


def finite():
    for test in ["signed", "gauge", "windows"]:
        output = run(HERE, sys.executable, "-I", "-B", "-W", "error", "check_" + test + ".py")
        check(output.startswith("PASS "), output)
        print(output, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--sources-only", action="store_true")
    group.add_argument("--finite-only", action="store_true")
    group.add_argument("--lean-only", action="store_true")
    parser.add_argument("--git", action="store_true", help="compare references to the cited Git revision")
    args = parser.parse_args()
    if not args.lean_only:
        print(run(HERE, sys.executable, "-I", "-B", "-W", "error", "check_sources.py",
                  *(["--git"] if args.git else [])), flush=True)
    with tempfile.TemporaryDirectory(prefix="measured-ward-") as tmp:
        names = stage(Path(tmp))
        if args.sources_only:
            return
        if not args.lean_only:
            finite()
        if not args.finite_only:
            lean(Path(tmp), names)


if __name__ == "__main__":
    main()
