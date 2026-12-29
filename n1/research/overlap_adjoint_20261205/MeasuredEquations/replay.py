"""Compile the finite algebra from pinned sources in a new Lean search path."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1] / "mass_gap_formal_20261227"
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, cwd=PROJECT, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=1200)
    if p.returncode or p.stderr.strip():
        raise RuntimeError(f"{args} returned {p.returncode}\n{p.stderr}\n{p.stdout}")
    return p.stdout.strip()


def verify_packages():
    if "version 4.19.0," not in run("lean", "--version"):
        raise ValueError("use Lean 4.19.0")
    pkgs = json.loads((PROJECT / "lake-manifest.json").read_text())["packages"]
    if [p["rev"] for p in pkgs if p["name"] == "mathlib"] != [MATHLIB]:
        raise ValueError("unexpected Mathlib pin")
    for p in pkgs:
        path = PROJECT / ".lake/packages" / p["name"]
        if run("git", "-C", path, "rev-parse", "HEAD") != p["rev"]:
            raise ValueError(p["name"])
    paths = run("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep)
    project_build = (PROJECT / ".lake/build/lib/lean").resolve()
    return [str((PROJECT / p).resolve()) for p in paths if p and
            (PROJECT / p).resolve() != project_build]


def audit(mod, src, log):
    expected = re.findall(r"^#print axioms (\w+)$", src, flags=re.M)
    expected = ["XuGap.MeasuredWard." + name for name in expected]
    actual = []
    for line in re.sub(r"\n[ \t]+", " ", log).splitlines():
        m = REPORT.fullmatch(line)
        if not m:
            raise ValueError(f"{mod}: unexpected compiler output {line}")
        name, ax = m.groups()
        if ax and set(ax.split(", ")) - ALLOWED:
            raise ValueError(f"{name}: unexpected axioms {ax}")
        actual.append(name)
    if expected != actual or not actual or len(set(actual)) != len(actual):
        raise ValueError((mod, actual, expected))
    return set(actual)


def main():
    paths = verify_packages()
    files = (HERE / "algebra.sha256").read_text().splitlines()
    done, declarations = set(), set()
    with tempfile.TemporaryDirectory(prefix="measured-equations-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]), LEAN_NUM_THREADS="1")
        for line in files:
            digest, name = line.split()
            if not re.fullmatch(r"Measured[A-Za-z]+\.lean", name):
                raise ValueError(name)
            mod = Path(name).stem
            content = (HERE / name).read_bytes()
            if mod in done or hashlib.sha256(content).hexdigest() != digest:
                raise ValueError(("pin mismatch", mod))
            code = content.decode()
            if re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b",
                         re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)):
                raise ValueError(("unexpected trust construct", mod))
            for dep in re.findall(r"^import (\S+)$", code, re.M):
                if not dep.startswith("Mathlib.") and dep not in done:
                    raise ValueError(("late or missing import", dep))
            (work / name).write_bytes(content)
            out = run("lean", "-j1", "--trust=0", "-R", tmp, "-o", mod + ".olean", name,
                      cwd=work, env=env)
            current = audit(mod, code, out)
            if current & declarations:
                raise ValueError(("duplicate", mod))
            declarations.update(current)
            done.add(mod)
            print(f"{mod}: {len(current)} declarations", flush=True)
    if done != {p.stem for p in HERE.glob("Measured*.lean")}:
        raise ValueError("incomplete source roster")
    print(f"PASS {len(done)} modules, {len(declarations)} public reports, standard axioms only")


if __name__ == "__main__":
    main()
