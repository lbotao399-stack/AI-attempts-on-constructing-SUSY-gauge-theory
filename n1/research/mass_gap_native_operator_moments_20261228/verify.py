"""Replay the actual global smooth-band and Haar estimates, on pinned sources."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
TIMEOUT = int(os.environ.get("LEAN_REPLAY_TIMEOUT", "1800"))


def run(cwd, *args, env=None):
    proc = subprocess.run(args, cwd=cwd, capture_output=True, text=True, env=env, timeout=TIMEOUT)
    if proc.returncode or proc.stderr.strip():
        raise RuntimeError(f"{args} exited {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout.strip()


def load(root):
    records = json.loads((HERE / "PINNED_AUDIT.json").read_text())
    modules = {}
    covered = set()
    new = prior = 0
    for rec in records:
        path = (root / rec["folder"] if rec["folder"] else HERE) / rec["file"]
        data = path.read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if blob != rec["blob"] or hashlib.sha256(data).hexdigest() != rec["sha256"]:
            raise ValueError(f"source pin differs: {path}")
        code = data.decode()
        stripped = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        if re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b", stripped):
            raise ValueError(f"forbidden trust token: {path}")
        for dep in re.findall(r"(?m)^import XuGap\.([\w]+)\s*$", stripped):
            if dep + ".lean" not in modules:
                raise ValueError(f"unordered or absent dependency: {dep}")
        theorems = set(re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([\w'.]+)\b", stripped))
        declarations = set(re.findall(r"(?m)^\s*(?:noncomputable\s+)?(?:theorem|lemma|def)\s+([\w'.]+)\b", stripped))
        prints = re.findall(r"(?m)^#print axioms\s+([\w.']+)\s*$", stripped)
        if len(prints) != rec["audits"] or len(prints) != len(set(prints)):
            raise ValueError(f"print roster differs: {path}")
        suffix = lambda seq: {n.rsplit(".", 1)[-1] for n in seq}
        if not suffix(theorems) <= suffix(prints) <= suffix(declarations):
            raise ValueError(f"theorem roster not covered: {path}")
        ns = re.findall(r"(?m)^namespace ([\w.]+)\s*$", stripped)
        if len(ns) != 1 and any("." not in name for name in prints):
            raise ValueError(f"ambiguous unqualified print: {path}")
        expected = {name if name.startswith("XuGap.") else ns[0] + "." + name for name in prints}
        if expected & covered or rec["file"] in modules:
            raise ValueError(f"duplicate declaration/module: {path}")
        covered |= expected
        modules[rec["file"]] = (path, expected)
        if rec["folder"]:
            prior += len(expected)
        else:
            new += len(expected)
    print(f"PASS exact pins, import order and audit roster: {len(modules)} modules, {prior} prior + {new} new reports")
    return modules


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--research-root", type=Path, default=HERE.parent)
    p.add_argument("--project", type=Path, default=HERE.parent / "mass_gap_formal_20261227")
    p.add_argument("--sources-only", action="store_true")
    a = p.parse_args()
    modules = load(a.research_root.resolve())
    if a.sources_only:
        return
    project = a.project.resolve()
    if "version 4.19.0," not in run(project, "lean", "--version"):
        raise ValueError("Lean version")
    pkgs = json.loads((project / "lake-manifest.json").read_text())["packages"]
    if [x["rev"] for x in pkgs if x["name"] == "mathlib"] != [MATHLIB]:
        raise ValueError("Mathlib pin")
    for x in pkgs:
        if run(project, "git", "-C", str(project / ".lake/packages" / x["name"]), "rev-parse", "HEAD") != x["rev"]:
            raise ValueError(f"package pin: {x['name']}")
    with tempfile.TemporaryDirectory(prefix="native-global-haar-") as tmp:
        overlay = Path(tmp)
        namespace = overlay / "XuGap"
        namespace.mkdir()
        env = dict(os.environ, LEAN_PATH=str(overlay) + os.pathsep + run(project, "lake", "env", "printenv", "LEAN_PATH"))
        for filename, (path, expected) in modules.items():
            dst = namespace / filename
            shutil.copyfile(path, dst)
            out = run(project, "lean", "-j1", "--trust=0", "-R", str(overlay), "-o", str(dst.with_suffix(".olean")), str(dst), env=env)
            actual = set()
            for line in re.sub(r"\n[ \t]+", " ", out).splitlines():
                match = AUDIT.fullmatch(line)
                if not match:
                    raise ValueError(f"unexpected compiler output: {line}")
                name, axioms = match.groups()
                if set(axioms.split(", ") if axioms else []) - ALLOWED or name in actual:
                    raise ValueError(f"invalid axiom report: {line}")
                actual.add(name)
            if actual != expected:
                raise ValueError(f"kernel audit roster differs: {filename}")
            print(f"{filename}: {len(actual)}")
    print("PASS full trust-zero replay, standard axioms only")


if __name__ == "__main__":
    main()
