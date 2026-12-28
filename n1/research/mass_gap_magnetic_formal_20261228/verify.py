"""Check the three proof-only magnetic algebra/topology modules on pinned Mathlib."""
import argparse
import json
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parent / "mass_gap_formal_20261227"
REV = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = {
    "MagneticPairAlgebra947.lean": 3,
    "MagneticCocycle947.lean": 6,
    "MagneticPositiveProfiles947.lean": 5,
    "MagneticPairIntegral947.lean": 2,
    "MagneticGram947.lean": 5,
}
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")

def run(project, *args):
    proc = subprocess.run(args, cwd=project, capture_output=True, text=True, timeout=120)
    if proc.returncode or proc.stderr.strip():
        raise RuntimeError(f"{args} exited {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout.strip()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", type=Path, default=DEFAULT)
    project = parser.parse_args().project.resolve()
    version = run(project, "lean", "--version")
    if "version 4.19.0," not in version:
        raise ValueError(version)
    manifest = json.loads((project / "lake-manifest.json").read_text())
    pins = manifest["packages"]
    if [p["rev"] for p in pins if p["name"] == "mathlib"] != [REV]:
        raise ValueError("Mathlib pin")
    for p in pins:
        got = run(project, "git", "-C", str(project / ".lake/packages" / p["name"]), "rev-parse", "HEAD")
        if got != p["rev"]:
            raise ValueError(f"Unpinned dependency: {p['name']}")
    all_names = set()
    for name, count in MODULES.items():
        path = HERE / name
        code = path.read_text()
        # These modules contain no admitted proofs or extra trust mechanisms.
        stripped = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        if re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b", stripped):
            raise ValueError(f"Forbidden token: {name}")
        expected = set(re.findall(r"(?m)^#print axioms\s+([\w.']+)\s*$", code))
        declared = set(re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([\w'.]+)\b", stripped))
        if len(expected) != count or {d.rsplit(".", 1)[-1] for d in expected} != declared:
            raise ValueError(f"Missing explicit audit: {name}")
        actual = set()
        output = run(project, "lake", "env", "lean", "-j1", "--trust=0", str(path))
        for line in re.sub(r"\n[ \t]+", " ", output).splitlines():
            match = AUDIT.fullmatch(line)
            if match is None:
                raise ValueError(f"Unexpected compiler output: {line}")
            decl, axioms = match.groups()
            used = set(axioms.split(", ")) if axioms else set()
            if not used <= ALLOWED or decl in actual:
                raise ValueError(f"Invalid axiom audit: {line}")
            actual.add(decl)
        if actual != expected or actual & all_names:
            raise ValueError(f"Declaration audit differs: {name}")
        all_names |= actual
        print(f"{name}: {len(actual)} declarations checked")
    print(f"PASS {len(all_names)} trust-zero declarations; standard axioms only.")

if __name__ == "__main__":
    main()
