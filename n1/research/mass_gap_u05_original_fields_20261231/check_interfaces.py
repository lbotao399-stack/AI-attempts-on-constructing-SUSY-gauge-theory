"""Cross-check the two published sector interfaces against the local statement.

This is a source-level comparison. verify.py checks the elaborated type and the
proof. The earlier sector proofs are not imported by this test.
"""
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
BASE = "4087a3d745e00a844a75d6b0f1442a2eb4d9ad09"
SECTORS = ["mass_gap_u18_normalized_sector_20261230", "mass_gap_u19_physical_sector_20261230"]
NAMES = ("renorm", "grid", "contact", "ordered", "choice", "flux", "adjoint", "points",
         "rotations", "derivatives")
EXPECTED = ["FieldNodes.Translations P E", "FieldNodes.ReflectionPositivity P E"]


def require(ok, why):
    if not ok:
        raise SystemExit("FAIL " + why)


def arrows(text):
    out = []
    depth = 0
    acc = ""
    for c in text:
        if c == "→" and depth == 0:
            out.append(acc.strip().removeprefix("(").removesuffix(")"))
            acc = ""
        else:
            acc += c
            depth += int(c == "(")-int(c == ")")
            require(depth >= 0, "balanced binders")
    require(depth == 0, "balanced goal")
    return out+[acc.strip()]


def proposition():
    code = (HERE/"Components.lean").read_text()
    body = code.split("def SectorFields : Prop :=", 1)[1].split("\ntheorem sector_fields", 1)[0]
    head, body = body.split(",", 1)
    require("∀ (Q : LatticeGap.Programme)" in head and "(f : Ordered.Fields Q)" in head,
            "quantified inputs")
    body = re.sub(r"\bQ\b", "P", body)
    body = re.sub(r"\bf\b", "o", body)
    body = re.sub(r"\bGrid\b", "BoundsSplit.Grid", body)
    return arrows(" ".join(body.split()))


def record(folder):
    path = f"n1/research/{folder}/Closed.lean"
    code = subprocess.check_output(["git", "show", f"{BASE}:{path}"], cwd=HERE).decode()
    block = code.split("structure Inputs ", 1)[1].split("\n\n", 1)[0]
    names = dict(re.findall(r"^  (\w+) : (.+)$", block, flags=re.M))
    require([names[n] for n in ("translations", "positivity")] == EXPECTED, "old inputs")
    use = code.split("theorem lattice_facts ", 1)[1].split("\n\n", 1)[0]
    for n in ("translations", "positivity"):
        require("h."+n in use, "source use "+n)
    end = re.search(r": (FieldNodes\.LatticeFacts P E) := by", use)
    require(end is not None, "target")
    return [names[n] for n in NAMES]+[end.group(1)]


def main():
    local = proposition()
    require(all(item not in local for item in EXPECTED), "two older inputs reintroduced")
    controls = 0
    for folder in SECTORS:
        inputs = record(folder)
        require(local == inputs, f"interface {folder} {local!r} {inputs!r}")
        for n in range(len(NAMES)):
            require(local != inputs[:n]+inputs[n+1:], "dropped field")
            controls += 1
    print(f"PASS {len(SECTORS)} archived interfaces, {len(NAMES)} retained premises, "
          f"one common target, {controls} single-field deletions detected")


if __name__ == "__main__":
    main()
