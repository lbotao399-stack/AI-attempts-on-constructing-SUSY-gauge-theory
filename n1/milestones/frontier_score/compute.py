"""Frontier score: progress between the canonical score and the next integer (README.md).

    F = canonical + (1/100) * sum_i weight_i * tier_i,   sum_i weight_i = 99,   tier_i in {0, 1/4, 1/2, 3/4, 1}.

F reaches canonical + 0.99 at most; the next integer is reached only by canonical acceptance in the ledger.
Run: python3 -I -B compute.py [--check]
"""

from fractions import Fraction
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
TIERS = {Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)}


def main():
    data = json.loads((HERE / "frontier_score.json").read_text())
    obs = data["obligations"]
    ids = [o["id"] for o in obs]
    assert len(ids) == len(set(ids)), "duplicate obligation id"
    total_w = sum(o["weight"] for o in obs)
    assert total_w == 99, f"weights must sum to 99, got {total_w}"
    earned = Fraction(0)
    groups = {}
    for o in obs:
        t = Fraction(str(o["tier"]))
        assert t in TIERS, f"{o['id']}: tier {o['tier']} not allowed"
        assert str(o["tier"]) in data["tiers"], f"{o['id']}: tier undefined"
        e = o["weight"] * t
        earned += e
        g = groups.setdefault(o["group"], [0, Fraction(0)])
        g[0] += o["weight"]; g[1] += e
    F = Fraction(data["canonical_score"]) + earned / 100
    print(f"canonical {data['canonical_score']}  target {data['target_milestone']}  frontier F = {float(F):.4f}  (earned {float(earned):.2f} of 99 hundredths)")
    for name, (w, e) in groups.items():
        print(f"  {name:45s} {float(e):6.2f} / {w}")
    if "--check" in sys.argv:
        assert F < data["canonical_score"] + 1
        print("check passed")


if __name__ == "__main__":
    main()
