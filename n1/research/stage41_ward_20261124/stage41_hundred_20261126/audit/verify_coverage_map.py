#!/usr/bin/env python3
"""Arithmetic and source/dependency integrity only; not a physical proof."""
import json
from fractions import Fraction
from pathlib import Path

root = Path(__file__).resolve().parent
data = json.loads((root / "coverage_map.json").read_text())
leaves = data["leaves"]
by_id = {leaf["id"]: leaf for leaf in leaves}
source_ids = {source["id"] for source in data["sources"]}
assert len(by_id) == len(leaves)
assert sum(leaf["weight"] for leaf in leaves) == 100
assert sum(leaf["credited_operational_units"] for leaf in leaves) == 36
assert all(leaf["credited_operational_units"] in (0, leaf["weight"]) for leaf in leaves)
assert all(set(leaf["source_ids"]) <= source_ids for leaf in leaves)
assert all(set(leaf["dependencies"]) <= set(by_id) for leaf in leaves)
for group in data["groups"]:
    subset = [leaf for leaf in leaves if leaf["group"] == group["id"]]
    assert sum(leaf["weight"] for leaf in subset) == group["weight"]
    assert sum(leaf["credited_operational_units"] for leaf in subset) == group["credited_operational_units"]
subtotals = {}
for leaf in leaves:
    state = leaf["publication_state"]
    subtotals[state] = subtotals.get(state, 0) + leaf["credited_operational_units"]
assert subtotals["merged_foundation"] == 20
assert subtotals["inherited_unmerged_proof"] == 3
assert subtotals["recent_unmerged_proof"] == 13
visiting, visited = set(), set()
def check_acyclic(item):
    assert item not in visiting
    if item in visited:
        return
    visiting.add(item)
    for parent in by_id[item]["dependencies"]:
        check_acyclic(parent)
    visiting.remove(item)
    visited.add(item)
for item in by_id:
    check_acyclic(item)
assert data["frozen_criterion"]["official_earned"] == 0
assert data["baseline"]["official_wilson_total_unchanged"] == 40
assert by_id["B03a"]["weight"] == 1
assert by_id["B03a"]["credited_operational_units"] == 0
slope = Fraction(245908 * 7737 - 1592 * 47809, 42 * 8615**2)
assert slope == Fraction(913239134, 1558582725)
assert slope > Fraction(1, 2)
error = 4 * 203 * Fraction(1, 20) + 2 * Fraction(1, 20)**2
assert error == Fraction(8121, 200) < 41
assert 20 * 42**4 == 62233920
assert 20 * 42**5 == 2613824640
receipt = {
    "check": "operational map arithmetic, links and dependencies",
    "status": "passed",
    "leaf_count": len(leaves),
    "total_weight": 100,
    "baseline_credited_units": 36,
    "remaining_units": 64,
    "merged_foundations": 20,
    "inherited_unmerged": 3,
    "recent_unmerged": 13,
    "slope_lower_bound": str(slope),
    "determinant_error_budget": str(error),
    "official_wilson_score": 40,
    "official_B08_earned": 0,
    "scope_limit": "This check proves no physical membership, coupled trajectory or theorem completeness.",
}
print(json.dumps(receipt, indent=2))

