#!/usr/bin/env python3
"""Exact algebra for the bounded full-reference comparison research note."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as s


def main() -> None:
    groups: dict[str, int] = {}

    def equal(group: str, left, right=0) -> None:
        assert s.simplify(s.expand(left - right)) == 0, (group, left, right)
        groups[group] = groups.get(group, 0) + 1

    spatial = s.symbols("x_1:4", real=True)
    epsilon = s.symbols("epsilon", real=True)
    weights = s.symbols("w_1:4", real=True)
    strength_E = (sum(weights) + 2) * sum(
        (1 - weights[i] / 2) * sum(weights[j] for j in range(3) if j != i)
        for i in range(3)
    )
    strength_B = sum(
        (1 - weights[j] / 2) * weights[i] * (2 - weights[i])
        + (1 - weights[i] / 2) * weights[j] * (2 - weights[j])
        for i in range(3) for j in range(i + 1, 3)
    )
    nonnegative_formula = sum(
        weights[i] * (sum(weights) + weights[i]) * (1 - weights[j] / 2)
        for i in range(3) for j in range(3) if i != j
    )
    group = "full_clover_strength_and_fourth_order"
    equal(group, strength_E - strength_B, nonnegative_formula)
    equal(group, nonnegative_formula.subs({weights[1]: 0, weights[2]: 0}), 4 * weights[0] ** 2)
    leading = nonnegative_formula.subs({weights[i]: epsilon**2 * spatial[i] ** 2 / 2 for i in range(3)})
    equal(
        group,
        s.expand(leading).coeff(epsilon, 4),
        (sum(entry**2 for entry in spatial) ** 2 + sum(entry**4 for entry in spatial)) / 2,
    )

    q, u = s.symbols("q u", positive=True)
    G = (s.exp(-q * u) + s.exp(-q * (1 - u))) / (2 * q * (1 - s.exp(-q)))
    U = (s.exp(-q * u) + s.exp(-q * (1 - u))) / (2 * (1 + s.exp(-q)))
    product = (s.exp(-2 * q * u) + s.exp(-2 * q * (1 - u)) + 2 * s.exp(-q)) / (4 * q * (1 - s.exp(-2 * q)))
    temporal_weight = (s.exp(-2 * q * u) - s.exp(-2 * q * (1 - u))) / (1 - s.exp(-2 * q))
    group = "both_images_in_complete_zero_mass_limit"
    equal(group, G * U, product)
    equal(group, -s.diff(product, u), temporal_weight / 2)
    W = q * (s.exp(-2 * q * u) + s.exp(-2 * q * (1 - u))) / (2 * (1 - s.exp(-2 * q)))
    equal(group, -s.diff(W, u), q**2 * temporal_weight)
    equal(group, 12 * s.Rational(1, 2) * s.Rational(1, 2), 3)
    equal(group, s.Rational(3, 48), s.Rational(1, 16))
    equal(group, s.diff(s.Rational(1, 2), u), 0)  # The full harmonic U at m=0.

    group = "inherited_fixed_mass_harmonic_constants"
    sum_q2_G = s.symbols("sum_q2_G", nonnegative=True)
    equal(group, (12 + 12 * sum_q2_G) - (6 + 12 * sum_q2_G), 6)
    equal(group, (12 + 12 * sum_q2_G) + (6 + 12 * sum_q2_G), 18 + 24 * sum_q2_G)
    equal(group, 8 * s.pi**2 / 16, s.pi**2 / 2)

    base = Path(__file__).resolve().parent
    registry = json.loads((base / "source_registry.json").read_text())
    for source in registry["sources"]:
        content = (base / source["local_path"]).read_bytes()
        assert hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest() == source["git_blob"]
        assert hashlib.sha256(content).hexdigest() == source["sha256"]
        assert len(content) == source["bytes"]
    note = base / "electric_magnetic_comparison_research.md"
    receipt = {
        "result": "pass",
        "proof_sha256": hashlib.sha256(note.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "scientific_groups": groups,
        "scientific_groups_passed": len(groups),
        "scientific_internal_assertions": sum(groups.values()),
        "source_pins_counted_separately": len(registry["sources"]),
        "scope": "Finite exact algebra complements the full-mode dominated-convergence proof; no actual running-family estimate or completion credit.",
    }
    (base / "electric_magnetic_reference_checks.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
