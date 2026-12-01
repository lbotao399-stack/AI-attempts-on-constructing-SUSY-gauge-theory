#!/usr/bin/env python3
"""Exact finite controls for the binary-label identities, not a QFT proof."""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import platform

import sympy as sp


def main():
    good = sp.symbols("good0:4")
    exponentials = sp.symbols("expV0:5")
    supports = ({0}, {1, 2}, {2, 3}, {0, 3}, {0, 1, 2, 3})
    assignments = list(product((0, 1), repeat=4))
    weights = {}
    gate_checks = 0
    gated_sum = sp.S.Zero
    for assignment in assignments:
        bad = {i for i, label in enumerate(assignment) if label}
        weight = sp.prod(1 - good[i] if i in bad else good[i] for i in range(4))
        weights[assignment] = weight
        term = sp.S.One
        for support, exponential in zip(supports, exponentials):
            meets_bad = bool(support & bad)
            strong = exponential if meets_bad else sp.S.One
            good_gate = sp.S.Zero if meets_bad else sp.S.One
            factor = strong * (1 + good_gate * (exponential - 1))
            assert sp.expand(factor - exponential) == 0
            gate_checks += 1
            term *= factor
        gated_sum += weight * term
    assert sp.expand(sum(weights.values()) - 1) == 0
    assert sp.expand(gated_sum - sp.prod(exponentials)) == 0

    cylinder_checks = 0
    exterior_derivative_checks = 0
    for prescription in product((-1, 0, 1), repeat=4):
        # -1 means free, 0 means prescribed good, 1 prescribed bad.
        marginal = sum(
            weight for assignment, weight in weights.items()
            if all(label == -1 or label == assignment[i]
                   for i, label in enumerate(prescription))
        )
        expected = sp.prod(
            good[i] if label == 0 else 1 - good[i]
            for i, label in enumerate(prescription) if label != -1
        )
        assert sp.expand(marginal - expected) == 0
        cylinder_checks += 1
        for i, label in enumerate(prescription):
            if label == -1:
                assert sp.expand(sp.diff(marginal, good[i])) == 0
                exterior_derivative_checks += 1

    g, e = sp.symbols("good exponential")
    discrepancy = g * e - g * (1 + g * (e - 1))
    assert sp.expand(discrepancy - g * (1 - g) * (e - 1)) == 0
    assert discrepancy.subs({g: sp.Rational(1, 2), e: 3}) == sp.Rational(1, 2)

    mean = (Fraction(1, 4) + Fraction(3, 4)) / 2
    joint = (Fraction(1, 4)**2 + Fraction(3, 4)**2) / 2
    covariance = joint - mean**2
    assert mean == Fraction(1, 2)
    assert joint == Fraction(5, 16)
    assert covariance == Fraction(1, 16)

    result = {
        "status": "PASS",
        "scope": "Exact finite soft-label algebra; no analytic QFT or convergence claim",
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "cells": 4,
        "overlapping_interaction_supports": 5,
        "binary_assignments": len(assignments),
        "exact_gate_identities": gate_checks,
        "cylinder_identities": cylinder_checks,
        "exterior_label_derivatives": exterior_derivative_checks,
        "naive_soft_gate_discrepancy_at_control": "1/2",
        "marginal_bad_probability": str(mean),
        "joint_bad_probability": str(joint),
        "marginal_label_covariance": str(covariance),
    }
    output = Path(__file__).with_name("soft_labels_certificate.json")
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
