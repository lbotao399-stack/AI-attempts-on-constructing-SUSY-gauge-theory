#!/usr/bin/env python3
"""Exact algebra for the conditional original-current endpoint certificate.

All test families below are algebraic error boxes, not evaluated Wilson
integrals. The arbitrary-cutoff physical comparison remains unproved.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

import sympy as sp


def minimum_on_reference_interval(expression, variable):
    """Exact minimum of a degree-at-most-two polynomial on [0,1/3]."""
    polynomial = sp.Poly(sp.expand(expression), variable)
    assert polynomial.degree() <= 2
    candidates = [sp.Rational(0), sp.Rational(1, 3)]
    if polynomial.degree() == 2 and polynomial.nth(2) > 0:
        vertex = -polynomial.nth(1) / (2 * polynomial.nth(2))
        if 0 < vertex < sp.Rational(1, 3):
            candidates.append(vertex)
    return min(sp.cancel(expression.subs(variable, point)) for point in candidates)


def verify():
    groups = []
    scalar_assertions = 0

    def record(name, condition=True):
        nonlocal scalar_assertions
        assert condition, name
        scalar_assertions += 1

    # Existing full reference sum is represented by a scalar only inside
    # this exact algebraic verifier. No physical momentum sum is truncated.
    summed_q2_G = sp.Symbol("complete_sum_q2_G", nonnegative=True)
    shape = 6 / (18 + 24 * summed_q2_G)
    electric_shape = (12 + 12 * summed_q2_G) / (18 + 24 * summed_q2_G)
    record("complete source coefficient identity",
           sp.cancel(electric_shape - (1 + shape) / 2) == 0)
    groups.append("Complete reference normalization identity")

    reference_shape = sp.Symbol("reference_shape", real=True)
    for mass_sign in (-1, 1):
        current1 = -mass_sign * reference_shape
        electric1 = -(1 + reference_shape) / 2
        electric2 = mass_sign * (1 + reference_shape) / 2
        supercurrent1 = reference_shape
        supercurrent2 = -mass_sign
        determinant = current1 * electric2 - electric1
        numerator = mass_sign * (
            supercurrent2 * electric1 - supercurrent1 * electric2
        )
        record("complete determinant identity",
               sp.expand(determinant - (1 - reference_shape**2) / 2) == 0)
        record("complete signed numerator identity",
               sp.expand(numerator - determinant) == 0)
    groups.append("Both mass signs and independent original Ward products")

    record("reference determinant floor",
           minimum_on_reference_interval(
               (1 - reference_shape**2) / 2, reference_shape
           ) == sp.Rational(4, 9))
    groups.append("Entire closed reference-shape interval")

    determinant_error = 2 * sp.Rational(1, 32) + sp.Rational(1, 32)**2
    numerator_error = sp.Rational(8, 3) / 32 + 2 * sp.Rational(1, 32)**2
    record("determinant perturbation budget",
           determinant_error == sp.Rational(65, 1024))
    record("numerator perturbation budget",
           numerator_error == sp.Rational(131, 1536))
    record("determinant lower bound",
           sp.Rational(4, 9) - determinant_error == sp.Rational(3511, 9216))
    record("numerator lower bound",
           sp.Rational(4, 9) - numerator_error == sp.Rational(1655, 4608))
    record("mass lower comparison",
           sp.Rational(4, 9) - 2 * numerator_error - determinant_error
           == sp.Rational(1939, 9216))
    record("mass upper comparison",
           sp.Rational(4, 9) - 2 * determinant_error - numerator_error
           == sp.Rational(535, 2304))
    groups.append("All linear and quadratic error constants")

    # Each expression is affine in each independent error coordinate.
    # Therefore all extrema on the full five-dimensional error box are
    # attained at its corners. The remaining reference-shape interval is
    # checked analytically by its exact polynomial extrema.
    corner_count = 0
    for mass_sign in (-1, 1):
        for errors in product((-sp.Rational(1, 32), sp.Rational(1, 32)), repeat=5):
            current1 = -mass_sign * reference_shape + errors[0]
            electric1 = -(1 + reference_shape) / 2 + errors[1]
            electric2 = mass_sign * (1 + reference_shape) / 2 + errors[2]
            supercurrent1 = reference_shape + errors[3]
            supercurrent2 = -mass_sign + errors[4]
            determinant = sp.expand(current1 * electric2 - electric1)
            numerator = sp.expand(mass_sign * (
                supercurrent2 * electric1 - supercurrent1 * electric2
            ))
            statements = {
                "determinant positive": determinant - sp.Rational(3511, 9216),
                "signed numerator positive": numerator - sp.Rational(1655, 4608),
                "mass at least half": 2 * numerator - determinant
                    - sp.Rational(1939, 9216),
                "mass at most twice": 2 * determinant - numerator
                    - sp.Rational(535, 2304),
            }
            for name, expression in statements.items():
                record(name, minimum_on_reference_interval(
                    expression, reference_shape
                ) >= 0)
            corner_count += 1
    groups.append("All 64 signed five-coordinate error corners, continuous shape interval")

    exact_endpoints = []
    for mass in (Fraction(1, 2592), Fraction(-1, 2592)):
        signed_limit = mass * (2 + mass) / (2 * (1 + mass))
        exact_endpoints.append(str(signed_limit))
    record("positive endpoint fraction", exact_endpoints[0] == "5185/13442112")
    record("negative endpoint fraction", exact_endpoints[1] == "-5183/13431744")
    record("positive endpoint half margin",
           Fraction(exact_endpoints[0]) / 2 == Fraction(5185, 26884224))
    record("negative endpoint half margin",
           Fraction(exact_endpoints[1]) / 2 == Fraction(-5183, 26863488))
    groups.append("Original signed-cap endpoint fractions")

    scale, c1, c2, t1, t2, s1, s2 = sp.symbols(
        "common_positive_scale c1 c2 tau1 tau2 s1 s2", nonzero=True
    )
    for numerator in (c1, t1, t2, s1, s2):
        record("common positive amplitude cancellation",
               sp.cancel(scale * numerator / (scale * c2) - numerator / c2) == 0)
    record("physical Ward mass invariance",
           sp.cancel(
               ((scale*s2)*(scale*t1) - (scale*s1)*(scale*t2))
               / ((scale*c1)*(scale*t2) - (scale*c2)*(scale*t1))
               - (s2*t1-s1*t2)/(c1*t2-c2*t1)
           ) == 0)
    groups.append("Exact cancellation of any common positive signal factor")

    record("two half-budgets",
           Fraction(1, 64) + Fraction(1, 64) == Fraction(1, 32))
    groups.append("Reference and actual comparison tolerance")

    # This is only a negative control for the algebraic implication:
    # endpoint signs do not exclude a common zero inside an interval.
    mass = sp.Symbol("auxiliary_mass", real=True)
    raw_numerator = mass
    raw_determinant = mass**2
    record("auxiliary opposite numerator signs",
           raw_numerator.subs(mass, -1) < 0 < raw_numerator.subs(mass, 1))
    record("auxiliary endpoint determinants positive",
           raw_determinant.subs(mass, -1) > 0
           and raw_determinant.subs(mass, 1) > 0)
    record("common zero does not define original quotient",
           sp.cancel(raw_numerator/raw_determinant) == 1/mass)
    groups.append("Admissibility limitation algebraic negative control")

    return {
        "scope": "Exact conditional ratio algebra; no interacting physical integral evaluated",
        "groups_passed": len(groups),
        "groups": groups,
        "scalar_assertions": scalar_assertions,
        "signed_error_corners": corner_count,
        "reference_shape_interval": ["0", "1/3"],
        "maximum_coordinate_error": "1/32",
        "determinant_floor": "3511/9216",
        "signed_numerator_floor": "1655/4608",
        "mass_ratio_interval": ["1/2", "2"],
        "reference_endpoint_limits": exact_endpoints,
        "positive_coupling_shape_hypotheses_proved": False,
        "actual_tuned_family_proved": False,
        "score_increment": "0",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    arguments = parser.parse_args()
    result = verify()
    target = Path(__file__).with_name("relative_current_endpoint_certificate.json")
    if arguments.write:
        target.write_text(json.dumps(result, indent=2) + "\n")
    elif target.exists():
        assert json.loads(target.read_text()) == result, "stored certificate differs"
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
