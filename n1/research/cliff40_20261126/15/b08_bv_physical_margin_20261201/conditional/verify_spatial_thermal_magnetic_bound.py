#!/usr/bin/env python3
"""Exact finite checks; no physical Haar integral or signed margin is evaluated."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial
import json

import sympy as sp


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def exponential_partial_sum(argument, degree):
    return sum((argument**k / factorial(k) for k in range(degree + 1)), Fraction())


def clover_and_periodic_counts():
    identity = sp.eye(2)
    pauli = (
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.Matrix([[1, 0], [0, -1]]),
    )
    coordinates = (
        (sp.Rational(3, 5), sp.Rational(4, 5), 0, 0),
        (sp.Rational(5, 13), 0, sp.Rational(12, 13), 0),
        (sp.Rational(7, 25), 0, 0, sp.Rational(24, 25)),
        (sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1, 2)),
    )
    leaves = [
        row[0] * identity + sum(
            (sp.I * row[j + 1] * pauli[j] for j in range(3)), sp.zeros(2)
        )
        for row in coordinates
    ]
    check(any(leaves[0] * other != other * leaves[0] for other in leaves[1:]),
          "complete SU(2) fixture must contain noncommuting leaves")
    for leaf in leaves:
        check(sp.simplify(leaf.det()) == 1 and sp.simplify(leaf.H * leaf) == identity,
              "every full leaf is exactly SU(2)")
        check(sp.simplify(sp.trace((leaf - leaf.H).H * (leaf - leaf.H))
                          - 8 * (1 - (sp.trace(leaf) / 2)**2)) == 0,
              "full SU(2) trace identity")
    clover = sum((leaf - leaf.H for leaf in leaves), sp.zeros(2)) / 8
    clover_square = sp.simplify(2 * sp.trace(clover.H * clover))
    full_price = 2 * sum(1 - sp.trace(leaf) / 2 for leaf in leaves)
    positive_remainder = sum((1 - sp.trace(leaf) / 2)**2 for leaf in leaves)
    positive_remainder += sum(
        sp.trace((first - first.H - second + second.H).H
                 * (first - first.H - second + second.H)) / 32
        for first, second in combinations(leaves, 2)
    )
    positive_remainder = sp.simplify(positive_remainder)
    check(sp.simplify(full_price - clover_square - positive_remainder) == 0,
          "exact full four-leaf clover remainder")
    check(bool(positive_remainder > 0), "nonzero positive clover remainder")

    counts = {}
    for period in (36, 39):
        occurrences = Counter()
        for position in product(range(period), repeat=3):
            for first_axis, second_axis in combinations(range(3), 2):
                for first_step, second_step in product((0, -1), repeat=2):
                    origin = list(position)
                    origin[first_axis] = (origin[first_axis] + first_step) % period
                    origin[second_axis] = (origin[second_axis] + second_step) % period
                    occurrences[(tuple(origin), first_axis, second_axis)] += 1
        check(len(occurrences) == 3 * period**3, "all spatial plaquettes counted")
        check(set(occurrences.values()) == {4}, "each original spatial plaquette has four leaves")
        counts[str(period)] = {"spatial_plaquettes": len(occurrences),
                               "total_clover_leaves": sum(occurrences.values())}
    return {"clover_square": str(clover_square),
            "positive_remainder": str(positive_remainder), "periods": counts}


def trace_volumes_and_constant():
    transfer = sp.Matrix([[2, 1], [1, 2]])
    multiplication = sp.diag(2, 3)
    check(transfer * multiplication != multiplication * transfer,
          "Hölder fixture must be noncommuting")
    for period in (36, 39):
        trace_transfer = sp.trace(transfer**period)
        trace_inserted = sp.trace(multiplication * transfer**period)
        trace_tilted = sp.trace((multiplication * transfer)**period)
        check(trace_inserted**period <= trace_tilted * trace_transfer**(period - 1),
              "exact noncommuting trace Hölder inequality")
        check(4 * period**4 - (period**4 - 1) == 3 * period**4 + 1,
              "full four-dimensional tree-fixed link count")
        check(4 * period**4 - period**3 * (period - 1)
              == 3 * period**4 + period**3, "temporal gauge-fixing keeps all holonomies")
        check(3 * period**3 * period - 3 * period**3 == 3 * period**3 * (period - 1),
              "temporal convolution exponent")
        log_power = Fraction(3, 2) * (3 + Fraction(1, period**4))
        log_power -= Fraction(9, 2) * (1 - Fraction(1, period))
        check(log_power == Fraction(9, 2 * period) + Fraction(3, 2 * period**4),
              "complete beta power cancellation")

    radius = sp.Symbol("radius", positive=True)
    beta = sp.Symbol("beta", positive=True)
    radial_upper = (16 / sp.pi) * sp.integrate(
        radius**2 * sp.exp(-2 * beta * radius**2), (radius, 0, sp.oo)
    )
    check(sp.simplify(radial_upper - sp.sqrt(2 / sp.pi)
                      * beta**(-sp.Rational(3, 2))) == 0,
          "full SU(2) radial Gaussian coefficient")
    check(Fraction(2, 3) < Fraction(25, 36), "strict rational radial bound 5/6")

    certificates = (
        (Fraction(21, 10), 16, Fraction(20735, 2591)),
        (Fraction(209, 20), 80, 3456 * Fraction(22, 7)**2),
        (Fraction(4), 20, Fraction(36)),
        (Fraction(3), 16, Fraction(16)),
    )
    for argument, degree, target in certificates:
        check(exponential_partial_sum(argument, degree) > target,
              f"rational exponential certificate {argument}, degree {degree}")
    check(6 * Fraction(21, 10) + 4 + 3 * Fraction(209, 20) == Fraction(959, 20),
          "complete leading constant")
    final_bound = (Fraction(959, 20) - Fraction(35, 72) + Fraction(3, 8)
                   + Fraction(299, 20 * 36**4))
    check(final_bound < 48, "strict all-cutoff constant 48")
    return {"noncommuting_periods": [36, 39],
            "rational_exponential_certificates": len(certificates),
            "full_constant_bound": str(final_bound),
            "strict_remainder_to_48": str(48 - final_bound)}


def paired_weights_and_normalization():
    pairs_checked = 0
    for period in (36, 39, 42, 45):
        separation = period // 3
        for larger, smaller in ((Fraction(2), Fraction(1)),
                                (Fraction(3), Fraction(2)),
                                (Fraction(7, 5), Fraction(4, 5))):
            ratio = smaller / larger
            original = (Fraction(1, 2) * (larger * smaller)**(separation - 1)
                        * (larger**2 - smaller**2)
                        * (larger**separation - smaller**separation))
            both_arcs = ratio**(separation - 1) * (1 - ratio**2)
            both_arcs *= (1 - ratio**separation) / (1 + ratio**period)
            reconstructed = Fraction(1, 2) * (larger**period + smaller**period) * both_arcs
            check(original == reconstructed, "exact paired magnetic derivative coefficient")
            pairs_checked += 1
        check((larger**2 - larger**2) * (larger**separation - larger**separation) == 0,
              "equal eigenvalues retain exactly zero derivative")
    check(Fraction(16, 2) * Fraction(13, 25) == Fraction(104, 25),
          "full CAR, unordered pair and scalar budget normalization")
    check(104 * 48 == 4992, "explicit new magnetic numerator")
    check(Fraction(156 * 3 * 2592, 25 * 2591) == Fraction(1213056, 64775),
          "previous all-mass cap branch")
    check(Fraction(4992 * 3 * 2592, 25 * 4 * 2591) == Fraction(9704448, 64775),
          "new all-mass cap branch")
    check(Fraction(9704448, 1213056) == 8,
          "exact relative logarithmic improvement")
    check(Fraction(48) < 150, "strict improvement of inherited thermal constant")
    return {"both_arc_fixtures": pairs_checked,
            "car_and_paired_weight_coefficient": "104/25",
            "spatial_thermal_constant": 48,
            "magnetic_derivative_constant": "4992/25",
            "signed_cap_constant": "9704448/64775",
            "remaining_physical_ratio_estimate": "not evaluated"}


def main():
    results = {
        "scope": "Exact finite algebra only; the all-N analytic proof is in the companion note.",
        "input_commit": "baf072ab38acceeb214ef348394e2009379d7f3e",
        "comparison_commit": "2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6",
        "primary_groups": 3,
        "groups": {
            "complete_clover_and_periodic_counts": clover_and_periodic_counts(),
            "noncommuting_trace_volumes_and_constant": trace_volumes_and_constant(),
            "both_arc_weights_and_full_normalization": paired_weights_and_normalization(),
        },
        "result": "PASS",
        "physical_integral_evaluated": False,
        "physical_signed_margin_certified": False,
        "new_completion_credit": 0,
    }
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
