#!/usr/bin/env python3
"""Independent analytic replay of the exact staple packet.

This does not import the author's verifier.  It uses direct symbolic
derivatives of the radial series, then matches complete coefficients to
Haar moments.  No physical source integral is evaluated.
"""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import factorial
from pathlib import Path
import argparse

import sympy as sp


HERE = Path(__file__).resolve().parent
CHECKS = defaultdict(int)


def check(group, value):
    CHECKS[group] += 1
    assert bool(value), (group, CHECKS[group])


def powers_up_to(degree):
    return [powers for powers in product(range(degree + 1), repeat=4)
            if sum(powers) <= degree]


def sphere_moment(powers):
    if any(degree % 2 for degree in powers):
        return sp.S.Zero
    halves = [degree // 2 for degree in powers]
    return (sp.prod(sp.rf(sp.Rational(1, 2), degree) for degree in halves)
            / sp.rf(2, sum(halves)))


def run():
    for period in (9, 12):
        selected = {point for point in product(range(period), repeat=4)
                    if (point[1] + point[2] + point[3]) % 3 == 0}
        check("independent_periodic_incidence", len(selected) == period ** 4 // 3)
        incident = set()
        for point in selected:
            for spatial_direction in (1, 2, 3):
                positive_neighbour = list(point)
                positive_neighbour[spatial_direction] = (positive_neighbour[spatial_direction] + 1) % period
                negative_neighbour = list(point)
                negative_neighbour[spatial_direction] = (negative_neighbour[spatial_direction] - 1) % period
                check("independent_periodic_incidence", tuple(positive_neighbour) not in selected)
                check("independent_periodic_incidence", tuple(negative_neighbour) not in selected)
                incident.add((point, spatial_direction))
                incident.add((tuple(negative_neighbour), spatial_direction))
        check("independent_periodic_incidence", len(incident) == 2 * period ** 4)

    variables = sp.symbols("v0:4")
    norm_square = sum(variable ** 2 for variable in variables)
    radial = sum((norm_square ** degree / (4 ** degree * factorial(degree) * factorial(degree + 1))
                  for degree in range(6)), sp.S.Zero)
    tests = powers_up_to(4)
    for source_power in powers_up_to(6):
        expression = radial
        for variable, degree in zip(variables, source_power):
            expression = sp.diff(expression, variable, degree)
        coefficients = sp.Poly(expression, *variables).as_dict()
        for exponential_power in tests:
            target = sphere_moment(tuple(first + second for first, second
                                         in zip(source_power, exponential_power)))
            target /= sp.prod(factorial(degree) for degree in exponential_power)
            check("independent_entire_derivative_tensor",
                  coefficients.get(exponential_power, 0) == target)

    # Quaternion polynomial quotient independence: Laplacian F = F.
    defect = sp.expand(sum(sp.diff(radial, variable, 2) for variable in variables) - radial)
    defect_coefficients = sp.Poly(defect, *variables).as_dict()
    check("quaternion_relation_and_zero_staple",
          all(sum(power) == 10 for power, value in defect_coefficients.items() if value))
    for derivative in powers_up_to(6):
        expression = radial
        for variable, degree in zip(variables, derivative):
            expression = sp.diff(expression, variable, degree)
        check("quaternion_relation_and_zero_staple",
              expression.subs(dict.fromkeys(variables, 0)) == sphere_moment(derivative))

    radius_square = Fraction(87 ** 2)
    first = (radius_square / 4) ** 193 / (factorial(193) * factorial(194))
    ratio = radius_square / (4 * 194 * 195)
    tail = first / (1 - ratio)
    check("independent_radial_interval", ratio == Fraction(2523, 50440))
    check("independent_radial_interval", tail < Fraction(1, 2 ** 250))
    # A separately reduced log: log36=4log2+2log(3/2).
    upper = Fraction(0)
    for rational, multiplier in ((Fraction(2), 96), (Fraction(3, 2), 48)):
        parameter = (rational - 1) / (rational + 1)
        first_sum = sum((2 * parameter ** (2 * degree + 1) / (2 * degree + 1)
                         for degree in range(40)), Fraction(0))
        remainder = 2 * parameter ** 81 / (81 * (1 - parameter ** 2))
        upper += multiplier * (first_sum + remainder)
    check("independent_radial_interval", upper < 87)

    staple = HERE.parent / "staple"
    paths = [staple / "exact_independent_link_integration.md",
             staple / "verify_exact_staple.py", staple / "exact_staple_certificate.json"]
    return {"reviewer": "ChatGPT, GPT-6 Astra Pro, /root/character_tail_39",
            "separate_AI_review": True, "human_or_formal_review": False,
            "input_commit": "0325a3c896573496f97788d120467392999c42d0",
            "independent_groups": dict(CHECKS), "assertion_count": sum(CHECKS.values()),
            "reviewed_sha256": {path.name: sha256(path.read_bytes()).hexdigest() for path in paths},
            "author_code_imported": False, "physical_center_evaluations": 0,
            "finding": "The stated exact method identities and scope are supported; no trajectory credit."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-certificate", action="store_true")
    arguments = parser.parse_args()
    result = run()
    target = HERE / "exact_staple_independent_review.json"
    if arguments.write_certificate:
        target.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    else:
        assert json.loads(target.read_text()) == result
    print(json.dumps({"independent_groups": len(CHECKS), "assertion_count": sum(CHECKS.values()),
                      "physical_center_evaluations": 0}))
