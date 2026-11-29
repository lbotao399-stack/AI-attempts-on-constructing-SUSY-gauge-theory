#!/usr/bin/env python3
"""Exact structured-character method checks, never a physical endpoint test.

No floating-point value enters an assertion.  Bessel coefficients at the
actual beta_36 are enclosed by positive rational series, including the
positive remainder.  The one-link fixture is the complete auxiliary source
family provided by the companion tensor packet, not the original lattice.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import importlib.util
import json
from math import factorial
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
ASSERTIONS = 0
GROUPS = []


def require(condition):
    global ASSERTIONS
    ASSERTIONS += 1
    assert bool(condition)


def rational(value):
    value = sp.Rational(value)
    return Fraction(int(value.p), int(value.q))


def ceil_fraction(value):
    return -((-value.numerator) // value.denominator)


def floor_fraction(value):
    return value.numerator // value.denominator


def decimal_enclosure(first, second, places=18):
    scale = 10 ** places
    lower = floor_fraction(first * scale)
    upper = ceil_fraction(second * scale)
    return {"integer_lower": lower, "integer_upper": upper,
            "common_denominator": str(scale)}


def log_rational_bounds(value, terms=50):
    """2 atanh((x-1)/(x+1)); upper bound includes every omitted term."""
    value = Fraction(value)
    parameter = (value - 1) / (value + 1)
    require(0 < parameter < 1)
    lower = 2 * sum((parameter ** (2 * j + 1) / (2 * j + 1)
                     for j in range(terms)), Fraction(0))
    remainder = (2 * parameter ** (2 * terms + 1)
                 / ((2 * terms + 1) * (1 - parameter ** 2)))
    return lower, lower + remainder


def beta36_bounds():
    log2 = log_rational_bounds(2)
    log_three_halves = log_rational_bounds(Fraction(3, 2))
    lower = 16 * log2[0] + 8 * log_three_halves[0]
    upper = 16 * log2[1] + 8 * log_three_halves[1]
    scale = 10 ** 32
    return (Fraction(floor_fraction(lower * scale), scale),
            Fraction(ceil_fraction(upper * scale), scale))


@lru_cache(None)
def character_coefficients(number):
    """Coefficients of the dimension-(number+1) SU(2) character in x."""
    if number == 0:
        return {0: sp.Integer(1)}
    if number == 1:
        return {1: sp.Integer(2)}
    output = {}
    for degree, coefficient in character_coefficients(number - 1).items():
        output[degree + 1] = output.get(degree + 1, 0) + 2 * coefficient
    for degree, coefficient in character_coefficients(number - 2).items():
        output[degree] = output.get(degree, 0) - coefficient
    return {degree: coefficient for degree, coefficient in output.items() if coefficient}


@lru_cache(None)
def haar_moment(powers):
    if any(power % 2 for power in powers):
        return sp.S.Zero
    halves = tuple(power // 2 for power in powers)
    return sp.Rational(sp.prod(factorial(2 * half) for half in halves),
                       4 ** sum(halves) * factorial(sum(halves) + 1)
                       * sp.prod(factorial(half) for half in halves))


def character_inner_product(first, second):
    return sum((a * b * haar_moment((j + k, 0, 0, 0))
                for j, a in character_coefficients(first).items()
                for k, b in character_coefficients(second).items()), sp.S.Zero)


def character_group():
    x, beta = sp.symbols("x beta")
    for first in range(17):
        for second in range(17):
            require(character_inner_product(first, second) == (first == second))
    # This calculation uses the Bessel recurrence to eliminate I_2,I_3,...
    # and checks the finite force defect as a rational symbolic identity.
    bessel = [sp.Symbol("I0"), sp.Symbol("I1")]
    for index in range(1, 15):
        bessel.append(sp.expand(bessel[index - 1] - 2 * index / beta * bessel[index]))
    characters = [sum((coefficient * x ** degree for degree, coefficient
                       in character_coefficients(number).items()), sp.S.Zero)
                  for number in range(15)]
    for cutoff in range(13):
        finite = sum((2 * (number + 1) / beta * bessel[number + 1]
                      * characters[number] for number in range(cutoff + 1)), sp.S.Zero)
        boundary = (bessel[cutoff + 1] * sp.diff(characters[cutoff + 1], x)
                    + bessel[cutoff + 2] * sp.diff(characters[cutoff], x))
        require(sp.expand(sp.diff(finite, x) - beta * finite + boundary) == 0)
    for number in range(1, 15):
        derivative = sp.diff(characters[number], x)
        require(derivative.subs(x, 1) == sp.Rational(number * (number + 1) * (number + 2), 3))
        recurrence = 2 * sum(((j + 1) * characters[j]
                              for j in range(number - 1, -1, -2)), sp.S.Zero)
        require(sp.expand(derivative - recurrence) == 0)
    GROUPS.append({"name": "exact_character_orthogonality_and_force_boundary",
                   "character_pairs": 289, "finite_force_cutoffs": 13})


@lru_cache(None)
def wilson_character_interval(number, terms=100):
    """Coefficient of tr_(number/2) at beta36; full rational enclosure."""
    lower_beta, upper_beta = beta36_bounds()
    # 2(n+1)e^-beta I_(n+1)/beta =
    # (n+1)36^-4 sum beta^(2r+n)/(2^(2r+n)r!(r+n+1)!).
    factor = Fraction(number + 1, 36 ** 4)
    def term(beta, order):
        return (beta ** (2 * order + number)
                / (2 ** (2 * order + number) * factorial(order)
                   * factorial(order + number + 1)))
    lower = factor * sum((term(lower_beta, order) for order in range(terms)), Fraction(0))
    upper = factor * sum((term(upper_beta, order) for order in range(terms)), Fraction(0))
    first_omitted = factor * term(upper_beta, terms)
    ratio = upper_beta ** 2 / (4 * (terms + 1) * (terms + number + 2))
    require(0 < ratio < 1)
    return lower, upper + first_omitted / (1 - ratio)


def tail_upper(cutoff, terms=50):
    beta = beta36_bounds()[1]
    n = cutoff + 2
    ratio = beta * (n + 1) / (2 * n ** 2)
    require(ratio < 1)
    first = n * wilson_character_interval(cutoff + 1, terms)[1]
    return first / (1 - ratio)


def tail_group():
    lower, upper = beta36_bounds()
    cutoff_lower = ceil_fraction(16 * lower) - 2
    cutoff_upper = ceil_fraction(16 * upper) - 2
    require(cutoff_lower == cutoff_upper == 228)
    bound = tail_upper(228)
    require(bound < Fraction(1, 36 ** 128))
    require(12 * 36 ** 4 * bound < Fraction(1, 36 ** 123))
    # For all N>=36 these constants are the exact ones used in the proof.
    require(Fraction(17, 512) < Fraction(1, 16))
    require(Fraction(9248, 15) <= 36 ** 2)
    GROUPS.append({"name": "prescribed_beta36_character_tail",
                   "cutoff": 228,
                   "beta36": decimal_enclosure(lower, upper, 30),
                   "one_plaquette_tail_strictly_below": "36^-128",
                   "two_history_weight_error_strictly_below": "36^-123",
                   "computed_one_plaquette_upper": decimal_enclosure(Fraction(0), bound, 250)})


def load_fixture():
    path = HERE.parent / "tensor" / "structured_haar.py"
    specification = importlib.util.spec_from_file_location("structured_character_fixture", path)
    module = importlib.util.module_from_spec(specification)
    specification.loader.exec_module(module)
    return path, module


def class_coefficients(polynomial, domain):
    degree = max((sum(powers) for powers in polynomial), default=0)
    output = {}
    for number in range(degree + 3):
        value = sum((domain.to_sympy(coefficient) * character_value
                     * haar_moment((powers[0] + character_degree,) + powers[1:])
                     for powers, coefficient in polynomial.items()
                     for character_degree, character_value
                     in character_coefficients(number).items()), sp.S.Zero)
        value = sp.expand(value)
        if number > degree:
            require(value == 0)
        if value:
            output[number] = value
    return degree, output


def integrated_interval(coefficients, cutoff=None):
    first = Fraction(0)
    second = Fraction(0)
    for number, coefficient in coefficients.items():
        if cutoff is not None and number > cutoff:
            continue
        require(sp.im(coefficient) == 0)
        coefficient = rational(coefficient)
        interval = wilson_character_interval(number)
        if coefficient < 0:
            interval = interval[::-1]
        first += coefficient * interval[0]
        second += coefficient * interval[1]
    require(first <= second)
    return first, second


def product_interval(first, second):
    values = [a * b for a in first for b in second]
    return min(values), max(values)


def difference_interval(first, second):
    return first[0] - second[1], first[1] - second[0]


def fixture_group():
    fixture_path, fixture = load_fixture()
    polynomials = fixture.fixture_polynomials()
    sources = {}
    intervals = {}
    degrees = []
    for name, polynomial in polynomials.items():
        degree, coefficients = class_coefficients(polynomial, fixture.QQ_I)
        require(all(number % 2 == 0 for number in coefficients))
        intervals[name] = integrated_interval(coefficients)
        sources[name] = {"degree": degree,
                         "character_coefficients": {str(k): str(v) for k, v in coefficients.items()},
                         "weighted_interval": decimal_enclosure(*intervals[name])}
        degrees.append(degree)
    require(max(degrees) == 6)
    bilinears = {}
    for first, second in fixture.THIRTEEN_PAIRS:
        polynomial = polynomials[first] * fixture.conjugate(polynomials[second])
        degree, coefficients = class_coefficients(polynomial, fixture.QQ_I)
        require(degree <= 12)
        require(coefficients.get(0, 0) == fixture.haar_pair(polynomials[first], polynomials[second]))
        # The complete complex spinor/source computation is retained.
        # Reality is checked, rather than inferred from positivity.
        require(all(sp.im(value) == 0 for value in coefficients.values()))
        interval = integrated_interval(coefficients)
        bilinears[first + "__" + second] = {
            "degree": degree,
            "character_coefficients": {str(k): str(v) for k, v in coefficients.items()},
            "weighted_interval": decimal_enclosure(*interval)}
    require(len(bilinears) == 13)
    current = intervals["fixture_c2"]
    require(current[0] > 0)
    numerator = difference_interval(
        product_interval(intervals["fixture_s2"], intervals["fixture_tau1"]),
        product_interval(intervals["fixture_s1"], intervals["fixture_tau2"]))
    determinant = difference_interval(
        product_interval(intervals["fixture_c1"], intervals["fixture_tau2"]),
        product_interval(intervals["fixture_c2"], intervals["fixture_tau1"]))
    require(determinant[0] > 0)
    require(numerator[0] > 3 * determinant[1])
    require(numerator[1] < 4 * determinant[0])
    # The auxiliary one-link center can test the current stopping condition.
    # Its actual source character integral terminates at six, but we also
    # apply the universal coefficient tail bound to the same full c2 norm.
    current_norm_square = rational(fixture.haar_pair(polynomials["fixture_c2"], polynomials["fixture_c2"]))
    chosen_cutoff = None
    for cutoff in range(6, 101):
        if beta36_bounds()[1] * (cutoff + 3) >= 2 * (cutoff + 2) ** 2:
            continue
        omitted = tail_upper(cutoff)
        if current[0] ** 2 > omitted ** 2 * current_norm_square:
            chosen_cutoff = cutoff
            break
    require(chosen_cutoff is not None)
    # A rational square-root upper bound gives a simple outward lower bound.
    norm_upper = ceil_fraction(current_norm_square)
    from math import isqrt
    norm_upper = isqrt(norm_upper) + 1
    omitted = tail_upper(chosen_cutoff)
    lower_current_from_tail = current[0] - omitted * norm_upper
    # If the rounded square-root bound is too crude, increase the cutoff.
    while lower_current_from_tail <= 0:
        chosen_cutoff += 1
        omitted = tail_upper(chosen_cutoff)
        lower_current_from_tail = current[0] - omitted * norm_upper
    require(lower_current_from_tail > 0)
    GROUPS.append({"name": "complete_auxiliary_one_link_character_contraction",
                   "fixture_source_sha256": hashlib.sha256(fixture_path.read_bytes()).hexdigest(),
                   "physical_original_lattice_evaluations": 0,
                   "mass": "0", "coupling": "beta_36=4 log 36",
                   "sources": sources, "thirteen_weighted_bilinears": bilinears,
                   "source_character_bandwidth": 6,
                   "bilinear_character_bandwidth": 12,
                   "auxiliary_numerator_interval": decimal_enclosure(*numerator),
                   "auxiliary_determinant_interval": decimal_enclosure(*determinant),
                   "auxiliary_ratio_strict_bounds": ["3", "4"],
                   "auxiliary_current_stopping_cutoff": chosen_cutoff,
                   "auxiliary_current_lower_bound_from_same_Haar_norm":
                   decimal_enclosure(lower_current_from_tail, current[1]),
                   "interpretation": "complete local Pfaffian/source method check, not a physical separated-current endpoint"})


def current_gram_group():
    # Exact signed two-history example checks the Cauchy matrix form without
    # pretending that the finite weight difference has a fixed sign.
    values = sp.Matrix([[1, 2], [-3, 1], [2, -4]])
    measure = sp.diag(sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 6))
    signed_weight_error = sp.Matrix([sp.Rational(2, 5), -sp.Rational(1, 2), sp.Rational(1, 3)])
    gram = values.T * measure * values
    error = values.T * measure * signed_weight_error
    error_norm = (signed_weight_error.T * measure * signed_weight_error)[0]
    remainder = error_norm * gram - error * error.T
    require(gram[0, 1] != 0)
    require(remainder[0, 0] >= 0 and remainder[1, 1] >= 0)
    require(remainder.det() >= 0)
    require(error_norm <= sp.Rational(1, 4))
    GROUPS.append({"name": "signed_weight_error_shared_Gram",
                   "Gram": [[str(x) for x in row] for row in gram.tolist()],
                   "error": [str(x) for x in error],
                   "positive_semidefinite_remainder_determinant": str(remainder.det())})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-certificate", action="store_true")
    parser.add_argument("--core-only", action="store_true")
    arguments = parser.parse_args()
    character_group()
    tail_group()
    current_gram_group()
    if not arguments.core_only:
        fixture_group()
    result = {"author": "ChatGPT, GPT-6 Astra Pro, /root/character_tail_39",
              "input_commit": "0325a3c896573496f97788d120467392999c42d0",
              "proof_sha256": hashlib.sha256((HERE / "structured_character_tail.md").read_bytes()).hexdigest(),
              "group_count": len(GROUPS), "internal_assertions": ASSERTIONS,
              "groups": GROUPS,
              "physical_endpoint_values": 0, "new_completion_credit": "0"}
    serialized = json.dumps(result, indent=2, sort_keys=True) + "\n"
    target = HERE / "structured_character_certificate.json"
    if arguments.write_certificate:
        target.write_text(serialized)
    elif not arguments.core_only:
        assert json.loads(target.read_text()) == result, "recorded certificate differs from replay"
    print(json.dumps({"group_count": len(GROUPS), "internal_assertions": ASSERTIONS,
                      "physical_endpoint_values": 0, "accepted_increment": "0"}))


if __name__ == "__main__":
    main()
