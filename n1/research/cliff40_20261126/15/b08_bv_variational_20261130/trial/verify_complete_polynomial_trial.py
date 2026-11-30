#!/usr/bin/env python3
"""Exact complete transfer-polynomial trial and magnetic moment certificate.

Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
One joined primary exact group. No physical spectral or source values assigned.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys

import sympy as sp

HERE = Path(__file__).resolve().parent
INPUT = "dd7e11c123c06a6d04a54d472648f33054741565"
TREE = "5c256ff2f6a82e277b54bfe3851b45d70871029d"
RECEIPT = HERE / "complete_polynomial_trial_receipt.json"
PROOF = HERE / "complete_polynomial_trial.md"
PROVENANCE = HERE / "source_provenance.json"


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def file_binding(path):
    raw = path.read_bytes()
    return {"path": path.relative_to(HERE).as_posix(),
            "bytes": len(raw), "sha256": sha256(raw), "git_blob": git_blob(raw)}


def clean(terms):
    return {word: Fraction(value) for word, value in terms.items() if value}


def add(*terms):
    result = {}
    for item in terms:
        for word, value in item.items():
            result[word] = result.get(word, Fraction(0)) + value
    return clean(result)


def scale(terms, factor):
    return clean({word: factor * value for word, value in terms.items()})


def polynomial_product(first, second):
    result = {}
    for (a, b), left in first.items():
        for (c, d), right in second.items():
            word = (a + c, b + d)
            result[word] = result.get(word, Fraction(0)) + left * right
    return clean(result)


def commutator_polynomial(terms):
    result = {}
    for (a, b), value in terms.items():
        result[(a + 1, b)] = result.get((a + 1, b), Fraction(0)) + value
        result[(a, b + 1)] = result.get((a, b + 1), Fraction(0)) - value
    return clean(result)


def canonical_complete_trace(word):
    """Only cyclicity is used; L and R are the two entire source columns."""
    assert word.count("L") == word.count("R") == 1
    start = word.index("L")
    rotated = word[start:] + word[:start]
    other = rotated.index("R")
    assert set(rotated[1:other] + rotated[other + 1:]).issubset({"T"})
    after_left = other - 1
    before_left = len(rotated) - other - 1
    return before_left, after_left


def sewn_trace(before, between, left, right):
    result = {}
    for (left_before, left_after), first in left.items():
        for (right_before, right_after), second in right.items():
            # The entire left source is adjointed, including its two
            # transfer-polynomial legs; no source factors are interchanged.
            word = (
                ["T"] * before
                + ["T"] * left_after + ["L"] + ["T"] * left_before
                + ["T"] * between
                + ["T"] * right_before + ["R"] + ["T"] * right_after
            )
            key = canonical_complete_trace(word)
            result[key] = result.get(key, Fraction(0)) + first * second
    return clean(result)


def ordinary_trace(period, cut, left, right):
    assert cut >= 2 and period - cut >= 2
    return sewn_trace(period - cut - 2, cut - 2, left, right)


def centered_derivative(period, cut, left, right):
    return add(scale(ordinary_trace(period, cut - 1, left, right), Fraction(1, 2)),
               scale(ordinary_trace(period, cut + 1, left, right), Fraction(-1, 2)))


def paired_complete_trace(terms):
    """The inherited real coherent adjoint equates the two orientations."""
    result = {}
    for (a, b), value in terms.items():
        key = tuple(sorted((a, b)))
        result[key] = result.get(key, Fraction(0)) + value
    return clean(result)


def full_two_arc_commutator(period, cut, left, right):
    assert period == 3 * cut
    first = commutator_polynomial(left)
    second = commutator_polynomial(right)
    result = {}
    for index in range(cut):
        for before, between in (
            (cut - 3 + index, 2 * cut - 3 - index),
            (cut - 2 + index, 2 * cut - 4 - index),
        ):
            assert before >= 0 and between >= 0
            result = add(result, scale(
                sewn_trace(before, between, first, second), Fraction(1, 4)))
    return result


def terms_as_json(terms):
    return [{"power_before_left_source": a,
             "power_between_complete_sources": b,
             "coefficient": str(coefficient)}
            for (a, b), coefficient in sorted(terms.items(), reverse=True)]


def spectral_polynomial(terms, first, second):
    return sp.expand(sum(sp.Rational(value.numerator, value.denominator)
                         * first ** a * second ** b
                         for (a, b), value in terms.items()))


def complete_polynomial_sewing():
    identity = {(0, 0): Fraction(1)}
    symmetric_linear = {(1, 0): Fraction(1, 2), (0, 1): Fraction(1, 2)}
    symmetric_square = {(2, 0): Fraction(1, 2), (0, 2): Fraction(1, 2)}
    two_sided = {(1, 1): Fraction(1)}
    basis = [identity, symmetric_linear, symmetric_square, two_sided]
    direction = {(2, 0): Fraction(1), (1, 1): Fraction(-2), (0, 2): Fraction(1)}
    assert direction == commutator_polynomial(commutator_polynomial(identity))
    assert direction == add(scale(symmetric_square, 2), scale(two_sided, -2))
    first, second = sp.symbols("r s", positive=True)
    r_plus_s = first + second
    expected_products = [
        1,
        r_plus_s / 2,
        (first**2 + second**2) / 2,
        first * second,
        (first**2 + 2 * first * second + second**2) / 4,
        (first**3 + first**2 * second + first * second**2 + second**3) / 4,
        (first**2 * second + first * second**2) / 2,
        (first**4 + 2 * first**2 * second**2 + second**4) / 4,
        (first**3 * second + first * second**3) / 2,
        first**2 * second**2,
    ]
    products = []
    for (i, j), expected in zip(combinations_with_replacement(range(4), 2),
                                expected_products):
        actual = polynomial_product(basis[i], basis[j])
        assert sp.expand(spectral_polynomial(actual, first, second) - expected) == 0
        products.append({"basis_pair": [i, j],
                         "complete_polynomial": str(sp.expand(expected))})

    assert polynomial_product(direction, direction) == {
        (4, 0): Fraction(1), (3, 1): Fraction(-4), (2, 2): Fraction(6),
        (1, 3): Fraction(-4), (0, 4): Fraction(1)}
    records = []
    for period in (36, 39):
        cut = period // 3
        direct_interference = centered_derivative(period, cut, direction, identity)
        expected_interference = {
            (2 * cut + 1, cut - 3): Fraction(1, 2),
            (2 * cut, cut - 2): Fraction(-1),
            (2 * cut - 2, cut): Fraction(1),
            (2 * cut - 3, cut + 1): Fraction(-1, 2),
        }
        assert direct_interference == expected_interference
        direct_norm = centered_derivative(period, cut, direction, direction)
        expected_norm = {
            (2 * cut + 3, cut - 3): Fraction(1, 2),
            (2 * cut + 2, cut - 2): Fraction(-2),
            (2 * cut + 1, cut - 1): Fraction(5, 2),
            (2 * cut - 1, cut + 1): Fraction(-5, 2),
            (2 * cut - 2, cut + 2): Fraction(2),
            (2 * cut - 3, cut + 3): Fraction(-1, 2),
        }
        assert direct_norm == expected_norm

        for i, j in combinations_with_replacement(range(4), 2):
            direct = centered_derivative(period, cut, basis[i], basis[j])
            propagated = full_two_arc_commutator(period, cut, basis[i], basis[j])
            assert paired_complete_trace(direct) == paired_complete_trace(propagated)
        for left, right in ((direction, identity), (direction, direction)):
            assert paired_complete_trace(centered_derivative(period, cut, left, right)) == (
                paired_complete_trace(full_two_arc_commutator(period, cut, left, right)))

        base = spectral_polynomial(centered_derivative(
            period, cut, identity, identity), first, second)
        base_pair = sp.expand(base + base.subs(
            {first: second, second: first}, simultaneous=True))
        closed = sp.Rational(1, 2) * (first * second) ** (cut - 3) * (
            first**2 - second**2) * (first**cut - second**cut)
        assert sp.expand(base_pair - closed) == 0
        for moment, actual in ((1, direct_interference), (2, direct_norm)):
            polynomial = spectral_polynomial(actual, first, second)
            paired = sp.expand(polynomial + polynomial.subs(
                {first: second, second: first}, simultaneous=True))
            assert sp.expand(paired - closed * (first - second)**(2 * moment)) == 0
            # Each full marked magnetic source contributes its two transfer legs.
            # Retain both thermal orientations before the complete row budget.
            middle_weight = sp.expand(paired * (first * second)**2)
            reduced = sp.expand(middle_weight.subs(first, 1))
            numerator = sp.Rational(1, 2) * second**(cut - 1) * (
                1 - second)**(2 * moment) * (1 - second**2) * (1 - second**cut)
            assert sp.expand(reduced - numerator) == 0
        records.append({
            "N": period, "t": cut,
            "all_degree_two_basis_pairs_checked": 10,
            "two_arc_terms_for_each_pair": 2 * cut,
            "smallest_original_thermal_power": cut - 3,
            "complete_interference_terms": terms_as_json(direct_interference),
            "complete_squared_direction_terms": terms_as_json(direct_norm),
            "uncombined_squared_direction_products": 9,
            "interference_total_transfer_power_including_marks": period + 2,
            "squared_direction_total_transfer_power_including_marks": period + 4,
            "original_partition_index": period,
        })
    return {
        "degree_two_basis_products": products,
        "admitted_period_checks": records,
        "explicit_direction_coefficient": "exp(-80*N**3)",
        "squared_direction_coefficient": "exp(-160*N**3)",
        "coefficient_does_not_require_a_physical_norm_evaluation": True,
        "original_T_beta_N_and_Z_N_retained": True,
        "all_common_momenta_and_full_spinors_retained": True,
        "original_source_coefficients_assigned": 0,
    }


def stationary_logarithmic_derivative(t, moment, x):
    return (-(t - 1)
            + 2 * moment * x / (1 - x)
            + 2 * x*x / (1 - x*x)
            + t * x**t / (1 - x**t)
            + 3 * t * x**(3*t) / (1 + x**(3*t)))


def scalar_value(t, moment, x):
    return x**(t-1) * (1-x)**(2*moment) * (1-x*x) * (1-x**t) / (1+x**(3*t))


def enclosing_scalar_interval(t, moment, low, high):
    lower = (low**(t-1) * (1-high)**(2*moment) * (1-high*high)
             * (1-high**t) / (1+high**(3*t)))
    upper = (high**(t-1) * (1-low)**(2*moment) * (1-low*low)
             * (1-low**t) / (1+low**(3*t)))
    return lower, upper


def complete_magnetic_moments():
    x = sp.symbols("x")
    checked = []
    for t in (12, 13):
        for moment in (1, 2):
            power = 2 * moment + 1
            full_numerator = x**(t-1) * (1-x)**(2*moment) * (1-x*x) * (1-x**t)
            coarse_numerator = 2 * x**(t-1) * (1-x)**power * (1+x**(3*t))
            positive_remainder = x**(t-1) * (1-x)**power * (
                (1-x) + (1+x) * x**t + 2*x**(3*t))
            assert sp.expand(coarse_numerator - full_numerator - positive_remainder) == 0
            polynomial = x**(t-1) * (1-x)**power
            derivative = x**(t-2) * (1-x)**(power-1) * (
                (t-1) - (t+power-1)*x)
            assert sp.expand(sp.diff(polynomial, x) - derivative) == 0
            maximizing_x = Fraction(t-1, t+power-1)
            value = maximizing_x**(t-1) * (1-maximizing_x)**power
            formula = Fraction(power**power * (t-1)**(t-1),
                               (t+power-1)**(t+power-1))
            assert value == formula
            checked.append({
                "N": 3*t, "magnetic_moment": moment,
                "positive_remainder_factorization_checked": True,
                "coarse_maximizing_x": str(maximizing_x),
                "coarse_complete_bound_times_1_plus_m": str(24*value),
                "coefficient": 24*power**power,
            })
    assert 24 * 3**3 == 648
    assert 24 * 5**5 == 75000
    endpoint_checks = []
    expected_lower = {
        1: 1169935035612154209710183967,
        2: 80733985049989808991702775,
    }
    denominator = 10**30
    for moment in (1, 2):
        low, high = Fraction(1, 2), Fraction(1)
        assert stationary_logarithmic_derivative(12, moment, low) < 0
        for _ in range(120):
            middle = (low + high) / 2
            sign = stationary_logarithmic_derivative(12, moment, middle)
            assert sign != 0
            if sign > 0:
                high = middle
            else:
                low = middle
        assert stationary_logarithmic_derivative(12, moment, low) < 0
        assert stationary_logarithmic_derivative(12, moment, high) > 0
        lower, upper = enclosing_scalar_interval(12, moment, low, high)
        floor = expected_lower[moment]
        assert Fraction(floor, denominator) < lower < upper < Fraction(floor + 1, denominator)
        # A directly evaluated point lies between the monotone-factor bounds.
        assert lower <= scalar_value(12, moment, (low + high)/2) <= upper
        endpoint_checks.append({
            "N": 36, "t": 12, "magnetic_moment": moment,
            "bisection_steps": 120,
            "stationary_x_lower": str(low), "stationary_x_upper": str(high),
            "scalar_maximum_interval": {
                "lower_numerator": floor, "upper_numerator": floor+1,
                "denominator": denominator,
            },
            "physical_upper_bound_multiplier": "12/(1+m)",
            "stationary_point_uniqueness": "Analytic monotonicity of every term in the logarithmic derivative; not a spectral claim.",
        })
    return {
        "all_N_complete_first_moment_bound":
            "648*(t-1)**(t-1)/((1+m)*(t+2)**(t+2))",
        "all_N_complete_second_moment_bound":
            "75000*(t-1)**(t-1)/((1+m)*(t+4)**(t+4))",
        "exact_finite_factor_checks": checked,
        "sharper_two_orientation_scalar_certificates": endpoint_checks,
        "both_magnetic_row_orientations_used_once": True,
        "transition_band_selected": False,
        "positive_physical_moment_lower_value_evaluated": False,
    }


def full_variational_cancellation():
    A, C, magnetic_square, electric_direction_cross, direction_square, signed_cross, u = (
        sp.symbols("A C magnetic_square electric_direction_cross direction_square signed_cross u",
                   real=True))
    trial_norm = A + 2*u*electric_direction_cross + u*u*direction_square
    trial_shifted = A + C/2 + u*electric_direction_cross + u*signed_cross/2
    excess = sp.expand(2*trial_shifted - trial_norm - magnetic_square/4)
    expected = A + C - magnetic_square/4 + u*signed_cross - u*u*direction_square
    assert sp.expand(excess - expected) == 0
    assert electric_direction_cross not in excess.free_symbols
    for sign in (1, -1):
        remainder_norm = magnetic_square/4 - sign*signed_cross + direction_square
        assert sp.expand(excess.subs(u, sign) - (A+C-remainder_norm)) == 0
    first_magnetic, second_magnetic, signed_current = sp.symbols(
        "first_magnetic second_magnetic signed_current", real=True)
    assert sp.expand(expected.subs(signed_cross, signed_current-first_magnetic) - (
        A+C-magnetic_square/4+u*signed_current-u*first_magnetic-u*u*direction_square)) == 0
    q = sp.symbols("q", real=True)
    assert sp.expand((1+q)**2 - (1+2*q+q*q)) == 0
    assert sp.expand(1-(1-q)**2 - q*(2-q)) == 0
    assert sp.expand(q-q*q - q*(1-q)) == 0
    assert sp.expand((1-q)**2 - (1-2*q+q*q)) == 0
    return {
        "full_excess": str(excess),
        "entire_electric_cross_term_cancelled": True,
        "plus_and_minus_trials_checked": True,
        "two_full_magnetic_moments_retained_in_trial_norm": True,
        "signed_current_pairing_identity": "signed_cross = signed_current - first_magnetic",
        "actual_A_divisor_in_interference_bound": True,
        "actual_c2_divisor_in_trial_norm_bound": True,
        "explicit_transfer_upper_exponent": 40,
        "explicit_trial_direction_exponent": 80,
        "explicit_squared_direction_exponent": 160,
        "positive_variational_margin_inferred": False,
        "physical_values_assigned": 0,
    }


def source_bindings():
    provenance = json.loads(PROVENANCE.read_text())
    assert provenance["input_commit"] == INPUT and provenance["input_tree"] == TREE
    assert len(provenance["sources"]) == 7
    for row in provenance["sources"]:
        raw = (HERE / row["copy"]).read_bytes()
        assert row["input_commit"] == INPUT
        assert len(raw) == row["bytes"]
        assert sha256(raw) == row["sha256"]
        assert git_blob(raw) == row["git_blob"]
    return provenance["sources"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    record = {
        "status": "passed",
        "date": "30 November 2026, America/New_York",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit",
        "human_operator": "Li Botao",
        "input_commit": INPUT, "input_tree": TREE,
        "primary_scientific_method_groups": 1,
        "diagnostic_method_groups": 0,
        "complete_polynomial_trial_and_magnetic_moment_group": {
            "complete_sewing": complete_polynomial_sewing(),
            "complete_magnetic_moments": complete_magnetic_moments(),
            "variational_cancellation": full_variational_cancellation(),
        },
        "source_bindings": source_bindings(),
        "original_input_copies_verified": 7,
        "proof": file_binding(PROOF),
        "verifier": file_binding(Path(__file__).resolve()),
        "provenance": file_binding(PROVENANCE),
        "physical_current_normalization_replaced": False,
        "both_original_thermal_arcs_retained": True,
        "full_original_source_density_and_contacts_retained": True,
        "physical_states_or_common_momenta_omitted": False,
        "physical_histories_identified": False,
        "new_physical_source_or_mass_prescription": False,
        "physical_variational_margin_certified": False,
        "physical_numerator_endpoint_certified": False,
        "physical_determinant_margin_certified": False,
        "original_admissible_small_ratio_sequence_certified": False,
        "physical_integrals_evaluated": 0,
        "new_completion_credit": 0,
        "reviewed_score": "1011/25",
        "ward_and_ledger_unchanged": True,
    }
    encoded = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if args.write_receipt:
        RECEIPT.write_text(encoded)
    else:
        assert RECEIPT.read_text() == encoded, "Frozen author receipt changed"
    sys.stdout.write(encoded)


if __name__ == "__main__":
    main()
