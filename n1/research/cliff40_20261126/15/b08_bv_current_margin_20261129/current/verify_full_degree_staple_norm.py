#!/usr/bin/env python3
"""Exact rational endpoint for the complete degree-thirteen staple functional.

This evaluates Bessel series and universal integer/rational inequalities.
It does not evaluate a physical source integral, a Haar source second moment,
a numerator endpoint, or a determinant margin. All-period monotonicity is
proved in full_degree_staple_obstruction.md, not inferred from this check.
"""

from __future__ import annotations

from fractions import Fraction
import argparse
import hashlib
import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def bessel_bounds(order: int, argument: int, terms: int = 256):
    """Positive I_order(argument) series, with rational geometric tail."""
    half_argument = Fraction(argument, 2)
    term = half_argument**order / math.factorial(order)
    lower = Fraction(0)
    for index in range(terms):
        lower += term
        term *= half_argument**2 / ((index + 1) * (index + order + 1))
    # term is now the first omitted term, indexed by `terms`.
    next_ratio = half_argument**2 / ((terms + 1) * (terms + order + 1))
    assert 0 < next_ratio < 1
    return lower, lower + term / (1 - next_ratio)


def rational_enclosure(lower: Fraction, upper: Fraction, digits: int = 24):
    scale = 10**digits
    below = (lower * scale).numerator // (lower * scale).denominator
    above_fraction = upper * scale
    above = -((-above_fraction.numerator) // above_fraction.denominator)
    assert Fraction(below, scale) <= lower <= upper <= Fraction(above, scale)
    return {'lower_integer': below, 'upper_integer': above, 'denominator': scale}


def full_degree_functional():
    radial_argument = 84
    numerator_lower = Fraction(0)
    numerator_upper = Fraction(0)
    intervals = []
    for order in range(1, 15):
        lower, upper = bessel_bounds(order, radial_argument)
        factor = Fraction(2 * order, radial_argument)
        numerator_lower += (factor * lower)**2
        numerator_upper += (factor * upper)**2
        intervals.append({'order': order, 'series_terms': 256})
    denominator_lower, denominator_upper = bessel_bounds(1, 2 * radial_argument)
    denominator_lower /= radial_argument
    denominator_upper /= radial_argument
    ratio_lower = numerator_lower / denominator_upper
    ratio_upper = numerator_upper / denominator_lower
    assert ratio_upper < Fraction(121, 144)
    return {
        'radial_argument': radial_argument,
        'complete_character_labels': list(range(14)),
        'bessel_orders': list(range(1, 15)),
        'finite_norm_squared_over_full_norm_squared': rational_enclosure(ratio_lower, ratio_upper),
        'strict_upper_bound': '121/144',
        'full_norm_denominator': 'I_1(168)/84',
        'all_series_terms_positive': True,
        'tail_enclosures_rational': True,
        'source_polynomial_was_not_evaluated': True,
    }


def exact_uniform_constants():
    # log 2 exceeds its first two positive atanh-series terms;
    # log(3/2) exceeds its first positive term.
    log2_lower = 2 * (Fraction(1, 3) + Fraction(1, 81))
    log_three_halves_lower = Fraction(2, 5)
    log36_lower = 4 * log2_lower + 2 * log_three_halves_lower
    assert log36_lower == Fraction(1444, 405) > Fraction(7, 2)
    # The parent bounds q < N^-128 and a6 >= N^-24 imply this.
    assert Fraction(6, 36**104) < Fraction(1, 48)
    assert Fraction(11, 12) + Fraction(1, 48) == Fraction(15, 16)
    # log(16/15) > 1/16 by integration of 1/x on [1,16/15].
    # Then N^4/48 > 276 log N follows from log N < N.
    assert Fraction(36**3, 48) == 972 > 276
    assert 36**4 // 3 == 559872
    # Unchanged parent q > N^-276 proof constants.
    assert 4 + 17 * 4 * 4 == 276
    exponential_four_lower = sum((Fraction(4**k, math.factorial(k)) for k in range(5)), Fraction())
    assert exponential_four_lower == Fraction(103, 3) > 34
    return {
        'log36_strict_lower_bound': '1444/405 > 7/2',
        'tail_over_full_staple_norm': '6 q / a6 < 6 N^-104 < 1/48',
        'complete_finite_staple_norm_over_a6': '<15/16',
        'period36_disjoint_staples': 559872,
        'all_period_comparison': '(15/16)^(N^4/3) < N^-276 < q',
        'endpoint_constant_36_cubed_over_48': 972,
        'logarithmic_comparisons_proved_analytically': True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-receipt', action='store_true')
    args = parser.parse_args()
    receipt = {
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit',
        'human_operator': 'Li Botao',
        'input_commit': 'de25a119e610177b1b97456b57e6f7380c62cc61',
        'exact_groups': [full_degree_functional(), exact_uniform_constants()],
        'all_original_masses_and_periods_covered_by_analytic_proof': True,
        'source_degree_cap': 13,
        'original_haar_second_moment_evaluated': False,
        'original_character_center_evaluated': False,
        'actual_signed_error_lower_bound_claimed': False,
        'positive_current_margin_obtained': False,
        'physical_endpoint_or_determinant_claimed': False,
        'new_completion_credit': 0,
        'unchanged_reviewed_score': '1011/25 = 40.44',
        'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    receipt_file = ROOT / 'full_degree_staple_norm_receipt.json'
    if args.write_receipt:
        receipt_file.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    else:
        assert json.loads(receipt_file.read_text()) == receipt
    print(json.dumps({'passed': True, 'exact_groups': 2, 'ratio_squared_interval': receipt['exact_groups'][0]['finite_norm_squared_over_full_norm_squared'], 'all_period_scope': '3 divides N, N >= 36, beta_N=4 log N, |m|<=1/2592', 'physical_integrals_evaluated': 0, 'completion_credit': 0}, sort_keys=True))


if __name__ == '__main__':
    main()
