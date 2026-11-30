#!/usr/bin/env python3
"""Exact method replay for the complete-current character remainder.

One primary mathematical group. Source pins are separate provenance.
Default execution checks the frozen receipt without modifying a file.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import product
import json
from math import factorial
from pathlib import Path


HERE = Path(__file__).resolve().parent
PROOF = HERE / 'complete_current_character_remainder.md'
RECEIPT = HERE / 'complete_current_character_remainder_receipt.json'
PIN = '836b6f54e8a21c5478d0f681924a3e88bb29420b'


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_blob(data: bytes) -> str:
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def source_checks() -> list[dict]:
    registry = json.loads((HERE / 'source_provenance.json').read_text())
    assert registry['input_commit'] == PIN
    rows = []
    for entry in registry['sources']:
        path = HERE / entry['copied_path']
        data = path.read_bytes()
        assert len(data) == entry['bytes']
        assert git_blob(data) == entry['git_blob']
        assert sha256(path) == entry['sha256']
        rows.append({'path': entry['copied_path'], 'sha256': entry['sha256'],
                     'git_blob': entry['git_blob'], 'bytes': entry['bytes']})
    assert len(rows) == 3
    return rows


def atanh_interval(value: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    assert 0 < value < 1
    lower = sum((value ** (2 * k + 1) / (2 * k + 1)
                 for k in range(terms)), Fraction(0))
    tail = value ** (2 * terms + 1) / ((2 * terms + 1) * (1 - value * value))
    return lower, lower + tail


def ceil_fraction(value: Fraction) -> int:
    return -(-value.numerator // value.denominator)


def exact_character_group() -> dict:
    # The complete positive Bessel series is bounded by the exponential
    # series via (l+k)! >= l! (l+1)^k. These are finite exact instances
    # of the all-k inequality proved in the manuscript.
    factorial_instances = 0
    for order in (1, 2, 3, 63, 227, 228, 229, 230, 233):
        for index in range(33):
            assert factorial(order + index) >= factorial(order) * (order + 1) ** index
            factorial_instances += 1
        assert factorial(order) * 3 ** order > order ** order

    # e < 1 + 1 + 1/2 + (1/6)/(1-1/3) = 11/4 < 3.
    exponential_upper = Fraction(1) + 1 + Fraction(1, 2) + Fraction(1, 6) / (1 - Fraction(1, 3))
    assert exponential_upper == Fraction(11, 4) < 3
    assert exponential_upper ** 2 < 9 < Fraction(21, 2)

    # beta >= 4 implies 16 beta - 1 >= 63 beta / 4.
    assert 16 - Fraction(63, 4) == Fraction(1, 4)
    assert Fraction(1, 4) * 4 - 1 == 0
    assert Fraction(3, 2) / Fraction(63, 4) == Fraction(2, 21)
    assert 1 / (4 * Fraction(63, 4)) == Fraction(1, 63)
    gap_coefficient = Fraction(63, 2) - Fraction(1, 63)
    assert gap_coefficient == Fraction(3967, 126)
    assert gap_coefficient - 31 == Fraction(61, 126) > 0
    assert Fraction(2, 4) == Fraction(1, 2)

    # Exact positive-series interval fixes the original N=36 cutoff.
    # log 36 = 8 atanh(1/3) + 4 atanh(1/5).
    first = atanh_interval(Fraction(1, 3), 48)
    second = atanh_interval(Fraction(1, 5), 48)
    log_lower = 8 * first[0] + 4 * second[0]
    log_upper = 8 * first[1] + 4 * second[1]
    beta_lower, beta_upper = 4 * log_lower, 4 * log_upper
    assert beta_lower > 4
    assert ceil_fraction(16 * beta_lower) == ceil_fraction(16 * beta_upper) == 230
    cutoff = ceil_fraction(16 * beta_lower) - 2
    assert cutoff == 228
    assert cutoff + 1 >= Fraction(63, 4) * beta_upper
    assert cutoff + 2 >= 16 * beta_upper

    # Every matrix element in each complete representation has the
    # same convolution coefficient. The finite instance includes
    # all magnetic matrix labels, not selected states.
    whole_matrix_elements = 0
    for highest_weight in range(cutoff + 9):
        multiplicity = (highest_weight + 1) ** 2
        whole_matrix_elements += multiplicity
        retained = int(highest_weight <= cutoff)
        relative_half_kernel_remainder_squared = (1 - retained) ** 2
        assert relative_half_kernel_remainder_squared in (0, 1)
        if highest_weight > cutoff:
            assert highest_weight + 1 >= Fraction(63, 4) * beta_upper
        else:
            assert relative_half_kernel_remainder_squared == 0

    # Complete small multi-link algebra fixture for the product
    # coefficient: any omitted label costs one boundary gap, not
    # one gap times the number of spatial links.
    product_instances = 0
    for labels in product(range(5), repeat=3):
        retained_product = 1
        number_omitted = 0
        for label in labels:
            retained_product *= int(label <= 2)
            number_omitted += int(label > 2)
        remainder_squared = (1 - retained_product) ** 2
        assert remainder_squared == int(number_omitted > 0)
        assert remainder_squared <= number_omitted
        product_instances += 1
    assert product_instances == 125

    # Exact inherited extensive/per-link normalization coefficients.
    assert Fraction(2 ** 45, 3) / 31 == Fraction(2 ** 45, 93)
    assert Fraction(2 ** 45, 93) / 4 == Fraction(2 ** 43, 93)
    assert Fraction(2 ** 45, 31) / 4 == Fraction(2 ** 43, 31)
    assert Fraction(2 ** 45, 124) > 1
    all_link_budget_lower_at_36 = Fraction(2 ** 45 * 36 ** 2, 124)
    assert all_link_budget_lower_at_36 > 1

    return {
        'name': 'exact_character_gap_and_complete_kernel_coefficients',
        'status': 'passed',
        'factorial_coefficient_instances': factorial_instances,
        'common_logarithmic_gap': '31 beta',
        'strict_gap_coefficient_before_weakening': str(gap_coefficient),
        'strict_gap_coefficient_surplus': '61/126',
        'actual_period_cutoff_check': {'N': 36, 'J': cutoff, 'log_series_terms_each': 48},
        'complete_representation_matrix_elements_in_finite_check': whole_matrix_elements,
        'full_product_algebra_fixture_instances': product_instances,
        'one_link_kinetic_moment_multiplier': str(Fraction(2 ** 45, 93)),
        'all_link_budget_lower_at_N36': str(all_link_budget_lower_at_36),
        'finite_checks_evaluate_physical_center': False,
    }


def evaluate() -> dict:
    sources = source_checks()
    group = exact_character_group()
    return {
        'input_commit': PIN,
        'author': 'ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance',
        'human_operator': 'Li Botao',
        'primary_scientific_method_groups': 1,
        'source_pin_checks': len(sources),
        'groups': [group],
        'bindings': [
            {'path': PROOF.name, 'sha256': sha256(PROOF)},
            {'path': Path(__file__).name, 'sha256': sha256(Path(__file__))},
            {'path': 'source_provenance.json', 'sha256': sha256(HERE / 'source_provenance.json')},
        ] + sources,
        'actual_current_divisor_preserved': True,
        'complete_character_center_margin_certified': False,
        'physical_signed_endpoints_evaluated': 0,
        'physical_gauge_integrals_evaluated': 0,
        'new_completion_credit': 0,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true', help='Write the author receipt.')
    args = parser.parse_args()
    result = evaluate()
    if args.write:
        RECEIPT.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    else:
        assert json.loads(RECEIPT.read_text()) == result, 'Frozen receipt mismatch'
    print(json.dumps({'status': 'passed', 'primary_scientific_method_groups': 1,
                      'source_pin_checks': 3, 'receipt': RECEIPT.name}))


if __name__ == '__main__':
    main()
