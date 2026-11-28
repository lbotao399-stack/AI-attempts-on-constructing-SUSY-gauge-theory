#!/usr/bin/env python3
"""Real rational enclosures for the complete original N=36 generator seed.

The Fourier solve proposes a witness only.  The separately recomputed exact
integer residual certifies every full Wilson covariance block.  This program
then sums the entire original cubic-source table over every spatial site
using Python integers, and propagates the certified covariance error.
No ordered sign of the interacting gauge integral follows from this seed.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import time

import numpy as np

from verify_full_rational_covariance import (
    N, MASS_DENOMINATOR, INPUT_COMMIT, scalar_witness,
    exact_scalar_residual, full_inverse_coefficients,
)


def plus(left, right):
    return left[0] + right[0], left[1] + right[1]


def minus(left, right):
    return left[0] - right[1], left[1] - right[0]


def times(left, right):
    values = [a*b for a in left for b in right]
    return min(values), max(values)


def scale(value, coefficient):
    return tuple(sorted([coefficient*x for x in value]))


def encoded(value):
    assert value[0] <= value[1]
    return {'lower': str(value[0]), 'upper': str(value[1]),
            'strict_sign': 1 if value[0] > 0 else -1 if value[1] < 0 else 0}


def dyadic_outer(value, bits=128):
    """An outward rounded exact rational presentation, not a numerical estimate."""
    denominator = 1 << bits
    lo = (value[0].numerator * denominator) // value[0].denominator
    hi = -((-value[1].numerator * denominator) // value[1].denominator)
    if Fraction(lo, denominator) == value[0]:
        lo -= 1
    if value[1] == Fraction(hi, denominator):
        hi += 1
    assert Fraction(lo, denominator) < value[0]
    assert value[1] < Fraction(hi, denominator)
    return {'lower_numerator': str(lo), 'upper_numerator': str(hi),
            'denominator_power_of_two': bits,
            'strict_sign': 1 if lo > 0 else -1 if hi < 0 else 0}


def evaluate(terms, coefficients, sink_time, coefficient_error_numerator):
    grouped = defaultdict(list)
    for term in terms:
        factors = [tuple(f) for f in term['factors']]
        grouped[tuple(factors[1:])].append((factors[0], term['integer_coefficients']))

    @lru_cache(320)
    def translated(factor):
        offset, first, second, third, coefficient = factor
        complete_time = sink_time + offset
        sign = -1 if (complete_time // N) % 2 else 1
        return sign*np.roll(coefficients[coefficient][complete_time % N],
                            (-first, -second, -third), axis=(0, 1, 2)).ravel()

    @lru_cache(None)
    def slice_maximum(factor):
        offset, first, second, third, coefficient = factor
        return max(abs(int(x)) for x in
                   coefficients[coefficient][(sink_time+offset) % N].flat)

    total = [0]*4
    error = [0]*4
    for pair, entries in sorted(grouped.items()):
        product_of_two = translated(pair[0]) * translated(pair[1])
        second_maximum, third_maximum = [slice_maximum(f) for f in pair]
        for first, integer_coefficients in entries:
            product_sum = int(np.dot(translated(first), product_of_two))
            first_maximum = slice_maximum(first)
            e = coefficient_error_numerator
            error_per_site = ((first_maximum+e)*(second_maximum+e)*(third_maximum+e)
                              - first_maximum*second_maximum*third_maximum)
            for channel, coefficient in enumerate(integer_coefficients):
                total[channel] += coefficient*product_sum
                error[channel] += abs(coefficient)*N**3*error_per_site
    return total, error


def run(mass_sign, precision, cache_directory, table_path):
    started = time.monotonic()
    assert mass_sign in (-1, 1) and precision >= 96
    table_bytes = table_path.read_bytes()
    assert hashlib.sha256(table_bytes).hexdigest() == '723cdb93be6b3ddea8bb721e01a29a4c8c6d47b7f8812890e81afcf861ad4c5b'
    table = json.loads(table_bytes)
    assert table['input_commit'] == INPUT_COMMIT
    assert table['common_coefficient_denominator'] == 16
    assert len(table['terms']) == 5027
    assert all(type(c) is int for t in table['terms'] for c in t['integer_coefficients'])
    witness, _ = scalar_witness(mass_sign, precision, cache_directory)
    residual, residual_denominator = exact_scalar_residual(witness, mass_sign, precision)
    maximum = max(abs(int(x)) for x in residual.flat)
    assert maximum <= 10**10
    covariance_error = Fraction(18*N**2*maximum, residual_denominator)
    del residual
    coefficients = full_inverse_coefficients(witness, mass_sign)
    del witness
    coefficient_denominator = MASS_DENOMINATOR*(1 << (precision+1))
    error_numerator = -((-covariance_error.numerator*coefficient_denominator)
                        // covariance_error.denominator)
    assert covariance_error <= Fraction(error_numerator, coefficient_denominator)
    common_denominator = 16*coefficient_denominator**3
    exact_sums = {}
    intervals = {}
    for sink_time in [11, 12, 13]:
        total, error = evaluate(table['terms'], coefficients, sink_time, error_numerator)
        intervals[sink_time] = [(Fraction(a-e, common_denominator),
                                 Fraction(a+e, common_denominator))
                                for a, e in zip(total, error)]
        exact_sums[str(sink_time)] = {
            'rational_witness_numerators': [str(v) for v in total],
            'absolute_error_numerators': [str(v) for v in error],
            'common_denominator': str(common_denominator),
            'complete_cubic_readout_enclosures': [encoded(v) for v in intervals[sink_time]],
        }
        print(json.dumps({'mass_sign': mass_sign, 'complete_sink_time': sink_time,
                          'full_spatial_sites': N**3,
                          'elapsed_seconds_informational': time.monotonic()-started}), flush=True)
    current = [scale(v, 2) for v in intervals[12][:2]]
    mixing = [minus(intervals[13][2+i], intervals[11][2+i]) for i in range(2)]
    supercurrent = [minus(minus(intervals[13][1-i], intervals[11][1-i]),
                          scale(mixing[i], 2)) for i in range(2)]
    # The exact -2*tau term cancels algebraically.  Keeping that cancellation
    # before interval multiplication avoids inventing independent copies.
    derivative = [minus(intervals[13][1-i], intervals[11][1-i]) for i in range(2)]
    numerator = minus(times(derivative[1], mixing[0]),
                      times(derivative[0], mixing[1]))
    determinant = minus(times(current[0], mixing[1]), times(current[1], mixing[0]))
    fourth_numerator = scale(numerator, 6)
    fourth_determinant = scale(determinant, 6)
    assert fourth_numerator[0] > 0, 'No positive real numerator-jet claim without a strict certificate.'
    assert fourth_determinant[0] > 0, 'No positive real determinant-jet claim without a strict certificate.'
    if determinant[0] > 0 or determinant[1] < 0:
        reciprocal = tuple(sorted([1/determinant[0], 1/determinant[1]]))
        quotient = times(numerator, reciprocal)
    else:
        quotient = None
    return {
        'input_commit': INPUT_COMMIT,
        'scope': 'exact real enclosures of the complete original flat-field fourth-generator jets; no gauge-integrated endpoint sign',
        'N': N,
        'exact_bare_mass': str(Fraction(mass_sign, MASS_DENOMINATOR)),
        'full_original_Wilson_coordinates': 12*N**4,
        'complete_spatial_sink_sites': N**3,
        'complete_clifford_products': len(table['terms']),
        'source_table_sha256': hashlib.sha256(table_bytes).hexdigest(),
        'residual_numerator_absolute_bound': str(maximum),
        'residual_denominator': str(residual_denominator),
        'inverse_coefficient_error_bound': str(covariance_error),
        'inverse_coefficient_error_numerator': str(error_numerator),
        'inverse_coefficient_denominator': str(coefficient_denominator),
        'exact_complete_spatial_sums': exact_sums,
        'second_generator_readouts_divided_by_flat_Pfaffian': {
            'c': [encoded(v) for v in current],
            's': [encoded(v) for v in supercurrent],
            'tau': [encoded(v) for v in mixing],
        },
        'fourth_numerator_jet_divided_by_flat_Pfaffian_squared': encoded(fourth_numerator),
        'fourth_determinant_jet_divided_by_flat_Pfaffian_squared': encoded(fourth_determinant),
        'fourth_numerator_dyadic_enclosure': dyadic_outer(fourth_numerator),
        'fourth_determinant_dyadic_enclosure': dyadic_outer(fourth_determinant),
        'jet_quotient_enclosure': encoded(quotient) if quotient else None,
        'jet_quotient_dyadic_enclosure': dyadic_outer(quotient, 32) if quotient else None,
        'physical_interacting_gauge_integral_evaluated': False,
        'score_credit': 0,
        'all_passed': True,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--mass-sign', type=int, choices=(-1, 1), required=True)
    parser.add_argument('--precision', type=int, default=128)
    parser.add_argument('--cache-directory', type=Path, required=True)
    parser.add_argument('--table', type=Path, default=Path(__file__).resolve().parents[1]/'integrated_tuning/complete_original_spatial_cubic_product_table.json')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = run(args.mass_sign, args.precision, args.cache_directory, args.table)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'mass': result['exact_bare_mass'],
                      'numerator': result['fourth_numerator_dyadic_enclosure'],
                      'determinant': result['fourth_determinant_dyadic_enclosure'],
                      'jet_quotient': result['jet_quotient_dyadic_enclosure']}))
