#!/usr/bin/env python3
"""Distinct review of root's exact rational original-current seed enclosure.

The spatial integer sums are independently checked modulo2147483647, which
is a consistency check of those stored integers.  Interval radii, centered
differences, original factors2/6, and outward dyadic bounds are independently
recomputed over the rationals.  No physical gauge integral is evaluated.
"""
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from math import isqrt
import argparse
import hashlib
import json
import numpy as np

HERE = Path(__file__).resolve().parent
P = 2147483647
N = 36
MASS_DENOMINATOR = 2592
PRECISION = 128


def signed_shift(value, axis, step):
    result = np.roll(value, -step, axis=axis)
    if axis == 0:
        selector = [slice(None)]*4
        selector[0] = -1 if step == 1 else 0
        result[tuple(selector)] *= -1
    return result


def modular_coefficients(witness, mass_sign):
    residue = np.fromiter((int(x) % P for x in witness.flat), dtype=np.int64, count=witness.size).reshape(witness.shape)
    scalar = (2*(4*MASS_DENOMINATOR+mass_sign)*residue) % P
    vectors = []
    for direction in range(4):
        forward = signed_shift(residue, direction, 1)
        backward = signed_shift(residue, direction, -1)
        scalar = (scalar-MASS_DENOMINATOR*(forward+backward)) % P
        vectors.append((-MASS_DENOMINATOR*(forward-backward)) % P)
    return [scalar]+vectors


def slice_maxima(witness, mass_sign):
    maxima = {}
    for time in range(9, 16):
        at_time = witness[time]
        scalar = 2*(4*MASS_DENOMINATOR+mass_sign)*at_time
        temporal_forward = witness[time+1]
        temporal_reverse = witness[time-1]
        scalar -= MASS_DENOMINATOR*(temporal_forward+temporal_reverse)
        vectors = [-MASS_DENOMINATOR*(temporal_forward-temporal_reverse)]
        for spatial_direction in range(3):
            forward = np.roll(at_time, -1, axis=spatial_direction)
            reverse = np.roll(at_time, 1, axis=spatial_direction)
            scalar -= MASS_DENOMINATOR*(forward+reverse)
            vectors.append(-MASS_DENOMINATOR*(forward-reverse))
        for coefficient, value in enumerate([scalar]+vectors):
            maxima[time, coefficient] = max(abs(int(x)) for x in value.flat)
    return maxima


def product_interval(left, right):
    values = [a*b for a in left for b in right]
    return min(values), max(values)


def subtract_interval(left, right):
    return left[0]-right[1], left[1]-right[0]


def scaled_interval(value, amount):
    return tuple(sorted(amount*x for x in value))


def matches_report(value, report):
    assert value == (Fraction(report['lower']), Fraction(report['upper']))


def run(mass_sign, cache_directory, root_directory):
    assert all(P%d for d in range(2, isqrt(P)+1))
    assert (P-1)**2 < 2**63 and N**3*(P-1) < 2**63
    table_path = HERE/'complete_original_spatial_cubic_product_table.json'
    table_data = table_path.read_bytes()
    table = json.loads(table_data)
    assert hashlib.sha256(table_data).hexdigest() == '723cdb93be6b3ddea8bb721e01a29a4c8c6d47b7f8812890e81afcf861ad4c5b'
    label = 'positive' if mass_sign == 1 else 'negative'
    certificate_path = root_directory/f'full_rational_original_cubic_seed_{label}.json'
    certificate_data = certificate_path.read_bytes()
    certificate = json.loads(certificate_data)
    assert certificate['source_table_sha256'] == hashlib.sha256(table_data).hexdigest()
    witness_path = cache_directory/f'scalar_N36_mass_{mass_sign:+d}_bits_128.npy'
    witness = np.load(witness_path, allow_pickle=True)
    assert witness.shape == (N,)*4
    assert all(type(x) is int for x in witness.flat)
    coefficients = modular_coefficients(witness, mass_sign)
    maxima = slice_maxima(witness, mass_sign)
    del witness
    denominator = MASS_DENOMINATOR*(1 << (PRECISION+1))
    residual_denominator = 2*MASS_DENOMINATOR**2*(1 << PRECISION)
    assert int(certificate['inverse_coefficient_denominator']) == denominator
    assert int(certificate['residual_denominator']) == residual_denominator
    covariance_error = Fraction(18*N**2*int(certificate['residual_numerator_absolute_bound']), residual_denominator)
    assert covariance_error == Fraction(certificate['inverse_coefficient_error_bound'])
    error = -((-covariance_error.numerator*denominator)//covariance_error.denominator)
    assert error == int(certificate['inverse_coefficient_error_numerator'])
    assert covariance_error <= Fraction(error, denominator)
    readouts = {}
    receipts = {}
    for time in [11, 12, 13]:
        @lru_cache(320)
        def translated(factor):
            dt, first, second, third, coefficient = factor
            return np.roll(coefficients[coefficient][time+dt], (-first, -second, -third), axis=(0, 1, 2))
        modular_sum = [0]*4
        error_sum = [0]*4
        for term in table['terms']:
            factors = [tuple(x) for x in term['factors']]
            arrays = [translated(factor) for factor in factors]
            first_product = arrays[0]*arrays[1] % P
            value = int(np.sum((first_product*arrays[2]) % P, dtype=np.int64)) % P
            bounds = [maxima[time+f[0], f[4]] for f in factors]
            radius = ((bounds[0]+error)*(bounds[1]+error)*(bounds[2]+error)-bounds[0]*bounds[1]*bounds[2])
            for channel, coefficient in enumerate(term['integer_coefficients']):
                modular_sum[channel] = (modular_sum[channel]+coefficient*value) % P
                error_sum[channel] += abs(coefficient)*N**3*radius
        stored = certificate['exact_complete_spatial_sums'][str(time)]
        assert [int(x) % P for x in stored['rational_witness_numerators']] == modular_sum
        assert [int(x) for x in stored['absolute_error_numerators']] == error_sum
        assert int(stored['common_denominator']) == 16*denominator**3
        intervals = [(Fraction(int(a)-e, 16*denominator**3), Fraction(int(a)+e, 16*denominator**3)) for a, e in zip(stored['rational_witness_numerators'], error_sum)]
        for interval, encoded in zip(intervals, stored['complete_cubic_readout_enclosures']):
            matches_report(interval, encoded)
        readouts[time] = intervals
        receipts[str(time)] = {'independently_recomputed_spatial_sum_residues': modular_sum, 'exact_error_totals_match': True, 'exact_rational_enclosures_match': True}
    current = [scaled_interval(value, 2) for value in readouts[12][:2]]
    mixing = [subtract_interval(readouts[13][2+i], readouts[11][2+i]) for i in range(2)]
    derivative = [subtract_interval(readouts[13][1-i], readouts[11][1-i]) for i in range(2)]
    supercurrent = [subtract_interval(derivative[i], scaled_interval(mixing[i], 2)) for i in range(2)]
    for name, intervals in [('c', current), ('tau', mixing), ('s', supercurrent)]:
        for interval, report in zip(intervals, certificate['second_generator_readouts_divided_by_flat_Pfaffian'][name]):
            matches_report(interval, report)
    numerator = subtract_interval(product_interval(derivative[1], mixing[0]), product_interval(derivative[0], mixing[1]))
    determinant = subtract_interval(product_interval(current[0], mixing[1]), product_interval(current[1], mixing[0]))
    fourth_numerator = scaled_interval(numerator, 6)
    fourth_determinant = scaled_interval(determinant, 6)
    matches_report(fourth_numerator, certificate['fourth_numerator_jet_divided_by_flat_Pfaffian_squared'])
    matches_report(fourth_determinant, certificate['fourth_determinant_jet_divided_by_flat_Pfaffian_squared'])
    assert determinant[0] > 0 or determinant[1] < 0
    quotient = product_interval(numerator, tuple(sorted([1/determinant[0], 1/determinant[1]])))
    matches_report(quotient, certificate['jet_quotient_enclosure'])
    for interval, name in [(fourth_numerator, 'fourth_numerator_dyadic_enclosure'), (fourth_determinant, 'fourth_determinant_dyadic_enclosure'), (quotient, 'jet_quotient_dyadic_enclosure')]:
        report = certificate[name]
        outer_denominator = 1 << report['denominator_power_of_two']
        lower, upper = Fraction(int(report['lower_numerator']), outer_denominator), Fraction(int(report['upper_numerator']), outer_denominator)
        assert lower < interval[0] <= interval[1] < upper
    return {
        'reviewer': 'ChatGPT, GPT-6 Astra Pro, agent /root/integrated_tuning; distinct from the rational-enclosure author',
        'exact_bare_mass': str(Fraction(mass_sign, MASS_DENOMINATOR)),
        'root_certificate_sha256': hashlib.sha256(certificate_data).hexdigest(),
        'root_rational_seed_checker_sha256': hashlib.sha256((root_directory/'verify_full_rational_cubic_seed.py').read_bytes()).hexdigest(),
        'source_table_sha256': hashlib.sha256(table_data).hexdigest(),
        'independent_spatial_sum_consistency_modulus': P,
        'full_original_spatial_sites_per_time': N**3,
        'complete_original_Clifford_product_terms': len(table['terms']),
        'times': receipts,
        'all_exact_interval_propagation_recomputed': True,
        'all_original_normalization_factors_recomputed': True,
        'strict_outward_dyadic_inequalities_verified': True,
        'large_integer_spatial_sum_review_scope': 'All stored sums independently checked modulo the separate prime2147483647; this is a consistency check, not an equality proof for arbitrary large integers.',
        'physical_gauge_integral_evaluated': False,
        'all_passed': True,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--mass-sign', type=int, choices=(-1, 1), required=True)
    parser.add_argument('--cache-directory', type=Path, required=True)
    parser.add_argument('--root-directory', type=Path, default=HERE.parent/'complete_seed')
    args = parser.parse_args()
    result = run(args.mass_sign, args.cache_directory, args.root_directory)
    output = HERE/('independent_rational_seed_positive_review.json' if args.mass_sign == 1 else 'independent_rational_seed_negative_review.json')
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'mass': result['exact_bare_mass'], 'modulus': P, 'all_exact_interval_propagation_recomputed': True, 'strict_outward_dyadic_inequalities_verified': True}))
