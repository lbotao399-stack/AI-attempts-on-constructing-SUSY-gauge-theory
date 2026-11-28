#!/usr/bin/env python3
"""Exact original N=36 spatially summed cubic-generator seed, modulo a prime.

Every original source term and all36^3 sink sites are retained.  The finite
symmetry grouping below evaluates precisely that sum; it removes no field.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import argparse
import importlib.util
import json
import time
import numpy as np
import sympy as s

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('thermal_cubic', HERE/'verify_complete_thermal_cubic_covariance.py')
THERMAL = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(THERMAL)
LOCAL = THERMAL.LOCAL
P = THERMAL.MODULUS
PERMUTATIONS = list(permutations(range(3)))
ROTATIONS = list(product(permutations(range(3)), product([-1, 1], repeat=3)))


def translated_key(factors):
    return min(tuple(sorted((f[0], f[1]-anchor[1], f[2]-anchor[2], f[3]-anchor[3], f[4]) for f in factors)) for anchor in factors)


def rotate_key(key, permutation, signs):
    transformed = []
    sign = 1
    for factor in key:
        index = factor[4]
        if index >= 2:
            new_direction = permutation.index(index-2)
            index = new_direction+2
            sign *= signs[new_direction]
        transformed.append((factor[0], *(signs[j]*factor[1+permutation[j]] for j in range(3)), index))
    return translated_key(transformed), sign


def trace_product(*matrices):
    value = matrices[0]
    for factor in matrices[1:]:
        value = value@factor % P
    return int(np.trace(value)) % P


def gaussian_matrix(value):
    real = np.array([[int(s.re(v)) for v in row] for row in value.tolist()], dtype=np.int64)
    imaginary = np.array([[int(s.im(v)) for v in row] for row in value.tolist()], dtype=np.int64)
    assert all(v == s.re(v)+s.I*s.im(v) and s.re(v).is_Integer and s.im(v).is_Integer for v in value)
    return real, imaginary


def gaussian_transpose(value):
    return value[0].T, value[1].T


def gaussian_multiply(left, right):
    return left[0]@right[0]-left[1]@right[1], left[0]@right[1]+left[1]@right[0]


def gaussian_trace_product(*matrices):
    value = matrices[0]
    for factor in matrices[1:]:
        value = gaussian_multiply(value, factor)
    return int(np.trace(value[0])), int(np.trace(value[1]))


def exact_spin_coefficients(left_source, left_bilinear, right_source, right_bilinear, readout, bases, permutation):
    first = gaussian_multiply(gaussian_multiply(gaussian_transpose(right_source), readout), left_source)
    result = []
    bt, dt = gaussian_transpose(left_bilinear), gaussian_transpose(right_bilinear)
    for indices in product(range(5), repeat=3):
        a, b, c = [bases[i] for i in indices]
        if permutation in [(0, 1, 2), (0, 2, 1)]:
            first_trace = gaussian_trace_product(first, a)
            second_trace = gaussian_trace_product(bt, b, right_bilinear if permutation == (0, 1, 2) else dt, gaussian_transpose(c))
            value = (first_trace[0]*second_trace[0]-first_trace[1]*second_trace[1], first_trace[0]*second_trace[1]+first_trace[1]*second_trace[0])
        elif permutation == (1, 0, 2):
            value = gaussian_trace_product(first, a, right_bilinear, gaussian_transpose(c), bt, b)
        elif permutation == (1, 2, 0):
            value = gaussian_trace_product(first, a, right_bilinear, gaussian_transpose(b), left_bilinear, c)
        elif permutation == (2, 0, 1):
            value = gaussian_trace_product(first, a, dt, gaussian_transpose(c), bt, b)
        elif permutation == (2, 1, 0):
            value = gaussian_trace_product(first, a, dt, gaussian_transpose(b), left_bilinear, c)
        else:
            raise AssertionError(permutation)
        assert value[1] == 0
        coefficient = -6*value[0]
        assert abs(coefficient) <= 384
        if coefficient:
            result.append((indices, coefficient))
    return result


def spin_coefficients(left_source, left_bilinear, right_source, right_bilinear, readout, bases, permutation):
    first = ((right_source.T@readout) % P)@left_source % P
    result = []
    for indices in product(range(5), repeat=3):
        a, b, c = [bases[i] for i in indices]
        if permutation == (0, 1, 2):
            value = trace_product(first, a)*trace_product(left_bilinear.T, b, right_bilinear, c.T)
        elif permutation == (0, 2, 1):
            value = trace_product(first, a)*trace_product(left_bilinear.T, b, right_bilinear.T, c.T)
        elif permutation == (1, 0, 2):
            value = trace_product(first, a, right_bilinear, c.T, left_bilinear.T, b)
        elif permutation == (1, 2, 0):
            value = trace_product(first, a, right_bilinear, b.T, left_bilinear, c)
        elif permutation == (2, 0, 1):
            value = trace_product(first, a, right_bilinear.T, c.T, left_bilinear.T, b)
        elif permutation == (2, 1, 0):
            value = trace_product(first, a, right_bilinear.T, b.T, left_bilinear, c)
        else:
            raise AssertionError(permutation)
        value = -6*value % P
        if value > P//2:
            value -= P
        # These original complete Clifford traces are rational integers.
        assert abs(value) <= 384
        if value:
            result.append((indices, value))
    return result


def verify_spin_contraction(imaginary_unit):
    """Compare all six closed-trace formulas with the full four-output tensor.

    This is a finite algebra fixture, independent of the physical propagator.
    Every fixture covariance is a full five-Clifford-coefficient matrix.
    """
    mat = lambda m: THERMAL.matrix(m, imaginary_unit)
    bases = [mat(s.eye(4)*LOCAL.CHARGE.inv())]+[mat(g*LOCAL.CHARGE.inv()) for g in LOCAL.GAMMA]
    left_source = mat(LOCAL.GAMMA[0]*LOCAL.GAMMA[2])
    right_source = mat(LOCAL.GAMMA[1]*LOCAL.GAMMA[3])
    left_bilinear = mat(LOCAL.CHARGE*(s.eye(4)-LOCAL.GAMMA[1]))
    right_bilinear = mat(LOCAL.CHARGE*(s.eye(4)-LOCAL.GAMMA[2]))
    coefficients = [[1, 2, 3, 5, 7], [11, 13, 17, 19, 23], [29, 31, 37, 41, 43]]
    cross = [sum((a*b for a, b in zip(row, bases)), np.zeros((4, 4), dtype=np.int64)) % P for row in coefficients]
    left = np.einsum('os,tu->ostu', left_source, left_bilinear) % P
    right = np.einsum('os,tu->ostu', right_source, right_bilinear) % P
    for readout in [mat(LOCAL.CHARGE), mat(LOCAL.CHARGE*LOCAL.GAMMA[0])]:
        for permutation in PERMUTATIONS:
            value = np.transpose(right, tuple(1+i for i in permutation)+(0,))
            value = np.einsum('ia,abco->ibco', cross[0], value) % P
            value = np.einsum('jb,ibco->ijco', cross[1], value) % P
            value = np.einsum('kc,ijco->ijko', cross[2], value) % P
            full_matrix = -6*(left.reshape(4, 64)@value.reshape(64, 4)) % P
            full_trace = int(np.trace(readout@full_matrix % P)) % P
            polynomial = spin_coefficients(left_source, left_bilinear, right_source, right_bilinear, readout, bases, permutation)
            reduced_trace = sum(value*coefficients[0][i]*coefficients[1][j]*coefficients[2][k] for (i, j, k), value in polynomial) % P
            assert full_trace == reduced_trace
    return 12


def full_original_terms(imaginary_unit):
    mat = gaussian_matrix
    bases = [mat(LOCAL.CHARGE.inv())]+[mat(g*LOCAL.CHARGE.inv()) for g in LOCAL.GAMMA]
    readouts = [mat(LOCAL.CHARGE), mat(LOCAL.CHARGE*LOCAL.GAMMA[0])]
    source = {plane: mat(LOCAL.GAMMA[plane[0]]*LOCAL.GAMMA[plane[1]]) for plane in LOCAL.incidence()}
    mixing = {plane: mat(LOCAL.GAMMA[plane[1]]) for plane in LOCAL.incidence() if plane[0] == 0}
    bilinear = {direction: mat(LOCAL.CHARGE*(s.eye(4)-LOCAL.GAMMA[direction])) for direction in range(4)}
    @lru_cache(None)
    def coefficients(left_plane, left_direction, right_plane, right_direction, permutation, mixing_left):
        left_source = mixing[left_plane] if mixing_left else source[left_plane]
        return [exact_spin_coefficients(left_source, bilinear[left_direction], source[right_plane], bilinear[right_direction], readout, bases, permutation) for readout in readouts]
    terms = {}
    edge_terms = []
    for plane, edges in LOCAL.incidence().items():
        for (base, direction), value in edges.items():
            edge_terms.append((plane, direction, (LOCAL.ZERO, base, LOCAL.shift(base, direction, 1)), int(4*value)))
    raw_nonzero_terms = 0
    for left_plane, left_direction, left_sites, left_sign in edge_terms:
        for right_plane, right_direction, right_sites, right_sign in edge_terms:
            for permutation in PERMUTATIONS:
                offsets = [tuple(left_sites[i][d]-right_sites[permutation[i]][d] for d in range(4)) for i in range(3)]
                for mixing_left in ([False, True] if left_plane[0] == 0 else [False]):
                    table = coefficients(left_plane, left_direction, right_plane, right_direction, permutation, mixing_left)
                    for readout, polynomial in enumerate(table):
                        channel = 2*mixing_left+readout
                        for indices, coefficient in polynomial:
                            key = translated_key([offsets[i]+(indices[i],) for i in range(3)])
                            if key not in terms:
                                terms[key] = [0, 0, 0, 0]
                            terms[key][channel] += left_sign*right_sign*coefficient
                            raw_nonzero_terms += 1
    terms = {key: value for key, value in terms.items() if any(value)}
    return terms, {'complete_source_edge_pairs': len(edge_terms)**2, 'six_crossing_permutations_per_pair': 6, 'raw_nonzero_scalar_terms': raw_nonzero_terms, 'translation_collected_terms': len(terms), 'spin_tables': coefficients.cache_info().currsize}


def collect_spatial_symmetry(terms):
    remaining = terms.copy()
    grouped = {}
    odd_orbits = 0
    while remaining:
        key, coefficients = remaining.popitem()
        orbit = {key: 1}
        odd = False
        for permutation, signs in ROTATIONS:
            transformed, sign = rotate_key(key, permutation, signs)
            if transformed in orbit and orbit[transformed] != sign:
                odd = True
            orbit[transformed] = sign
        total = coefficients.copy()
        for transformed, sign in orbit.items():
            if transformed == key:
                continue
            if transformed in remaining:
                values = remaining.pop(transformed)
                total = [a+sign*b for a, b in zip(total, values)]
        if odd:
            odd_orbits += 1
        elif any(total):
            grouped[key] = total
    return grouped, odd_orbits


def evaluate(grouped, position, sink_time):
    @lru_cache(256)
    def translated(coefficient, time_offset, first, second, third):
        time = sink_time+time_offset
        sign = -1 if (time//THERMAL.N) % 2 else 1
        return sign*np.roll(position[coefficient][time % THERMAL.N], (-first, -second, -third), axis=(0, 1, 2)) % P
    total = [0, 0, 0, 0]
    for key, coefficients in grouped.items():
        arrays = [translated(f[4], *f[:4]) for f in key]
        product_sum = int(np.sum(((arrays[0]*arrays[1] % P)*arrays[2]) % P, dtype=np.int64)) % P
        total = [(a+b*product_sum) % P for a, b in zip(total, coefficients)]
    return [value*pow(16, -1, P) % P for value in total]


def run(mass_sign):
    started = time.monotonic()
    covariance, imaginary_unit, free_evidence = THERMAL.complete_covariance(mass_sign)
    exact_tensor_crosschecks = verify_spin_contraction(imaginary_unit)
    terms, grouping_evidence = full_original_terms(imaginary_unit)
    grouped, odd_orbits = collect_spatial_symmetry(terms)
    grouping_evidence.update({'all_signed_spatial_permutations': len(ROTATIONS), 'rotation_collected_terms': len(grouped), 'exact_odd_orbits_vanishing': odd_orbits})
    table = {
        'input_commit': LOCAL.INPUT_COMMIT,
        'definition': 'For each channel, sum over every x in (Z/NZ)^3 of the three complete free inverse Clifford coefficients at (t+time_offset,x+spatial_offset), multiplied by the integer coefficient and divided by16.',
        'channels': ['chi_chi_ell1', 'chi_chi_ell2', 'T0_chi_ell1', 'T0_chi_ell2'],
        'factor_entry_order': ['time_offset', 'spatial_1_offset', 'spatial_2_offset', 'spatial_3_offset', 'Clifford_coefficient_index'],
        'Clifford_coefficient_indices': ['identity', 'gamma_0', 'gamma_1', 'gamma_2', 'gamma_3'],
        'common_coefficient_denominator': 16,
        'all_scalar_coefficients_exact_Gaussian_integer_computation': True,
        'symmetry_scope': 'common spatial translation and all48 signed spatial coordinate permutations, with exact vector-component signs; no temporal grouping',
        'terms': [{'factors': [list(f) for f in key], 'integer_coefficients': value} for key, value in sorted(grouped.items())],
        'grouping_evidence': grouping_evidence,
    }
    (HERE/'complete_original_spatial_cubic_product_table.json').write_text(json.dumps(table, indent=2)+'\n')
    values = {time: evaluate(grouped, covariance.position_coefficients, time) for time in [11, 12, 13]}
    # Normalize by the one-history flat Pfaffian, which is nonzero.  L^2 of
    # a raw amplitude is twice its cubic correlation; centered differences
    # therefore cancel the factor2 for the s and tau entries.
    current = [2*x % P for x in values[12][:2]]
    mixing = [(a-b) % P for a, b in zip(values[13][2:], values[11][2:])]
    supercurrent = [(values[13][1-i]-values[11][1-i]-2*mixing[i]) % P for i in range(2)]
    numerator = (supercurrent[1]*mixing[0]-supercurrent[0]*mixing[1]) % P
    determinant = (current[0]*mixing[1]-current[1]*mixing[0]) % P
    assert numerator != 0
    assert determinant != 0
    return {
        'input_commit': LOCAL.INPUT_COMMIT,
        'scope': 'complete original flat-field fourth-generator-jet nonvanishing; no real ordered sign or physical gauge integral',
        'free_covariance': free_evidence,
        'independent_full_spinor_Wick_trace_checks': exact_tensor_crosschecks,
        'algebraic_spatial_sum_grouping': grouping_evidence,
        'complete_spatial_sink_sites': THERMAL.N**3,
        'cubic_correlations_mod_prime': {str(t): {'chi_readouts': row[:2], 'T0_readouts': row[2:]} for t, row in values.items()},
        'second_generator_jets_divided_by_original_flat_Pfaffian': {'c': current, 's': supercurrent, 'tau': mixing},
        'numerator_of_jets_mod_prime': numerator,
        'determinant_of_jets_mod_prime': determinant,
        'fourth_generator_numerator_jet_divided_by_flat_Pfaffian_squared': 6*numerator % P,
        'fourth_generator_determinant_jet_divided_by_flat_Pfaffian_squared': 6*determinant % P,
        'elapsed_seconds_informational': int(time.monotonic()-started),
        'full_original_spatial_sink_sum_evaluated': True,
        'nonzero_over_Q_i': True,
        'physical_interacting_gauge_integral_evaluated': False,
        'real_ordered_sign_established': False,
        'all_passed': True,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--negative-mass', action='store_true')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = run(-1 if args.negative_mass else 1)
    target = HERE/('original_spatial_cubic_seed_negative.json' if args.negative_mass else 'original_spatial_cubic_seed_positive.json')
    if args.check:
        expected = json.loads(target.read_text())
        expected.pop('elapsed_seconds_informational', None)
        actual = result.copy()
        actual.pop('elapsed_seconds_informational', None)
        assert expected == actual
    else:
        target.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'N': THERMAL.N, 'mass': result['free_covariance']['exact_original_bare_mass'], 'terms_after_exact_grouping': result['algebraic_spatial_sum_grouping']['rotation_collected_terms'], 'fourth_numerator_jet_nonzero': True, 'fourth_determinant_jet_nonzero': True, 'real_ordered_sign_established': False, 'elapsed_seconds_informational': result['elapsed_seconds_informational']}))
