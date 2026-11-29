#!/usr/bin/env python3
"""Exact full Wilson source-family reuse and conditioning method checks.

The only Wilson fixture is all 36 Majorana coordinates on 3 x 1 x 1 x 1.
No physical gauge integral, original-cut determinant or tuned family is
computed.  Every claimed scalar output below is explicitly conditional.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import itertools
import json
from functools import lru_cache
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location('bv_ward_complete_wilson_fixture', ROOT / 'wilson_fixture.py')
_fixture_module = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_fixture_module)
build_fixture = _fixture_module.build_fixture
equal = _fixture_module.equal
exact_product = _fixture_module.exact_product
pfaffian = _fixture_module.pfaffian


def subset_matrix(matrix, positions):
    return matrix.extract(positions, positions)


def bordered(matrix, rows):
    return matrix.row_join(rows).col_join((-rows.T).row_join(sp.zeros(rows.cols)))


def pfaffian_derivative(matrix, derivative):
    return sp.cancel(sum((
        (-1) ** (first + second + 1) * derivative[first, second]
        * pfaffian(matrix.minor_submatrix(first, first).minor_submatrix(second - 1, second - 1))
        for first in range(matrix.rows) for second in range(first + 1, matrix.rows)
        if derivative[first, second] != 0), sp.S.Zero))


def exact_conditioning(values):
    """A deterministic rational enclosure, never a physical confidence claim."""
    assert all(value.is_Rational for value in values.values())
    epsilon = sp.Rational(1, 2**256)
    centers = {key: sp.floor(value / epsilon) * epsilon for key, value in values.items()}
    for key, value in values.items():
        assert abs(value - centers[key]) <= epsilon

    def product_error(first, second):
        return (abs(centers[first]) + abs(centers[second])) * epsilon + epsilon**2

    actual_delta = sp.cancel(values['c1'] * values['tau2'] - values['c2'] * values['tau1'])
    center_delta = sp.cancel(centers['c1'] * centers['tau2'] - centers['c2'] * centers['tau1'])
    error_delta = product_error('c1', 'tau2') + product_error('c2', 'tau1')
    actual_numerator = sp.cancel(values['s2'] * values['tau1'] - values['s1'] * values['tau2'])
    center_numerator = sp.cancel(centers['s2'] * centers['tau1'] - centers['s1'] * centers['tau2'])
    error_numerator = product_error('s2', 'tau1') + product_error('s1', 'tau2')
    assert abs(actual_delta - center_delta) <= error_delta
    assert abs(actual_numerator - center_numerator) <= error_numerator
    assert abs(center_delta) > error_delta
    assert abs(centers['c2']) > epsilon
    assert sp.Rational(1, 4) < values['c2'] < sp.Rational(1, 3)
    assert sp.Rational(1, 32) < actual_delta < sp.Rational(1, 16)
    mass_error = (error_numerator * abs(center_delta) + abs(center_numerator) * error_delta) / (
        (abs(center_delta) - error_delta) * abs(center_delta))
    assert abs(actual_numerator / actual_delta - center_numerator / center_delta) <= mass_error
    assert mass_error < sp.Rational(1, 2**240)
    assert -9 < actual_numerator / actual_delta < -8

    current_relative_bounds = []
    for actual, center, error in [(actual_delta, center_delta, error_delta),
                                  (actual_numerator, center_numerator, error_numerator)]:
        relative_error = error / (abs(centers['c2']) - epsilon)**2 + (
            abs(center) * epsilon * (2 * abs(centers['c2']) + epsilon)
            / ((abs(centers['c2']) - epsilon)**2 * abs(centers['c2'])**2))
        assert abs(actual / values['c2']**2 - center / centers['c2']**2) <= relative_error
        assert relative_error < sp.Rational(1, 2**245)
        current_relative_bounds.append(str(relative_error))
    return {
        'scope': 'conditional coefficient fixture only; no gauge integral',
        'dyadic_error_per_readout': str(epsilon),
        'conditional_c2': str(values['c2']),
        'conditional_determinant': str(actual_delta),
        'conditional_numerator': str(actual_numerator),
        'conditional_mass_ratio': str(sp.cancel(actual_numerator / actual_delta)),
        'determinant_center_margin_strict': True,
        'same_c2_relative_error_verified': True,
        'same_determinant_ratio_error_verified': True,
        'conditional_c2_interval': ['1/4', '1/3'],
        'conditional_determinant_interval': ['1/32', '1/16'],
        'conditional_mass_ratio_interval': ['-9', '-8'],
        'conditional_mass_ratio_error_strictly_below': '1/2^240',
        'conditional_c2_squared_relative_error_strictly_below': '1/2^245',
        'readout_centers': {key: str(value) for key, value in centers.items()},
        'center_numerator': str(center_numerator),
        'center_determinant': str(center_delta),
        'numerator_absolute_error': str(error_numerator),
        'determinant_absolute_error': str(error_delta),
        'determinant_margin': str(abs(center_delta) - error_delta),
        'c2_margin': str(abs(centers['c2']) - epsilon),
        'quotient_absolute_error_bound': str(mass_error),
        'c2_squared_relative_error_bounds_delta_then_numerator': current_relative_bounds,
    }


def run():
    registry = json.loads((ROOT / 'source_registry.json').read_text())
    assert registry['input_commit'] == 'cf04f3e55e27f4948e592b68417876e33a29ad59'
    assert registry['input_tree'] == '9a43dba02d745ee335ab9bdf45a4da23f3d2e754'
    for source in registry['sources']:
        content = (ROOT / source['local_path']).read_bytes()
        assert len(content) == source['bytes']
        assert hashlib.sha256(content).hexdigest() == source['sha256']
        assert hashlib.sha1(b'blob ' + str(len(content)).encode() + b'\0' + content).hexdigest() == source['git_blob']
    fixture = build_fixture()
    matrix, rows = fixture['skew'], fixture['rows']
    complete_pfaffian = pfaffian(matrix)
    charge_pfaffian = pfaffian(fixture['full_charge'])
    inverse = matrix.inv(method='DM')
    equal(exact_product(matrix, inverse), sp.eye(36))
    equal(complete_pfaffian**2, matrix.det(method='domain-ge'))
    assert complete_pfaffian / charge_pfaffian > 0
    source_covariance = exact_product(rows.T, inverse, rows)
    equal(source_covariance.T, -source_covariance)
    assert rows.rank() == 8

    # A single shared covariance table holds all 28 unordered source pairs.
    # Recursion constructs every higher coefficient from that same table.
    @lru_cache(maxsize=None)
    def reused_source_pfaffian(positions):
        if not positions:
            return sp.S.One
        return sp.cancel(sum(((-1) ** (offset + 1)
                              * source_covariance[positions[0], positions[offset]]
                              * reused_source_pfaffian(positions[1:offset] + positions[offset+1:])
                              for offset in range(1, len(positions))), sp.S.Zero))

    degree_counts, nonzero_counts = {}, {}
    for degree in range(0, 9, 2):
        degree_counts[degree], nonzero_counts[degree] = 0, 0
        for positions in itertools.combinations(range(8), degree):
            selected = rows.extract(range(36), positions)
            direct = pfaffian(bordered(matrix, selected))
            cached = complete_pfaffian * reused_source_pfaffian(positions)
            equal(direct, cached)
            degree_counts[degree] += 1
            nonzero_counts[degree] += int(direct != 0)
    assert degree_counts == {0: 1, 2: 28, 4: 70, 6: 28, 8: 1}
    raw_pairing_terms = sum(degree_counts[degree] * sp.factorial2(degree - 1)
                            for degree in (2, 4, 6, 8))
    assert raw_pairing_terms == 763

    # Full mass insertion: every one of the 36 original Majorana positions
    # participates through the entire C matrix.  No separated-site deletion.
    inverse_derivative = -exact_product(inverse, fixture['full_charge'], inverse)
    source_derivative = exact_product(rows.T, inverse_derivative, rows)
    vacuum_log_derivative = sp.trace(exact_product(inverse, fixture['full_charge'])) / 2
    mass_checks = []
    for degree in (0, 2, 4, 6):
        positions = tuple(range(degree))
        selected = rows[:, :degree]
        full_bordered = bordered(matrix, selected)
        full_derivative = sp.diag(fixture['full_charge'], sp.zeros(degree))
        direct_derivative = pfaffian_derivative(full_bordered, full_derivative)
        pair_minor = subset_matrix(source_covariance, positions)
        pair_derivative = subset_matrix(source_derivative, positions)
        reused_derivative = complete_pfaffian * (
            vacuum_log_derivative * pfaffian(pair_minor)
            + pfaffian_derivative(pair_minor, pair_derivative))
        equal(direct_derivative, reused_derivative)
        mass_checks.append({'source_degree': degree, 'with_mass_degree': degree + 2,
                            'full_C_upper_pairs': 18})

    # Two complete spinor readouts from the actual four-component chi probe.
    # The centered differences at this period overlap the probe; no Ward-zero
    # identity is asserted and no insertion contacts are discarded.
    probe = fixture['chi'][0].T
    solved_probe = exact_product(inverse, probe)
    c_matrix = exact_product(fixture['chi'][1], solved_probe)
    s_matrix = exact_product((fixture['current_s'][2] - fixture['current_s'][0]) / 2,
                             solved_probe)
    tau_matrix = exact_product((fixture['current_t'][2] - fixture['current_t'][0]) / 2,
                               solved_probe)
    values = {}
    for label, readout_matrix in [('c', c_matrix), ('s', s_matrix), ('tau', tau_matrix)]:
        values[label + '1'] = sp.cancel(sp.trace(fixture['charge'] * readout_matrix))
        values[label + '2'] = sp.cancel(sp.trace(fixture['charge'] * fixture['gamma'][0]
                                                * readout_matrix))
    conditioning = exact_conditioning(values)

    # A separate algebraic kernel-stratum test verifies the inverse-free
    # extension. It is not a Wilson field or an admissible-mass assertion.
    variable = sp.symbols('variable')
    skew2 = sp.Matrix([[0, 1], [-1, 0]])
    singular_family = sp.diag(variable * skew2, 2 * skew2, 3 * skew2, 5 * skew2)
    coordinate_rows = sp.eye(8)[:, :2]
    # Polynomial expansion only here, since the elimination implementation
    # intentionally restricts its arithmetic to exact Gaussian rationals.
    polynomial_pfaffian = 30 * variable
    bordered_at_zero = pfaffian(bordered(singular_family.subs(variable, 0), coordinate_rows))
    assert polynomial_pfaffian.subs(variable, 0) == 0
    equal(bordered_at_zero, -30)

    groups = {
        'complete_original_clifford_clovers_cap_mass_and_AP_matrix': {
            'majorana_coordinates': 36, 'period': 3, 'spatial_sites': 1,
            'mass': str(fixture['mass']), 'clover_planes_per_site': 6,
            'leaves_per_plane': 4, 'complete_source_rows': 8,
            'spinor_rows_per_source': 4, 'original_N4_integral': False},
        'independent_bordered_Pfaffians_equal_reused_source_families': {
            'full_pfaffians_independently_checked': sum(degree_counts.values()),
            'subset_counts': degree_counts, 'nonzero_subset_counts': nonzero_counts,
            'shared_unordered_covariance_pairs': 28,
            'unreused_Wick_monomials_for_nonempty_subsets': int(raw_pairing_terms),
            'distinct_nonempty_source_coefficients': 127,
            'measured_family': 'eight complete chi(1),chi(0) output rows only',
            'complete_point_split_cubic_defect_rows_evaluated': False,
            'cached_recursion_states': reused_source_pfaffian.cache_info().currsize,
            'separate_families_for_BV_and_Ward': False},
        'complete_mass_insertion_and_vacuum_normalization': mass_checks,
        'identical_full_probe_two_readouts_and_certified_conditional_error': conditioning,
        'polynomial_minor_continuation_at_zero_vacuum_Pfaffian': {
            'vacuum_Pfaffian': 0, 'retained_two_source_coefficient': '-30',
            'scope': 'separate exact skew-matrix method check only'},
    }
    return {'status': 'passed', 'declared_exact_groups': len(groups), 'groups': groups,
            'conditional_readouts': {key: str(value) for key, value in values.items()},
            'complete_oriented_conditional_Pfaffian': str(sp.cancel(complete_pfaffian / charge_pfaffian)),
            'files': {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                      for name in ['wilson_fixture.py', Path(__file__).name]},
            'scope': 'Exact finite coefficient method comparison. No integrated center, original-cut determinant exclusion, or trajectory result.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = run()
    rendered = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.write_text(rendered)
    print(rendered, end='')

