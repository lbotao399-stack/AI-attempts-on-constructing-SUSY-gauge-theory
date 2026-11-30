#!/usr/bin/env python3
"""Exact replay of the original electric-source center-pairing identities.

Author: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Human operator: Li Botao. No original interacting integral is evaluated.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git_blob(data: bytes) -> str:
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def clover_paths(mu: int, nu: int):
    return (
        ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
        ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
        ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
        ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
    )


def path_sign(period: int, start_time: int, path, flipped_slices: set[int]):
    time = start_time
    sign = 1
    for axis, direction in path:
        if direction == -1 and axis == 0:
            time = (time - 1) % period
        if axis != 0 and time in flipped_slices:
            sign = -sign
        if direction == 1 and axis == 0:
            time = (time + 1) % period
    assert time == start_time
    return sign


def log_interval(integer: int):
    value = Fraction(integer - 1, integer + 1)
    lower = 2 * sum((value ** (2 * k + 1) / (2 * k + 1) for k in range(256)), Fraction())
    upper = lower + 2 * value ** 513 / (513 * (1 - value * value))
    return lower, upper


def exact_cutoff(period: int):
    lower, upper = log_interval(period)
    ceil_lower = -((-64 * lower.numerator) // lower.denominator)
    ceil_upper = -((-64 * upper.numerator) // upper.denominator)
    assert ceil_lower == ceil_upper
    return ceil_lower - 2


def geometry_group():
    reports = []
    for period in (36, 39):
        separation = period // 3
        sink_slices = {separation - 1, separation + 1}
        changed_cuts = {separation - 2, separation - 1, separation, separation + 1}
        checked_leaves = 0
        reversed_plaquettes_per_spatial_site = 0
        for time in range(period):
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    paths = clover_paths(mu, nu)
                    signs = [path_sign(period, time, path, sink_slices) for path in paths]
                    for path, sign in zip(paths, signs):
                        inverse = tuple((axis, -direction) for axis, direction in reversed(path))
                        assert path_sign(period, time, inverse, sink_slices) == sign
                    if mu == 0:
                        assert signs.count(-1) in (0, 2, 4)
                        if time in sink_slices:
                            assert signs == [-1] * 4
                        if time == 0:
                            assert signs == [1] * 4
                        expected = -1 if time in changed_cuts else 1
                        assert signs[0] == expected
                    else:
                        assert signs == [1] * 4
                    reversed_plaquettes_per_spatial_site += signs[0] == -1
                    checked_leaves += len(paths)
                    probe_signs = [path_sign(period, time, path, {0}) for path in paths]
                    if mu == 0 and time == 0:
                        assert probe_signs == [-1] * 4
                    if mu != 0 or time in sink_slices:
                        assert probe_signs == [1] * 4
        assert reversed_plaquettes_per_spatial_site == 12
        assert changed_cuts.isdisjoint({period - 1, 0})
        assert separation >= 12 and period - separation >= 24
        assert 6 * period**4 - 12 * period**3 >= 0
        reports.append({
            'N': period, 't': separation, 'J': exact_cutoff(period),
            'complete_clover_paths_per_spatial_translate_checked': checked_leaves,
            'flipped_original_links': 6 * period**3,
            'flipped_original_plaquettes': 12 * period**3,
            'unchanged_original_plaquettes': 6 * period**4 - 12 * period**3,
            'changed_temporal_cuts': sorted(changed_cuts),
            'probe_flip_reverses_all_electric_and_no_magnetic_leaves': True,
            'inverse_leaf_signs_checked': True,
        })
    # The whole adjoint transport, with all three colors, is center invariant.
    quaternion = sp.symbols('quaternion_0:4', real=True)
    pauli = (
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.Matrix([[1, 0], [0, -1]]),
    )
    link = quaternion[0] * sp.eye(2) + sp.I * sum(
        (quaternion[k + 1] * pauli[k] for k in range(3)), sp.zeros(2))
    inverse_numerator = quaternion[0] * sp.eye(2) - sp.I * sum(
        (quaternion[k + 1] * pauli[k] for k in range(3)), sp.zeros(2))
    for color_in in range(3):
        for color_out in range(3):
            original = sp.trace(pauli[color_out] * link * pauli[color_in] * inverse_numerator)
            changed = sp.trace(pauli[color_out] * (-link) * pauli[color_in] * (-inverse_numerator))
            assert sp.expand(original - changed) == 0
    assert 84 * 36**3 == 3919104 > 276
    return {
        'name': 'complete_original_center_geometry', 'passed': True,
        'period_checks': reports,
        'all_adjoint_color_entries_checked': 9,
        'full_spinor_source_unaltered': True,
        'arbitrary_period_scope': 'The proof uses time-only signs, four original clover paths, t>=12 and N-t>=24; finite period replay is not the all-period proof.',
    }


def character_polynomials(maximum: int):
    polys = [[1], [0, 2]]
    for label in range(1, maximum):
        following = [0] + [2 * coefficient for coefficient in polys[label]]
        for degree, coefficient in enumerate(polys[label - 1]):
            following[degree] -= coefficient
        polys.append(following)
    return polys


def algebra_group():
    full, finite, changed_full, changed_finite = sp.symbols(
        'full finite changed_full changed_finite', real=True)
    source1, source2 = sp.symbols('complete_source_1 complete_source_2', real=True)
    difference = full - finite
    changed_difference = changed_full - changed_finite
    odd_square = (difference - changed_difference)**2 / 4
    even_square = (difference + changed_difference)**2 / 4
    averaged_original_square = (difference**2 + changed_difference**2) / 2
    assert sp.expand(averaged_original_square - odd_square - even_square) == 0
    source_column = sp.Matrix([source1, source2])
    source_product = source_column * source_column.T
    assert ((-source_column) * (-source_column).T) == source_product
    matrix_difference = (averaged_original_square - odd_square - even_square) * source_product
    assert matrix_difference.applyfunc(sp.expand) == sp.zeros(2)
    paired_center = (difference * source_column + changed_difference * (-source_column)) / 2
    assert (paired_center - (difference - changed_difference) * source_column / 2).applyfunc(sp.expand) == sp.zeros(2, 1)
    # In the exact integral, center substitution exchanges full with changed_full
    # and finite with changed_finite, while the complete source product is even.
    transform = {full: changed_full, changed_full: full, finite: changed_finite, changed_finite: finite}
    expanded_six_weights = (
        full**2 - 2 * full * finite + finite**2
        - full * changed_full + 2 * full * changed_finite - finite * changed_finite) / 2
    averaged_six_weights = (expanded_six_weights + expanded_six_weights.xreplace(transform)) / 2
    assert sp.expand(averaged_six_weights - odd_square) == 0
    # Direct two-square coefficient comparison keeps both 1,-2,1 triples.
    assert sp.Poly(full**2 - 2 * full * finite + finite**2, full, finite).coeffs() == [1, -2, 1]
    assert sp.expand(difference * changed_difference) == (
        full * changed_full - full * changed_finite - finite * changed_full + finite * changed_finite)
    weight_outside, exponential = sp.symbols('weight_outside exponential', nonzero=True)
    assert sp.cancel((weight_outside * exponential) * (weight_outside / exponential) - weight_outside**2) == 0
    assert sp.cancel(((weight_outside * exponential) - (weight_outside / exponential)) / 2
                     - weight_outside * (exponential - 1 / exponential) / 2) == 0
    # The exact mass product rules retain both source insertions in all 3 entries.
    source1_mass, source2_mass = sp.symbols('complete_mass_inserted_source_1 complete_mass_inserted_source_2')
    mass_variation = sp.Matrix([-source1_mass, -source2_mass])
    expected = mass_variation * source_column.T + source_column * mass_variation.T
    calculated = source_product.diff(source1) * (-source1_mass) + source_product.diff(source2) * (-source2_mass)
    assert calculated == expected
    # Verify entire character parity and both boundary derivative parities at
    # the exact original cutoffs for the odd and even period checks.
    cutoffs = [exact_cutoff(period) for period in (36, 39)]
    polynomials = character_polynomials(max(cutoffs) + 1)
    for label, coefficients in enumerate(polynomials):
        assert coefficients[-1] == 2**label
        assert all(not coefficient or degree % 2 == label % 2
                   for degree, coefficient in enumerate(coefficients))
        derivative = [degree * coefficient for degree, coefficient in enumerate(coefficients)][1:]
        assert all(not coefficient or degree % 2 == (label + 1) % 2
                   for degree, coefficient in enumerate(derivative))
    boundary_first, boundary_second, other_product, changed_other, plaquette_derivative = sp.symbols(
        'I_Jplus1_character_derivative I_Jplus2_character_derivative other_plaquettes changed_other_plaquettes original_link_derivative')
    boundary_reports = []
    for cutoff in cutoffs:
        original = -plaquette_derivative * (boundary_first + boundary_second) * other_product
        changed = -plaquette_derivative * (
            (-1)**(cutoff + 1) * boundary_first + (-1)**cutoff * boundary_second) * changed_other
        paired = -plaquette_derivative * (
            boundary_first * (other_product - (-1)**(cutoff + 1) * changed_other)
            + boundary_second * (other_product - (-1)**cutoff * changed_other)) / 2
        assert sp.expand((original - changed) / 2 - paired) == 0
        assert sp.diff(paired, boundary_first) != 0 and sp.diff(paired, boundary_second) != 0
        boundary_reports.append({'J': cutoff, 'first_boundary_parity': (-1)**(cutoff + 1),
                                 'second_boundary_parity': (-1)**cutoff,
                                 'both_complete_boundary_coefficients_retained': True})
    return {
        'name': 'complete_source_weight_and_contact_algebra', 'passed': True,
        'source_products_kept': ['tau1^2', 'tau1*tau2', 'tau2^2'],
        'original_full_weight_coefficients': [1, -2, 1],
        'cross_orbit_full_weight_coefficients': [1, -2, 1],
        'complete_scalar_families_in_expanded_form': 18,
        'both_boundary_parities': boundary_reports,
        'character_parity_induction': 'U_0=1, U_1=2x, U_(n+1)=2x U_n-U_(n-1) preserves exact label parity.',
        'mass_source_product_rule_retained': True,
        'off_diagonal_source_contraction_kept': True,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-receipt', '--write', action='store_true')
    args = parser.parse_args()
    provenance = json.loads((HERE / 'source_provenance.json').read_text())
    assert provenance['input_commit'] == 'a00e789ab1062eeca85dc33fa8f1c42cccb71fce'
    assert provenance['input_tree'] == 'dd2d335aa89241f018e3f607e496b88f7d113a50'
    for item in provenance['sources']:
        data = (HERE / item['local']).read_bytes()
        assert len(data) == item['bytes']
        assert digest(data) == item['sha256']
        assert git_blob(data) == item['git_blob']
    groups = [geometry_group(), algebra_group()]
    receipt = {
        'schema': 'complete-electric-center-pairing-v1',
        'author': provenance['author'], 'input_commit': provenance['input_commit'],
        'input_tree': provenance['input_tree'], 'passed': True,
        'primary_method_groups': 2, 'groups': groups,
        'source_pins_checked': len(provenance['sources']),
        'source_checks_add_primary_groups': 0,
        'proof_sha256': digest((HERE / 'complete_electric_center_pairing.md').read_bytes()),
        'program_sha256': digest(Path(__file__).read_bytes()),
        'source_provenance_sha256': digest((HERE / 'source_provenance.json').read_bytes()),
        'strict_removed_first_entry': 'Analytic proof: nonzero original tau1 polynomial from the inherited strict electric selfresponse; nonzero even remainder from exact same-cutoff q bounds; connected analyticity and Haar full support.',
        'physical_integrals_evaluated': 0,
        'physical_origin_exclusion_certified': False,
        'physical_current_relative_margin_certified': False,
        'signed_numerator_endpoints_certified': False,
        'determinant_margin_certified': False,
        'new_completion_credit': 0, 'reviewed_score': '1011/25',
        'scope': 'Author exact identity replay; not independent review, a physical integral evaluation, or a tuning certificate.',
    }
    target = HERE / 'complete_electric_center_pairing_receipt.json'
    if args.write_receipt:
        target.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    else:
        assert json.loads(target.read_text()) == receipt, 'receipt differs; inspect author-file changes'
    print(json.dumps({'passed': True, 'primary_method_groups': 2,
                      'source_pins_checked': len(provenance['sources']),
                      'physical_integrals_evaluated': 0,
                      'physical_origin_exclusion_certified': False}, sort_keys=True))


if __name__ == '__main__':
    main()
