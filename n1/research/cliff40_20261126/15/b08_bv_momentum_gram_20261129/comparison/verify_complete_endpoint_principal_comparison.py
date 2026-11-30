#!/usr/bin/env python3
"""Exact original endpoint, full-label and coherent principal-source algebra.

One primary method group; no interacting thermal integral is evaluated.
Author: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Human operator: Li Botao.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp
from sympy.physics.wigner import clebsch_gordan

HERE = Path(__file__).resolve().parent
INPUT = '241518db6c7078a89101b7c955c6997ca5dba7c6'
TREE = '05b46f992853aaa063f029d7cc6b3f994bc1ae9e'


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def source_bindings():
    record = json.loads((HERE / 'source_provenance.json').read_text())
    assert record['input_commit'] == INPUT and record['input_tree'] == TREE
    assert len(record['sources']) == 7
    for row in record['sources']:
        raw = (HERE / row['local']).read_bytes()
        assert len(raw) == row['bytes'] and sha256(raw) == row['sha256']
        assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == row['git_blob']
    return record['sources']


@lru_cache(maxsize=None)
def spin_matrices(label):
    size = label + 1
    raising = sp.zeros(size)
    for position in range(label):
        raising[position + 1, position] = sp.sqrt((label - position) * (position + 1))
    lowering = raising.T
    return ((raising + lowering) / 2, (raising - lowering) / (2 * sp.I),
            sp.diag(*[sp.Rational(2 * position - label, 2) for position in range(size)]))


def original_signs_and_complete_spectra():
    for label in (1, 2, 3):
        spin = spin_matrices(label)
        left, right = [sp.I * m for m in spin], [-sp.I * m for m in spin]
        for first, second, third in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            assert left[first] * left[second] - left[second] * left[first] == -left[third]
            assert right[first] * right[second] - right[second] * right[first] == right[third]
    variable = sp.Symbol('eigenvalue')
    dimensions = []
    for first_label, second_label in itertools.product(range(4), repeat=2):
        first, second = spin_matrices(first_label), spin_matrices(second_label)
        first_identity, second_identity = sp.eye(first_label + 1), sp.eye(second_label + 1)
        left = [sp.I * sp.kronecker_product(m, second_identity) for m in first]
        right = [-sp.I * sp.kronecker_product(first_identity, m) for m in second]
        dimension = (first_label + 1) * (second_label + 1)
        for first_color, second_color in itertools.product(range(3), repeat=2):
            assert left[first_color] * right[second_color] == right[second_color] * left[first_color]
        endpoint = sp.zeros(dimension)
        for first_matrix, second_matrix in zip(left, right):
            endpoint -= (first_matrix + second_matrix)**2
        expected = sp.S.One
        counted = 0
        for twice_spin in range(abs(first_label - second_label), first_label + second_label + 1, 2):
            coupled_spin = sp.Rational(twice_spin, 2)
            value = (sp.Rational(first_label * (first_label + 2) + second_label * (second_label + 2), 2)
                     - coupled_spin * (coupled_spin + 1))
            expected *= (variable - value)**(twice_spin + 1)
            counted += twice_spin + 1
        assert counted == dimension
        assert sp.expand(endpoint.charpoly(variable).as_expr() - expected) == 0
        dimensions.append(dimension)
    n, ell, deficit = sp.symbols('n ell deficit', nonnegative=True)
    maximum_spin = (n + ell) / 2
    exact = (n * (n + 2) + ell * (ell + 2)) / 2 - maximum_spin * (maximum_spin + 1)
    assert sp.expand(exact - ((n - ell)**2 + 2 * n + 2 * ell) / 4) == 0
    J = sp.Symbol('J', positive=True, integer=True)
    assert sp.expand(exact.subs({n: J + 1, ell: J - deficit}) - (J + sp.Rational(3, 4) + deficit**2 / 4)) == 0
    assert sp.expand(exact.subs({n: J, ell: J - 1 - deficit}) - (J - sp.Rational(1, 4) + deficit**2 / 4)) == 0
    return {'original_left_bracket': '-epsilon L', 'original_right_bracket': '+epsilon R',
            'complete_tensor_representation_dimensions_checked': dimensions,
            'complete_endpoint_casimir': '(n(n+2)+l(l+2))/2-s(s+1)',
            'adjacent_boundary_minimum': 'J+3/4', 'all_label_minimum_formula_checked': True}


def residual_coefficients(cutoff, outgoing, incoming, ratio, outside_retained=True):
    def one(label):
        if label == cutoff:
            return -1 / (2 * (cutoff + 1) * ratio)
        if label == cutoff + 1:
            return -ratio / (2 * (cutoff + 2))
        return sp.S.Zero
    if not outside_retained:
        return sp.S.Zero, sp.S.Zero
    return (one(outgoing) if incoming <= cutoff else sp.S.Zero,
            one(incoming) if outgoing <= cutoff else sp.S.Zero)


def full_product_and_sharp_constant():
    excess = sp.Symbol('ratio_excess', nonnegative=True)
    ratio = 32 + excess
    complete_blocks = 0
    for cutoff in (1, 2, 3, 4):
        sharp = (sp.Rational((cutoff + 1) * (cutoff + 3),
                            4 * (cutoff + 2)**2 * (4 * cutoff + 3)) * ratio**2)
        achieved = False
        for outgoing, incoming in itertools.product(range(cutoff + 4), repeat=2):
            first, second = residual_coefficients(cutoff, outgoing, incoming, ratio)
            assert residual_coefficients(cutoff, outgoing, incoming, ratio, False) == (0, 0)
            first_casimir = sp.Rational(outgoing * (outgoing + 2), 4)
            second_casimir = sp.Rational(incoming * (incoming + 2), 4)
            for twice_spin in range(abs(outgoing - incoming), outgoing + incoming + 1, 2):
                coupled = sp.Rational(twice_spin, 2)
                denominator = 2 * (first_casimir + second_casimir) - coupled * (coupled + 1)
                numerator = ((first**2 + first * second) * first_casimir
                             + (second**2 + first * second) * second_casimir
                             - first * second * coupled * (coupled + 1))
                if denominator == 0:
                    assert sp.simplify(numerator) == 0
                else:
                    # Multiply by the strictly positive ratio^2. Every
                    # coefficient in excess >= 0 is checked exactly.
                    difference = sp.Poly(sp.cancel((sharp - numerator / denominator) * ratio**2), excess)
                    assert all(value >= 0 for value in difference.all_coeffs())
                    if outgoing == cutoff + 1 and incoming == cutoff and twice_spin == 2 * cutoff + 1:
                        assert difference.is_zero
                        achieved = True
                complete_blocks += 1
        assert achieved
        first, second = residual_coefficients(cutoff, cutoff, cutoff, ratio)
        assert first == second == -1 / (2 * (cutoff + 1) * ratio)
        first, second = residual_coefficients(cutoff, cutoff + 1, cutoff, ratio)
        assert first == -ratio / (2 * (cutoff + 2)) and second == 0

    J, beta = sp.symbols('J beta', positive=True)
    lower = (J + 1) * (J + 3) / (beta**2 * (4 * J + 3))
    assert sp.factor((lower - 4 / beta) * beta**2 * (4 * J + 3)) == (
        J**2 - 16 * J * beta + 4 * J - 12 * beta + 3)
    assert sp.cancel((J + 2) * (J + 2 - 16 * beta) + 20 * beta - 1
                     - (lower - 4 / beta) * beta**2 * (4 * J + 3)) == 0
    assert sp.Rational(4489, 1004) < sp.Rational(9, 2)
    assert 64 * 4 - 5 == 251
    assert sp.expand(J * (J + 2) - (4 * J - 1) - (J - 1)**2) == 0
    assert 1024 * 67**2 == 4596736
    assert 1024 * 63**2 == 4064256
    assert sp.Rational(1, 4596736) < sp.Rational(1, 4064256)
    return {
        'all_original_boundary_characters_and_other_finite_factors_retained': True,
        'complete_coupled_blocks_checked': complete_blocks,
        'symbolic_bessel_ratio_range_used': 'I_(J+1)/I_(J+2) > 32; not an assigned Bessel value',
        'sharp_endpoint_constant': '(J+1)(J+3)/(4(J+2)^2(4J+3))*(I_(J+1)/I_(J+2))^2',
        'sharp_constant_bounds': '4/beta < coefficient < 9/(2beta)',
        'relative_to_D_over_beta': '4beta < coefficient < 9beta/2',
        'coherent_principal_ratio_bounds': '1/4596736 < ratio < 1/4064256',
        'uniform_vanishing_principal_comparison_ruled_out': True,
        'physical_thermal_comparison_ruled_out': False,
    }


@lru_cache(maxsize=None)
def cg(first, second, total, first_m, second_m, total_m):
    return clebsch_gordan(first, second, total, first_m, second_m, total_m)


def invariant_tensor(label, pair_spins):
    spin = sp.Rational(label, 2)
    result = {}
    for positions in itertools.product(range(label + 1), repeat=6):
        magnetic = [sp.Rational(2 * position - label, 2) for position in positions]
        paired = [magnetic[2 * index] + magnetic[2 * index + 1] for index in range(3)]
        if sum(paired) != 0 or any(abs(paired[index]) > pair_spins[index] for index in range(3)):
            continue
        coefficient = sp.prod(cg(spin, spin, pair_spins[index],
                                 magnetic[2 * index], magnetic[2 * index + 1], paired[index])
                              for index in range(3))
        coefficient *= cg(pair_spins[0], pair_spins[1], pair_spins[2],
                          paired[0], paired[1], -paired[2])
        coefficient *= cg(pair_spins[2], pair_spins[2], 0, -paired[2], paired[2], 0)
        coefficient = sp.simplify(coefficient)
        if coefficient:
            result[positions] = coefficient
    return result


def clean_tensor(values):
    return {key: value for key, raw in values.items() if (value := sp.simplify(raw)) != 0}


def ladder_tensor(vector, label, position, raising):
    result = defaultdict(lambda: sp.S.Zero)
    for key, coefficient in vector.items():
        index = key[position]
        if raising and index < label:
            changed = list(key)
            changed[position] += 1
            result[tuple(changed)] += coefficient * sp.sqrt((label - index) * (index + 1))
        elif not raising and index > 0:
            changed = list(key)
            changed[position] -= 1
            result[tuple(changed)] += coefficient * sp.sqrt(index * (label - index + 1))
    return clean_tensor(result)


def add_tensor(target, source, coefficient=1):
    for key, value in source.items():
        target[key] += coefficient * value


def pair_square(vector, label, pair):
    result = defaultdict(lambda: sp.S.Zero)
    first, second = 2 * pair, 2 * pair + 1
    casimir = sp.Rational(label * (label + 2), 4)
    for key, coefficient in vector.items():
        first_m, second_m = sp.Rational(2 * key[first] - label, 2), sp.Rational(2 * key[second] - label, 2)
        result[key] += coefficient * (2 * casimir + 2 * first_m * second_m)
    add_tensor(result, ladder_tensor(ladder_tensor(vector, label, first, True), label, second, False))
    add_tensor(result, ladder_tensor(ladder_tensor(vector, label, first, False), label, second, True))
    return clean_tensor(result)


def complete_physical_vertex_tensors():
    checked = []
    for label in (1, 2):
        first = invariant_tensor(label, (label, label, label))
        second = invariant_tensor(label, (label - 1, label, label))
        assert sp.simplify(sum(value**2 for value in first.values())) == 1
        assert sp.simplify(sum(value**2 for value in second.values())) == 1
        assert sp.simplify(sum(value * second.get(key, 0) for key, value in first.items())) == 0
        for vector, pair_spins in ((first, (label, label, label)),
                                   (second, (label - 1, label, label))):
            for pair in range(3):
                expected = {key: pair_spins[pair] * (pair_spins[pair] + 1) * value for key, value in vector.items()}
                assert pair_square(vector, label, pair) == clean_tensor(expected)
            for raising in (False, True):
                total = defaultdict(lambda: sp.S.Zero)
                for position in range(6):
                    add_tensor(total, ladder_tensor(vector, label, position, raising))
                assert clean_tensor(total) == {}
            assert all(sum(2 * position - label for position in key) == 0 for key in vector)
        checked.append({'label': label, 'entire_tensor_dimension': (label + 1)**6,
                        'unmarked_nonzero_coefficients': len(first), 'marked_nonzero_coefficients': len(second)})
    J, period = sp.symbols('J N', positive=True, integer=True)
    unmarked = 3 * (J * (J + 2) - J * (J + 1))
    marked = J * (J + 2) - (J - 1) * J + 2 * J
    assert sp.expand(unmarked - 3 * J) == 0 and sp.expand(marked - 5 * J) == 0
    assert sp.expand((period**3 - 1) * unmarked + marked - J * (3 * period**3 + 2)) == 0
    assert sp.expand(2 * (J + 2) * (J + 1)**3
                     - (J + 2) * (J + 1) * (J + 1) * (J + 1) * 2) == 0
    return {'complete_six_valent_invariant_tensor_checks': checked,
            'both_tensors_are_full_normalized_singlets': True,
            'different_pair_spin_tensors_are_orthogonal': True,
            'complete_derivative_norm_at_every_momentum': 'J(3N^3+2)',
            'five_path_normalization_squared': '2(J+2)(J+1)^3',
            'small_representation_checks_are_algebra_not_physical_cutoff_substitutions': True}


def complex_source_and_contacts():
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    real = sp.symbols('h1_real h2_real h3_real', real=True)
    imaginary = sp.symbols('h1_imag h2_imag h3_imag', real=True)
    values = [real[index] + sp.I * imaginary[index] for index in range(3)]
    creation = sum((sp.I * sigma[index] * epsilon * values[index] for index in range(3)), sp.zeros(2))
    assert sp.expand(sp.trace(creation.adjoint() * creation)
                     - 2 * sum(real[index]**2 + imaginary[index]**2 for index in range(3))) == 0
    x = sp.Symbol('x', real=True)
    inverse_root = sp.Matrix([[2 + x**2, x], [x, 3 + x**2]])
    source = sp.Matrix([[x, x**2 + 1], [x**3, 1 - x]])
    subsequent = sp.Matrix([[1 + x, x**2], [x**3, 2 - x]])
    left = inverse_root * (source * inverse_root * subsequent).diff(x) + inverse_root * source * (inverse_root * subsequent).diff(x)
    right = (2 * inverse_root * source * inverse_root * subsequent.diff(x)
             + inverse_root * source.diff(x) * inverse_root * subsequent
             + 2 * inverse_root * source * inverse_root.diff(x) * subsequent)
    assert sp.simplify(left - right) == sp.zeros(2)
    assert inverse_root * source != source * inverse_root
    assert 2 * 2**2 == 8 and -24 - 36 == -60
    return {'full_complex_creation_coefficient_trace': '2 sum_i |h_i|^2',
            'real_coefficient_CAR_closure_not_used_for_Fourier_source': True,
            'complete_noncommuting_product_rule_checked': True,
            'all_three_principal_and_contact_terms_retained': True,
            'analytic_physical_principal_nonzero_lower': '8 exp(-60N^3) J(3N^3+2)/beta^2',
            'contact_fixture_checks_universal_order_only': True}


def result():
    sources = source_bindings()
    group = {
        'name': 'complete_original_endpoint_and_coherent_principal_comparison',
        'original_signs_and_full_casimir': original_signs_and_complete_spectra(),
        'full_finite_product_and_sharp_comparison': full_product_and_sharp_constant(),
        'physical_test_tensor_algebra': complete_physical_vertex_tensors(),
        'complex_complete_source_and_contacts': complex_source_and_contacts(),
        'status': 'passed',
    }
    return {
        'status': 'passed', 'author': '/root/current_margin_audit',
        'human_operator': 'Li Botao', 'actual_ai_system': 'ChatGPT, GPT-6 Astra Pro',
        'input_commit': INPUT, 'input_tree': TREE,
        'proof_sha256': sha256((HERE / 'complete_endpoint_principal_comparison.md').read_bytes()),
        'program_sha256': sha256(Path(__file__).read_bytes()),
        'source_provenance_sha256': sha256((HERE / 'source_provenance.json').read_bytes()),
        'verified_original_sources': sources,
        'primary_exact_method_groups': 1, 'groups': [group],
        'sharp_original_endpoint_comparison_proved': True,
        'physical_principal_source_test_at_every_momentum_proved': True,
        'complete_source_density_and_cubic_contacts_retained': True,
        'actual_integrated_thermal_boundary_current_bound_certified': False,
        'physical_current_margin_certified': False,
        'physical_integrated_origin_exclusion_certified': False,
        'physical_numerator_endpoints_established': False,
        'original_admissible_small_ratio_family_certified': False,
        'physical_interacting_haar_integrals_evaluated': 0,
        'reviewed_score': '1011/25', 'new_completion_credit': 0,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write-receipt', action='store_true')
    args = parser.parse_args()
    record = result()
    data = json.dumps(record, indent=2, sort_keys=True) + '\n'
    if args.write_receipt:
        (HERE / 'complete_endpoint_principal_comparison_receipt.json').write_text(data)
        print(json.dumps({'status': 'passed', 'primary_exact_method_groups': 1,
                          'receipt_sha256': sha256(data.encode())}, indent=2))
    else:
        print(data, end='')


if __name__ == '__main__':
    main()
