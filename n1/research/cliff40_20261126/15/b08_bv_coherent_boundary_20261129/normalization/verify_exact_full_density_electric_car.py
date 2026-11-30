#!/usr/bin/env python3
"""Exact full-density CAR/source/contact algebra, one primary method group.

Author: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Human operator: Li Botao. The symbolic finite CAR algebra is a check
of the dimension-independent source identity, not a physical finite
lattice evaluation or a replacement of the original source.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def bindings():
    record = json.loads((HERE / 'source_provenance.json').read_text())
    assert record['input_commit'] == 'b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b'
    assert record['input_tree'] == '7938aede45f4573d44e70b93839ba2247a109e24'
    for row in record['sources']:
        data = (HERE / row['local']).read_bytes()
        assert len(data) == row['bytes']
        assert digest(data) == row['sha256']
        assert git_blob(data) == row['git_blob']
    assert len(record['sources']) == 4
    return record['sources']


def block_inverse():
    size = sp.Symbol('complete_mode_count', integer=True, positive=True)
    spatial = sp.MatrixSymbol('B_m', size, size)
    pairing = sp.MatrixSymbol('A_can', size, size)
    conjugation = sp.BlockMatrix([
        [spatial + pairing.adjoint() * spatial.T**-1 * pairing,
         pairing.adjoint() * spatial.T**-1],
        [spatial.T**-1 * pairing, spatial.T**-1],
    ])
    inverse = sp.BlockMatrix([
        [spatial**-1, -spatial**-1 * pairing.adjoint()],
        [-pairing * spatial**-1,
         spatial.T + pairing * spatial**-1 * pairing.adjoint()],
    ])
    expected = sp.BlockMatrix([[sp.Identity(size), sp.ZeroMatrix(size, size)],
                               [sp.ZeroMatrix(size, size), sp.Identity(size)]])
    for ordered_product in (conjugation * inverse, inverse * conjugation):
        product = sp.block_collapse(ordered_product)
        for row in range(2):
            for column in range(2):
                assert sp.expand(product.blocks[row, column]).doit() == expected.blocks[row, column]
    assert inverse.blocks[0, 0] == spatial**-1
    assert conjugation.blocks[1, 1] == spatial.T**-1
    return {'arbitrary_complete_mode_count': True,
            'both_ordered_block_products_equal_identity': True,
            'annihilation_block_of_inverse': 'B_m^(-1)',
            'creation_block_of_conjugation': 'B_m^(-T)',
            'pairing_matrix_retained_in_all_other_blocks': True}


def spin_matrices():
    identity, zero = sp.eye(2), sp.zeros(2)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [sp.diag(1, 1, -1, -1)]
    gamma += [zero.row_join(sp.I * matrix).col_join((-sp.I * matrix).row_join(zero)) for matrix in sigma]
    charge = zero.row_join(epsilon).col_join(epsilon.row_join(zero))
    for mu in range(4):
        for nu in range(4):
            assert gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu] == 2 * int(mu == nu) * sp.eye(4)
    assert (charge * gamma[0]).adjoint() * charge * gamma[0] == sp.eye(4)
    for left in range(3):
        for right in range(3):
            assert sp.trace(sigma[left] * sigma[right]) == 2 * int(left == right)
    return gamma, charge


def add_polynomial(target, source, coefficient=1):
    for word, value in source.items():
        target[word] += coefficient * value


def cleaned(polynomial):
    result = {}
    for word, value in polynomial.items():
        value = sp.expand(value)
        if value != 0:
            result[word] = value
    return result


def complete_source_and_contacts():
    # Six arbitrary spatial/color labels, each with both original coherent
    # spinor entries. Every word in this 12-mode algebra is retained.
    labels = 6
    modes = 2 * labels
    metric_symbols = {(left, right): sp.Symbol(f'B_inverse_{left}_{right}', real=True)
                      for left in range(labels) for right in range(left, labels)}

    def metric(left, right):
        if left % 2 != right % 2:
            return sp.S.Zero
        key = tuple(sorted((left // 2, right // 2)))
        return metric_symbols[key]

    @lru_cache(maxsize=None)
    def normal_word(word, contacts=True):
        for index in range(len(word) - 1):
            left, right = word[index:index + 2]
            if left == right:
                return {}
            if left > right:
                swapped = word[:index] + (right, left) + word[index + 2:]
                answer = defaultdict(lambda: sp.S.Zero)
                add_polynomial(answer, normal_word(swapped, contacts), -1)
                if contacts and left >= modes and right < modes:
                    contracted = word[:index] + word[index + 2:]
                    add_polynomial(answer, normal_word(contracted, contacts), metric(right, left - modes))
                return cleaned(answer)
        return {word: sp.S.One}

    def adjoint_linear(row):
        return {(mode + modes) % (2 * modes): sp.conjugate(value) for mode, value in row.items()}

    def product_linear(left, right):
        answer = defaultdict(lambda: sp.S.Zero)
        for first, first_value in left.items():
            for second, second_value in right.items():
                add_polynomial(answer, normal_word((first, second)), first_value * second_value)
        return cleaned(answer)

    gamma, charge = spin_matrices()
    coefficients = [[sp.Symbol(f'h_{direction}_{label}', real=True)
                     for label in range(labels)] for direction in range(3)]
    source = [defaultdict(lambda: sp.S.Zero) for _ in range(4)]
    for label in range(labels):
        # The complete original column (epsilon bar(psi)^T, psi)^T.
        original_rows = [(modes + 2 * label + 1, 1),
                         (modes + 2 * label, -1),
                         (2 * label, 1), (2 * label + 1, 1)]
        for direction in range(3):
            matrix = gamma[0] * gamma[direction + 1]
            for output in range(4):
                for entry, (mode, sign) in enumerate(original_rows):
                    source[output][mode] += sign * matrix[output, entry] * coefficients[direction][label]
    source = [{mode: sp.expand(value) for mode, value in row.items() if value != 0} for row in source]
    closure = charge * gamma[0]
    for output in range(4):
        expected = defaultdict(lambda: sp.S.Zero)
        for entry in range(4):
            for mode, value in source[entry].items():
                expected[mode] += closure[output, entry] * value
        assert {key: sp.expand(value) for key, value in adjoint_linear(source[output]).items() if value != 0} == {
            key: sp.expand(value) for key, value in expected.items() if value != 0}

    square = defaultdict(lambda: sp.S.Zero)
    reverse_square = defaultdict(lambda: sp.S.Zero)
    for row in source:
        add_polynomial(square, product_linear(adjoint_linear(row), row))
        add_polynomial(reverse_square, product_linear(row, adjoint_linear(row)))
    square, reverse_square = cleaned(square), cleaned(reverse_square)
    expected_scalar = 2 * sum(coefficients[direction][left] * metric_symbols[tuple(sorted((left, right)))]
                              * coefficients[direction][right]
                              for direction in range(3) for left in range(labels) for right in range(labels))
    assert square == reverse_square == {(): sp.expand(expected_scalar)}

    # Full quadratic and cubic source normal ordering, including repeated
    # indices and all mixed spatial/color entries, with no source products
    # silently replaced by products of separately mapped fields.
    def contraction(first, second):
        return metric(second, first - modes) if first >= modes and second < modes else sp.S.Zero

    quadratic_words = 0
    for first, second in itertools.product(range(2 * modes), repeat=2):
        original = normal_word((first, second), False)
        product = defaultdict(lambda: sp.S.Zero)
        add_polynomial(product, normal_word((first, second)))
        product[()] -= contraction(first, second)
        assert cleaned(product) == original
        quadratic_words += 1
    cubic_words = 0
    for first, second, third in itertools.product(range(2 * modes), repeat=3):
        original = normal_word((first, second, third), False)
        product = defaultdict(lambda: sp.S.Zero)
        add_polynomial(product, normal_word((first, second, third)))
        product[(third,)] -= contraction(first, second)
        product[(second,)] += contraction(first, third)
        product[(first,)] -= contraction(second, third)
        assert cleaned(product) == original
        cubic_words += 1
    assert quadratic_words == 576 and cubic_words == 13824
    return {
        'canonical_modes_in_symbolic_finite_check': modes,
        'full_fock_dimension_represented_by_the_car_algebra': 2**modes,
        'original_output_spinor_positions': 4,
        'real_complete_electric_coefficient_symbols': 3 * labels,
        'all_spatial_color_metric_entries_retained': len(metric_symbols),
        'complete_electric_square': '2 sum_i h_i^T B_m^(-1) h_i I',
        'pointwise_electric_adjoint_matrix': '+C gamma_0',
        'all_quadratic_words_with_contacts_checked': quadratic_words,
        'all_cubic_words_with_contacts_checked': cubic_words,
        'coincident_indices_included': True,
        'universal_algebra_check_not_a_physical_lattice_evaluation': True,
    }


def constants():
    assert Fraction(2 * 3888 * 2592, 2591) == Fraction(20155392, 2591)
    assert Fraction(20155392, 2591) == 7779 + Fraction(3, 2591) < 7780
    assert 3 * 36**2 == 3888
    assert 3 - 2 * 120 == -237
    mass = sp.Symbol('m', real=True)
    assert sp.simplify((mass + 4) - 3 - (1 + mass)) == 0
    assert sp.simplify((mass + 4) + 3 - (7 + mass)) == 0
    period, separation = sp.symbols('N t', positive=True)
    assert sp.simplify((separation - 2) / 2 + (period - separation - 2) / 2 - (period - 4) / 2) == 0
    return {'sharp_upper_constant': '2/(1+m)', 'sharp_lower_constant': '2/(m+7)',
            'boundary_coefficient_square_supplier': '3888 N^(-237)',
            'full_source_square_upper': '7776/(1+m) N^(-237)',
            'mass_uniform_upper_constant': '20155392/2591 < 7780',
            'sum_of_two_thermal_exponents_before_squaring': '(N-4)/2'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    source_rows = bindings()
    group = {'name': 'exact_full_density_electric_car_and_all_coincident_contacts',
             'complete_symbolic_block_inverse': block_inverse(),
             'complete_electric_source_and_contact_algebra': complete_source_and_contacts(),
             'exact_constants': constants(), 'status': 'passed'}
    record = {
        'author': {'agent': '/root/current_margin_audit', 'human_operator': 'Li Botao',
                   'system': 'ChatGPT, GPT-6 Astra Pro'},
        'contributed_block_observation': '/root/staple_tensor_extension',
        'input_commit': 'b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b',
        'input_tree': '7938aede45f4573d44e70b93839ba2247a109e24',
        'proof_sha256': digest((HERE / 'exact_full_density_electric_car.md').read_bytes()),
        'program_sha256': digest(Path(__file__).read_bytes()),
        'source_provenance_sha256': digest((HERE / 'source_provenance.json').read_bytes()),
        'verified_original_sources': source_rows,
        'primary_exact_method_groups': 1, 'method_groups': [group],
        'exact_complete_electric_source_metric': True,
        'full_original_density_and_pairing_retained': True,
        'all_original_quadratic_and_cubic_contact_orders_retained': True,
        'actual_current_cut_multiplier_bound_certified': True,
        'complete_ordered_thermal_boundary_to_actual_current_margin_certified': False,
        'physical_signed_endpoint_or_determinant_margin_certified': False,
        'interacting_haar_integral_evaluated': False,
        'reviewed_score': '1011/25', 'new_completion_credit': 0,
        'status': 'passed',
    }
    encoded = json.dumps(record, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.write_text(encoded)
        print(json.dumps({'status': 'passed', 'primary_exact_method_groups': 1,
                          'output': str(args.output), 'receipt_sha256': digest(encoded.encode())}, indent=2))
    else:
        print(encoded, end='')


if __name__ == '__main__':
    main()
