#!/usr/bin/env python3
"""Exact auxiliary algebra for the original-block reuse theorem.

This is not an original Wilson field or a gauge quadrature.  The direct
exterior expansion, complementary Pfaffian recursion, and fine pushforward
are independent finite evaluations.  No files are written without --output.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import json
from pathlib import Path


ZERO = ()
ONE = (Fraction(1),)


def polynomial(values):
    values = [Fraction(value) for value in values]
    while values and values[-1] == 0:
        values.pop()
    return tuple(values)


def constant(value):
    return polynomial([value])


def add(left, right):
    answer = [Fraction(0)] * max(len(left), len(right))
    for i, value in enumerate(left):
        answer[i] += value
    for i, value in enumerate(right):
        answer[i] += value
    return polynomial(answer)


def scale(value, factor):
    return polynomial([coefficient * factor for coefficient in value])


def multiply(left, right):
    if not left or not right:
        return ZERO
    answer = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, first in enumerate(left):
        for j, second in enumerate(right):
            answer[i + j] += first * second
    return polynomial(answer)


def derivative(value):
    return polynomial([i * value[i] for i in range(1, len(value))])


def evaluate(value, mass):
    answer = Fraction(0)
    for coefficient in reversed(value):
        answer = answer * mass + coefficient
    return answer


def exterior_add(left, right):
    answer = dict(left)
    for mask, value in right.items():
        answer[mask] = add(answer.get(mask, ZERO), value)
        if not answer[mask]:
            del answer[mask]
    return answer


def exterior_scale(value, factor):
    return {mask: scaled for mask, coefficient in value.items()
            if (scaled := scale(coefficient, factor))}


def product_sign(left_mask, right_mask):
    crossings = 0
    bits = left_mask
    while bits:
        bit = bits & -bits
        crossings += (right_mask & (bit - 1)).bit_count()
        bits -= bit
    return -1 if crossings % 2 else 1


def exterior_multiply(left, right):
    answer = {}
    for left_mask, first in left.items():
        for right_mask, second in right.items():
            if left_mask & right_mask:
                continue
            mask = left_mask | right_mask
            value = scale(multiply(first, second),
                          product_sign(left_mask, right_mask))
            answer[mask] = add(answer.get(mask, ZERO), value)
            if not answer[mask]:
                del answer[mask]
    return answer


def exterior_exponential(quadratic, dimension):
    answer = {0: ONE}
    term = {0: ONE}
    for degree in range(1, dimension // 2 + 1):
        term = exterior_scale(exterior_multiply(term, quadratic),
                              Fraction(1, degree))
        answer = exterior_add(answer, term)
    return answer


def quadratic_form(matrix):
    answer = {}
    for i, row in enumerate(matrix):
        for j in range(i + 1, len(matrix)):
            if row[j]:
                answer[(1 << i) | (1 << j)] = row[j]
    return answer


def gaussian(matrix):
    return exterior_exponential(
        exterior_scale(quadratic_form(matrix), -1), len(matrix))


def oriented_integral(value, dimension):
    return scale(value.get((1 << dimension) - 1, ZERO),
                 (-1) ** (dimension // 2))


def integrate_fine(value, retained_dimension, fine_dimension):
    fine_mask = ((1 << fine_dimension) - 1) << retained_dimension
    answer = {}
    for mask, coefficient in value.items():
        if mask & fine_mask == fine_mask:
            answer[mask ^ fine_mask] = scale(
                coefficient, (-1) ** (fine_dimension // 2))
    return answer


def pfaffian(matrix):
    if not matrix:
        return ONE
    answer = ZERO
    for j in range(1, len(matrix)):
        keep = [i for i in range(len(matrix)) if i not in (0, j)]
        minor = [[matrix[i][k] for k in keep] for i in keep]
        answer = add(answer, scale(multiply(matrix[0][j], pfaffian(minor)),
                                   (-1) ** (j + 1)))
    return answer


def complementary_moment(matrix, subset):
    keep = [i for i in range(len(matrix)) if i not in subset]
    minor = [[matrix[i][j] for j in keep] for i in keep]
    crossings = sum(i > j for i in keep for j in subset)
    return scale(pfaffian(minor), (-1) ** (len(subset) // 2 + crossings))


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def matrix_product(left, right):
    return [[sum((left[i][k] * right[k][j] for k in range(len(right))),
                 Fraction(0)) for j in range(len(right[0]))]
            for i in range(len(left))]


def matrix_add(left, right):
    return [[first + second for first, second in zip(row_a, row_b)]
            for row_a, row_b in zip(left, right)]


def matrix_scale(matrix, factor):
    return [[factor * value for value in row] for row in matrix]


def identity(dimension):
    return [[Fraction(i == j) for j in range(dimension)]
            for i in range(dimension)]


def matrix_inverse(matrix):
    dimension = len(matrix)
    augmented = [list(row) + unit for row, unit in zip(matrix, identity(dimension))]
    for column in range(dimension):
        pivot = next(row for row in range(column, dimension)
                     if augmented[row][column])
        augmented[column], augmented[pivot] = augmented[pivot], augmented[column]
        divisor = augmented[column][column]
        augmented[column] = [value / divisor for value in augmented[column]]
        for row in range(dimension):
            if row == column:
                continue
            factor = augmented[row][column]
            augmented[row] = [first - factor * second
                              for first, second in zip(augmented[row], augmented[column])]
    return [row[dimension:] for row in augmented]


def matrix_rank(matrix):
    work = [list(row) for row in matrix]
    rank = 0
    for column in range(len(work[0])):
        pivot = next((row for row in range(rank, len(work)) if work[row][column]), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        divisor = work[rank][column]
        work[rank] = [value / divisor for value in work[rank]]
        for row in range(len(work)):
            if row != rank:
                factor = work[row][column]
                work[row] = [first - factor * second
                             for first, second in zip(work[row], work[rank])]
        rank += 1
        if rank == len(work):
            break
    return rank


def standard_charge(dimension):
    answer = [[Fraction(0) for _ in range(dimension)] for _ in range(dimension)]
    for i in range(0, dimension, 2):
        answer[i][i + 1] = 1
        answer[i + 1][i] = -1
    return answer


def make_fixture():
    fine_zero = [[Fraction(value) for value in row] for row in
                 ((0, 3, 1, -1), (-3, 0, 2, 0),
                  (-1, -2, 0, 4), (1, 0, -4, 0))]
    cross = [[Fraction(i == j + 2) for j in range(4)] for i in range(6)]
    target_retained = [[Fraction(0) for _ in range(6)] for _ in range(6)]
    target_retained[0][1], target_retained[1][0] = Fraction(1), Fraction(-1)
    correction = matrix_product(matrix_product(cross, matrix_inverse(fine_zero)),
                                transpose(cross))
    retained_zero = matrix_add(target_retained, matrix_scale(correction, -1))
    charge = standard_charge(6)
    fine_charge = standard_charge(4)
    retained = [[polynomial((retained_zero[i][j], charge[i][j]))
                 for j in range(6)] for i in range(6)]
    fine = [[polynomial((fine_zero[i][j], fine_charge[i][j]))
             for j in range(4)] for i in range(4)]
    full = [[ZERO for _ in range(10)] for _ in range(10)]
    interface_only = [[ZERO for _ in range(10)] for _ in range(10)]
    for i in range(6):
        for j in range(6):
            full[i][j] = retained[i][j]
    for i in range(4):
        for j in range(4):
            full[6 + i][6 + j] = fine[i][j]
            interface_only[6 + i][6 + j] = fine[i][j]
    for i in range(6):
        for j in range(4):
            full[i][6 + j] = interface_only[i][6 + j] = constant(cross[i][j])
            full[6 + j][i] = interface_only[6 + j][i] = constant(-cross[i][j])
    return full, retained, fine, interface_only, cross


def serial_polynomial(value):
    return [str(coefficient) for coefficient in value]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    full, retained, fine, interface_only, cross = make_fixture()
    full_gaussian = gaussian(full)
    retained_gaussian = gaussian(retained)
    fine_pushforward = integrate_fine(gaussian(interface_only), 6, 4)
    assert integrate_fine(full_gaussian, 6, 4) == exterior_multiply(
        retained_gaussian, fine_pushforward)

    degree_receipt = {}
    for mask, coefficient in fine_pushforward.items():
        degree = mask.bit_count()
        assert degree % 2 == 0 and degree <= 4
        assert len(coefficient) - 1 <= 2 - degree // 2
        key = str(degree)
        item = degree_receipt.setdefault(key, {'coefficient_count': 0, 'max_mass_degree': -1})
        item['coefficient_count'] += 1
        item['max_mass_degree'] = max(item['max_mass_degree'], len(coefficient) - 1)
    assert fine_pushforward[0] == polynomial((10, 7, 1))
    assert fine_pushforward[sum(1 << i for i in range(2, 6))] == ONE

    basis_rows = [{1 << i: ONE} for i in range(6)]
    probe_rows = [basis_rows[0], basis_rows[1],
                  exterior_add(basis_rows[0], basis_rows[2]),
                  exterior_add(basis_rows[1], basis_rows[3])]
    sink_rows = basis_rows + [exterior_add(basis_rows[i], basis_rows[(i + 1) % 6])
                              for i in range(6)]
    ordered_pairs = [exterior_multiply(sink, probe)
                     for sink in sink_rows for probe in probe_rows]
    for probe in probe_rows:
        assert integrate_fine(exterior_multiply(gaussian(interface_only), probe), 6, 4) == \
            exterior_multiply(fine_pushforward, probe)
    for pair in ordered_pairs:
        direct = oriented_integral(exterior_multiply(full_gaussian, pair), 10)
        blocked = oriented_integral(exterior_multiply(
            exterior_multiply(retained_gaussian, fine_pushforward), pair), 6)
        assert direct == blocked

    source_families = []
    for size in range(0, 7, 2):
        for subset in itertools.combinations(range(6), size):
            source = {sum(1 << i for i in subset): ONE}
            direct = oriented_integral(exterior_multiply(full_gaussian, source), 10)
            assert direct == complementary_moment(full, subset)
            source_families.append((subset, direct))
    assert len(source_families) == 32

    charge_full = [[constant(value) for value in row] for row in standard_charge(10)]
    charge_retained = [[constant(value) for value in row] for row in standard_charge(6)]
    negative_mass_full = exterior_scale(quadratic_form(charge_full), -1)
    negative_mass_retained = exterior_scale(quadratic_form(charge_retained), -1)
    fine_derivative = {mask: differentiated for mask, value in fine_pushforward.items()
                       if (differentiated := derivative(value))}
    blocked_derivative_factor = exterior_add(
        fine_derivative, exterior_multiply(negative_mass_retained, fine_pushforward))
    for source in [{0: ONE}] + ordered_pairs:
        amplitude = oriented_integral(exterior_multiply(full_gaussian, source), 10)
        inserted = oriented_integral(exterior_multiply(
            exterior_multiply(full_gaussian, negative_mass_full), source), 10)
        blocked_inserted = oriented_integral(exterior_multiply(
            exterior_multiply(retained_gaussian, blocked_derivative_factor), source), 6)
        assert derivative(amplitude) == inserted == blocked_inserted

    full_at_zero = [[evaluate(value, 0) for value in row] for row in full]
    fine_at_zero = [[evaluate(value, 0) for value in row] for row in fine]
    retained_at_zero = [[evaluate(value, 0) for value in row] for row in retained]
    retained_schur_at_zero = matrix_add(
        retained_at_zero, matrix_product(matrix_product(cross, matrix_inverse(fine_at_zero)),
                                        transpose(cross)))
    assert matrix_rank(full_at_zero) == 6
    assert matrix_rank(retained_schur_at_zero) == 2
    pair_values_at_zero = [evaluate(value, 0) for subset, value in source_families
                           if len(subset) == 2]
    assert len(pair_values_at_zero) == 15 and not any(pair_values_at_zero)
    quartet = complementary_moment(full, (2, 3, 4, 5))
    assert evaluate(quartet, 0) == 10
    assert evaluate(pfaffian(fine), -2) == 0
    assert evaluate(fine_pushforward[sum(1 << i for i in range(2, 6))], -2) == 1

    shear_cases = []
    for mass in (Fraction(-1, 2592), Fraction(0), Fraction(1, 2592)):
        fine_value = [[evaluate(value, mass) for value in row] for row in fine]
        retained_value = [[evaluate(value, mass) for value in row] for row in retained]
        full_value = [[evaluate(value, mass) for value in row] for row in full]
        off_diagonal = matrix_product(cross, matrix_inverse(fine_value))
        retained_schur = matrix_add(retained_value,
                                    matrix_product(off_diagonal, transpose(cross)))
        shear = identity(10)
        diagonal = [[Fraction(0) for _ in range(10)] for _ in range(10)]
        for i in range(6):
            for j in range(4):
                shear[i][6 + j] = off_diagonal[i][j]
            for j in range(6):
                diagonal[i][j] = retained_schur[i][j]
        for i in range(4):
            for j in range(4):
                diagonal[6 + i][6 + j] = fine_value[i][j]
        assert matrix_product(matrix_product(shear, diagonal), transpose(shear)) == full_value
        shear_cases.append(str(mass))
    squared_cross_bound = Fraction(2592, 2591) ** 2
    positive_minor = 4 - 3 * squared_cross_bound
    assert squared_cross_bound == Fraction(6718464, 6713281)
    assert squared_cross_bound < Fraction(4, 3) and positive_minor > 0
    actual_period = 36
    actual_dimensions = {
        'fine_majorana_positions': 12 * actual_period ** 3,
        'retained_majorana_positions': 12 * (actual_period ** 4 - actual_period ** 3),
        'full_majorana_positions': 12 * actual_period ** 4,
        'largest_fine_pair_count': 6 * actual_period ** 3,
        'blocked_probe_degree_bound': 12 * actual_period ** 3 + 1,
        'linear_sink_probe_degree_bound': 12 * actual_period ** 3 + 2,
        'cubic_sink_probe_degree_bound': 12 * actual_period ** 3 + 4,
        'cubic_sink_probe_mass_degree_bound': 12 * actual_period ** 3 + 6,
    }
    assert actual_dimensions == {
        'fine_majorana_positions': 559872,
        'retained_majorana_positions': 19595520,
        'full_majorana_positions': 20155392,
        'largest_fine_pair_count': 279936,
        'blocked_probe_degree_bound': 559873,
        'linear_sink_probe_degree_bound': 559874,
        'cubic_sink_probe_degree_bound': 559876,
        'cubic_sink_probe_mass_degree_bound': 559878,
    }

    receipt = {
        'status': 'passed',
        'scientific_groups': 4,
        'scope': 'Exact auxiliary Berezin/Pfaffian algebra and original dimension arithmetic; no Wilson gauge integral or timing claim.',
        'input_commit': 'e0af6b5b5d20183686d12ec51de5a99071bc8364',
        'groups': {
            'shared_interface_polynomial': {
                'auxiliary_fine_dimension': 4,
                'auxiliary_retained_dimension': 6,
                'complete_even_retained_source_subsets': len(source_families),
                'four_probe_outputs_retained': len(probe_rows),
                'ordered_sink_probe_pairs': len(ordered_pairs),
                'coefficient_degree_inventory': degree_receipt,
                'fine_vacuum_pfaffian_coefficients': serial_polynomial(pfaffian(fine)),
                'highest_interface_coefficient': '1',
                'direct_exterior_equals_fine_pushforward_equals_complementary_minors': True,
            },
            'complete_mass_response': {
                'source_families_including_vacuum': 1 + len(ordered_pairs),
                'retained_mass_contact_kept': True,
                'fine_polynomial_mass_contact_kept': True,
                'direct_derivative_equals_full_insertion_equals_blocked_response': True,
            },
            'kernel_strata': {
                'auxiliary_full_corank_at_zero_mass': 10 - matrix_rank(full_at_zero),
                'auxiliary_retained_corank_at_zero_mass': 6 - matrix_rank(retained_schur_at_zero),
                'vanishing_two_source_subsets_at_zero_mass': len(pair_values_at_zero),
                'ordered_four_source_subset': [2, 3, 4, 5],
                'ordered_four_source_value_at_zero_mass': '10',
                'fine_pfaffian_zero_test_mass_outside_physical_scope': '-2',
                'surviving_highest_interface_coefficient_at_fine_zero': '1',
            },
            'uniform_shear_and_original_dimensions': {
                'exact_auxiliary_shear_checks_at_masses': shear_cases,
                'squared_cross_bound': str(squared_cross_bound),
                'positive_two_by_two_minor': str(positive_minor),
                'uniform_singular_value_factor': 3,
                'uniform_matrix_condition_number_factor': 9,
                'original_period': actual_period,
                'actual_dimensions': actual_dimensions,
            },
        },
        'physical_signed_center_evaluated': False,
        'physical_response_determinant_excluded': False,
        'tuned_mass_constructed': False,
        'score_increment_claimed': '0',
    }
    encoded = json.dumps(receipt, indent=2, sort_keys=True) + '\n'
    if args.output is not None:
        args.output.write_text(encoded, encoding='utf-8')
    print(encoded, end='')


if __name__ == '__main__':
    main()
