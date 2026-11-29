#!/usr/bin/env python3
"""Independent consumer audit of the complete serialized source tensor.

Reviewer: ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance.
Human operator: Li Botao. No primary scientific group is added.
The author program is not imported. Positivity is checked by direct
interval Schur elimination on matrices reconstructed from radial data.
"""

from fractions import Fraction
from hashlib import sha256
from math import comb, factorial
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parents[1]
DENOMINATOR = 1 << 4096


def decode(value):
    lower, upper = (int(x, 16) for x in value)
    assert lower <= upper
    return lower, upper


def plus(first, second):
    return first[0] + second[0], first[1] + second[1]


def minus(first, second):
    return first[0] - second[1], first[1] - second[0]


def scale(interval, integer):
    endpoints = (interval[0] * integer, interval[1] * integer)
    return min(endpoints), max(endpoints)


def upper_divide(integer, denominator):
    return -((-integer) // denominator)


def multiply(first, second):
    corners = [a * b for a in first for b in second]
    return min(corners) // DENOMINATOR, upper_divide(max(corners), DENOMINATOR)


def quotient(first, second):
    assert second[0] > 0
    lower = [a * DENOMINATOR // b for a in first for b in second]
    upper = [upper_divide(a * DENOMINATOR, b) for a in first for b in second]
    return min(lower), max(upper)


def tensor_maps(payload):
    rows = payload['all_reduced_degree26_monomial_slots']
    actual = {tuple(row['powers']): row for row in rows}
    expected = {
        (a, i, j, k)
        for a in (0, 1)
        for i in range(27 - a)
        for j in range(27 - a - i)
        for k in range(27 - a - i - j)
    }
    assert len(rows) == len(actual) == len(expected) == 6930
    assert set(actual) == expected
    nonzero_slots = 0
    for powers, row in actual.items():
        a, i, j, k = powers
        if any(x % 2 for x in (i, j, k)):
            assert row == {'powers': list(powers), 'exact_zero': True}
        else:
            pairs = (i // 2, j // 2, k // 2)
            total = sum(pairs)
            factor = Fraction(factorial(total), factorial(2 * total + 1))
            for count in pairs:
                factor *= Fraction(factorial(2 * count), factorial(count))
            assert row['radial_slot'] == [a, total]
            assert Fraction(*row['angular_factor']) == factor
            nonzero_slots += 1
    return nonzero_slots


def read_radial(rows):
    result = {tuple(row['slot']): {name: decode(row[name])
                                  for name in ('full', 'mixed', 'retained', 'error')}
              for row in rows}
    expected = {(0, k) for k in range(14)} | {(1, k) for k in range(13)}
    assert len(rows) == len(result) == 27 and set(result) == expected
    return result


def radial_power(radial, weight, scalar_power, spatial_power):
    # q0^(2r+a)(1-q0^2)^l, by binomial expansion in 1-q0^2.
    # This uses the stored radial moments directly; the author instead
    # constructs them from ordinary power moments and uses interval LDL.
    remainder, parity = divmod(scalar_power, 2)
    result = (0, 0)
    for k in range(remainder + 1):
        result = plus(result, scale(radial[(parity, spatial_power + k)][weight],
                                    (-1)**k * comb(remainder, k)))
    return result


def schur_positive(matrix):
    # Every updated submatrix encloses the actual Schur complement.
    # Direct symmetric elimination is independent of the author's LDL arrays.
    matrix = [row[:] for row in matrix]
    count = 0
    for pivot_index in range(len(matrix)):
        pivot = matrix[pivot_index][pivot_index]
        assert pivot[0] > 0, ('nonpositive_review_pivot', pivot_index)
        count += 1
        for i in range(pivot_index + 1, len(matrix)):
            for j in range(i, len(matrix)):
                correction = quotient(multiply(matrix[i][pivot_index],
                                                matrix[pivot_index][j]), pivot)
                updated = minus(matrix[i][j], correction)
                matrix[i][j] = updated
                matrix[j][i] = updated
    return count


def all_source_comparison(radial, exponent):
    normalization = radial[(0, 0)]['full']
    pivots = 0
    dimension_sum = 0
    for angular_degree in range(14):
        dimension = 14 - angular_degree
        matrix = []
        for i in range(dimension):
            row = []
            for j in range(dimension):
                full = radial_power(radial, 'full', i + j, angular_degree)
                error = radial_power(radial, 'error', i + j, angular_degree)
                row.append(quotient(minus(full, scale(error, 1 << exponent)),
                                    normalization))
            matrix.append(row)
        pivots += schur_positive(matrix)
        dimension_sum += dimension * (2 * angular_degree + 1)
    assert pivots == 105 and dimension_sum == 1015
    return {'positive_schur_pivots': pivots,
            'complete_source_dimension': dimension_sum,
            'squared_error_factor': f'2^-{exponent}'}


def main():
    source = ROOT / 'staple/complete_joint_staple_tensor.json'
    data = source.read_bytes()
    payload = json.loads(data)
    assert payload['dyadic_denominator_power'] == 4096
    assert payload['single_star_common_positive_factor'] == '36^-48'
    assert payload['joint_two_star_common_positive_factor'] == '36^-96'
    nonzero_slots = tensor_maps(payload)
    aligned = read_radial(payload['single_star_radial_slots'])
    zero = read_radial(payload['zero_staple_complete_source_tensor']['single_star_radial_slots'])
    assert all(all(value == (0, 0) for value in zero[(1, k)].values())
               for k in range(13))

    joint = payload['joint_two_star_radial_slots']
    assert len(joint) == 729
    seen = set()
    for row in joint:
        left, right = tuple(row['left_slot']), tuple(row['right_slot'])
        assert (left, right) not in seen
        seen.add((left, right))
        expected = plus(minus(multiply(aligned[left]['full'], aligned[right]['full']),
                              scale(multiply(aligned[left]['mixed'], aligned[right]['mixed']), 2)),
                        multiply(aligned[left]['retained'], aligned[right]['retained']))
        assert decode(row['joint_error']) == expected
    assert seen == {(a, b) for a in aligned for b in aligned}

    full, mixed, error = (aligned[(0, 0)][name] for name in ('full', 'mixed', 'error'))
    odd = aligned[(1, 0)]['error']
    difference = minus(full, mixed)
    assert error[0] * (1 << 1668) > full[1]
    assert error[1] * (1 << 1667) < full[0]
    assert difference[0] * (1 << 1044) > full[1]
    assert difference[1] * (1 << 1043) < full[0]
    assert 1000000 * odd[0] > 996507 * error[1]
    assert 1000000 * odd[1] < 996508 * error[0]
    zero_full, zero_error = zero[(0, 0)]['full'], zero[(0, 0)]['error']
    assert zero_error[0] * (1 << 1597) > zero_full[1]
    assert zero_error[1] * (1 << 1596) < zero_full[0]

    result = {
        'passed': True,
        'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance',
        'human_operator': 'Li Botao',
        'tensor_sha256': sha256(data).hexdigest(),
        'all_reduced_source_square_slots': 6930,
        'nonzero_radial_mapping_slots': nonzero_slots,
        'all_joint_radial_slots': len(joint),
        'aligned_star_independent_matrix_check': all_source_comparison(aligned, 1600),
        'zero_star_independent_matrix_check': all_source_comparison(zero, 1500),
        'weighted_mixed_and_even_odd_diagnostics_checked': True,
        'author_program_imported': False,
        'actual_Bessel_endpoints_recomputed_in_this_consumer': False,
        'actual_physical_sources_or_outer_gauge_integrals_evaluated': False,
        'new_primary_scientific_groups': 0,
        'score_credit': 0,
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
