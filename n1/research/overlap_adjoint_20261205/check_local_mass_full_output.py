#!/usr/bin/env python3
"""Exact finite replay for local_mass_full_output_identification.md.

The fixtures contain four complete four-component fine spinors and two
complete coarse spinors. They obey charge compatibility and the literal
half-normalized Ginsparg--Wilson algebra, but are not asserted to be Wilson
matrices of SU(2) gauge fields. Every coarse Grassmann coefficient is checked.
No stochastic sampling, spectral truncation, or continuum claim is made.
"""
from itertools import combinations
import json
from math import factorial
import sympy as sp


def pfaffian(matrix):
    """Independent skew elimination, with simultaneous row/column swaps."""
    matrix = sp.MutableDenseMatrix(matrix)
    assert matrix.T == -matrix
    answer = sp.Integer(1)
    for i in range(0, matrix.rows, 2):
        pivot = next((j for j in range(i + 1, matrix.rows)
                      if matrix[i, j] != 0), None)
        if pivot is None:
            return sp.Integer(0)
        if pivot != i + 1:
            matrix.row_swap(pivot, i + 1)
            matrix.col_swap(pivot, i + 1)
            answer = -answer
        value = matrix[i, i + 1]
        answer *= value
        for j in range(i + 2, matrix.rows):
            for k in range(j + 1, matrix.rows):
                matrix[j, k] = sp.cancel(
                    matrix[j, k]
                    - (matrix[i, j] * matrix[i + 1, k]
                       - matrix[i, k] * matrix[i + 1, j]) / value)
                matrix[k, j] = -matrix[j, k]
    return sp.factor(answer)


def wedge_sign(left, right):
    if left & right:
        return 0
    parity = 0
    while right:
        bit = right & -right
        parity ^= (left >> bit.bit_length()).bit_count() & 1
        right -= bit
    return -1 if parity else 1


def add(left, right):
    result = dict(left)
    for mask, value in right.items():
        result[mask] = sp.cancel(result.get(mask, 0) + value)
        if result[mask] == 0:
            del result[mask]
    return result


def scale(polynomial, scalar):
    return {mask: sp.cancel(scalar * value)
            for mask, value in polynomial.items() if scalar * value != 0}


def multiply(left, right):
    result = {}
    for a, av in left.items():
        for b, bv in right.items():
            sign = wedge_sign(a, b)
            if sign:
                mask = a | b
                result[mask] = result.get(mask, 0) + sign * av * bv
    return {mask: sp.cancel(value) for mask, value in result.items()
            if sp.cancel(value) != 0}


def quadratic(matrix):
    assert matrix.T == -matrix
    return {(1 << i) | (1 << j): matrix[i, j]
            for i in range(matrix.rows) for j in range(i + 1, matrix.rows)
            if matrix[i, j] != 0}


def exponential(polynomial):
    result, power = {0: sp.Integer(1)}, {0: sp.Integer(1)}
    for k in range(1, 5):
        power = multiply(power, polynomial)
        result = add(result, scale(power, sp.Rational(1, factorial(k))))
    return result


def inverse_body_one(polynomial):
    assert polynomial.get(0) == 1
    nilpotent = add(polynomial, {0: -sp.Integer(1)})
    result, power = {0: sp.Integer(1)}, {0: sp.Integer(1)}
    for k in range(1, 5):
        power = multiply(power, nilpotent)
        result = add(result, scale(power, (-1) ** k))
    return result


def partitions(labels):
    if not labels:
        yield []
        return
    first, *rest = labels
    for tail in partitions(rest):
        yield [[first]] + tail
        for i in range(len(tail)):
            yield tail[:i] + [[first] + tail[i]] + tail[i + 1:]


def expectation(values, weights):
    result = {}
    for value, weight in zip(values, weights):
        result = add(result, scale(value, weight))
    return result


def cumulant(arguments, weights):
    """Direct set-partition definition; every argument has two fiber values."""
    result = {}
    for partition in partitions(list(range(len(arguments)))):
        product = {0: sp.Integer(1)}
        for block in partition:
            values = []
            for fiber in range(2):
                value = {0: sp.Integer(1)}
                for label in block:
                    value = multiply(value, arguments[label][fiber])
                values.append(value)
            product = multiply(product, expectation(values, weights))
        result = add(result, scale(product,
                     (-1) ** (len(partition) - 1)
                     * factorial(len(partition) - 1)))
    return result


def matrix_equal(left, right):
    return all(sp.cancel(value) == 0 for value in left - right)


def main():
    charge = sp.Matrix([[0, -1, 0, 0], [1, 0, 0, 0],
                        [0, 0, 0, 1], [0, 0, -1, 0]])
    gamma4 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                        [1, 0, 0, 0], [0, 1, 0, 0]])
    chir = sp.diag(1, 1, -1, -1)
    skew = sp.BlockMatrix([[sp.zeros(4), gamma4],
                          [-gamma4, sp.zeros(4)]]).as_explicit()
    coarse_charge = sp.diag(charge, charge)
    fine_charge = sp.diag(coarse_charge, coarse_charge)
    fine_chir = sp.diag(chir, chir, chir, chir)
    q = sp.Matrix.hstack(sp.Rational(3, 5) * sp.eye(8),
                        sp.Rational(4, 5) * sp.eye(8))
    assert q * q.T == sp.eye(8)
    assert q * fine_charge.inv() * q.T == coarse_charge.inv()
    assert pfaffian(coarse_charge) == pfaffian(fine_charge) == 1
    assert skew * skew == -sp.eye(8)
    assert skew.T * coarse_charge == coarse_charge * skew
    m = sp.Symbol("m", real=True)
    sectors = []
    report = {"mass_jet_matrix_equalities": 0,
              "log_pfaffian_derivative_equalities": 0,
              "complete_kernel_coefficient_slots": 0,
              "connected_response_coefficient_slots": 0,
              "partition_normalization_equalities": 0}

    for u, v in [(sp.Rational(1, 2), sp.Rational(2, 3)),
                 (sp.Rational(3, 2), sp.Rational(1, 4))]:
        d = sp.diag((sp.eye(8) - u * skew) / (1 + u * u),
                    (sp.eye(8) - v * skew) / (1 + v * v))
        assert fine_charge * d == -(fine_charge * d).T
        assert d.T * d == (d + d.T) / 2
        assert fine_chir * d + d * fine_chir == 2 * d * fine_chir * d
        dm = m * sp.eye(16) + (1 - m) * d
        lifted = dm + q.T * q
        inverse = lifted.inv().applyfunc(sp.cancel)
        coarse = (sp.eye(8) - q * inverse * q.T).applyfunc(sp.cancel)
        fine_pfaffian = pfaffian(fine_charge * lifted)
        assert not matrix_equal(inverse * (sp.eye(16) - d),
                                (sp.eye(16) - d) * inverse)
        response_power = sp.eye(16)
        for k in range(1, 5):
            response_power = (response_power * (sp.eye(16) - d)
                              * inverse).applyfunc(sp.cancel)
            expected = ((-1) ** (k + 1) * factorial(k)
                        * q * inverse * response_power * q.T)
            assert matrix_equal(coarse.diff(m, k), expected)
            report["mass_jet_matrix_equalities"] += 1
            expected_log = ((-1) ** (k - 1)
                            * sp.Rational(factorial(k - 1), 2)
                            * sp.trace(response_power))
            assert sp.cancel(sp.diff(sp.log(fine_pfaffian), m, k)
                             - expected_log) == 0
            report["log_pfaffian_derivative_equalities"] += 1

        for mass in [sp.Integer(0), sp.Rational(2, 7), sp.Integer(1)]:
            lift_value = lifted.subs(m, mass)
            coarse_value = coarse.subs(m, mass).applyfunc(sp.cancel)
            pf_value = fine_pfaffian.subs(m, mass)
            gaussian = exponential(quadratic(3 * coarse_charge * coarse_value))
            schur_density = scale(gaussian, pf_value / 81)
            joint = sp.BlockMatrix([
                [fine_charge * lift_value, -sp.sqrt(3) * q.T * coarse_charge],
                [-sp.sqrt(3) * coarse_charge * q, 3 * coarse_charge]
            ]).as_explicit()
            for degree in range(0, 9, 2):
                for subset in combinations(range(8), degree):
                    mask = sum(1 << i for i in subset)
                    indices = list(range(16)) + [16 + i for i in subset]
                    direct = pfaffian(joint.extract(indices, indices)) / 81
                    assert sp.cancel(direct - schur_density.get(mask, 0)) == 0
                    report["complete_kernel_coefficient_slots"] += 1
            original = pfaffian(fine_charge * dm.subs(m, mass))
            assert sp.cancel(schur_density.get(255, 0) - original) == 0
            assert sp.cancel(pf_value * gaussian.get(255, 0) - 81 * original) == 0
            report["partition_normalization_equalities"] += 2
        sectors.append((coarse, fine_pfaffian))

    nonzero_degree_four = []
    omitted_scalar_score = []
    for mass in [sp.Integer(0), sp.Rational(2, 7)]:
        fine_weights = [2 * sectors[0][1].subs(m, mass),
                        3 * sectors[1][1].subs(m, mass)]
        weights = [sp.cancel(value / sum(fine_weights)) for value in fine_weights]
        quadratic_values, mass_values, scalar_values, exponentials = [], [], [], []
        for coarse, fine_pfaffian in sectors:
            a = quadratic(3 * coarse_charge
                          * coarse.subs(m, mass).applyfunc(sp.cancel))
            b = quadratic(3 * coarse_charge
                          * coarse.diff(m).subs(m, mass).applyfunc(sp.cancel))
            h = sp.cancel((fine_pfaffian.diff(m) / fine_pfaffian).subs(m, mass))
            quadratic_values.append(a)
            mass_values.append(b)
            scalar_values.append({0: h})
            exponentials.append(exponential(a))
        normalized = expectation(exponentials, weights)
        derivative = expectation([
            multiply(exponentials[i], add(mass_values[i], scalar_values[i]))
            for i in range(2)], weights)
        derivative = add(derivative, scale(normalized,
                    -expectation(scalar_values, weights)[0]))
        direct_log_derivative = multiply(inverse_body_one(normalized), derivative)
        kernel_terms, scalar_terms = {}, {}
        for j in range(1, 5):
            kernel_terms = add(kernel_terms, scale(cumulant(
                [mass_values] + [quadratic_values] * (j - 1), weights),
                sp.Rational(1, factorial(j - 1))))
            scalar_terms = add(scalar_terms, scale(cumulant(
                [scalar_values] + [quadratic_values] * j, weights),
                sp.Rational(1, factorial(j))))
        result = add(kernel_terms, scalar_terms)
        for mask in range(256):
            assert sp.cancel(result.get(mask, 0)
                             - direct_log_derivative.get(mask, 0)) == 0
            report["connected_response_coefficient_slots"] += 1
        quartic = next((value for mask, value in result.items()
                        if mask.bit_count() == 4 and value != 0), None)
        scalar_quadratic = next((value for mask, value in scalar_terms.items()
                                if mask.bit_count() == 2 and value != 0), None)
        assert quartic is not None and scalar_quadratic is not None
        nonzero_degree_four.append(str(quartic))
        omitted_scalar_score.append(str(scalar_quadratic))

    report["nonzero_connected_four_source_mass_coefficients"] = nonzero_degree_four
    report["nonzero_scalar_measure_covariance_coefficients"] = omitted_scalar_score
    report["normalization_without_3_to_minus_4_is_wrong_by"] = 81
    report["status"] = "passed; finite exact algebra only"
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
