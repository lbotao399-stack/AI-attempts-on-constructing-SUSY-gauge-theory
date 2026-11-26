#!/usr/bin/env python3
"""Exact finite controls for the complete curved grouped-cut argument.

Human operator: Li Botao. Author: GPT-6 Astra Pro, curved_scalar agent.
Issue 99; input 22fc7463f74da9aeb68d1882bbc27232365b4a8d.

The actual SU(2) plaquette calculation retains all twelve link/color
coordinates of a one-site four-direction torus. It demonstrates why a
positive atom may have an indefinite Hessian at arbitrarily small
curved fields. The appended Gaussian coordinates are an auxiliary
matrix comparison control, explicitly not a physical Wilson compiler.
No numerical floating-point arithmetic is used.
"""

from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
INPUT = "22fc7463f74da9aeb68d1882bbc27232365b4a8d"
ZERO = (F(0),) * 4
ONE = (F(1), F(0), F(0), F(0))


def qadd(left, right):
    return tuple(a + b for a, b in zip(left, right))


def qscale(value, factor):
    return tuple(factor * a for a in value)


def qmul(left, right):
    # q = q0 I + i q_a sigma_a, with every Pauli direction retained.
    a, b, c, d = left
    e, f, g, h = right
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e - c * h + d * g,
        a * g + c * e - d * f + b * h,
        a * h + d * e - b * g + c * f,
    )


def qinverse(value):
    return value[:1] + tuple(-a for a in value[1:])


def pmul(left, right):
    output = {}
    for a, avalue in left.items():
        for b, bvalue in right.items():
            if len(a) + len(b) <= 2:
                key = tuple(sorted(a + b))
                output[key] = qadd(output.get(key, ZERO),
                                   qmul(avalue, bvalue))
    return {key: value for key, value in output.items() if value != ZERO}


def link_jet(base, direction, inverse=False):
    """Complete right-exponential Taylor jet through degree two."""
    constant = qinverse(base) if inverse else base
    output = {(): constant}
    for color in range(3):
        generator = tuple(F(int(axis == color + 1)) for axis in range(4))
        index = 3 * direction + color
        if inverse:
            linear = qscale(qmul(generator, constant), F(-1, 2))
        else:
            linear = qscale(qmul(constant, generator), F(1, 2))
        output[(index,)] = linear
        output[(index, index)] = qscale(constant, F(-1, 8))
    return output


def dot(left, right):
    return sum((a * b for a, b in zip(left, right)), F(0))


def matvec(matrix, vector):
    return [dot(row, vector) for row in matrix]


def rank(matrix):
    rows = [list(row) for row in matrix]
    pivot = 0
    for column in range(len(rows[0])):
        selected = next((i for i in range(pivot, len(rows))
                         if rows[i][column]), None)
        if selected is None:
            continue
        rows[pivot], rows[selected] = rows[selected], rows[pivot]
        divisor = rows[pivot][column]
        rows[pivot] = [x / divisor for x in rows[pivot]]
        for i in range(pivot + 1, len(rows)):
            coefficient = rows[i][column]
            if coefficient:
                rows[i] = [a - coefficient * b
                           for a, b in zip(rows[i], rows[pivot])]
        pivot += 1
        if pivot == len(rows):
            break
    return pivot


def inverse_and_determinant(matrix):
    n = len(matrix)
    rows = [list(row) + [F(int(i == j)) for j in range(n)]
            for i, row in enumerate(matrix)]
    determinant = F(1)
    for column in range(n):
        selected = next(i for i in range(column, n) if rows[i][column])
        if selected != column:
            rows[column], rows[selected] = rows[selected], rows[column]
            determinant = -determinant
        divisor = rows[column][column]
        determinant *= divisor
        rows[column] = [x / divisor for x in rows[column]]
        for i in range(n):
            if i == column:
                continue
            coefficient = rows[i][column]
            if coefficient:
                rows[i] = [a - coefficient * b
                           for a, b in zip(rows[i], rows[column])]
    assert all(rows[i][j] == int(i == j)
               for i in range(n) for j in range(n))
    return [row[n:] for row in rows], determinant


def bounds(matrix):
    lower = min(row[i] - sum(abs(x) for j, x in enumerate(row) if j != i)
                for i, row in enumerate(matrix))
    upper = max(row[i] + sum(abs(x) for j, x in enumerate(row) if j != i)
                for i, row in enumerate(matrix))
    return lower, upper


def actual_plaquette(half_angle_parameter):
    r = half_angle_parameter
    cosine = (1 - r * r) / (1 + r * r)
    sine = 2 * r / (1 + r * r)
    first = (cosine, sine, F(0), F(0))
    second = (cosine, F(0), sine, F(0))
    assert dot(first, first) == dot(second, second) == 1
    assert qmul(first, second) != qmul(second, first)
    word = {(): ONE}
    for base, direction, inverse in [
        (first, 0, False), (second, 1, False),
        (first, 0, True), (second, 1, True),
    ]:
        word = pmul(word, link_jet(base, direction, inverse))
    value = 4 * (1 - word[()][0])
    gradient = [-4 * word.get((i,), ZERO)[0] for i in range(12)]
    hessian = [[-4 * (2 if i == j else 1)
                * word.get(tuple(sorted((i, j))), ZERO)[0]
                for j in range(12)] for i in range(12)]
    assert all(hessian[i][j] == hessian[j][i]
               for i in range(12) for j in range(12))
    full_cosine = cosine * cosine - sine * sine
    assert value == 2 * (1 - full_cosine)**2 > 0
    negative = [F(int(i == 0) - int(i == 4)) for i in range(12)]
    positive = [F(int(i == 0) + int(i == 4)) for i in range(12)]
    negative_value = dot(negative, matvec(hessian, negative))
    positive_value = dot(positive, matvec(hessian, positive))
    assert negative_value == 4 * (full_cosine - 1) < 0
    assert positive_value == 4 * (1 - full_cosine) * (1 + 2 * full_cosine) > 0
    # Every coordinate of all four original links is kept in the matrix.
    assert len(hessian) == len(gradient) == 12
    return value, gradient, hessian, {
        "rational_half_angle_parameter": str(r),
        "complete_coordinate_dimension": 12,
        "curved_plaquette_value": str(value),
        "negative_full_vector_quadratic_value": str(negative_value),
        "positive_full_vector_quadratic_value": str(positive_value),
        "complete_hessian_rank": rank(hessian),
    }


def gaussian_control(value, gradient, atom_hessian, size, coefficient):
    """The full local difference is indefinite; all exterior entries remain."""
    cut = [[F(256 * int(i == j)) for j in range(size)] for i in range(size)]
    for i in range(size):
        j = (i + 1) % size
        cut[i][i] += F(1, 8)
        cut[j][j] += F(1, 8)
        cut[i][j] -= F(1, 8)
        cut[j][i] -= F(1, 8)
    difference = [[coefficient * atom_hessian[i][j]
                   if i < 12 and j < 12 else F(0)
                   for j in range(size)] for i in range(size)]
    full = [[cut[i][j] + difference[i][j] for j in range(size)]
            for i in range(size)]
    lower = min(bounds(cut)[0], bounds(full)[0])
    upper = max(bounds(cut)[1], bounds(full)[1])
    assert lower > 0
    cut_inverse, cut_determinant = inverse_and_determinant(cut)
    _, full_determinant = inverse_and_determinant(full)
    complete_rank = rank(difference)
    assert complete_rank == rank(atom_hessian) <= 6
    ratio = full_determinant / cut_determinant
    condition = upper / lower
    assert condition**(-complete_rank) <= ratio <= condition**complete_rank
    # The auxiliary cut force cancels the entire atom gradient so that
    # this common center is stationary for the uncut Taylor polynomial.
    force = [-coefficient * gradient[i] if i < 12 else F(0)
             for i in range(size)]
    shift = matvec(cut_inverse, force)
    square_cost = dot(force, shift) / 2
    assert square_cost >= 0
    assert square_cost <= dot(force, force) / (2 * lower)
    assert matvec(cut, shift) == force
    # Direct quadratic identity before any Gaussian integration.
    vector = [F((i % 5) - 2, i + 3) for i in range(size)]
    displaced = [v + h for v, h in zip(vector, shift)]
    left = dot(vector, matvec(cut, vector)) / 2 + dot(force, vector)
    right = dot(displaced, matvec(cut, displaced)) / 2 - square_cost
    assert left == right
    return {
        "all_coordinate_dimension": size,
        "atom_coefficient": str(coefficient),
        "difference_rank": complete_rank,
        "positive_lower_bound": str(lower),
        "positive_upper_bound": str(upper),
        "full_determinant_ratio": str(ratio),
        "exact_completed_square_cost": str(square_cost),
        "retained_constant_difference": str(coefficient * value),
        "force_support_components": sum(bool(x) for x in force),
        "external_components_kept": size - 12,
    }


def budget_arithmetic():
    one_step = (
        F(244 + 1220 + 2 * (93312 + 244) + 1080, 1704)
        + F(216 * 324 * 325, 1704 * 81)
        + 972
    )
    assert one_step < 4096
    assert F(216, 1704) + 4 < 5
    assert 486 * 192 == 93312
    transfer_terms = [420, 1968, 1920, 499200, 2630232]
    assert F(384, 81) * 324 * 325 == transfer_terms[3]
    assert 5412 * 486 == transfer_terms[4]
    assert sum(transfer_terms) == 3133740
    # Polynomial difference: 2^23 (k+1)^2 minus every counted family.
    counted_constant = 4096 + 3133740 + 244 + 488 + 32 + 5 + 384
    polynomial_difference = [
        2**23 - counted_constant, 2**24, 2**23 - 244
    ]
    assert all(x > 0 for x in polynomial_difference)
    assert 81 * 2**23 < 2**32
    group_records = []
    for k in range(1, 13):
        cells = sum(81**i for i in range(k))
        assert cells == (81**k - 1) // 80
        dimensions = sum(732 * 81**i for i in range(k))
        assert dimensions == 732 * cells
        assert counted_constant + 244 * k * k < 2**23 * (k + 1)**2
        group_records.append({"steps": k, "cells": cells,
                              "complete_real_coordinates": dimensions})
    cauchy_checks = 0
    for degree in range(3, 129):
        for order in (2, 3):
            radius = F(1, 2)
            term = F(comb(degree, order)) * radius**(degree - order) \
                * (1 - radius)**order
            assert 0 <= term <= 1
            cauchy_checks += 1
    return {
        "one_step_distance_coefficient_bound": str(one_step),
        "transfer_distance_terms": transfer_terms,
        "transfer_distance_sum": sum(transfer_terms),
        "positive_overcount_polynomial_coefficients": polynomial_difference,
        "group_dimension_checks": group_records,
        "cauchy_binomial_checks": cauchy_checks,
    }


def main():
    plaquettes = []
    comparisons = []
    for parameter in (F(1, 4), F(1, 16), F(1, 256)):
        value, gradient, hessian, record = actual_plaquette(parameter)
        plaquettes.append(record)
        for size in (12, 24):
            for coefficient in (F(1), F(7, 3)):
                comparisons.append(gaussian_control(
                    value, gradient, hessian, size, coefficient))
    output = {
        "input_commit": INPUT,
        "status": "passed",
        "scope": (
            "Exact finite coefficient arithmetic; complete twelve-coordinate "
            "actual noncommuting SU(2) plaquette Hessians; auxiliary complete "
            "Gaussian comparisons with an indefinite local difference. "
            "Not a certificate of the analytic all-volume theorem, compact "
            "normalization, interacting trajectory, or milestone closure."
        ),
        "budget_arithmetic": budget_arithmetic(),
        "actual_curved_plaquettes": plaquettes,
        "complete_gaussian_controls": comparisons,
        "program_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    target = HERE / "curved_grouped_cuts_certificate.json"
    target.write_text(json.dumps(output, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "status": output["status"],
        "actual_complete_plaquette_hessians": len(plaquettes),
        "exact_full_gaussian_controls": len(comparisons),
        "certificate": str(target.name),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
