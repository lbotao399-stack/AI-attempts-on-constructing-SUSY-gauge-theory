"""Exact finite checks for grouped_free_mean.md; not its analytic proof.

The Clifford generators used here are i*gamma_mu, with square -1.
Keeping all 16 Clifford coefficients avoids selecting spinor components.
The adjoint color factor is the complete three-dimensional identity.
"""

from __future__ import annotations

import itertools
import json
from fractions import Fraction
from math import factorial
from pathlib import Path

from sympy import Rational, sqrt
from sympy.polys.domains import QQ


FIELD = QQ.algebraic_field(sqrt(3))
ZERO = FIELD.zero
ONE = FIELD.one
ROOT3 = FIELD.from_sympy(sqrt(3))


def scalar(value):
    return {0: FIELD.convert(value)} if value else {}


def add(left, right):
    answer = dict(left)
    for mask, coefficient in right.items():
        answer[mask] = answer.get(mask, ZERO) + coefficient
        if not answer[mask]:
            del answer[mask]
    return answer


def scale(value, expression):
    value = FIELD.convert(value)
    return {mask: value * coefficient for mask, coefficient in expression.items()
            if value * coefficient}


def multiply(left, right):
    answer = {}
    for first, coefficient1 in left.items():
        for second, coefficient2 in right.items():
            swaps = sum((second & ((1 << index) - 1)).bit_count()
                        for index in range(4) if first & (1 << index))
            squares = (first & second).bit_count()
            coefficient = coefficient1 * coefficient2
            if (swaps + squares) % 2:
                coefficient = -coefficient
            mask = first ^ second
            answer[mask] = answer.get(mask, ZERO) + coefficient
            if not answer[mask]:
                del answer[mask]
    return answer


def inverse_paravector(expression):
    assert all(mask in (0, 1, 2, 4, 8) for mask in expression)
    denominator = sum((value * value for value in expression.values()), ZERO)
    assert denominator
    return {mask: (value if mask == 0 else -value) / denominator
            for mask, value in expression.items()}


def describe(expression):
    return {str(mask): str(FIELD.to_sympy(coefficient))
            for mask, coefficient in sorted(expression.items())}


def main():
    # The finite geometry has all 3^4 aliases at coarse p_mu = pi/2.
    # Fine q_mu = -pi/2, pi/6, 5pi/6, respectively.
    cosine = {-1: ZERO, 0: ROOT3 / 2, 1: -ROOT3 / 2}
    sine = {-1: -ONE, 0: ONE / 2, 1: ONE / 2}
    average = {-1: ONE / 3, 0: (ONE + ROOT3) / 3,
               1: (ONE - ROOT3) / 3}
    assert sum((value * value for value in average.values()), ZERO) == ONE

    aliases = []
    total_weight = ZERO
    coarse_sum = {}
    for alias in itertools.product((-1, 0, 1), repeat=4):
        q = ONE
        wilson = scalar(sum((ONE - cosine[index] for index in alias), ZERO))
        for axis, index in enumerate(alias):
            q *= average[index]
            wilson = add(wilson, {1 << axis: sine[index]})
        covariance = inverse_paravector(wilson)
        assert multiply(wilson, covariance) == scalar(ONE)
        assert multiply(covariance, wilson) == scalar(ONE)
        total_weight += q * q
        coarse_sum = add(coarse_sum, scale(q * q, covariance))
        aliases.append((alias, q, wilson, covariance))
    assert len(aliases) == 81 and total_weight == ONE

    contact = ONE / 3
    lifted_coefficient = ONE
    coarse_covariance = add(scalar(contact), scale(ONE / 3, coarse_sum))
    coarse_dirac = inverse_paravector(coarse_covariance)
    assert multiply(coarse_covariance, coarse_dirac) == scalar(ONE)
    assert multiply(coarse_dirac, coarse_covariance) == scalar(ONE)

    # This is the complete low-rank inverse residual. Multiplying it by
    # q_i G_i and q_j G_j gives every one of the 81^2 block residuals.
    residual = add(scalar(lifted_coefficient),
                   scale(-ONE / 3, coarse_dirac))
    residual = add(residual, scale(-lifted_coefficient / 3,
                                  multiply(coarse_sum, coarse_dirac)))
    assert residual == {}

    # The mean identity is checked for every alias without commuting G_i
    # through D_coarse. The right factor is the actual full matrix.
    for alias, q, wilson, covariance in aliases:
        conditional_times_q = add(
            scale(q, covariance),
            scale(-q / 3,
                  multiply(multiply(covariance, coarse_dirac), coarse_sum)),
        )
        assert scale(ROOT3, conditional_times_q) == scale(
            q / ROOT3, multiply(covariance, coarse_dirac))

    # The determinant/contact identity depends on the complete matrices,
    # so this covariance/mean identity fixes every Gaussian source
    # coefficient, including coincident source contacts.
    assert add(coarse_covariance, scale(-ONE / 3, coarse_sum)) == scalar(contact)

    # Exact composition of the actual centered cell coordinates.
    centered = range(-1, 2)
    cells = [tuple(3 * first[axis] + second[axis] for axis in range(4))
             for first in itertools.product(centered, repeat=4)
             for second in itertools.product(centered, repeat=4)]
    assert len(cells) == len(set(cells)) == 9 ** 4
    assert set(cells) == set(itertools.product(range(-4, 5), repeat=4))
    assert Fraction(1, 9) ** 2 == Fraction(1, 81)
    assert Fraction(1, 3) + Fraction(1, 3) * Fraction(1, 3) == Fraction(4, 9)

    # Verify the exact coordinate-path counts, keeping the whole 4D cell.
    path_count = {}
    points = list(itertools.product(range(3), repeat=4))
    for start in points:
        for end in points:
            current = list(start)
            for axis in range(4):
                step = 1 if end[axis] > current[axis] else -1
                while current[axis] != end[axis]:
                    base = list(current)
                    if step == -1:
                        base[axis] -= 1
                    edge = (axis, tuple(base))
                    path_count[edge] = path_count.get(edge, 0) + 1
                    current[axis] += step
    assert len(path_count) == 4 * 2 * 3 ** 3
    for (axis, base), count in path_count.items():
        position = base[axis]
        assert count == 2 * 3 ** 3 * (position + 1) * (3 - position - 1)
        assert 2 * count <= 3 ** 5

    # The integral in equation (15) is an exact exponential-moment sum.
    moment_sum = 27 * factorial(0) + 54 * factorial(1)
    moment_sum += 36 * factorial(2) + 8 * factorial(3)
    assert moment_sum == 201 and 8 * moment_sum == 1608
    assert 2 * 4 ** 4 * Fraction(5, 2) * 4 * 1608 == 8232960
    assert 8232960 + 4112 < 2 ** 23
    assert 3 ** 64 > 2 ** 96
    assert Fraction(12 * 2 ** 23 * 2 ** 112, 2 ** 144) == Fraction(3, 128)
    assert Fraction(3, 128) < Fraction(1, 32)
    assert Fraction(1, 32) + Fraction(1, 2) == Fraction(17, 32) < 1

    result = {
        "scope": "Exact finite algebra and counting; no analytic-uniformity certification",
        "alias_count": len(aliases),
        "Clifford_coefficients_retained": 16,
        "spinor_dimension": 4,
        "adjoint_color_dimension": 3,
        "fine_spin_color_coordinates_per_Bloch_cell": 81 * 4 * 3,
        "coarse_momentum_each_coordinate": "pi/2",
        "coarse_covariance_Clifford_coefficients": describe(coarse_covariance),
        "coarse_Dirac_Clifford_coefficients": describe(coarse_dirac),
        "complete_inverse_residual": describe(residual),
        "all_alias_mean_identities": True,
        "composed_sites": len(cells),
        "tested_internal_edges": len(path_count),
        "alias_series_bound": 1608,
        "nonzero_alias_numerator_bound": 8232960,
        "full_numerator_bound": 8237072,
        "chosen_grouping": "3^64",
        "canonical_weighted_row_upper_bound": "3/128",
        "same_radius_ratio": "17/32",
    }
    target = Path(__file__).with_name("grouped_free_mean_check.json")
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
