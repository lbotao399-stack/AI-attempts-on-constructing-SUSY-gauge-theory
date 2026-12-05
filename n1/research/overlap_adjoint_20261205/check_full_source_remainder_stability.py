#!/usr/bin/env python3
"""Exact controls for complete-source remainder stability.

The fixtures keep a complete four-spin, three-color Majorana space.
They test the finite skew-contraction lemma, including singular vacua,
every even source word, the original left-source contact sign, and an
even non-Gaussian remainder. They are algebra fixtures, not physical
four-dimensional gauge configurations or a reflection-positivity test.
"""

from fractions import Fraction
from functools import lru_cache, reduce
from pathlib import Path
import json
import runpy

import sympy as sp


COORDINATES = 12
FULL = (1 << COORDINATES) - 1


def scalar(value):
    value = sp.Rational(value)
    return Fraction(int(value.p), int(value.q))


def entries(matrix):
    return tuple(tuple(scalar(matrix[i, j]) for j in range(COORDINATES))
                 for i in range(COORDINATES))


def gaussian(matrix):
    matrix = entries(matrix)

    @lru_cache(None)
    def pfaffian(mask):
        if mask == 0:
            return Fraction(1)
        first_bit = mask & -mask
        first = first_bit.bit_length() - 1
        rest = mask ^ first_bit
        pending = rest
        result = Fraction(0)
        sign = 1
        while pending:
            bit = pending & -pending
            second = bit.bit_length() - 1
            result += sign * matrix[first][second] * pfaffian(rest ^ bit)
            pending ^= bit
            sign = -sign
        return result

    return {mask: value for mask in range(1 << COORDINATES)
            if mask.bit_count() % 2 == 0 and (value := pfaffian(mask))}


def wedge_sign(left, right):
    inversions = 0
    while left:
        bit = left & -left
        inversions += (right & (bit - 1)).bit_count()
        left ^= bit
    return -1 if inversions % 2 else 1


def multiply(left, right):
    result = {}
    for first, coefficient_first in left.items():
        for second, coefficient_second in right.items():
            if first & second:
                continue
            mask = first | second
            result[mask] = result.get(mask, Fraction(0)) + (
                wedge_sign(first, second) * coefficient_first * coefficient_second
            )
    return {mask: coefficient for mask, coefficient in result.items() if coefficient}


def mask_of(indices):
    return sum(1 << index for index in indices)


def interaction_exponential(terms):
    result = {0: Fraction(1)}
    for indices, coefficient in terms:
        assert len(indices) % 2 == 0 and len(set(indices)) == len(indices)
        result = multiply(result, {0: Fraction(1), mask_of(indices): coefficient})
    return result


def terminal_source(fine_density, noise, mean):
    result = {}
    for mask in range(1 << COORDINATES):
        degree = mask.bit_count()
        if degree % 2:
            continue
        value = fine_density.get(FULL ^ mask, Fraction(0))
        if value:
            # Left source tags anticommute with every fine generator.
            result[mask] = ((-1) ** (degree // 2) * wedge_sign(mask, FULL ^ mask)
                            * mean ** degree * value)
    return multiply(noise, result)


def rotation(first, second, cosine, sine):
    result = sp.eye(COORDINATES)
    result[first, first] = result[second, second] = cosine
    result[first, second] = sine
    result[second, first] = -sine
    assert result.T * result == sp.eye(COORDINATES)
    return result


def spin_paired_diagonal(values):
    # The original spin/color order: spin partners 0,1 and 2,3.
    assert len(values) == 6
    return sp.diag(*(list(values[:3]) * 2 + list(values[3:]) * 2))


def check():
    packet = Path(__file__).resolve().parent
    _, chirality, spin_j = runpy.run_path(str(packet / 'verify_overlap.py'))['spin_matrices']()
    charge = sp.kronecker_product(spin_j.inv() * chirality, sp.eye(3))
    assert charge.T == -charge and charge.T * charge == sp.eye(COORDINATES)
    assert charge * charge == -sp.eye(COORDINATES)
    orientation = gaussian(charge)[FULL]
    assert orientation == -1  # One algebraic cell, not the physical even thermal lattice.

    fine_rotation = (rotation(0, 7, sp.Rational(5, 13), sp.Rational(12, 13))
                     * rotation(4, 10, sp.Rational(3, 5), sp.Rational(4, 5)))
    perturbation_rotation = (rotation(1, 8, sp.Rational(3, 5), sp.Rational(4, 5))
                            * rotation(2, 9, sp.Rational(5, 13), sp.Rational(12, 13)))
    fine_values = list(map(sp.Rational, [0, sp.Rational(1, 5), sp.Rational(2, 5),
                                       sp.Rational(3, 5), sp.Rational(4, 5), 1]))
    perturbation_values = [sp.Rational(1, value) for value in (32, 24, 16, 12, 8, 6)]
    fine_diagonal = spin_paired_diagonal(fine_values)
    perturbation_diagonal = spin_paired_diagonal(perturbation_values)
    mixed_fine = fine_rotation * charge * fine_diagonal * fine_rotation.T
    perturbation = perturbation_rotation * charge * perturbation_diagonal * perturbation_rotation.T
    assert mixed_fine.T == -mixed_fine and perturbation.T == -perturbation
    assert mixed_fine * perturbation != perturbation * mixed_fine
    assert mixed_fine.T * mixed_fine == fine_rotation * fine_diagonal**2 * fine_rotation.T
    assert perturbation.T * perturbation == perturbation_rotation * perturbation_diagonal**2 * perturbation_rotation.T
    assert all(0 <= value <= 1 for value in fine_values)
    assert mixed_fine.det() == 0
    quadratic_budget_product = reduce(lambda a, b: a * b,
                                      [1 + scalar(value) for value in perturbation_values], Fraction(1))
    quadratic_budget = sum((scalar(value) for value in perturbation_values), Fraction(0))
    assert quadratic_budget == Fraction(49, 96)

    mean = Fraction(1, 2)
    contact = Fraction(1, 3)
    # The source exponent is +contact*C^{-1}/2, the original overlap sign.
    noise_matrix = sp.Rational(contact.numerator, contact.denominator) * charge.inv()
    noise = gaussian(noise_matrix)
    row_constant = contact + mean**2
    assert row_constant == Fraction(7, 12)

    # Check the exact sign and entire source polynomial at the unitary fixture.
    source_identity = terminal_source(gaussian(charge), noise, mean)
    expected = gaussian((sp.Rational(contact.numerator, contact.denominator)
                         + sp.Rational(mean.numerator, mean.denominator)**2) * charge.inv())
    assert source_identity == {mask: orientation * value for mask, value in expected.items()}
    assert source_identity[FULL] == row_constant**6
    source_zero = terminal_source({0: Fraction(1)}, noise, mean)
    assert source_zero.get(0, 0) == 0
    assert abs(source_zero[FULL]) == mean**12

    basic_word_checks = 0
    quadratic_difference_checks = 0
    non_gaussian_difference_checks = 0
    saturation_checks = 0
    source_odd_checks = 0
    scalar_pressure_checks = 0
    base_terms = [((0, 1, 4, 7), Fraction(1, 21)),
                  ((2, 3, 8, 11), Fraction(-1, 29))]
    error_terms = [((0, 2, 5, 9), Fraction(1, 17)),
                   ((1, 3, 6, 8, 10, 11), Fraction(-1, 23))]
    base_exponential = interaction_exponential(base_terms)
    error_exponential = interaction_exponential(error_terms)
    base_product = reduce(lambda a, b: a * b, [1 + abs(c) for _, c in base_terms], Fraction(1))
    error_product = reduce(lambda a, b: a * b, [1 + abs(c) for _, c in error_terms], Fraction(1))

    for fine in (sp.zeros(COORDINATES), charge, mixed_fine):
        density = gaussian(fine)
        source = terminal_source(density, noise, mean)
        perturbed_source = terminal_source(gaussian(fine + perturbation), noise, mean)
        base_density = multiply(density, base_exponential)
        base_source = terminal_source(base_density, noise, mean)
        error_source = terminal_source(multiply(base_density, error_exponential), noise, mean)
        for mask in range(1 << COORDINATES):
            degree = mask.bit_count()
            if degree % 2:
                assert mask not in source and mask not in perturbed_source and mask not in error_source
                source_odd_checks += 1
                continue
            bound = row_constant ** (degree // 2)
            assert abs(source.get(mask, 0)) <= bound
            assert abs(perturbed_source.get(mask, 0) - source.get(mask, 0)) <= bound * (quadratic_budget_product - 1)
            assert abs(error_source.get(mask, 0) - base_source.get(mask, 0)) <= bound * base_product * (error_product - 1)
            basic_word_checks += 1
            quadratic_difference_checks += 1
            non_gaussian_difference_checks += 1

        for indices in ((0, 1), (2, 5, 8, 11), tuple(range(12))):
            saturated = terminal_source(multiply(density, {mask_of(indices): Fraction(1)}), noise, mean)
            for mask in range(1 << COORDINATES):
                if mask.bit_count() % 2 == 0:
                    assert abs(saturated.get(mask, 0)) <= row_constant ** (mask.bit_count() // 2)
                    saturation_checks += 1

    for period in (4, 6, 32, 96, 288):
        assert 649 * period**4 + 74 - 12 * period**3 <= 650 * period**4
        assert Fraction(48, 2**44) < Fraction(2, 3)
        assert Fraction(2, period - 1) <= Fraction(3, period)
        scalar_pressure_checks += 3

    return {
        'full_twelve_coordinate_even_word_bounds': basic_word_checks,
        'full_twelve_coordinate_quadratic_difference_bounds': quadratic_difference_checks,
        'full_twelve_coordinate_non_gaussian_difference_bounds': non_gaussian_difference_checks,
        'saturated_insertion_even_word_bounds': saturation_checks,
        'odd_word_vanishing_checks': source_odd_checks,
        'contact_and_orientation_identities': 4,
        'pressure_and_normalized_constant_checks': scalar_pressure_checks,
        'quadratic_half_trace_norm': str(quadratic_budget),
        'scope': 'exact finite exterior algebra; no gauge-integral or reflection-positivity verification'
    }


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    print(json.dumps(check(), indent=2))
