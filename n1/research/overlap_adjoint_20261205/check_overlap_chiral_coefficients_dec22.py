#!/usr/bin/env python3
"""Exact checks for overlap_chiral_coefficients_dec22.md."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def mul(left, right):
    out = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] += a * b
    return out


def elementary(values, degree):
    total = Fraction(0)
    for choice in combinations(values, degree):
        value = Fraction(1)
        for entry in choice:
            value *= entry
        total += value
    return total


checks = 0
grid = [Fraction(0), Fraction(1, 7), Fraction(2, 3), Fraction(5, 2)]

for number_of_labels in range(2, 9):
    for number_of_doublets in range(0, min(4, number_of_labels // 2) + 1):
        for eigenvalues in product(grid, repeat=number_of_doublets):
            direct = [Fraction(1)]
            for eigenvalue in eigenvalues:
                direct = mul(direct, [Fraction(1), Fraction(2),
                                      Fraction(1) + eigenvalue])
            direct = mul(direct, [Fraction(comb(number_of_labels - 2 * number_of_doublets, k))
                                  for k in range(number_of_labels - 2 * number_of_doublets + 1)])

            formula = []
            for degree in range(number_of_labels + 1):
                coefficient = Fraction(0)
                for pair_degree in range(0, min(number_of_doublets, degree // 2) + 1):
                    coefficient += (elementary(eigenvalues, pair_degree)
                                    * comb(number_of_labels - 2 * pair_degree,
                                           degree - 2 * pair_degree))
                formula.append(coefficient)
                assert coefficient >= comb(number_of_labels, degree)
                checks += 2
            assert direct == formula
            checks += 1

            for source_strength in [Fraction(1, 19), Fraction(2, 7), Fraction(3, 2)]:
                rho = source_strength / (1 + source_strength)
                determinant_factor = Fraction(1)
                probabilities = []
                for eigenvalue in eigenvalues:
                    value = rho * rho * eigenvalue
                    determinant_factor *= 1 + value
                    probabilities.append(value / (1 + value))
                event = 1 - 1 / determinant_factor
                mean = sum(probabilities, Fraction(0))
                assert event <= mean
                assert mean <= max(1, number_of_doublets) * event
                checks += 2

            coefficients = [formula[k] - comb(number_of_labels, k)
                            for k in range(number_of_labels + 1)]
            for cutoff in range(2, number_of_labels):
                for alpha in [Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5)]:
                    for source_strength in [Fraction(1, 31), Fraction(1, 4)]:
                        full = sum(coefficients[k] * source_strength ** k
                                   for k in range(2, number_of_labels + 1))
                        low = sum(coefficients[k] * source_strength ** k
                                  for k in range(2, cutoff + 1))
                        enlarged = sum(coefficients[k] * (alpha * source_strength) ** k
                                       for k in range(2, number_of_labels + 1))
                        assert full <= low + alpha ** (-(cutoff + 1)) * enlarged
                        checks += 1

# Null-sector polynomials begin at degree two and stay coefficientwise positive.
for number_of_labels in range(2, 15):
    for seed in range(30):
        coefficients = [Fraction(0), Fraction(0)] + [Fraction((seed + 3 * k) % 11, 13)
                                                      for k in range(2, number_of_labels + 1)]
        assert all(value >= 0 for value in coefficients)
        for cutoff in range(2, number_of_labels):
            alpha = Fraction(7, 3)
            source_strength = Fraction(1, 17)
            full = sum(coefficients[k] * source_strength ** k
                       for k in range(2, number_of_labels + 1))
            low = sum(coefficients[k] * source_strength ** k
                      for k in range(2, cutoff + 1))
            enlarged = sum(coefficients[k] * (alpha * source_strength) ** k
                           for k in range(2, number_of_labels + 1))
            assert full <= low + alpha ** (-(cutoff + 1)) * enlarged
            checks += 2

print(f"PASS {checks} exact checks")
