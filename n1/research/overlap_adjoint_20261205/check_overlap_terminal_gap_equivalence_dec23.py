#!/usr/bin/env python3
"""Exact checks for overlap_terminal_gap_equivalence_dec23.md."""

from fractions import Fraction
from itertools import product


checks = 0
grid = [Fraction(1, 97), Fraction(1, 5), Fraction(1, 2),
        Fraction(4, 5), Fraction(1)]


def multiply(left, right):
    return [[sum(left[i][k] * right[k][j] for k in range(len(right)))
             for j in range(len(right[0]))] for i in range(len(left))]


def inverse_two(matrix):
    determinant = matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]
    return [[matrix[1][1] / determinant, -matrix[0][1] / determinant],
            [-matrix[1][0] / determinant, matrix[0][0] / determinant]]


identity = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]

# Exact Woodbury/Schur response test with H anti-Hermitian and chiral odd.
for amplitude in [Fraction(0), Fraction(1, 7), Fraction(2, 3), Fraction(5, 2)]:
    H = [[Fraction(0), -amplitude], [amplitude, Fraction(0)]]
    D = inverse_two([[identity[i][j] + H[i][j] for j in range(2)]
                     for i in range(2)])
    for source_strength in [Fraction(1, 19), Fraction(2, 7), Fraction(3, 2)]:
        L = [[D[i][j] + source_strength * identity[i][j] for j in range(2)]
             for i in range(2)]
        L_inverse = inverse_two(L)
        actual = [[(1 + source_strength)
                   * (identity[i][j] - source_strength * L_inverse[i][j])
                   for j in range(2)] for i in range(2)]
        rho = source_strength / (1 + source_strength)
        predicted = inverse_two([[identity[i][j] + rho * H[i][j]
                                  for j in range(2)] for i in range(2)])
        assert actual == predicted
        transpose = [[actual[j][i] for j in range(2)] for i in range(2)]
        squared = multiply(transpose, actual)
        gap = 1 / (1 + rho * rho * amplitude * amplitude)
        assert squared == [[gap, Fraction(0)], [Fraction(0), gap]]
        checks += 2

for number_of_doublets in range(1, 7):
    for values in product(grid, repeat=number_of_doublets):
        determinant = Fraction(1)
        for value in values:
            determinant *= value
        least = min(values)
        assert least ** number_of_doublets <= determinant <= least
        checks += 2

        excess_ratio = 1 / determinant - 1
        assert 1 / (1 + excess_ratio) == determinant
        checks += 1

        for threshold in grid:
            probability = Fraction(int(least >= threshold))
            assert determinant >= probability * threshold ** number_of_doublets
            checks += 1

# Exact probability inequalities for arbitrary finite laws.
atoms = [
    (Fraction(1, 7), (Fraction(1, 5), Fraction(2, 5), Fraction(1))),
    (Fraction(2, 7), (Fraction(1, 2), Fraction(3, 4), Fraction(1))),
    (Fraction(4, 7), (Fraction(4, 5), Fraction(9, 10), Fraction(1))),
]
contact = sum(weight * a * b * c for weight, (a, b, c) in atoms)
mean_least = sum(weight * min(a, b, c) for weight, (a, b, c) in atoms)
mean_power = sum(weight * min(a, b, c) ** 3 for weight, (a, b, c) in atoms)
assert mean_power <= contact <= mean_least
checks += 2

for threshold in [Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)]:
    probability = sum(weight for weight, values in atoms if min(values) >= threshold)
    assert contact >= probability * threshold ** 3
    checks += 1

# If contact >= 1/C, threshold 1/(2C) has probability at least 1/(2C-1).
for denominator in range(2, 30):
    C = Fraction(denominator, 1)
    threshold = 1 / (2 * C)
    lower_probability = 1 / (2 * C - 1)
    # Extremizer: threshold approached from below plus mass at one.
    required_mass_at_one = (1 / C - threshold) / (1 - threshold)
    assert required_mass_at_one == lower_probability
    checks += 1

# The #743 constant gives the advertised 15/17 gap probability.
x = Fraction(1, 16)
contact = 1 / (1 + x)
threshold = Fraction(1, 2)
probability_lower_bound = (contact - threshold) / (1 - threshold)
assert contact == Fraction(16, 17)
assert probability_lower_bound == Fraction(15, 17)
checks += 2

print(f"PASS {checks} exact checks")
