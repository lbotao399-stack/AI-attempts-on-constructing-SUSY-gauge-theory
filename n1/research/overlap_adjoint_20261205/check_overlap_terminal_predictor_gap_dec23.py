#!/usr/bin/env python3
"""Exact checks for overlap_terminal_predictor_gap_dec23.md."""

from fractions import Fraction


checks = 0

# Scalar extremizers test the residual-to-gap implication and constants.
for L_denominator in range(1, 20):
    L = Fraction(L_denominator + 1, L_denominator)
    for r_numerator in range(1, 20):
        r = Fraction(r_numerator, 20)
        gap = (1 - r) ** 2 / L ** 2
        actual_singular_value = (1 - r) / L
        residual = 1 - L * actual_singular_value
        assert residual == r
        assert actual_singular_value ** 2 == gap
        checks += 2

        for residual_mean_numerator in range(0, r_numerator * r_numerator + 1):
            residual_mean = Fraction(residual_mean_numerator, 400)
            probability = 1 - residual_mean / (r * r)
            assert probability >= 0
            M = 4
            normalization_bound = L ** (2 * M) / (probability * (1 - r) ** (2 * M)) if probability else None
            if probability:
                assert normalization_bound * probability * gap ** M == 1
            checks += 2

# r=1/2 specialization.
for L_integer in range(1, 20):
    L = Fraction(L_integer)
    for residual_numerator in range(0, 25):
        residual_mean = Fraction(residual_numerator, 100)
        if residual_mean < Fraction(1, 4):
            probability = 1 - 4 * residual_mean
            gap = 1 / (4 * L * L)
            M = 3
            bound = (4 * L * L) ** M / probability
            assert probability > 0
            assert bound * probability * gap ** M == 1
            checks += 3

# Exact orthogonal decomposition on a finite probability space.
# F has two cells, G has four cells, each containing two actual matrices;
# scalar entries suffice because the Hilbert-space identity is coordinatewise.
actual = [Fraction(1, 10), Fraction(3, 10), Fraction(2, 5), Fraction(4, 5),
          Fraction(1, 5), Fraction(3, 5), Fraction(7, 10), Fraction(9, 10)]
g_cells = [(0, 1), (2, 3), (4, 5), (6, 7)]
f_cells = [(0, 1, 2, 3), (4, 5, 6, 7)]
mean_g = {}
for cell in g_cells:
    value = sum(actual[index] for index in cell) / len(cell)
    for index in cell:
        mean_g[index] = value
mean_f = {}
for cell in f_cells:
    value = sum(actual[index] for index in cell) / len(cell)
    for index in cell:
        mean_f[index] = value

for predictor_left, predictor_right in [(Fraction(1), Fraction(1)),
                                         (Fraction(3, 2), Fraction(4, 3)),
                                         (Fraction(2), Fraction(5, 4))]:
    predictor = [predictor_left] * 4 + [predictor_right] * 4
    full = sum((1 - predictor[i] * actual[i]) ** 2 for i in range(8)) / 8
    conditional_variance = sum((predictor[i] * (actual[i] - mean_g[i])) ** 2
                               for i in range(8)) / 8
    discarded_means = sum((predictor[i] * (mean_g[i] - mean_f[i])) ** 2
                          for i in range(8)) / 8
    predictor_error = sum((1 - predictor[i] * mean_f[i]) ** 2
                          for i in range(8)) / 8
    assert full == conditional_variance + discarded_means + predictor_error
    checks += 1

print(f"PASS {checks} exact checks")
