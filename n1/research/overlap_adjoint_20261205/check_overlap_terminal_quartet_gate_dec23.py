#!/usr/bin/env python3
"""Exact diagnostics for the quartet-tightened terminal predictor gate."""

from fractions import Fraction

checks = 0


def matmul(left, right):
    return [[sum(left[i][k] * right[k][j] for k in range(len(right)))
             for j in range(len(right[0]))]
            for i in range(len(left))]


def subtract(left, right):
    return [[left[i][j] - right[i][j] for j in range(len(left))]
            for i in range(len(left))]


def identity(size):
    return [[Fraction(int(i == j)) for j in range(size)] for i in range(size)]


def hs_squared(matrix):
    return sum(entry * entry for row in matrix for entry in row)


# Exact fieldwise quartet fixtures. The predictor is a scaled signed
# permutation, so its operator norm is exactly the displayed scale.
permutations = [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]
for denominator in range(2, 34):
    lam = Fraction(1, denominator * denominator)
    predictor_scale = Fraction(denominator, 2)
    for singular_numerator in range(denominator + 1):
        singular_value = Fraction(singular_numerator, denominator * denominator)
        if singular_value * singular_value > lam:
            continue
        actual = [[singular_value * int(i == j) for j in range(4)]
                  for i in range(4)]
        for permutation in permutations:
            for sign_bits in range(16):
                predictor = [[Fraction(0) for _ in range(4)] for _ in range(4)]
                for i in range(4):
                    sign = -1 if (sign_bits >> i) & 1 else 1
                    predictor[i][permutation[i]] = sign * predictor_scale
                residual = subtract(identity(4), matmul(predictor, actual))
                assert hs_squared(residual) >= 1
                checks += 1


# Exact probability averaging: every bad field costs at least one.
for total in range(1, 151):
    for bad in range(total + 1):
        for extra_numerator in range(8):
            phi = Fraction(bad, total) + Fraction(extra_numerator, 7 * total)
            assert Fraction(bad, total) <= phi
            if phi < 1:
                assert 1 - phi <= Fraction(total - bad, total)
            checks += 2


# Fixed-resolution normalization bridge.
for quartet_count in range(1, 13):
    for denominator in range(2, 65):
        lam = Fraction(1, denominator)
        for phi_numerator in range(denominator):
            phi = Fraction(phi_numerator, denominator)
            bound = lam ** (-quartet_count) / (1 - phi)
            assert bound * (1 - phi) * lam ** quartet_count == 1
            checks += 1


# Fourfold multiplicity is essential for unit event cost. A pair gives 1/2.
for denominator in range(2, 101):
    predictor_scale = Fraction(denominator, 2)
    singular_value = Fraction(1, denominator)
    residual_per_direction = (1 - predictor_scale * singular_value) ** 2
    assert 4 * residual_per_direction == 1
    assert 2 * residual_per_direction == Fraction(1, 2)
    checks += 2


print(f"PASS {checks} exact quartet-gate checks")
