"""Exact finite checks for the signed-source and inverse-moment arguments."""

from fractions import Fraction
from itertools import combinations
from math import prod

from sympy import eye


def pairings(labels):
    if not labels:
        yield ()
        return
    first, *rest = labels
    for j, partner in enumerate(rest):
        for tail in pairings(rest[:j] + rest[j + 1:]):
            yield ((first, partner),) + tail


checked = 0
for pairs in range(1, 6):
    labels = tuple(range(2 * pairs))
    for left_count in range(1, 2 * pairs, 2):
        matches = list(pairings(labels))
        assert len(matches) == prod(range(1, 2 * pairs, 2))
        for matching in matches:
            crossings = sum((i < left_count) != (j < left_count) for i, j in matching)
            assert crossings % 2 == 1
            checked += 1


def chebyshev(order, value):
    previous, current = 1, value
    for _ in range(1, order):
        previous, current = current, 2 * value * current - previous
    return current if order else previous


# A nonnormal range-one matrix on a finite path; its endpoints are separated.
sites = 11
matrix = 3 * eye(sites)
for i in range(sites - 1):
    matrix[i, i + 1] = 1
    matrix[i + 1, i] = -2
squared = matrix.T * matrix
identity = eye(sites)
M, d = 9, Fraction(1, 4)
center = (M * M + d * d) / (M * M - d * d)
arg = center * identity - (2 / (M * M - d * d)) * squared
older, newer = identity, arg
inverse = matrix.inv()
for order in range(1, 6):
    residual = newer / chebyshev(order, center)
    approximant = (identity - residual) * inverse
    assert all(approximant[i, j] == 0 for i, j in combinations(range(sites), 2)
               if j - i >= 2 * order)
    assert all(approximant[j, i] == 0 for i, j in combinations(range(sites), 2)
               if j - i >= 2 * order)
    older, newer = newer, 2 * arg * newer - older

for depth in (32, 64, 128):
    power = Fraction(5 * depth**4, 32)
    for order in (1, 2, 8, 32):
        assert 1 + order / (power - order) == power / (power - order)
assert 2304 * 24 == 55296
print(f"{checked} odd-cut matchings, five exact Chebyshev range tests, twelve moment factors")
