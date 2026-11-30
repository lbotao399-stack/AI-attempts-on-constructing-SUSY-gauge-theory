"""Exact colour-orbit moments, support geometry and rational second-lift bounds."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def multiply(left, right):
    return tuple(
        tuple(sum(x * y for x, y in zip(row, column)) for column in zip(*right))
        for row in left
    )


def transpose(matrix):
    return tuple(zip(*matrix))


def basis_matrix(row, column):
    return tuple(
        tuple(int((i, j) == (row, column)) for j in range(3)) for i in range(3)
    )


def check_tetrahedral_orbits():
    rotations = []
    for shift in range(3):
        for signs in product((-1, 1), repeat=3):
            if signs[0] * signs[1] * signs[2] == 1:
                rotations.append(tuple(
                    tuple(signs[i] * int(j == (i + shift) % 3) for j in range(3))
                    for i in range(3)
                ))
    assert len(set(rotations)) == 12
    assignments = [(g, h, multiply(g, h)) for g, h in product(rotations, repeat=2)]
    full = Counter(product(rotations, repeat=2))
    for i, j in combinations(range(3), 2):
        assert Counter((sample[i], sample[j]) for sample in assignments) == full
    for i, j in product(range(3), repeat=2):
        assert sum(rotation[i][j] for rotation in rotations) == 0
        unit = basis_matrix(i, j)
        terms = [multiply(multiply(g, unit), transpose(g)) for g in rotations]
        for k, l in product(range(3), repeat=2):
            assert sum(term[k][l] for term in terms) == 4 * int(i == j and k == l)


def check_support(period, centers):
    neighbors = [(x + step) % (period // 3) for x in centers for step in (-1, 1)]
    assert len(set(neighbors)) == 2 * len(centers)
    assert centers.isdisjoint(neighbors)
    bonds = Counter()
    for center, offset, step in product(centers, (-1, 0, 1), (-1, 1)):
        start = (3 * center + offset) % period
        for distance in range(3):
            edge = (start + step * distance + min(0, step)) % period
            bonds[edge] += 1
    assert max(bonds.values()) == 3


def check_geometry():
    for period in (36, 45, 54, 72):
        separation = period // 3
        fixed = {t % period for t in (-1, 0, 1, *range(separation - 2, separation + 3))}
        planes = {t // 3 for t in fixed if t % 3 == 0}
        assert planes == {0, period // 9}
        check_support(period, planes)
        for residue in range(3):
            check_support(period, set(range(residue, period // 3, 3)))


def check_constants():
    f = Fraction
    assert f(3) / (1 + f(13, 2) ** 2) == f(12, 173) > f(1, 16)
    at_cap = (1 - f(49, 2 * 2592)) * f(12, 173) - f(6, 2592)
    assert at_cap == f(827, 12456)
    assert (at_cap - f(1, 16)) / (4 + at_cap - f(1, 8)) == f(97, 98188)
    assert f(4803, 10000) > f(12, 25)


if __name__ == "__main__":
    check_tetrahedral_orbits()
    check_geometry()
    check_constants()
    print("12 rotations, 144 pairwise-independent triples, 9 matrix units, 4 periods and all rational comparisons passed.")
