"""Exact Maxwell OScale moments with one factor pi^(-2) removed per Wick edge."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


AXES = range(4)
PLANES = tuple(combinations(AXES, 2))


def edge_form(left, right):
    displacement = tuple(a - b for a, b in zip(left, right))
    squared = sum(a * a for a in displacement)
    assert squared > 0
    reflected = [[squared * (i == j) - 2 * displacement[i] * displacement[j]
                  for j in AXES] for i in AXES]
    entries = [[reflected[i][k] * reflected[j][l] - reflected[i][l] * reflected[j][k]
                for k, l in PLANES] for i, j in PLANES]
    return entries, squared**4


def cross_matchings(legs):
    if not legs:
        yield ()
        return
    first, *rest = legs
    for i, second in enumerate(rest):
        if first // 2 != second // 2:
            for links in cross_matchings(rest[:i] + rest[i + 1:]):
                yield ((first // 2, second // 2),) + links


def connected(edges, n):
    reached = {0}
    for _ in range(n):
        for i, j in edges:
            if i in reached or j in reached:
                reached.update((i, j))
    return len(reached) == n


def moments(points, colors):
    n = len(points)
    cov = {(i, j): edge_form(points[i], points[j]) for i, j in combinations(range(n), 2)}
    planes = tuple(product(range(6), repeat=n))
    colored = tuple(product(range(colors), repeat=n))
    full, linked = Fraction(0), Fraction(0)
    for edges in cross_matchings(tuple(range(2 * n))):
        denominators = prod(cov[e][1] for e in edges)
        colors_kept = sum(all(shade[i] == shade[j] for i, j in edges) for shade in colored)
        kernels = [(i, j, cov[i, j][0]) for i, j in edges]
        numerator = sum(prod(matrix[axes[i]][axes[j]] for i, j, matrix in kernels) for axes in planes)
        value = Fraction(colors_kept * numerator, 2**n * denominators)
        full += value
        if connected(edges, n):
            linked += value
    return full, linked


def matrix_product(a, b):
    return [[sum(u * v for u, v in zip(row, column)) for column in zip(*b)] for row in a]


def four_cycle_sum(points, colors):
    value = Fraction(0)
    for i, j, k in permutations((1, 2, 3)):
        if i > k:  # Reverse traversal gives the same unoriented cycle.
            continue
        sequence = (0, i, j, k, 0)
        factors = [edge_form(points[left], points[right]) for left, right in zip(sequence, sequence[1:])]
        matrix = factors[0][0]
        for factor, _ in factors[1:]:
            matrix = matrix_product(matrix, factor)
        value += Fraction(colors * sum(matrix[l][l] for l in range(6)), prod(d for _, d in factors))
    return value


if __name__ == '__main__':
    line = [(i, 0, 0, 0) for i in range(4)]
    off_axis = [(0, 0, 0, 0), (1, 1, 0, 0), (0, 2, 1, 0), (1, 0, 2, 1), (0, 1, 0, 2)]
    assert [len(list(cross_matchings(tuple(range(2*n))))) for n in range(2, 6)] == [2, 8, 60, 544]
    assert moments(line[:2], 3) == (9, 9)
    assert moments(off_axis[:3], 3) == (0, 0)
    full, linked = moments(line, 3)
    assert linked == four_cycle_sum(line, 3) == Fraction(169, 576)
    assert full == Fraction(431611297, 5308416)
    off_full, off_linked = moments(off_axis[:4], 3)
    assert off_linked == four_cycle_sum(off_axis[:4], 3)
    assert moments(off_axis, 3) == (0, 0)
    print('Distinct Wick pairings for n=2,3,4,5: 2, 8, 60, 544')
    print('SU(2), four equally spaced collinear points, full and connected:', full, linked)
    print('SU(2), four rational noncollinear points, full and connected:', off_full, off_linked)
    print('SU(2), three and five rational noncollinear points: zero')
