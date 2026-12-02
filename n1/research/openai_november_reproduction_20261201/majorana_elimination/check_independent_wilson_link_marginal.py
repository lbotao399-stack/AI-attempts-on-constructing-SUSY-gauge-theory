"""Exact parity matching, seam, radial barrier and induced color tensor tests."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod, factorial


MATCHING = ((1, 2), (3, 3), (13, 1), (8, 0), (0, 1), (6, 0), (10, 2), (4, 3))


def schedule():
    axes = {}
    for base, axis in MATCHING:
        for vertex in (base, base ^ (1 << axis)):
            assert vertex not in axes
            axes[vertex] = axis
    assert set(axes) == set(range(16))
    for first, second in combinations(range(4), 2):
        for base in range(16):
            if base & ((1 << first) | (1 << second)):
                continue
            face_edges = ((base, first), (base, second),
                          (base ^ (1 << second), first),
                          (base ^ (1 << first), second))
            assert sum(axes[v] == direction for v, direction in face_edges) == 1
    return axes


def shifted(site, axis, distance, period):
    moved = list(site)
    moved[axis] = (moved[axis] + distance) % period
    return tuple(moved)


def test_torus(axes, period):
    sites = list(product(range(period), repeat=4))
    selected = set()
    for site in sites:
        v = sum((x % 2) << i for i, x in enumerate(site))
        axis = axes[v]
        if period % 2 and (0 in site or 0 in shifted(site, axis, 1, period)):
            continue
        selected.add((site, axis))
    checked = 0
    for site in sites:
        degree = sum(((site, axis) in selected) +
                     ((shifted(site, axis, -1, period), axis) in selected)
                     for axis in range(4))
        if period % 2 == 0 or all(x not in (0, 1, period-1) for x in site):
            assert degree == 2
        assert degree <= 2
        for i, j in combinations(range(4), 2):
            edges = ((site, i), (site, j), (shifted(site, i, 1, period), j),
                     (shifted(site, j, 1, period), i))
            hits = sum(e in selected for e in edges)
            assert hits == 1 if period % 2 == 0 else hits <= 1
            checked += 1
    return len(selected), checked


def bessel_ratio_series(order):
    # t-expansion of I_n(t), represented after the leading t^n.
    return [F(1, 2**(2*k+order)*factorial(k)*factorial(k+order))
            for k in range(7)]


def color_generators():
    return [[[int((i, j, k) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)))
              - int((j, i, k) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)))
              for j in range(3)] for i in range(3)] for k in range(3)]


def test_radial_and_quartic():
    # The radial recurrence I1-I3=4 I2/t holds termwise.
    r1, r2, r3 = [bessel_ratio_series(n) for n in (1, 2, 3)]
    assert all(x-(r3[k-1] if k else 0) == 4*r2[k] for k, x in enumerate(r1))
    for t in (F(1, 11), F(5, 2), F(64), F(600)):
        y = t/(t+4)
        assert 1-y*y-3*y/t-4/(4+t)**2 == 5*t/(4+t)**2
    m = F(1, 2592)
    c = F(4, 6*575+4)
    assert m*m - (F(9, 2)+c)*m + 3*c/2 > 0
    assert F(1, 25)-m > F(1, 26)
    generators = color_generators()
    trace = sum(F(2, 3)*g[i][j]**2 for g in generators
                for i, j in product(range(3), repeat=2))
    assert trace == 4
    # Opposite variance contractions differ: R tensor R acts on 3x3 matrices.
    for matrix, eigenvalue in (
        ([[int(i == j) for j in range(3)] for i in range(3)], F(4, 3)),
        (generators[0], F(2, 3)),
        ([[1, 0, 0], [0, -1, 0], [0, 0, 0]], F(-2, 3)),
    ):
        for i, k in product(range(3), repeat=2):
            contracted = sum(F(2, 3)*g[i][j]*g[k][l]*matrix[j][l]
                             for g in generators for j, l in product(range(3), repeat=2))
            assert contracted == eigenvalue*matrix[i][k]


if __name__ == '__main__':
    axes = schedule()
    print('24 parity faces with exactly one matched side')
    for n in (3, 4, 6, 9, 12):
        print('period, selected bonds, plaquettes:', n, *test_torus(axes, n))
    test_radial_and_quartic()
    print('Bessel recurrence, quadratic pin, 4 quartic trace and three color channels passed')
