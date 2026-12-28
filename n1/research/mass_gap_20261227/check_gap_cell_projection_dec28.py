#!/usr/bin/env python3
"""Exact small tests for the marked-box and cell projection estimates.

These verify algebraic identities and rational margins. The density,
uniformity and limit arguments are the ones in the companion notes.
"""
from fractions import Fraction as F
from itertools import product
from random import Random


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


def margins():
    hi = F(22, 7)
    lo = F(314159, 100000)
    f = F(".016667")
    check(16 * F("7.30") / (3 * (1 - f*f / 48)) < F("6.25")**2, "diffuse upper")
    check(128 * lo**2 / 27 > F("6.84")**2, "radial lower")
    check((1 - F(".97"))/2 - F(1, 160) > F(".008"), "price")
    theta, p = 3 - F(2, 10**9), F("2.12")
    check(F(".97") * 3 * F("7.28") / hi**2 > p, "one event")
    far = 2*p - 2*(4-theta)
    check(far > F("2.23") and 2*theta > 4, "two events")
    h, r, u = F(".10"), F(".24"), F(".24")
    check(4*r < 1 and 2*h+u < 2*r and 2*h < u < F(".5"), "cell powers")
    check(1 - 2*u == F(".52"), "exceptional probability")
    print("Rational margins passed, far power", far)


def array(n, m, f):
    return tuple(tuple(F(f(i, j)) for j in range(m)) for i in range(n))


def identity(n):
    return array(n, n, lambda i, j: i == j)


def transpose(matrix):
    return tuple(zip(*matrix))


def mul(*matrices):
    first = matrices[0]
    for matrix in matrices[1:]:
        check(len(first[0]) == len(matrix), "matrix dimensions")
        cols = transpose(matrix)
        first = tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in cols)
                      for row in first)
    return first


def sub(a, b):
    return array(len(a), len(a[0]), lambda i, j: a[i][j] - b[i][j])


def inv(matrix):
    n = len(matrix)
    augmented = [list(a+b) for a, b in zip(matrix, identity(n))]
    for i in range(n):
        k = next(j for j in range(i, n) if augmented[j][i])
        augmented[i], augmented[k] = augmented[k], augmented[i]
        pivot = augmented[i][i]
        row = [x/pivot for x in augmented[i]]
        augmented[i] = row
        for j in range(n):
            if i != j and augmented[j][i]:
                c = augmented[j][i]
                augmented[j] = [x-c*y for x, y in zip(augmented[j], row)]
    result = tuple(tuple(r[n:]) for r in augmented)
    check(mul(result, matrix) == identity(n), "exact inverse")
    return result


def compression(h, p):
    # p commutes with neither the test h nor its inverse in general.
    matrix = sub(identity(len(p)), sub(p, mul(p, h, p)))
    return mul(p, inv(matrix), p)


def schur():
    rng = Random(280305)
    n = 6
    eye = identity(n)
    tests = 0
    for _ in range(6):
        u = array(n, n, lambda i, j: rng.randrange(-5, 6))
        h = sub(mul(transpose(u), u), array(n, n, lambda i, j: -(i == j)))
        c = inv(h)
        signs = [rng.choice((-1, 1)) for _ in range(n)]
        # Two-site cells. The mean and difference rows are orthogonal.
        # Unnormalized means give the same projection and Schur formula.
        q = array(n//2, n, lambda i, j: signs[j] if j//2 == i else 0)
        qt = transpose(q)
        proj = mul(qt, inv(mul(q, qt)), q)
        p = sub(eye, proj)
        g = compression(h, p)
        cell = mul(c, qt, inv(mul(q, c, qt)), q, c)
        check(sub(c, g) == cell, "cell observation (1)")
        check(mul(p, h) != mul(h, p), "noncommuting regression")
        for types in product(range(3), repeat=n//2):
            def mask(level):
                return array(n, n, lambda i, j: p[i][j] if types[i//2] <= level else 0)
            p0, p1 = mask(0), mask(1)
            g0, g1 = compression(h, p0), compression(h, p1)
            for big, small, gb, gs in ((p, p1, g, g1), (p1, p0, g1, g0)):
                z = sub(big, small)
                lift = mul(sub(eye, mul(gs, h)), z)
                check(sub(gb, gs) == mul(lift, gb, transpose(lift)), "nested (7)")
            residual = sub(eye, mul(h, g1))
            bad = mul(sub(p, p1), residual)
            avg = mul(proj, residual)
            check(sub(sub(residual, bad), avg) == array(n, n, lambda i, j: 0),
                  "source split (10)")
            check(mul(proj, avg) == avg and mul(p1, bad) == array(n, n, lambda i, j: 0),
                  "source supports")
            tests += 1
    print(tests, "exact noncommuting three-cell decompositions passed")


def paths():
    # Track exact path congestion for every directed edge, including
    # opposite directions and degenerate cell sides.
    checked = 0
    for widths in product((1, 2, 3), repeat=4):
        vertices = list(product(*(range(width) for width in widths)))
        counts = {}
        for origin, root in product(vertices, repeat=2):
            loc = list(origin)
            for i, target in enumerate(root):
                while loc[i] != target:
                    step = 1 if loc[i] < target else -1
                    edge = (tuple(loc), i, step)
                    counts[edge] = 1 + counts.get(edge, 0)
                    loc[i] += step
            check(tuple(loc) == root, "root path")
            checked += 1
        check(max(counts.values(), default=0) <= max(widths) * len(vertices),
              "directed edge congestion")
    print(checked, "coordinate paths passed")


if __name__ == "__main__":
    margins()
    schur()
    paths()
