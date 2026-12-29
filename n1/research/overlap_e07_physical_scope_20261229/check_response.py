#!/usr/bin/env python3
"""Signed differentiation of undivided finite source coefficients, including rank jumps."""
from math import comb
from random import Random


def add_to(total, i, x):
    if x:
        total[i] = total.get(i, 0) + x


def exterior(left, right):
    out = {}
    for i, x in left.items():
        for j, y in right.items():
            if not i & j:
                inversions = sum((j & ((1 << k) - 1)).bit_count()
                                 for k in range(i.bit_length()) if i & (1 << k))
                add_to(out, i | j, (-1)**inversions * x * y)
    return out


def letter(row):
    return {1 << i: x for i, x in enumerate(row) if x}


def coeff(matrix, rows):
    # Direct product in a fixed orientation. Each elementary 2-form squares to zero.
    n = len(matrix)
    poly = {0: 1}
    for i in range(n):
        for j in range(i+1, n):
            if matrix[i][j]:
                poly = exterior(poly, {0: 1, (1 << i) | (1 << j): matrix[i][j]})
    for row in rows:
        poly = exterior(poly, letter(row))
    return poly.get((1 << n) - 1, 0)


def pfaffian(m):
    if not m:
        return 1
    return sum((-1)**(i+1) * first * pfaffian(
        [[row[j] for j in range(1, len(m)) if i != j]
         for k, row in enumerate(m) if k not in (0, i)])
        for i, first in enumerate(m[0]) if i and first)


def minor(matrix, rows):
    # Pfaffian of the augmented matrix. Moving the external letters to
    # the end crosses r(r-1)/2 pairs. No inverse of either block is used.
    n, r = len(matrix), len(rows)
    if n < r:
        return 0
    aug = [list(a) + [row[i] for row in rows] for i, a in enumerate(matrix)]
    aug += [[-x for x in row] + [0]*r for row in rows]
    return (-1)**(r*(r-1)//2) * pfaffian(aug)


def plus(a, h, t):
    return [[x + t*y for x, y in zip(u, v, strict=True)] for u, v in zip(a, h, strict=True)]


def actual_derivative(a, h, f, g):
    # Exact forward interpolation at zero. The degree is ≤ (n+r)/2.
    d = (len(a) + len(f)) // 2
    from fractions import Fraction
    at_zero = coeff(a, f)
    return sum(Fraction((-1)**(j-1)*comb(d, j), j) *
               (coeff(plus(a, h, j), plus(f, g, j)) - at_zero) for j in range(1, d+1))


def comparison(a, h, f, g):
    n = len(a)
    unit = [[int(i == j) for i in range(n)] for j in range(n)]
    terms = sum(minor(a, f[:i] + [row] + f[i+1:]) for i, row in enumerate(g))
    # The factor 1/2 and antisymmetry give a single positive i<j copy.
    response = sum(h[i][j] * minor(a, [unit[i], unit[j]] + f)
                   for i in range(n) for j in range(i+1, n) if h[i][j])
    return terms, response


def skew_pair(n, rank, rng):
    # Apply the same elementary congruences to the rank-deficient matrix
    # and an explicit path that is nonsingular away from t=0 near zero.
    a = [[0]*n for _ in range(n)]
    h = [[0]*n for _ in range(n)]
    for i in range(0, n, 2):
        if i < rank:
            a[i][i+1], a[i+1][i] = 2, -2
        h[i][i+1], h[i+1][i] = 1, -1
    for _ in range(2*n):
        i, j = rng.sample(range(n), 2)
        w = rng.choice((-1, 1))
        for x in (a, h):
            for k in range(n):
                x[i][k] += w*x[j][k]
            for k in range(n):
                x[k][i] += w*x[k][j]
    return a, h


def main():
    rng = Random(20261229)
    total = rank_changes = saturated = both = protected = 0
    for n in (2, 4, 6):
        for rank in range(0, n+1, 2):
            for r in range(0, n+1, 2):
                for _ in range(9):
                    a, h = skew_pair(n, rank, rng)
                    f, g = [[[rng.randint(-2, 2) for _ in range(n)]
                             for _ in range(r)] for _ in range(2)]
                    val = coeff(a, f)
                    if val != minor(a, f):
                        raise ValueError("incompatible orientation")
                    d = actual_derivative(a, h, f, g)
                    direct, response = comparison(a, h, f, g)
                    if d != direct + response:
                        raise ValueError((n, rank, r, d, direct, response))
                    total += 1
                    if rank < n:
                        rank_changes += 1
                        if val:
                            saturated += 1
                        if response and not val:
                            protected += 1
                    if response and direct:
                        both += 1
    if not min(saturated, protected, both):
        raise ValueError("missing a required control")
    print(f"PASS {total} cases, {rank_changes} rank changes, {saturated} saturated, "
          f"{protected} zero values with matrix response, {both} joint responses")


if __name__ == "__main__":
    main()
