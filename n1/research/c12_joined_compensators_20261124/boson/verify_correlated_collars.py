#!/usr/bin/env python3
"""Exact finite checks for correlated_collar_bound.md; no numerical proof claim."""

from fractions import Fraction as Q
from functools import lru_cache
import json


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def add(a, b):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(a, c):
    return [[c * x for x in row] for row in a]


def mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), Q(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def det(a):
    a = [row[:] for row in a]
    ans = Q(1)
    for col in range(len(a)):
        pivot = next((i for i in range(col, len(a)) if a[i][col]), None)
        if pivot is None:
            return Q(0)
        if pivot != col:
            a[pivot], a[col] = a[col], a[pivot]
            ans = -ans
        v = a[col][col]
        ans *= v
        for j in range(col, len(a)):
            a[col][j] /= v
        for i in range(col + 1, len(a)):
            v = a[i][col]
            for j in range(col, len(a)):
                a[i][j] -= v * a[col][j]
    return ans


def inv(a):
    n = len(a)
    b = [a[i][:] + eye(n)[i] for i in range(n)]
    for col in range(n):
        pivot = next(i for i in range(col, n) if b[i][col])
        b[pivot], b[col] = b[col], b[pivot]
        v = b[col][col]
        b[col] = [x / v for x in b[col]]
        for i in range(n):
            if i != col:
                v = b[i][col]
                b[i] = [x - v * y for x, y in zip(b[i], b[col])]
    return [row[n:] for row in b]


def positive(a):
    assert a == [list(row) for row in zip(*a)]
    return all(det([row[:k] for row in a[:k]]) > 0
               for k in range(1, len(a) + 1))


def frac(q):
    return f"{q.numerator}/{q.denominator}"


def main():
    # Three coupled complete-cell components. The same three-by-three
    # covariance acts independently on each of the 732 real coordinates.
    one = eye(3)
    a = [[Q(0), Q(1, 4096), Q(0)],
         [Q(1, 4096), Q(0), Q(1, 8192)],
         [Q(0), Q(1, 8192), Q(0)]]
    r = add(one, a)
    alpha = Q(1, 2)  # Rational algebraic control, not the physical alpha.
    p = 1 + alpha / 128
    s = p / (p - 1)
    q = Q(1, 1024)
    assert max(sum(abs(x) for x in row) for row in a) <= q
    assert q <= alpha / 256 < p - 1
    assert sum(a[i][i] for i in range(3)) == 0
    assert positive(r)
    assert positive(add(scale(one, 1 + q), scale(r, -1)))
    assert positive(add(r, scale(one, -(1 - q))))
    assert mul(r, inv(r)) == one

    # Exact determinant identity underlying the L^s density integral.
    density_precision = add(scale(inv(r), s), scale(one, -(s - 1)))
    holder_precision = add(one, scale(a, -1 / (p - 1)))
    assert positive(density_precision)
    assert positive(holder_precision)
    assert density_precision == mul(inv(r), holder_precision)
    assert det(density_precision) == det(holder_precision) / det(r)
    assert s.denominator == 1
    direct = det(r) ** (-int(s)) / det(density_precision)
    rewritten = det(r) ** (1 - int(s)) / det(holder_precision)
    assert direct == rewritten

    delta = p * alpha - 32 * (p - 1)
    assert delta == 3 * alpha / 4 + alpha * alpha / 128
    assert delta / p >= 3 * alpha / 4
    beta = alpha - 32 * q / (1 + q)
    assert beta >= 3 * alpha / 4

    # At intermediate interpolation times, check positivity and the exact
    # trace cancellation used for the connected bound.
    for t in (Q(0), Q(1, 7), Q(1, 2), Q(1)):
        rt = add(one, scale(a, t))
        rtinv = inv(rt)
        assert positive(rt)
        tr_left = sum(mul(rtinv, a)[i][i] for i in range(3))
        tr_right = -t * sum(mul(rtinv, mul(a, a))[i][i]
                            for i in range(3))
        assert tr_left == tr_right

    # Exact Wick recursion independently checks the polynomial-control
    # formula for 1, 2, 3, and 4 coordinates per collar.
    @lru_cache(None)
    def wick(variables):
        if not variables:
            return Q(1)
        first = variables[0]
        ans = Q(0)
        for j in range(1, len(variables)):
            other = variables[j]
            cov = r[first[0]][other[0]] if first[1] == other[1] else Q(0)
            remaining = variables[1:j] + variables[j + 1:]
            ans += cov * wick(remaining)
        return ans

    squares = r[0][1] ** 2 + r[0][2] ** 2 + r[1][2] ** 2
    triangle = r[0][1] * r[0][2] * r[1][2]
    checked_coordinates = []
    for n in range(1, 5):
        total = Q(1 + 3 * n)
        for i, j in ((0, 1), (0, 2), (1, 2)):
            for x in range(n):
                for y in range(n):
                    total += wick(((i, x), (i, x), (j, y), (j, y)))
        for x in range(n):
            for y in range(n):
                for z in range(n):
                    total += wick(((0, x), (0, x), (1, y), (1, y),
                                   (2, z), (2, z)))
        formula = Q((n + 1) ** 3) + 2 * n * (n + 1) * squares + 8 * n * triangle
        assert total == formula
        assert total > (n + 1) ** 3
        checked_coordinates.append(n)

    n = 732
    connected_difference = 2 * n * (n + 1) * squares + 8 * n * triangle
    assert connected_difference > 0
    assert 732 / 2 == 366
    assert 732 / 4 == 183
    print(json.dumps({
        "status": "passed",
        "scope": "exact finite Gaussian identities; analytic uniform bounds proved in note",
        "rational_control_alpha": frac(alpha),
        "holder_exponent": frac(p),
        "density_exponent": frac(s),
        "off_diagonal_norm_upper_bound": frac(q),
        "covariance_determinant": frac(det(r)),
        "holder_precision_determinant": frac(det(holder_precision)),
        "wick_coordinates_independently_enumerated": checked_coordinates,
        "complete_cell_coordinates": n,
        "three_cell_dimension": 3 * n,
        "complete_cell_nonfactorization_difference": frac(connected_difference),
        "source_scope": "no finite Grassmann-source claim; all-degree analytic norm in note",
    }, indent=2))


if __name__ == "__main__":
    main()
