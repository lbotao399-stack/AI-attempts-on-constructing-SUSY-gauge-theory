#!/usr/bin/env python3
"""Exact finite checks of the auxiliary Gaussian identities, not a continuum proof."""
from fractions import Fraction as F
from itertools import product
import json


def transpose(a):
    return tuple(zip(*a))


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in transpose(b)) for row in a)


def add(a, b):
    return tuple(tuple(x+y for x, y in zip(r, s)) for r, s in zip(a, b))


def scale(a, t):
    return tuple(tuple(t*x for x in row) for row in a)


def identity(n):
    return tuple(tuple(F(i == j) for j in range(n)) for i in range(n))


def inverse(a):
    n = len(a)
    rows = [list(r+s) for r, s in zip(a, identity(n))]
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        t = rows[i][i]
        rows[i] = [x/t for x in rows[i]]
        for j in range(n):
            if j != i:
                t = rows[j][i]
                rows[j] = [x-t*y for x, y in zip(rows[j], rows[i])]
    return tuple(tuple(r[n:]) for r in rows)


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**i*a[0][i]*det(tuple(tuple(x for j, x in enumerate(r) if j != i) for r in a[1:])) for i in range(len(a)))


def col(v):
    return tuple((F(x),) for x in v)


def quadratic(v, a):
    return mul(mul(transpose(v), a), v)[0][0]


def main():
    vectors = 0
    algebra = 0
    records = []
    for n in (2, 3, 4):
        h = tuple(tuple(F(3+i, 2) if i == j else F(1, 8) if abs(i-j) == 1 else F(0) for j in range(n)) for i in range(n))
        one = identity(n)
        p = add(one, scale(h, -F(1, 4)))
        # A rational polynomial control of the same commuting-matrix type as T_N.
        b = scale(add(add(one, scale(p, F(1, 2))), scale(mul(p, p), F(3, 8))), F(1, 2))
        for tau in (F(1, 64), F(1, 13)):
            c = add(mul(b, transpose(b)), scale(one, tau))
            ci = inverse(c)
            m = mul(transpose(b), ci)
            k = add(one, scale(mul(transpose(b), b), 1/tau))
            e = add(mul(c, h), scale(one, -1))
            assert mul(c, ci) == one
            assert inverse(k) == add(one, scale(mul(m, b), -1))
            assert det(k)*tau**n == det(c)
            assert add(h, scale(ci, -1)) == mul(mul(h, e), inverse(add(one, e)))
            assert mul(b, h) == mul(h, b)
            algebra += 5
            for values in product((-1, 0, 1), repeat=2*n):
                x, phi = col(values[:n]), col(values[n:])
                v = add(x, scale(mul(b, phi), -1))
                w = add(phi, scale(mul(m, x), -1))
                assert quadratic(phi, one)/2 + quadratic(v, one)/(2*tau) - quadratic(x, ci)/2 == quadratic(w, k)/2
                vectors += 1
            records.append({'dimension': n, 'tau': str(tau), 'det_covariance': str(det(c))})
    # Exact Taylor coefficient recurrence for the conditional density ratio.
    # exp(A t + B t^2) has c_n=(A c_(n-1)+2 B c_(n-2))/n.
    series_checks = 0
    for a, b in product((F(-3, 5), F(0), F(7, 9)), (F(-2, 7), F(0))):
        c, majorant = [F(1)], [F(1)]
        for n in range(1, 17):
            c.append((a*c[n-1]+(2*b*c[n-2] if n >= 2 else 0))/n)
            majorant.append((abs(a)*majorant[n-1]+(2*abs(b)*majorant[n-2] if n >= 2 else 0))/n)
            assert abs(c[n]) <= majorant[n]
            series_checks += 1
    return {'exact_matrix_identities': algebra, 'exact_quadratic_vectors': vectors, 'conditional_taylor_coefficient_checks': series_checks, 'controls': records}


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
