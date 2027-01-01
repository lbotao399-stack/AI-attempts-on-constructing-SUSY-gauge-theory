"""Exact recursions for Open inverses. These tests do not model a gauge measure."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def mat(n, m, f):
    return [[Q(f(i, k)) for k in range(m)] for i in range(n)]


def times(a, b):
    return [[sum(x*y for x, y in zip(row, col, strict=True))
             for col in zip(*b, strict=True)] for row in a]


def add(a, b, sign=1):
    return [[x+sign*y for x, y in zip(row, col, strict=True)]
            for row, col in zip(a, b, strict=True)]


def lower_inverse(a):
    n = len(a)
    t = mat(n, n, lambda i, j: 0)
    for i in range(n):
        for j in range(i+1):
            t[i][j] = (int(i == j)-sum(a[i][k]*t[k][j] for k in range(j, i)))/a[i][i]
    assert times(t, a) == mat(n, n, lambda i, j: int(i == j))
    return t


def check_tests(cut, length):
    # One-dimensional restriction with polynomial multiplier moments.
    n = cut+1

    def shift(x):
        return mat(n, n, lambda i, j: Q(x)**(i-j)/factorial(i-j) if i >= j else 0)

    d = mat(n, n, lambda i, j: Q(int(i == j), 3**(i+2)))
    q = shift(0)
    for s in reversed(range(length)):
        h = mat(n, n, lambda i, j: 0 if i < j else (1 if i == j else (s+2)*(i-j)))
        q0 = times(times(times(d, q), lower_inverse(h)), lower_inverse(d))
        for c in (-1, 0, 1):
            assert times(q0, times(times(d, h), shift(c))) == times(shift(Q(c, 3)), times(d, q))
        q = q0
    return 3*length


def check_rec(cut, length, fine):
    # A low block, one complementary variable and arbitrary low-to-high mixing.
    n = cut+1
    count = 3**4 if fine else 1
    a = [mat(n+1, n+1, lambda i, j: count*Q(
        0 if i < j else (1 if i == j else s+1+i*j), 3**i)) for s in range(length)]
    h = [mat(n+1, 1, lambda i, j: Q((s+2)**(i+1), i+1)) for s in range(length)]
    y = [None]*(length+1)
    if fine:
        c = [[Q(0)] for i in range(n)]
        for u, t in zip(a, h, strict=True):
            c = times(lower_inverse([r[:n] for r in u[:n]]), add(c, t[:n], -1))
        y[length] = c+[[Q(0)]]
        for s in reversed(range(length)):
            y[s] = add(times(a[s], y[s+1]), h[s])
        assert not any(r[0] for r in y[0][:n])
    else:
        z = [Q(0)]
        for u, t in zip(a, h, strict=True):
            z.append(z[-1]*u[-1][-1]+t[-1][0])
        low = [[Q(0)]*n]
        for s in reversed(range(length)):
            u = a[s]
            low = times(add(add(low, [[x[0] for x in h[s][:n]]], -1),
                            [[x*z[s] for x in u[n][:n]]], -1),
                        lower_inverse([r[:n] for r in u[:n]]))
        y[0] = [low[0]+[z[0]]]
        for s in range(length):
            y[s+1] = add(times(y[s], a[s]), [[x[0] for x in h[s]]])
            assert y[s+1][0][-1] == z[s+1]
        assert not any(y[-1][0][:n])
    return length


def check_moments():
    # A stencil with many slots can have zero readings without each slot vanishing.
    tests = 0
    for n in range(1, 9):
        for a, b, c in product(range(n+1), repeat=3):
            if a+b+c > n:
                continue
            q = sum(comb(n, k)*(-1)**(n-k)*(2*k+1)**a*(5-3*k)**b*(k-2)**c
                    for k in range(n+1))
            assert q == (factorial(n)*2**a*(-3)**b if a+b+c == n else 0)
            tests += 1
    return tests


if __name__ == "__main__":
    print("Open inverses:", sum(check_tests(d, 6) for d in range(7)),
          sum(check_rec(d, l, fine) for d, l, fine in product(range(6), (1, 3, 8), (True, False))),
          check_moments(), "shifts, boundary steps, total moments")
