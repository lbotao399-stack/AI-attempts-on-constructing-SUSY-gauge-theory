"""Rational tests of (5)-(7) of signed-gram.md. No measurement input."""
from fractions import Fraction as Q
from itertools import product


def times(a, b):
    return [[sum(x*y for x, y in zip(u, v)) for v in zip(*b)] for u in a]


def lin(*weights):
    return [[sum(k*a[i][j] for k, a in weights)
             for j in range(len(weights[0][1][0]))] for i in range(len(weights[0][1]))]


def ident(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def inv(a):
    n = len(a)
    v = [x+y for x, y in zip(a, ident(n))]
    for j in range(n):
        k = next(k for k in range(j, n) if v[k][j])
        v[j], v[k] = v[k], v[j]
        v[j] = [x/v[j][j] for x in v[j]]
        for i in range(n):
            if i != j:
                v[i] = [x-v[i][j]*y for x, y in zip(v[i], v[j])]
    return [row[n:] for row in v]


def norm2(a):
    return sum(x*x for row in a for x in row)


def check(m):
    n = 4
    e = ident(n)
    def mat(k):
        return [[Q(((i+j+1)**k+i*j) % 11-5, 80) for i in range(n)] for j in range(n)]
    c, f, h, r = [mat(k) for k in range(1, 5)]
    ordinary = lin((1, e), (1/m, h))
    delta = lin((m**-6, c), (2*m**-6, f), (m**-8, r))
    signed = lin((Q(1, 3), ordinary), (1, delta))
    left, right = lin((1, e), (1, c)), lin((1, e), (-1, r))
    diag = [[x*v for v in row] for x, row in zip((1, m**-6, m**-12, 0), e)]
    d = times(times(left, diag), right)
    h0, h1 = times(ordinary, d), times(signed, d)
    assert times(inv(signed), h1) == d
    diff = lin((1, h1), (-Q(1, 3), h0))
    for i in range(n):
        v = [[row[i]] for row in inv(right)]
        assert norm2(times(diff, v)) <= m**-12*norm2(times(h0, v))
        assert (norm2(times(h1, v)) == 0) == (i == n-1)
        if i < n-1:
            assert Q(1, 30) < m**(12*i)*norm2(times(h1, v)) < 1
    # Two sectors with signed weights +/-1/2. A remote sign restores the ordinary row.
    plus, minus = lin((1, ordinary), (1, delta)), lin((1, ordinary), (-1, delta))
    for spectator in (1, -1):
        gram = lin((Q(1, 2), plus), (-Q(spectator, 2), minus))
        assert gram == (delta if spectator == 1 else ordinary)
        if spectator == -1:
            assert times(inv(gram), times(gram, d)) == d


if __name__ == "__main__":
    count = 0
    for p, m, der in product(range(13), repeat=3):
        if (p-m) % 4 or (p+der) % 2 or (m+der) % 2:
            continue
        assert (3*(p+m)+2*der) % 4 == 0
        count += 1
    for base in (2, 3, 10, 128, 1024):
        check(Q(base))
    print("Signed Gram: five scales, three nonzero rates, zero kernel, signed spectator and",
          count, "neutral scalar checks passed")
