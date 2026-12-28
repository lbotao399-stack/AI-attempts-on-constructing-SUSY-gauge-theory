"""Finite checks for overlap_odd_rank_dec27.md.

Issue 305. Operator Li Botao. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
These check algebraic identities, not the estimate of a lattice distribution.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

SPIN = range(4)
PLANES = tuple(combinations(SPIN, 2))


def matrix(m, n, f):
    return [[f(i, j) for j in range(n)] for i in range(m)]


def ident(n):
    return matrix(n, n, lambda i, j: int(i == j))


def transpose(a):
    return list(map(list, zip(*a)))


def mul(a, b):
    assert len(a[0]) == len(b)
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(u, v) if x and y) for v in cols] for u in a]


def sub(a, b):
    return [[x-y for x, y in zip(u, v)] for u, v in zip(a, b)]


def inv(a):
    n = len(a)
    b = [list(map(Q, row+e)) for row, e in zip(a, ident(n))]
    for j in range(n):
        p = next(i for i in range(j, n) if b[i][j])
        b[j], b[p] = b[p], b[j]
        b[j] = [x/b[j][j] for x in b[j]]
        for i in range(n):
            c = b[i][j]
            if i != j and c:
                b[i] = [x-c*y for x, y in zip(b[i], b[j])]
    assert [row[:n] for row in b] == ident(n)
    return [row[n:] for row in b]


def maxwell():
    cases = 0
    for p in product(range(-2, 3), repeat=4):
        d = sum(x*x for x in p)
        if not d:
            continue

        def curl(x, y, k):
            return p[x]*(y == k)-p[y]*(x == k)

        def pair(x, y, i, j):
            return sum(curl(x, y, k)*curl(i, j, k) for k in SPIN)

        # Clearing |p|² tests the longitudinal cancellation without division.
        for nu, (i, j) in product(SPIN, PLANES):
            assert sum(p[mu]*pair(mu, nu, i, j) for mu in SPIN) == d*curl(i, j, nu)
            cases += 1
    return cases


def test_minors():
    # Delete one index of A, reading a complete basis on the far Z.
    # For each i choose j distinct. Keep exactly the outgoing spin j.
    c = [[0, 1, 2, -1], [-1, 0, 1, 0], [-2, -1, 0, 3], [1, 0, -3, 0]]
    cols = list(product(PLANES, SPIN))
    a = []
    for plane, i in cols:
        j = (i+1) % 4
        # An oriented A is available by antisymmetry, including i > j.
        def entry(pi, alpha, k):
            return -2*(pi == plane)*(c[alpha][i]*(k == j)-c[alpha][j]*(k == i))
        a.append([entry(pi, alpha, j) for pi, alpha in cols])
    assert mul(a, inv(a)) == ident(24)

    # Each chosen profile has f=0 at y0 and gradient a coordinate vector.
    b = []
    for nu, k in product(SPIN, repeat=2):
        mu = (nu+1) % 4
        i, j = sorted((mu, nu))
        b.append([-2*((mu == i)*(v == j)-(mu == j)*(v == i))*(k == l)
                  for v, l in product(SPIN, repeat=2)])
    assert mul(b, inv(b)) == ident(16)
    return 24, 16


def relative_coordinates():
    rng = Random(1083305)

    def random(m, n):
        return matrix(m, n, lambda i, j: rng.randrange(-2, 3))

    def upper(n):
        return matrix(n, n, lambda i, j: 1 if i == j else
                      (rng.randrange(-2, 3) if i < j else 0))

    def add(a, b):
        return sub(a, [[-x for x in row] for row in b])

    for _ in range(4):
        # The two sectors have different noncommuting change-of-basis matrices.
        bw, cu, ta, tb = upper(16), upper(24), upper(24), upper(16)
        aw, bu, tab = random(24, 16), random(16, 24), random(24, 16)
        au = add(cu, mul(aw, mul(inv(bw), bu)))
        a, b = random(24, 7), random(16, 7)
        ma = lambda x, y: add(mul(ta, x), mul(tab, y))
        mb = lambda y: mul(tb, y)
        lam = lambda y: mul(inv(mb(bw)), mb(y))
        cp = lambda x, y: sub(x, mul(aw, lam(y)))
        mp = lambda x, y: sub(ma(x, y), mul(ma(aw, bw), lam(y)))
        assert lam(b) == mul(inv(bw), b)
        assert cp(au, bu) == cu
        m = mul(inv(mp(au, bu)), mp(a, b))
        assert m == mul(inv(cu), cp(a, b))
        assert add(mul(aw, lam(b)), mul(cu, m)) == a
        assert mul(bw, lam(b)) == b
    return 4*7


if __name__ == "__main__":
    print("Maxwell divergence entries", maxwell())
    print("Orders of invertible contact minors", test_minors())
    print("Relative coordinates in the full 40-row space", relative_coordinates())
