"""Recompute all four splices in FlatGram.md with exact SymPy arithmetic.

Run with python3 -I -B flat_gram.py. Checks the finite matrices. The
continuity and gauge orbit arguments are separate from this computation.
"""
from functools import cache
from itertools import combinations, product
from sympy import I, Matrix, Rational, SparseMatrix, eye, trace, zeros

if not __debug__:
    raise RuntimeError("Do not disable assertions")

pauli = (Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]),
         Matrix.diag(1, -1))
gamma = tuple(Matrix.vstack(Matrix.hstack(zeros(2), -I * p),
                            Matrix.hstack(I * p, zeros(2))) for p in pauli)
gamma += (Matrix.vstack(Matrix.hstack(zeros(2), eye(2)),
                        Matrix.hstack(eye(2), zeros(2))),)
gamma5 = Matrix.diag(1, 1, -1, -1)
charge = Matrix([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]])
h = I * pauli[2]
ident = eye(2)
assert h.H * h == ident and h.det() == 1
fine = list(product(range(4), repeat=4))
coarse = list(product(range(2), repeat=4))
sites = {x: i for i, x in enumerate(coarse)}
size = len(coarse) * 4 * 3
one = SparseMatrix.eye(size)
zero = SparseMatrix.zeros(size)


def step(x, j, n):
    return x[:j] + ((x[j] + 1) % n,) + x[j+1:]


def half(a, y, j):
    return h if a and j == 3 and y[3] == 0 else ident


def splice(a, b, x, j):
    if j != 3 and x[3] in (0, 2):
        return ident
    if x[3] < 2:
        return half(a, x, j)
    y = x[:3] + ((-x[3] - int(j == 3)) % 4,)
    v = half(b, y, j)
    return v.H if j == 3 else v


def idx(x, s, c):
    return 12 * sites[x] + 3 * s + c


def on_spin(g):
    return SparseMatrix(size, size, {(idx(x, i, c), idx(x, j, c)): z
        for x in coarse for c in range(3) for (i, j), z in g.todok().items()})


spin = tuple(map(on_spin, gamma))
g5 = on_spin(gamma5)
C = on_spin(charge)


def check(a, b):
    @cache
    def link(x, i):
        return splice(a, b, x, i)

    for x in fine:
        for i, j in combinations(range(4), 2):
            pl = link(x, i) * link(step(x, i, 4), j) * (link(x, j) * link(step(x, j, 4), i)).H
            assert pl == ident

    W = -one
    for j in range(4):
        entries = {}
        for x in coarse:
            y = tuple(2 * u + 1 for u in x)
            g = link(y, j) * link(step(y, j, 4), j)
            ad = Matrix(3, 3, lambda u, v: trace(pauli[u] * g * pauli[v] * g.H) / 2)
            for (u, v), z in ad.todok().items():
                for s in range(4):
                    entries[idx(x, s, u), idx(step(x, j, 2), s, v)] = (-1 if x[j] == 1 else 1) * z
        T = SparseMatrix(size, size, entries)
        assert T.H * T == one
        W += one - (T + T.H) / 2 + spin[j] * (T - T.H) / 2
    H = g5 * W
    assert H.H == H and W.T * C == C * W
    A = H * H
    assert A == W.H * W
    dims = []
    total = zero
    for s, r in [(7, 2), (13, 3), (19, 4)]:
        P = one
        for u in (7, 13, 19):
            if u != s:
                P = P * (A - u * one) / (s-u)
        assert P * P == P == P.H == P.T
        assert P * A == s * P
        assert P * W == W * P and P * C == C * P and P * g5 == g5 * P
        assert (W + W.H) * P == 2 * r * P
        assert (W * P).trace() == r * P.trace()
        dims.append(P.trace())
        total = total + P
    assert total == one
    assert dims == ([0, 192, 0] if a == b else [64, 64, 64])
    print("splice", a, b, "dimension", size, "multiplicities at 7, 13, 19", dims)


if __name__ == "__main__":
    for pair in product((0, 1), repeat=2):
        check(*pair)
    assert 7*151**2 < 4*200**2 and 19*917**2 < 16*1000**2 and 9*6**2 < 13*5**2
    assert (Rational(11, 12) + Rational(1, 2**12))**2 < Rational(351 * 1917, 800000)
    print("All exact comparisons passed.")
