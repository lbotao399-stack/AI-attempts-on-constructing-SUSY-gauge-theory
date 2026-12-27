#!/usr/bin/env python3
"""Finite checks for overlap_schedule_charge_equivariance_dec27.md, with exact Gaussian rationals.

One spinor slot in four dimensions. An array is a linear functional on polynomials of degree at most 3
with values in C^4. The free band is the graph (3) of Bands with the rational choice v = p / p^2, that is
P(p) = 1/2 + Gamma (p^2 - 1 + 2 i pslash) / (2 (p^2 + 1)). It is a projection with P(0) = P_-. A plus slot uses
1 - P. Links, colors, steps and products are not tested.
"""
import itertools
import random
from fractions import Fraction as Q

random.seed(12271)
COUNT = {}


def ok(cond, name):
    if not cond:
        raise SystemExit("FAIL " + name)
    COUNT[name] = COUNT.get(name, 0) + 1


class Z:
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(s, o):
        return Z(s.a + o.a, s.b + o.b)

    def __sub__(s, o):
        return Z(s.a - o.a, s.b - o.b)

    def __mul__(s, o):
        return Z(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)

    def __eq__(s, o):
        return s.a == o.a and s.b == o.b

    def __bool__(s):
        return bool(s.a or s.b)


O, I, IM, M1 = Z(0), Z(1), Z(0, 1), Z(-1)
SPLUS, SMINUS = (0, 1), (2, 3)                               # spin indices of the two chiralities
SIG = [[[O, I], [I, O]], [[O, Z(0, -1)], [IM, O]], [[I, O], [O, M1]]]


def gamma(m):
    g = [[O] * 4 for _ in range(4)]
    for i, j in itertools.product(range(2), repeat=2):
        g[i][j + 2] = Z(0, -1) * SIG[m][i][j] if m < 3 else Z(int(i == j))
        g[i + 2][j] = IM * SIG[m][i][j] if m < 3 else Z(int(i == j))
    return g


GAM = [gamma(m) for m in range(4)]
CHI = [1, 1, -1, -1]


def mm(A, B):
    return [[sum((x * B[k][j] for k, x in enumerate(r) if x), O) for j in range(len(B[0]))] for r in A]


for m, n in itertools.product(range(4), repeat=2):
    X, Y = mm(GAM[m], GAM[n]), mm(GAM[n], GAM[m])
    ok(all(X[i][j] + Y[i][j] == Z(2 * int(m == n and i == j)) for i in range(4) for j in range(4)), "Clifford relations")

# ---------------------------------------------------------------- the band as a power series in p
DEG = 3
MON = [b for b in itertools.product(range(DEG + 1), repeat=4) if sum(b) <= DEG]
MON.sort(key=lambda b: (sum(b), b))


def unit(m):
    return tuple(int(i == m) for i in range(4))


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def pmul(A, B):                                              # products of truncated series with matrix values
    out = {}
    for a, x in A.items():
        for b, y in B.items():
            c = plus(a, b)
            if sum(c) <= DEG:
                z = mm(x, y)
                out[c] = [[u + v for u, v in zip(r, s)] for r, s in zip(out[c], z)] if c in out else z
    return out


ID = [[Z(int(i == j)) for j in range(4)] for i in range(4)]
GA = [[Z(CHI[i] * int(i == j)) for j in range(4)] for i in range(4)]


def scal(c, A):
    return [[c * x for x in r] for r in A]


def psum(*S):
    out = {}
    for A in S:
        for a, x in A.items():
            out[a] = [[u + v for u, v in zip(r, s)] for r, s in zip(out[a], x)] if a in out else x
    return out


ZERO = (0, 0, 0, 0)
P2 = {tuple(2 * x for x in unit(m)): ID for m in range(4)}
NUM = psum(P2, {ZERO: scal(M1, ID)}, {unit(m): scal(Z(0, 2), GAM[m]) for m in range(4)})
INV = psum({ZERO: ID}, {k: scal(M1, v) for k, v in P2.items()})                      # 1 / (1 + p^2) up to order 3
BAND = psum({ZERO: scal(Z(Q(1, 2)), ID)}, pmul({ZERO: scal(Z(Q(1, 2)), GA)}, pmul(NUM, INV)))


def same(A, B):
    N0 = [[O] * 4 for _ in range(4)]
    return all(A.get(k, N0) == B.get(k, N0) for k in set(A) | set(B))


ok(same(pmul(BAND, BAND), BAND), "the band is a projection")
ok(BAND[ZERO] == [[Z(int(i == j and i in SMINUS)) for j in range(4)] for i in range(4)], "the band at zero momentum")
for m in range(4):
    ok(BAND[unit(m)] == scal(IM, mm(GA, GAM[m])), "the first derivative mixes the chiralities")
COMP = psum({ZERO: ID}, {k: scal(M1, v) for k, v in BAND.items()})
for B in (BAND, COMP):
    ok(same({k: scal(Z((-1) ** sum(k)), v) for k, v in B.items()}, {k: mm(mm(GA, v), GA) for k, v in B.items()}),
       "the inversion acts by Gamma")

# ---------------------------------------------------------------- readings of one slot
IDX = [(b, i) for b in MON for i in range(4)]                # x^b times the unit spinor i
POS = {k: n for n, k in enumerate(IDX)}


def fact_ratio(b, k):                                        # derivative of order k of x^b: factor of x^(b-k)
    c = 1
    for x, y in zip(b, k):
        for t in range(y):
            c *= x - t
    return c


def project(b, j):
    """The components (Pi x^b e_j)_alpha seen by the slots: coefficients on IDX. p acts as -i d/dx."""
    out = {}
    for B, comps in ((COMP, SPLUS), (BAND, SMINUS)):
        for k, m in B.items():
            if any(y > x for x, y in zip(b, k)):
                continue
            f = Z(fact_ratio(b, k))
            for _ in range(sum(k)):
                f = f * Z(0, -1)
            c = tuple(x - y for x, y in zip(b, k))
            for i in comps:
                if m[i][j]:
                    out[POS[c, i]] = out.get(POS[c, i], O) + f * m[i][j]
    return out


READ = 2                                                     # readings of degree at most 2, arrays up to degree 3
ROWS = [k for k in IDX if sum(k[0]) <= READ]
PMAT = [project(b, j) for b, j in ROWS]                      # reading r of the array G is sum PMAT[r][n] G[n]
ACT = [Z(0, CHI[i]) for _, i in IDX]                         # rho on arrays, and on the spinor arguments


def read(G):
    return [sum((c * G[n] for n, c in r.items()), O) for r in PMAT]


def rho(G):
    return [a * x for a, x in zip(ACT, G)]


def rz():
    return Z(Q(random.randint(-6, 6), random.randint(1, 3)), Q(random.randint(-6, 6), random.randint(1, 3)))


bad = 0
for _ in range(5):
    G = [rz() for _ in IDX]
    left, right = read(rho(G)), [ACT[POS[k]] * x for k, x in zip(ROWS, read(G))]
    for (b, i), x, y in zip(ROWS, left, right):
        if sum(b) == 0:
            ok(x == y, "readings of the lowest degree are equivariant")
        else:
            bad += x != y
ok(bad > 0, "control: one reading alone is not equivariant")
for r, (b, i) in enumerate(ROWS):                            # Lemma 2 (a): one on the diagonal, lower degrees else
    ok(PMAT[r].get(r) == I and all(n == r or sum(IDX[n][0]) < sum(b) for n in PMAT[r]), "tests are triangular")
for deg in range(READ + 1):                                  # Lemma 2 (c)
    G = [O if sum(b) < deg else rz() for b, _ in IDX]
    left, right = read(rho(G)), [ACT[POS[k]] * x for k, x in zip(ROWS, read(G))]
    ok(all(x == y == O for (b, _), x, y in zip(ROWS, left, right) if sum(b) < deg), "lower readings vanish")
    ok(all(x == y for (b, _), x, y in zip(ROWS, left, right) if sum(b) == deg), "the first reading is equivariant")

# ---------------------------------------------------------------- lifts: averaged centered differences at the root


def diff(b, c):
    """Centered differences with multi-index b of the monomial x^c at zero."""
    axes = [m for m in range(4) for _ in range(b[m])]
    s = Q(0)
    for e in itertools.product((1, -1), repeat=len(axes)):
        x, sg = [0] * 4, 1
        for m, y in zip(axes, e):
            x[m] += y
            sg *= y
        v = sg
        for m in range(4):
            v *= x[m] ** c[m]
        s += Q(v, 2 ** len(axes))
    return s


def lift(b, i):                                              # reading one on x^b e_i up to b!, as an array
    n = 1
    for x in b:
        for t in range(1, x + 1):
            n *= t
    return [Z(diff(b, c) / n) if j == i else O for c, j in IDX]


COLS = [lift(*k) for k in ROWS]
for (b, i), c in zip(ROWS, COLS):
    ok(rho(c) == [Z(0, CHI[i]) * x for x in c], "the lifts have the charge of the field")
    ok(all(not x or (sum(IDX[n][0]) - sum(b)) % 2 == 0 for n, x in enumerate(c)), "the lifts keep the inversion")


def solve(A, B):                                             # A X = B, square A
    n = len(A)
    M = [A[i][:] + B[i][:] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c])
        M[c], M[p] = M[p], M[c]
        x = M[c][c]
        d = x.a * x.a + x.b * x.b
        q = Z(x.a / d, -x.b / d)
        M[c] = [q * y if y else y for y in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [y - f * z if z else y for y, z in zip(M[r], M[c])]
    return [r[n:] for r in M]


def projector(cols):
    R = [read(c) for c in cols]                              # R[j][r]: reading r of column j
    A = [[R[j][r] for j in range(len(cols))] for r in range(len(ROWS))]

    def E(G):
        z = solve(A, [[x] for x in read(G)])
        return [sum((z[j][0] * cols[j][n] for j in range(len(cols)) if z[j][0]), O) for n in range(len(IDX))], z
    return E


E = projector(COLS)
for _ in range(2):
    G = [rz() for _ in IDX]
    EG, z = E(G)
    ErG, zr = E(rho(G))
    ok(ErG == rho(EG), "the subtraction is equivariant")
    ok(all(x[0] == ACT[POS[k]] * y[0] for k, x, y in zip(ROWS, zr, z)), "its coefficients are equivariant")
    ok(all(not x for x in read([x - y for x, y in zip(G, EG)])), "the subtraction removes all readings")
# a lift that mixes the chiralities at one degree is not equivariant
BADCOLS = [c[:] for c in COLS]
j0, j1 = POS[unit(0), 0], POS[unit(1), 2]
BADCOLS[j0] = [x + y for x, y in zip(COLS[j0], COLS[j1][:])]
BADCOLS[j0][POS[(3, 0, 0, 0), 2]] = Z(5)
G = [rz() for _ in IDX]
F = projector(BADCOLS)
ok(F(rho(G))[0] != rho(F(G)[0]), "control: a lift of mixed charge")

# ---------------------------------------------------------------- the parity count of Lemma 3
seen = {}
for n, k, d in itertools.product(range(5), range(7), range(9)):
    if n + k < 2:
        continue
    w = 2 * n + Q(3 * k, 2) + d
    ok(seen.setdefault((w, k), d % 2) == d % 2, "weight and slot number fix the parity of the derivatives")
    for minus in range(k + 1):
        ok((k - 2 * minus - 2 * (d + minus) + int(2 * w)) % 4 == 0, "charge from the weight and the inversion")

for k, n in COUNT.items():
    print(f"{n:6d}  {k}")
print("PASS", sum(COUNT.values()))
