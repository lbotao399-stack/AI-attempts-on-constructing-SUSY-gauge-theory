"""Numerical ordered-matrix stress checks plus exact rational fixtures."""
from fractions import Fraction as F
from itertools import product
import numpy as np

rng = np.random.default_rng(190611)
tests = 0

def check(ok):
    global tests
    assert ok
    tests += 1

def moments(M, p, rho):
    U, s, Vh = np.linalg.svd(M)
    return [
        float(rho @ (abs(U)**2 @ s**p)) ** (1/p),
        float(rho @ (abs(Vh.T)**2 @ s**p)) ** (1/p),
    ]

for _ in range(120):
    k = int(rng.integers(2, 7))
    z = rng.uniform(.15, 1.0, 4); z /= z.max()
    gaps = rng.uniform(.2, 2, k)
    N = gaps.sum()
    r, h, ellnext = (rng.dirichlet([1, 1, 1], k) * gaps[:, None]).T
    ell = np.roll(ellnext, 1)
    u = ell + r
    if u.max() > N / 2:
        r = gaps / 2
        ell = np.roll(r, 1)
        h = np.zeros(k)
        u = r + ell
    assert u.max() <= N / 2 + 1e-12
    rho = z**N / sum(z**N)
    val, bd = np.eye(4), 1.
    for i in range(k):
        B = (rng.normal(size=(4,4)) + 1j*rng.normal(size=(4,4))) / 5
        a, d = moments(B, N/u[i], rho)
        bd *= a**(ell[i]/u[i]) * d**(r[i]/u[i])
        val = val @ B @ np.diag(z**gaps[i])
    check(abs(np.trace(val)) / sum(z**N) <= bd + 1e-13)

# Noncommuting integer marks, second-order two-source words, exact arithmetic.
def mm(A, B):
    return tuple(tuple(sum(A[i][c]*B[c][j] for c in range(2))
                       for j in range(2)) for i in range(2))
def tr(A):
    return A[0][0] + A[1][1]
def therm_word(marks, gaps):
    V = ((1,0),(0,1))
    for B, g in zip(marks, gaps):
        V = mm(mm(V, B), ((1,0),(0,F(1,2**g))))
    return tr(V) / (1 + F(1,2**sum(gaps)))
I = ((1,0),(0,1))
X = ((0,1),(1,0))
Y = ((1,3),(2,1))
D = ((0,0),(0,1))
gaps = (3,4,5)
check(therm_word([D]*3, gaps) == F(1,4097))
check(therm_word([I,I,D], gaps) == therm_word([D,D,D], gaps))
check(therm_word([D,Y,X], gaps) != therm_word([D,X,Y], gaps))

# Exact tensor proxy determinant, with both signs possible at zero proxy.
for e in [F(-1,100),F(1,100)]:
    M0 = (F(1),)*4
    M = (1+e,)+M0[1:]
    check(M[0]*M[3]-M[1]*M[2] == e)
# Every signed vertex of the complete deterministic interval error envelope.
proxy = [F(-3,2), F(1,4), F(2,3), F(4,3)]
deltas = [F(1,13), F(1,7), F(1,11), F(1,3)]
def det(m):
    return m[0]*m[3]-m[1]*m[2]
def err(i,j):
    b,d = proxy,deltas
    return abs(b[i])*d[j]+abs(b[j])*d[i]+d[i]*d[j]
for signs in product([-1,1], repeat=4):
    true = [m+s*d for m,s,d in zip(proxy,signs,deltas)]
    check(abs(det(true)-det(proxy)) <= err(0,3)+err(1,2))
print(f'{tests} checks (120 numerical ordered word, {tests-120} exact rational fixtures)')
