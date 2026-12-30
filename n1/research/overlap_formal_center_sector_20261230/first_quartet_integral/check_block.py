"""Rational finite-matrix checks of block.md. Requires SymPy; no lattice inference."""
from itertools import product
from math import prod
import sympy as sp

R = sp.Rational
I = sp.eye
c = R(7, 39)
K, k = 12, 8
z = sp.Symbol("z")


def rotation(a, b, p, q, d):
    M = I(6)
    assert p**2 + q**2 == d**2
    M[a, a] = M[b, b] = R(p, d)
    M[a, b], M[b, a] = -R(q, d), R(q, d)
    return M


# One row per quaternionic line. In the complex realization tensor every
# matrix with I(2), except C = chirality tensor [[0,1],[-1,0]]. Thus the
# Pfaffian of C times a chirality-Hermitian real matrix equals its reduced
# determinant because the negative chirality has even dimension in lines.
cell = (rotation(3, 4, 15, 8, 17) * rotation(1, 5, 12, 5, 13)
        * rotation(0, 4, 3, 4, 5) * rotation(0, 1, 3, 4, 5))[:4, :]
Q = sp.diag(cell, cell)
gamma = sp.diag(I(6), -I(6))
coarse_gamma = sp.diag(I(4), -I(4))
assert gamma.det() == coarse_gamma.det() == 1
assert Q * Q.T == I(k) and Q * gamma == coarse_gamma * Q
mixing = 0
cases = 0
ranks = 0
strata = set()


def check(a, b, t):
    global mixing, cases, ranks
    s = a + b
    h = s % 2
    r = h + 2
    D = I(K)
    E = D[:, list(range(a)) + list(range(6, 6+b))]
    # SymPy uses an empty list to index a zero-column matrix.
    P = E * E.T
    D -= P
    u = 1/(1+t*t)
    D[3, 3], D[9, 9], D[3, 9], D[9, 3] = u, u, -t*u, t*u
    assert 2*D.T*D == D + D.T and gamma*D == D.T*gamma
    form = Q.T*Q + 28*D.T*D - c*I(K)
    assert all(form[:i, :i].det() > 0 for i in range(1, K+1))

    L = D + Q.T*Q
    pL = L.det()
    assert 0 < pL <= 2**k
    A = 2*(I(k)-Q*L.inv()*Q.T)
    assert 2*A.T*A == A+A.T and coarse_gamma*A == A.T*coarse_gamma
    U = Q*E
    G = U.T*U
    assert R(1, 5)**s <= G.det() <= 1
    mixing += int(G != sp.diag(*G.diagonal()) if s else False)
    P1 = U*G.inv()*U.T
    assert P1*P1 == P1 and A*P1 == sp.zeros(k)
    assert 2*(gamma*(I(K)-D)).trace() == 2*(a-b)
    assert 2*(coarse_gamma*(I(k)-A)).trace() == 2*(a-b)
    T = (D+P).inv()-I(K)
    T1 = (A+P1).inv()-I(k)
    W = (I(k)-P1)*Q*(I(K)-P)
    assert W*T*W.T == 2*T1
    u1 = (A.trace() - (k-s-2))/2
    assert u <= u1 <= min(1, 33**2*u)
    assert u > R(1, 128)**2 or u1 <= 12**2*u
    assert 4*(1/u1-1) <= 1/u-1
    assert c*c*(1/u-1) <= 4*(1/u1-1)+28*(1+c)

    slots = [0]*s + [u]*2 + [1]*(K-s-2)
    slots1 = [0]*s + [u1]*2 + [1]*(k-s-2)
    for M, vals in ((D, slots), (A, slots1)):
        assert (M.T*M).charpoly(z).as_expr() == sp.expand(prod(z-x for x in vals))
    p = R(pL, 2**k)
    assert u == p*2**s*u1/G.det()
    for j in range(h, k+1):
        H2, H12 = prod(slots[j:]), prod(slots1[j:])
        if j >= s:
            assert H2 == H12*(p*2**s/G.det())**2 * prod(slots1[s:j])/prod(slots[s:j])
        else:
            assert H2 == H12 == 0
        assert 2**(2*h)*p**2*H12 <= H2 <= (10**h*33**(j-h)*p)**2*H12
        ranks += 1
    for floors in ([R(1, 128)**2]*K, [R(1, 128)**2/i**5 for i in range(1, K+1)]):
        clip = prod(max(x, y) for x, y in zip(slots, floors))
        clip1 = lambda C: p**2*prod(max(x, C*C*y) for x, y in zip(slots1, floors))
        assert clip1(1) <= clip <= clip1(12)

    # [z^j] det(M+z) with M reduced, hence the paired bare insertions.
    phi = R((a-b)**2-h*h, r*r-h*h)
    for M, height in ((D, u), (A, u1)):
        poly = (-M).charpoly(z)
        assert poly.nth(h) == (height if s == h else 0)
        assert phi*poly.nth(r) == (height if s == r == abs(a-b) else 0)
    if s <= r:
        strata.add((h, s, abs(a-b)))
    cases += 1


for args in product(range(4), range(4), (R(0), R(3,4), R(511))):
    check(*args)
assert mixing > 0
assert strata == {(h, s, d) for h in (0, 1) for s, d in ((h,h), (h+2,h), (h+2,h+2))}
print(f"PASS block cases={cases} ranks={ranks} nondiagonal_Gram={mixing} strata={len(strata)}")
