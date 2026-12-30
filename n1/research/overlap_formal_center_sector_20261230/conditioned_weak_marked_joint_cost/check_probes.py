#!/usr/bin/env python3
"""Finite exact tests for D1–D9. No samples or spectral-law assumptions."""
from itertools import combinations, product
from fractions import Fraction
import sympy as s

Q = s.Rational
I = s.I
hcat = s.Matrix.hstack


def polarization():
    # A non-Hermitian form and unordered input/output conjugations.
    roots = (1, I, -1, -I)
    A = s.Matrix([[1, 1+2*I], [2-I, 3*I]])
    x = s.Matrix([1, 2+I])
    y = s.Matrix([3-I, 4])
    def form(y, x):
        return (y.H*A*x)[0].expand()
    assert s.expand(sum(s.conjugate(z)*form(y+z*x, y+z*x)
                        for z in roots)/4) == form(y, x)
    assert form(y, x) != s.conjugate(form(x, y))


def minors():
    t, delta = Q(1,10), Q(3,10)
    U = s.eye(7)[:, :5]
    F = U * s.diag(Q(2,5), delta, Q(1,5), Q(2,25), 0)
    Nt = s.diag(Q(2,5), delta, Q(1,5), t, t)
    E = s.eye(5)
    # Rotate across distinct nonzero hard heights of the near band.
    E[1:3,1:3] = s.Matrix([[3, -4], [4, 3]])/5
    O = U*E
    O = hcat(O, s.eye(7)[:, 5:])
    D = s.Matrix(7,5,lambda i,j: Q(1,i+2*j+1))
    p = s.Symbol("p")
    trial = F + p*D + p**2*D[::-1, :]
    NI = Nt.inv()
    nhard = Nt[:3,:3].det()
    count, terms = 0, 0
    for q, q1 in product(range(3), repeat=2):
        j = max(q,q1)
        A = E[:, list(range(1,q+1)) + [3,4][:2-q]]
        C = O[:, list(range(1,q1+1)) + [3,5][:2-q1]]
        V = E[:,[0]+list(range(j+1,3))]
        out = hcat(U*V,C)
        assert V.H*A == s.zeros(V.cols,2)
        assert C.H*U*V == s.zeros(2,V.cols)
        lift = out.H*hcat(trial*NI*V, (trial-F)*NI*A)
        pol = s.Poly(lift.det(method="berkowitz"),p)
        assert pol.nth(0) == pol.nth(1) == 0
        assert pol.nth(2) == (C.H*D*NI*A).det() != 0
        # D4's complementary volume before multiplication by the varying field.
        for b in range(q+1):
            for kept in combinations(range(q),b):
                for c in range(2-q+1):
                    hard = hcat(V, A[:,list(kept)])
                    base = NI*hcat(hard,A[:,q:q+c])
                    # kept labels are zero based, whereas the ambient indices start at 1.
                    comp = [i+1 for i in range(j) if i not in kept]
                    orth = Nt*E[:,comp]
                    volume2 = (base.H*base).det()
                    assert volume2 == (orth.H*orth).det()/nhard**2/t**(2*c)
                    assert volume2 <= delta**(2*(j-b))/nhard**2/t**(2*c)
                    assert Nt.det()*delta**(j-b)/nhard/t**c/t**(5-base.cols) == (delta/t)**(j-b)
                    terms += 1
        count += 1
    return count, terms


def positive(A):
    assert A == A.H
    for k in range(1,A.rows+1):
        for ind in combinations(range(A.rows),k):
            assert A.extract(ind,ind).det() >= 0


def harmonic():
    # Two scales sharing the first two coordinates. The third coordinate
    # of each extension is free. The average is formed before penalization.
    A = s.Matrix([[4,1,1],[1,5,-1],[1,-1,4]])
    B = s.Matrix([[5,-2,1],[-2,6,2],[1,2,5]])
    C, D = s.eye(3)[:2,:], s.Matrix([[1,2,-1],[-1,1,2]])
    for T in (A,B):
        positive(T-s.eye(3))
    def minimizer(T):
        G = C*T.inv()*C.T
        return G, T.inv()*C.T*G.inv()
    G1,X1 = minimizer(A)
    G2,X2 = minimizer(B)
    assert C*X1 == C*X2 == s.eye(2)
    assert G1*G2 != G2*G1
    K = ((G1.inv()+G2.inv())/2).inv()
    assert (X1.T*A*X1 + X2.T*B*X2)/2 == K.inv()
    old = D*(X1+X2)/2
    T1 = s.eye(4)[[0,1,2],:]
    T2 = s.eye(4)[[0,1,3],:]
    pen = D*(T1+T2)/2
    H = (T1.T*A*T1+T2.T*B*T2)/2+7*pen.T*pen
    Kh = H.inv()[:2,:2]
    lo = (K.inv()+7*old.T*old).inv()
    positive(K-Kh)
    positive(Kh-lo)
    assert K != Kh != lo
    assert old.T*old != (X1.T*D.T*D*X1+X2.T*D.T*D*X2)/2


def exponents():
    for r,p,l,k,decay in ((2,3,2,2,Fraction(3,5)),(3,8,5,28,Fraction(1,5))):
        g = 2*Fraction(97,100)-Fraction(r,2)-Fraction(1,50)
        assert min(p+2,1+2*l)*g-4 == decay
        assert (p-1)*(l-1) == k
    tail = Fraction(49,50)-Fraction(97,100)
    assert 2*tail-Fraction(1,100) == Fraction(1,100)


if __name__ == "__main__":
    polarization()
    harmonic()
    exponents()
    print("D1-D9 exact polarization, nested borders, complementary volumes, harmonic order, powers", *minors())
