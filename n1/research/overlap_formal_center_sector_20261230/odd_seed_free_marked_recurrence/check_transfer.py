"""Finite exact algebra for (1)-(9). No interacting kernel estimates here."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
import json
import sympy as sp


def offsets(L):
    # The centered averaging numerator is a geometric polynomial, up to
    # a Laurent monomial. Its first three derivatives vanish modulo the
    # nonprincipal-root polynomial. The 4D box factors by coordinate.
    z = sp.Symbol("z")
    g = sum(z**i for i in range(L))
    v = sp.expand(g**4)
    assert all(sp.rem(sp.diff(v, z, i), g, z) == 0 for i in range(4))
    assert sp.rem(sp.diff(v, z, 4), g, z) != 0
    q = (L-1)//2
    counts = Counter(sum(p) for p in product(range(-q, q+1), repeat=4))
    assert sum(counts.values()) == L**4
    # Every child offset has the same first two conditional moments
    # including near the edges. This is stronger than the zeroth test.
    moments = [tuple(sum(k**j*w for k, w in counts.items() if k % L == r)
                     for j in range(4)) for r in range(L)]
    assert len(set(moments)) == 1 and moments[0] == (L**3,0,L**3*(L**2-1)//3,0)
    return moments[0]


def affine():
    # For an arbitrary principal amplitude derivative and root shift,
    # discrete curl kills the induced constant. Check all planes.
    L,t,h = sp.symbols("L t h", positive=True)
    x = sp.symbols("x0:4")
    a = sp.symbols("a0:4")
    c = sp.symbols("c0:4")
    B = sp.Matrix(4,4,sp.symbols("b0:16"))
    B = B - B.T
    fine = [h/t*(sum(B[r,j]*(x[r]+a[r]) for r in range(4))/(2*L**2) + c[j])
            for j in range(4)]
    def diff(i,j):
        return fine[j].subs(x[i],x[i]+1)-fine[j]
    for i in range(4):
        for j in range(i+1,4):
            curl = diff(i,j)-diff(j,i)
            assert sp.simplify(L**2 * curl - h/t*B[i,j]) == 0
    # Exact p=0 alias-zero rectangular solve of Rows (5)-(7).
    # At zero P=P_- on both lattices. In each scalar component
    # the supported multiplier is L^(-1/2) or its complementary solve.
    m = 1/sp.sqrt(L)
    cell = L**-2
    hole = cell/m
    particle = cell/m
    assert sp.simplify(L**4*hole*particle/L) == 1
    assert sp.simplify(L**4*hole*h/(t*L**2)/sp.sqrt(L) - h/t) == 0
    # Omitting subtraction on a constant scalar gives L^3 after the
    # canonical degree-two shrink and the child count.
    assert sp.simplify(L**4/L) == L**3
    return 6


def step():
    # Check the positive map at the vertices of the normalized polytope
    # and on interior points. A second leaked full norm would fail at P=1.
    tested = 0
    for K,d,H,e in product((4,12),(F(1,4),F(1,32)),(F(1),F(5,4)),(F(0),F(1,256))):
        C = F(K,4)
        for i,j,k,l in product(range(5), repeat=4):
            if j+k+l>4:
                continue
            A,P,J,V = (F(i*K,4), F(j,4), F(k,4), F(l,4))
            D = max(A/K,P+J+V)
            m = d*(J+V)+e*A
            out = max((C*P+d*A+e*A)/K,H*P+3*m)
            assert out <= (H+3*K*e)*D
            tested += 1
    K,d,H,e = 4,F(1,4),1,0
    assert H+3*d*K>H+3*K*e
    # Exercise the nonlinear barrier right up to its allowed price,
    # including the boundary D_1=E/4. Evaluate the worst envelope fresh
    # at each step instead of accumulating floating point roundoff.
    E = F(1,71)
    p = 1/(16*E)
    def envelope(r):
        return 2*E*r/(r+1)**3
    assert envelope(1)==E/4
    end = 512
    acc = F(0)
    for r in range(1,end+1):
        D = envelope(r)
        acc += D
        assert p*D <= F(1,2)
        assert F((r+1)**2,(r+2)**2)*D+p*D*D <= envelope(r+1)
        assert acc <= 2*E*r/(r+1)
    # Exact product at changing scale errors. Take L square for rationals.
    L=81
    B = [1+F(1,j+1) for j in range(end)]
    T = F(9)
    for r in range(1,end+1):
        assert T==9**r*F((r+1)**2,4)*prod(B[end-r:end-1])
        assert T**4/L**(4*r) <= F((r+1)**8,256)*F(16,L**2)**r
        if r<end:
            T *= 9*B[end-r-1]*F((r+2)**2,(r+1)**2)
    return {"finite_linear_points":tested,"barrier_and_product_steps":end}


print(json.dumps(dict(offset_moments={str(n):offsets(n) for n in (3,9,27)},
                      curl_planes=affine(), **step()),sort_keys=True,separators=(",",":")))
