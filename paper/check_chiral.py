#!/usr/bin/env python3
"""Exact exterior products and determinants for chiral-weights.md and flat-modes.md."""
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_finite import exponential, multiply
from check_reflection import C, G, J, gamma

kron = sp.kronecker_product


def check(D, colors, name):
    # Spin major order. The right pair is (3,2), not (2,3).
    I = sp.eye(D.rows)
    charge, grade, reality = [kron(q, sp.eye(colors)) for q in (C, G, J)]
    assert D+D.H == (2*D.H*D).expand() and charge*D == D.T*charge
    assert grade*D == D.H*grade and D*reality == reality*D.conjugate()
    pairs = [(a*colors+j, b*colors+j) for a, b in [(0, 1), (3, 2)] for j in range(colors)]
    top = 2**D.rows-1
    ref = exponential(charge)[top]
    assert ref in (1, -1)
    weight = exponential(charge*D)

    def pair(i):
        a, b = pairs[i]
        return {0: -1, (1 << a) | (1 << b): 1 if a < b else -1}

    def evaluate(poly):
        return sp.expand(multiply(weight, poly).get(top, 0)/sp.Integer(ref))

    def field(left):
        start = 0 if left else colors
        return {0: -2*colors, **{k: 2*v for i in range(start, start+colors)
                                 for k, v in pair(i).items() if k}}

    coeff = {}
    for size in range(2*colors+1):
        for s in combinations(range(2*colors), size):
            P = sp.zeros(D.rows)
            poly = {0: 1}
            for i in s:
                for a in pairs[i]:
                    P[a, a] = 1
                poly = multiply(poly, pair(i))
            r = I-2*P
            assert r*r == I and r*charge == charge*r
            assert exponential(charge*r)[top] == (-1)**size*ref
            value = evaluate(poly)
            assert value.is_Rational and value >= 0
            if value:
                index = (grade*(I-D)).trace().expand()
                assert index == (grade*P).trace() == 2*sum(1 if j < colors else -1 for j in s)
            assert value**2 == (D-P).det(method="domain-ge")
            assert value == (-1)**size*exponential(charge*(D-P)).get(top, 0)/sp.Integer(ref)
            coeff[s] = value
    assert sum(coeff.values()) == 1
    m = sp.Symbol("m")
    series = sum(v*m**len(s) for s, v in coeff.items())
    # Both sides are polynomials of degree at most 2*colors.
    for j in range(-colors, colors+1):
        assert series.subs(m, j) == exponential(charge*(j*I+(1-j)*D)).get(top, 0)/sp.Integer(ref)
    pair_test = multiply(field(True), field(False))
    value = evaluate(pair_test)
    assert value == 4*sum(coeff[j, colors+k] for j, k in product(range(colors), repeat=2))
    ml, mr = sp.symbols("ml mr")
    two_masses = sum(v*prod(ml if i < colors else mr for i in s) for s, v in coeff.items())
    assert value == 4*two_masses.diff(ml, mr).subs({ml: 0, mr: 0})
    for m0 in (0, sp.Rational(1, 3), 1, 2):
        assert 0 <= m0**2*value <= 4*series.subs(m, m0)
    if coeff[()]:
        K = D.inv()-I
        assert K.H == -K and K*grade == -grade*K
        Q = (K.H*K).expand()
        assert value == coeff[()]*Q.trace() and (D.H*D).inv().expand() == I+Q
        plus, minus = (I+grade)/2, (I-grade)/2
        for m0 in (sp.Rational(1, 8), sp.Rational(2, 3)):
            inv = (m0*I+(1-m0)*D).inv()
            R = (I+m0**2*Q).inv()
            assert (plus*inv*minus/(1-m0)).expand() == (plus*K*R*minus).expand()
            assert ((inv.H*inv-I)/(1-m0**2)).expand() == (Q*R).expand()
            A = plus*(K-inv/(1-m0))*minus
            error = 2*(A.H*A).trace().expand()
            assert error == (Q*(I-R)**2).trace().expand()
            assert 0 <= error <= (Q*(I-R)).trace().expand()
        for j, k in product(range(colors), repeat=2):
            B = K.extract([j, colors+j], [2*colors+k, 3*colors+k])
            z, w = B[0, :]
            assert B == sp.Matrix([[z, w], [-w.conjugate(), z.conjugate()]])
            assert coeff[j, colors+k] == coeff[()]*(z*z.conjugate()+w*w.conjugate()).expand()
    print(f"{name}: {len(coeff)} subsets, mass polynomial {sp.factor(series)}, pair {value}")
    return coeff[()], value, evaluate(multiply(pair_test, pair_test))


def flat():
    # At N=1 all links cross a seam. Displace only the fourth angle,
    # with u = tan t. The three other signed transverse translations
    # are one. On the third color all four translations equal -1.
    for u in [0, sp.Rational(1, 2), sp.Rational(2, 3), 1]:
        p = sp.diag(1, 1, 0)
        r = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]])
        T = (1-u*u)*p/(1+u*u)+2*u*r/(1+u*u)-(sp.eye(3)-p)
        assert T*T.T == sp.eye(3)
        W = -sp.eye(12)
        for j, trans in enumerate([2*p-sp.eye(3)]*3+[T]):
            W += sp.eye(12)-kron(sp.eye(4), trans+trans.T)/2+kron(gamma[j], trans-trans.T)/2
        R = kron(sp.eye(4), sp.diag(1, 1, 7))
        assert W.H*W == R*R
        D = (sp.eye(12)+W*R.inv())/2
        vacuum, pair, four = check(D, 3, f"one site, tan t = {u}")
        assert vacuum == u**4/sp.sympify(1+u*u)**2
        if u == 0:
            assert D.rank() == 4 and pair == 0 and four == 64
            assert (D-kron(sp.eye(4), p)).det() == 1
        else:
            assert pair/vacuum == 8/sp.Rational(u)**2
        assert four == 16*(9*u**4+8*u**2+4)/sp.sympify(1+u*u)**2


def mixed():
    # Two colors with a non-diagonal quaternionic propagator, including
    # both nonzero entries of each two by two block.
    z = sp.Matrix([[1+sp.I, 2], [sp.I, 1-2*sp.I]])
    w = sp.Matrix([[3, -sp.I], [1+sp.I, -2]])
    B = z.row_join(w).col_join((-w.conjugate()).row_join(z.conjugate()))
    O = sp.zeros(4)
    K = O.row_join(B).col_join((-B.H).row_join(O))
    check((sp.eye(8)+K).inv(), 2, "mixed colors")
    check(sp.diag(0, 1, 0, 1, 1, 1, 1, 1), 2, "one left zero pair")
    # A matrix example, without asserting a lattice lift or positive measure.
    vac, pair, _ = check(sp.diag(0, 1, 0, 1, 0, 1, 0, 1), 2, "balanced zeros")
    assert vac == 0 and pair == 4


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    flat()
    mixed()
