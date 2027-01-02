#!/usr/bin/env python3
"""Exact paired matrix checks of the finite auxiliary mass condition."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_finite import exponential
from check_fock import amplitude, pair, rotation
from check_reflection import G, gamma


def constants():
    assert Q(1, 10) - Q(1, 128) == Q(59, 640)
    assert 124*59**2 - 640**2 == 22044
    assert Q(1, 98) > Q(1, 10)**2
    assert 1-4*Q(1, 128) == Q(31, 32)
    q, r = sp.symbols("q r", real=True)
    assert sp.cancel(((1+r)*(1-q)/(1+q)-(1-r))/2 - (r-q)/(1+q)) == 0
    assert sp.cancel((1-((1-q)/(1+q))**2)/4-q/(1+q)**2) == 0


def evolution(V, values):
    n = 2*len(values)
    spin = pair(n)
    one = sp.eye(n)
    assert (V.H*V).expand() == one and (V*spin*V.T).expand() == spin
    E = (V*sp.diag(*(v*sp.eye(2) for v in values))*V.H).expand()
    T = ((E-one)*(E+one).inv()).expand()
    grade = sp.diag(sp.eye(n//2), -sp.eye(n//2))
    D = ((one+grade*T)/2).expand()
    sign = (V*sp.diag(*((1 if v > 1 else -1)*sp.eye(2) for v in values))*V.H).expand()
    overlap = ((one+grade*sign)/2).expand()
    assert (spin*grade*D).T == -spin*grade*D
    return E, T, D, overlap, grade


def polynomial(E):
    """Act on the ket by all subsets of ordered creation/removal pairs."""
    count = E.rows//2
    masses = sp.symbols(f"m:{count}", real=True)
    state = exponential(E*pair(2*count))
    assert state[0] == 1
    Z = 0
    for use in product((0, 1), repeat=count):
        word = [i for j, bit in enumerate(use) if bit for i in (2*j, 2*j+1)]
        term = (-1)**sum(use[count//2:])*amplitude(state, word, count)
        assert term.expand() > 0
        Z += term*prod(x for x, bit in zip(masses, use) if bit)
    return Z.expand(), masses


def test_fit(V, values):
    E, T, D, overlap, grade = evolution(V, values)
    q = sp.Rational(1, 256)
    rho = sp.Rational(1, 2**14)
    assert prod(values) == 1
    assert all(rho <= min(v, 1/v) <= q for v in values)
    one = sp.eye(E.rows)
    assert (grade*(one-overlap)).trace() % 4 == 0
    assert ((one-overlap).H*(one-overlap)).trace().expand() >= one.rows*sp.Rational(1, 98)
    s = sp.Symbol("s", real=True)
    Z, variables = polynomial(E)
    together = {x: s for x in variables}
    common = Z.subs(together).expand()
    assert common.subs(s, 1) == prod(1+v for v in values)
    B = one-D
    for m in (-1, -128*q, -rho/2, 0, 1):
        M = D+m*B
        Y = M.inv()
        A = (B*Y).expand()
        vacuum = common.subs(s, m)
        assert vacuum > 0
        assert vacuum**2 == sp.expand((one+E).det()*M.det())
        assert ((A+A.H)/2-Y.H*((one-T*T)/4+m*B.H*B)*Y).expand().is_zero_matrix
        assert (Y-one-(1-m)*A).expand().is_zero_matrix
        for j, x in enumerate(variables):
            val = Z.diff(x).subs(together).subs(s, m)
            assert 2*val == sp.expand(vacuum*(A[2*j, 2*j]+A[2*j+1, 2*j+1]))
            if m == 0:
                assert val >= rho*vacuum
        assert 2*common.diff(s).subs(s, m) == sp.expand(A.trace()*vacuum)
        if m in (-1, -128*q):
            assert common.diff(s).subs(s, m) < 0
        else:
            assert common.diff(s).subs(s, m) > 0
    if E.rows == 4:
        assert not (grade*E-E*grade).expand().is_zero_matrix
        assert G == grade
        for g in gamma:
            R = g*G
            reflected = (R*E.inv()*R.H).expand()
            other, names = polynomial(reflected)
            swap = {names[0]: variables[1], names[1]: variables[0]}
            assert sp.expand(other.subs(swap, simultaneous=True) - Z) == 0
        root = -common.diff(s).subs(s, 0)/common.diff(s, 2)
        assert -128*q < root <= -rho
        assert common.subs(s, root) > 0
        assert common.diff(s).subs(s, root) == 0
    return 5*len(variables)


def wrong_index():
    """A single positive pair versus two reference pairs reverses the sign."""
    q = sp.Rational(1, 256)
    values = (q**-3, q, q, q)
    E, T, D, overlap, grade = evolution(sp.eye(8), values)
    assert (grade*(sp.eye(8)-overlap)).trace() == 2
    Z, xs = polynomial(E)
    assert Z.subs({x: -128*q for x in xs}) < 0


if __name__ == "__main__":
    constants()
    n = test_fit(rotation(), (sp.Integer(256), sp.Rational(1, 256)))
    r = sp.diag(rotation(), rotation().T)*sp.diag(sp.eye(2), rotation(), sp.eye(2))
    n += test_fit(r, (sp.Integer(2)**14, sp.Integer(256), sp.Rational(1, 256), sp.Rational(1, 2**14)))
    wrong_index()
    print(f"PASS {n} independent pair derivatives, 4 reflections, both mass signs and one stationary root")
    print("PASS index-two counterexample to dropping the index hypothesis")
