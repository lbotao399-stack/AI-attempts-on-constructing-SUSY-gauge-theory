"""Exact spinor trace, clover polynomial and separated angular coefficient."""

from itertools import combinations
from math import factorial
from pathlib import Path
from runpy import run_path

import sympy as sp

q = sp.Matrix(sp.symbols("q1:5"))
u = sp.eye(4)[:, 0]
angle = sp.sqrt(2)/2
rotation = sp.Matrix([[angle, -angle, 0, 0], [angle, angle, 0, 0],
                      [0, 0, 1, 0], [0, 0, 0, 1]])
planes = list(combinations(range(4), 2))


def clifford():
    X = sp.Matrix([[0, 1], [1, 0]])
    Y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    Z = sp.diag(1, -1)
    tensor = sp.kronecker_product
    return [tensor(X, sp.eye(2)), tensor(Y, sp.eye(2)), tensor(Z, X), tensor(Z, Y)]


def reflection_pairing(direction):
    gamma = clifford()
    C = gamma[0]*gamma[2]
    for g in gamma:
        assert C*g*C.inv() == -g.T
    bulk = sum((direction[i]*gamma[i] for i in range(4)), sp.zeros(4))
    generators = [gamma[i]*gamma[j] for i, j in planes]
    H = sp.eye(4) - 2*direction*direction.T
    traces = sp.zeros(6)
    for a, (i, j) in enumerate(planes):
        for b, (k, l) in enumerate(planes):
            dual = C.inv()*generators[b].T*C
            assert dual == -generators[b]
            traces[a, b] = sp.expand(sp.trace(bulk*generators[a]*bulk*dual)/4)
            assert sp.expand(traces[a, b] - H[i, k]*H[j, l] + H[i, l]*H[j, k]) == 0
    return traces


def projected_numerators(p, direction):
    """Check compact gauge formula against six planes and explicit gamma traces."""
    traces = reflection_pairing(direction)
    leading = sp.zeros(6, 4)
    second = sp.zeros(6, 4)
    for a, (i, j) in enumerate(planes):
        leading[a, j], leading[a, i] = p[i], -p[j]
        second[a, j] = -p[i]**3/6 - p[i]*p[j]**2/8
        second[a, i] = p[j]**3/6 + p[j]*p[i]**2/8
    n0 = sp.trace(traces*leading*leading.T).expand()
    n2 = sp.trace(traces*(second*leading.T + leading*second.T)).expand()
    H = sp.eye(4) - 2*direction*direction.T
    diag = sp.diag(*[v**2 for v in p])
    cubes = p.applyfunc(lambda v: v**3)
    hmomentum = H*p
    compact = (-sp.Rational(2, 3)*cubes.dot(hmomentum)
               - p.dot(hmomentum)*sp.trace(diag*H)/4 + cubes.dot(p)/3
               + hmomentum.dot(diag*hmomentum)/4)
    assert (n0 - 2*p.dot(hmomentum) + p.dot(p)).expand() == 0
    assert (n2 - compact).expand() == 0
    return n2, (n0*cubes.dot(p)/12).expand()


def axis_derivative(kind, indices):
    """At (1,0,0,0), differentiate log|z| or |z|^{-2} via radial Taylor series."""
    x_order, *transverse = indices
    if any(k % 2 for k in transverse):
        return 0
    n = sum(transverse)//2
    if kind == "log" and n == 0:
        assert x_order > 0
        return (-1)**(x_order-1)*factorial(x_order-1)
    if kind == "log":
        coefficient = sp.Rational((-1)**(n+1), 2*n)
        power = -2*n
    else:
        coefficient, power = (-1)**n, -2*(n+1)
    value = coefficient * factorial(n)
    for k in transverse:
        value *= sp.Rational(factorial(k), factorial(k//2))
    for j in range(x_order):
        value *= power - j
    return value


def polynomial_derivative(expr, kind):
    return sum(c*axis_derivative(kind, k) for k, c in sp.Poly(expr, *q).terms())


def check():
    assert rotation.T*rotation == sp.eye(4) and rotation.det() == 1
    local4, local6 = projected_numerators(q, u)
    rotated4, rotated6 = projected_numerators(rotation*q, rotation*u)
    quarter_turn = rotation*rotation
    quarter4, quarter6 = projected_numerators(quarter_turn*q, quarter_turn*u)
    assert (quarter4 - local4).expand() == 0 and (quarter6 - local6).expand() == 0
    inv4 = polynomial_derivative(rotated4 - local4, "inverse")
    log6 = polynomial_derivative(rotated6 - local6, "log")
    gauge = inv4/4 + log6/8  # (-i)^4 G and (-i)^6 H, H=-log/(8*pi^2)
    assert (inv4, log6, gauge) == (-24, -192, -30)

    # Continuum g^{-2} magnetic plane covariance +1/pi^2,
    # electric -1/pi^2, projected with the ordered spin trace.
    hessian = (8*u*u.T - 2*sp.eye(4))/4
    coordinate_covariances = [-hessian[i, i] - hessian[j, j] for i, j in planes]
    assert sum(reflection_pairing(u)[l, l]*coordinate_covariances[l]
               for l in range(6)) == 6
    two_d = run_path(str(Path(__file__).with_name('verify_free_angular.py')))['axis_derivative']
    log_jet = -sp.Rational(1, 2)*(two_d("log", 5, 0) + two_d("log", 1, 4) - 6*two_d("log", 3, 2))
    inv_jet = sp.Rational(1, 2)*(-two_d("inverse", 3, 0) + 3*two_d("inverse", 1, 2))
    fermion = sp.Rational(1, 24)*log_jet - sp.Rational(1, 24)*inv_jet
    assert fermion == -5
    normalized = gauge/2 + 6*fermion
    assert normalized == -45 and 3*normalized == -135
    print("six-plane charge-conjugate traces: exact; 90-degree control cancels")
    print(f"quartic/inverse jet {inv4}, sextic/log jet {log6}; gauge contribution = {gauge}/pi^2")
    print("mixed projected difference at unit separation: -45/pi^4 normalized, -135/pi^4 unaveraged")


if __name__ == "__main__":
    check()
