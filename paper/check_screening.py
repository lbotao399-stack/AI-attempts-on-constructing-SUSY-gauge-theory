#!/usr/bin/env python3
"""Finite exact tests for screening.md, mesh.md and gauge-endpoint.md. Requires SymPy."""
from itertools import product
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_reflection import G, gamma, pauli

I = sp.I
kron = sp.kronecker_product


def principal():
    plus = (sp.eye(4)+G)/2
    direction = [I*plus*g for g in gamma]
    p = sp.symbols("p:4", real=True)
    w = sp.Symbol("q", real=True)
    a = sum((x*d/2 for x, d in zip(p, direction)), sp.zeros(4))
    X = I*pauli[2]
    ad = sp.Matrix(3, 3, lambda i, j: (pauli[i]*(X*pauli[j]-pauli[j]*X)).trace()/2)
    T = -I*ad
    assert T == T.H and (T*T).trace() == 8
    assert (a*a.H).expand() == plus*sum(x**2 for x in p)/4
    for j, d in enumerate(direction):
        v = (direction[1]*a.H+(a+w*d)*direction[1].H).expand()
        assert v == p[1]*plus+w*d*direction[1].H
        assert sp.expand((v*v.H).trace()-2*(p[1]**2+w*w+2*w*p[1]*int(j == 1))) == 0

    x, y, t = sp.symbols("x y t", real=True)

    def term(u, z, a):
        return 32*(y*y+a*a+2*z*a)/(1+4*a*a+4*u*a)

    def d(u):
        return (1+4*t*t)**2-16*u*u*t*t

    diff = sum(term(x, 0, a)-term(y, y, a) for a in (t, -t))/(64*t*t)
    regular = 16*(y*y+t*t)*(1+4*t*t)*(x*x-y*y)/(d(x)*d(y))+8*y*y/d(y)
    assert sp.cancel(diff-regular) == 0
    assert sp.expand(regular.subs(t, 0)) == 16*x*x*y*y-16*y**4+8*y*y
    print("spin and color traces, both transfers and zero-frequency cancellation")


def block(axis, signs):
    """One pair p,p+pi e_axis of four-axis antiperiodic modes at N=2."""
    eye = sp.eye(8)
    exchange = pauli[0]  # multiplication by (-1)^x_axis
    grade = kron(sp.eye(2), G)
    plus = (eye+grade)/2
    # At t=0 the covariant translations are i times the signs.
    # Vary the link in direction 1 by exp(i t (-1)^x_axis).
    h = -grade
    for j in range(4):
        shift = I*signs[j]*(pauli[2] if j == axis else sp.eye(2))

        def linear(u):
            return grade*(-kron(u+u.H, sp.eye(4))+kron(u-u.H, gamma[j]))/2

        h += grade+linear(shift)
        if j == 1:
            dh, ddh = linear(I*exchange*shift), linear(-shift)
    assert h == h.H and dh == dh.H and ddh == ddh.H
    assert (h*h).expand() == 13*eye
    # Differentiate sign(h) = h (h^2)^(-1/2) without commuting h and dh.
    m1 = h*dh+dh*h
    m2 = h*ddh+ddh*h+2*dh*dh
    root = sp.sqrt(13)
    s = h/root
    s1 = (dh-h*m1/26)/root
    s2 = (ddh-dh*m1/13+h*(-m2/26+3*m1*m1/(4*13**2)))/root
    assert (s*s1+s1*s).expand() == sp.zeros(8)
    assert (s*s2+s2*s+2*s1*s1).expand() == sp.zeros(8)
    inv = (root-3)*root/2  # 2/(1+3/sqrt(13))
    g = inv*plus+(eye-plus)
    gram = plus*(eye+s)*plus/2+eye-plus
    assert (g*gram).expand() == eye
    r1, r2 = plus*s1*plus/2, plus*s2*plus/2
    bubble = sp.expand((g*r1*g*r1).trace()/2)
    contact = sp.expand(-(g*r2).trace()/2)
    # A separate trace calculation uses the full massless Dirac matrix.
    D = (eye+grade*s)/2
    assert (D.H*D*inv).expand() == eye
    d1, d2 = D.H*inv*grade*s1/2, D.H*inv*grade*s2/2
    direct = sp.expand((d1*d1-d2).trace()/2)
    assert sp.expand(direct-bubble-contact) == 0
    return bubble, contact


def small_torus():
    for axis in [0, 1]:
        traces = [block(axis, s) for s in product([-1, 1], repeat=4) if s[axis] == 1]
        assert len(traces) == 8 and len(set(traces)) == 1
        b, c = traces[0]
        print(f"axis {axis}: bubble {b}, contact {c}, total {b+c}")
        if axis == 1:
            assert b+c == 0
        else:
            # 8 pairs, sum of squared adjoint charges 8, amplitude squared
            # summed over real phases 4. Divide by 4^4 (pi/2)^2.
            assert sp.expand(4*(b+c)) == (204-60*sp.sqrt(13))/169
            print("pi^2 J_2 =", sp.expand(4*(b+c)))


def longitudinal():
    # N=3, one spin and one charged color, fixing all momenta except p1
    # at pi/3.  H is scalar on spin.  Translation by 2q cycles the three
    # momenta. The gauge phase has modulus one after division by 1-exp(iq).
    h = sp.diag(sp.Rational(3, 4), (1+5/sp.sqrt(34))/2, sp.Rational(3, 4))
    g = h.inv()
    phase = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])

    def vary(a, x):
        return I*(a*x-x*a)

    a, b = vary(phase, h), vary(phase.H, h)
    bubble = sp.simplify((g*a*g*b).trace())
    contact = sp.simplify(-(g*vary(phase, b)).trace())
    assert sp.simplify(bubble-2*(h[0, 0]-h[1, 1])**2/(h[0, 0]*h[1, 1])) == 0
    assert bubble.is_positive and sp.simplify(bubble+contact) == 0
    print("N=3 longitudinal response: nonzero traces cancel")


def gauge_endpoint():
    # The derivative at exponent zero gives the logarithmic angular moment.
    a, t = sp.symbols("a t", real=True)
    angular = sp.Poly((1-t**2)/3-4*(1-t**2)**2/15-1, t)
    full = sp.Poly(-sp.Rational(14, 15)+t**2/5-4*t**4/15, t)
    assert angular == full
    ratio = (a+1)/(a+4)
    # Independently differentiate the beta integral after the change t^2 = u.
    beta_moment = sp.gamma((a+1)/2)/(sp.sqrt(sp.pi)*sp.gamma((a+4)/2))
    moment, derivative = sp.Integer(1), -sp.log(2)-sp.Rational(1, 2)
    mean, finite = 0, 0
    for n in (0, 2, 4):
        # At power n the two terms test E[t^n] and E[t^n log(t)].
        assert moment == sp.Rational(sp.catalan(n//2), 2**n)
        assert sp.simplify(beta_moment.subs(a, n)-moment) == 0
        assert sp.simplify(sp.diff(beta_moment, a).subs(a, n)-derivative) == 0
        mean += angular.nth(n)*moment
        finite += angular.nth(n)*derivative
        r = ratio.subs(a, n)
        derivative = r*derivative + sp.diff(ratio, a).subs(a, n)*moment
        moment *= r
    assert mean == -sp.Rational(11, 12)
    assert sp.expand(finite+mean*sp.log(2)) == sp.Rational(67, 144)
    # The missing strip has first moment d, and second spatial moment d^3/9.
    assert -4*angular.nth(0) == sp.Rational(56, 15)
    assert 4*sp.Rational(6, 5)/9 == sp.Rational(8, 15)
    print("slab integral: angular mean -11/12, constant 67/144 + 11 log(2)/12")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    principal()
    small_torus()
    longitudinal()
    gauge_endpoint()
