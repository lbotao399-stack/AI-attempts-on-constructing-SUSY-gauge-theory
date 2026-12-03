"""Finite exact checks supporting the scalar-variance estimates."""

from fractions import Fraction
from math import comb

import sympy as sp


# Four-dimensional density, two-site-style character, and a nonnormal inverse.
D = sp.Matrix([[3, 1, 0, -1], [-1, 4, 1, 0], [0, -2, 5, 1], [1, 0, -1, 3]])
U = sp.diag(1, -1, 1, -1)
R = D.inv()
Rq = U * R * U.T
assert R * R.T != R.T * R
assert sp.trace(R**2 - R * Rq) == sp.trace((R - Rq)**2) / 2
assert abs(sp.trace((R - Rq)**2)) <= sp.trace((R - Rq).T * (R - Rq))
assert R - Rq == R * (U * D * U.T - D) * Rq
print("PASS nonnormal Wilson-resolvent trace comparison and mixed resolvent identity")

# This is the positive single-link derivative from the native spin trace.
B, ss = sp.symbols("B ss", positive=True)
A = B**2 + ss - 1
det = A**2 + 4 * ss
integrand = A / (2 * sp.sqrt(det))
assert sp.simplify(sp.diff(integrand, B) - 4 * B * ss / det**sp.Rational(3, 2)) == 0
h = sp.symbols("h", real=True)
assert sp.expand(3 * (32*h + 32*h**2) / 2 - 48*h*(1+h)) == 0
print("PASS Pauli single-edge coefficient 48h(1+h) and h' integrand")

# SU(2) Haar class coordinate t=Re tr(g)/2. The Pauli directional Casimir
# gives delta f=(1-t^2)f''-3tf'. Compute normalized Haar moments exactly.
t = sp.symbols("t")
def haar(poly):
    total = Fraction(0)
    for (degree,), coefficient in sp.Poly(sp.expand(poly), t).terms():
        if degree % 2 == 0:
            k = degree // 2
            moment = Fraction(comb(2*k, k), (k+1) * 4**k)
            total += Fraction(int(coefficient.p), int(coefficient.q)) * moment
    return total

def lap(poly):
    return (1-t**2) * sp.diff(poly,t,2) - 3*t*sp.diff(poly,t)

weight = 2 + t + t**2 / 2
for f in (sp.Integer(1), t, t**2, t**3 + t):
    assert haar(f*lap(weight)) == haar(lap(f)*weight)
assert haar(lap(weight)) == 0
assert haar(t*lap(weight)) != 0
print("PASS four exact compact SU(2) score integration-by-parts readings")

# An oriented four-dimensional plaquette boundary is an incidence row of d.
# Form just the row of d* d at the origin edge in direction zero.
from collections import Counter
from itertools import combinations, product
shape = (5,)*4
origin = (0,)*4
edge = (origin, 0)
def shift(z, j):
    return z[:j] + ((z[j]+1)%shape[j],) + z[j+1:]
row = Counter()
for z in product(*(range(n) for n in shape)):
    for mu, nu in combinations(range(4),2):
        boundary = {(z,mu):1, (shift(z,mu),nu):1,
                    (shift(z,nu),mu):-1, (z,nu):-1}
        incidence = boundary.get(edge,0)
        if incidence:
            for f, sign in boundary.items():
                row[f] += incidence*sign
assert row[edge] == 6
assert tuple(sum(v*v for (_,j), v in row.items() if j == axis)
             for axis in range(4)) == (42,4,4,4)
assert 4 * 6 * sum(v*v for v in row.values()) == 1296
print("PASS flat Wilson incidence, diagonal 252, off-diagonal 24, summed 1296")
