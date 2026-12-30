"""Exact checks for the radial law, source sign, and product indexing."""
import json
from math import comb, factorial
from fractions import Fraction as F
from itertools import combinations

import sympy as sp

# Haar moments on S^3, from beta(1/2,3/2) for x^2.
def m(k):
    if k % 2:
        return F(0)
    r = k // 2
    return F(comb(k, r), (r + 1)*4**r)


def coeff(k, shift=0):
    return m(k+shift)/factorial(k) if k >= 0 else F(0)


def radial():
    assert m(2) == F(1, 4)
    for k in range(121):
        # IBP in the original, unnormalized series.
        assert coeff(k-1)-coeff(k-1, 2) == 3*coeff(k, 1)
        assert 4*coeff(k, 2)-coeff(k) >= 0
        if k % 2 == 0:
            assert (k+4)*m(k+2) == (k+1)*m(k)
    # The sign of the mean and the trace identity for an arbitrary center.
    x, b, c, d = sp.symbols('x b c d', real=True)
    y = sp.Matrix([b, c, d])
    eye = sp.eye(3)
    cross = sp.Matrix([[0, -d, c], [d, 0, -b], [-c, b, 0]])
    R = (x**2-y.dot(y))*eye+2*y*y.T+2*x*cross
    assert sp.expand(sp.trace(R)-(3*x**2-y.dot(y))) == 0
    assert sp.expand(R.T*R-(x**2+y.dot(y))**2*eye) == sp.zeros(3)
    for k in range(21):
        def tilted(e):
            s = F(0)
            for powers, a in sp.Poly(e, x, b, c, d).terms():
                i, *v = powers
                if all(j % 2 == 0 for j in v):
                    assert sum(v) in (0, 2)
                    s += int(a)*(m(i+k) if sum(v) == 0 else (m(i+k)-m(i+k+2))/3)
            return s
        avg = R.applyfunc(tilted)
        assert avg == (4*m(k+2)-m(k))*eye/3
    return [str(m(i)) for i in range(0, 11, 2)]


def products():
    p = F(23, 48)**4
    delta = p*p/4
    for J in range(43):
        for s in range(J+1):
            ks = list(range(s+2+(J-s)%2, J+1, 2))
            assert ks == list(range(J, s+1, -2))[::-1]
            assert len(ks) == (J-s)//2
            # Synthetic affine upper-band input. Compare with exact
            # lower-end shifted Riemann sums for the reciprocal.
            a = F(5, 7)
            x = lambda j: F(11)+F(3, 5)*j
            r = lambda j: delta/(4+2*a*x(j))
            assert sum(r(k) for k in ks) >= sum(
                (r(k)+r(k+1))/2 for k in ks)
            assert all(0 < 1-r(k) < 1 for k in ks)
    return str(delta)


# Local check by multiplying even two-letter blocks with positive exponent.
# Ordered source convention. Each tuple denotes the source labels present.
def mul(a, b):
    ans = {}
    for I, x in a.items():
        for J, y in b.items():
            if set(I).intersection(J):
                continue
            k = tuple(sorted(I+J))
            sig = (-1)**sum(i > j for i in I for j in J)
            ans[k] = sp.expand(ans.get(k, 0)+sig*x*y)
    return ans


def cofactor():
    mvar = sp.Symbol("m")
    # Positive paired vacuum factor from one physical mixed block.
    c, s = F(3, 5), F(4, 5)
    pf = c**2+s**2*mvar**2
    readings = []
    for chir in ((1,), (-1,), (1, 1, -1), (-1, -1, 1), (1,)*5):
        result = {(): pf}
        for i, sign in enumerate(chir):
            # Local Pf(C) = -sign. The ordered source coefficient is
            # -1/Pf(C), hence sign. Field coefficient is the opposite.
            result = mul(result, {(): mvar, (2*i, 2*i+1): sign})
        c1 = result[()].coeff(mvar, 1)
        trace = 0
        for i, sign in enumerate(chir):
            trace += sign*result[(2*i, 2*i+1)].subs(mvar, 0)
        assert trace == c1 == (c*c if len(chir) == 1 else 0)
        assert result[tuple(range(2*len(chir)))].subs(mvar, 0) != 0
        readings.append(str(c1))
    r, s, t, u = sp.symbols("r s t u", real=True)
    a, b = r+sp.I*s, t+sp.I*u
    pair = sp.Matrix([[a, b], [-sp.conjugate(b), sp.conjugate(a)]])
    assert sp.expand(pair.det()) == r*r+s*s+t*t+u*u
    return readings


print(json.dumps({"haar": radial(), "orders": 121, "delta": products(),
                  "signed_c1": cofactor()}, sort_keys=True, separators=(",", ":")))
