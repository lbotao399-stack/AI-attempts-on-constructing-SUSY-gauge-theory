"""Exact local crossing, distributional root terms, and two-law swap checks."""

from fractions import Fraction as F
from itertools import product
from math import isqrt

import sympy as sp


def check_linear_crossing():
    x, m, h = sp.symbols("x m h", real=True)
    normalizer = sp.integrate(m - x, (x, -1, m)) + sp.integrate(x - m, (x, m, 1))
    assert normalizer == 1 + m**2
    assert sp.diff(normalizer, m, 2) == 2
    assert sp.integrate(x, (x, 0, h)) == h**2 / 2

    # For 0<h<1 the middle interval gives the area of a semicircle.
    # On the two outer intervals translate x by h/2 and integrate a hyperbola.
    z, b = sp.symbols("z b", positive=True)
    primitive = (z * sp.sqrt(z**2-b**2) - b**2 * sp.log(z+sp.sqrt(z**2-b**2))) / 2
    assert sp.simplify(sp.diff(primitive, z) - sp.sqrt(z**2-b**2)) == 0
    b = h/2
    upper = [1-b, 1+b]
    regular = sp.pi*h**2/8
    for endpoint in upper:
        radical = sp.sqrt(sp.expand(endpoint**2 - b**2))
        regular += (endpoint * radical - b**2 * sp.log(endpoint + radical)) / 2
    # Each lower endpoint of the primitive contributes b² log(h/2)/2.
    affinity_regular = (regular - b**2 * sp.log(2)) / sp.sqrt(1+h**2)
    assert affinity_regular.subs(h, 0) == 1
    assert sp.diff(affinity_regular, h).subs(h, 0) == 0
    log_coefficient = b**2 / (h**2 * sp.sqrt(1+h**2))
    assert sp.simplify(log_coefficient).subs(h, 0) == sp.Rational(1, 4)


def check_distribution():
    m = sp.Symbol("m", real=True)
    fixtures = [((m+2)*(m+1)**2*m**3*(m-1)*(m**2+1), [-2, -1, 0, 1]),
                ((m+1)*(m-1)**2*(m-2)**3, [-1, 1, 2]),
                (m**2+1, [])]
    for p, roots in fixtures:
        for test_factor in (1, m, 1-m**2):
            test = (m**2-9)**2 * test_factor
            left = sp.Poly(sp.expand(p * sp.diff(test, m, 2)), m).integrate()
            smooth = sp.Poly(sp.expand(test * sp.diff(p, m, 2)), m).integrate()
            breaks = [-3, *roots, 3]
            difference = 0
            for lo, hi in zip(breaks, breaks[1:]):
                sign = sp.sign(p.subs(m, sp.Rational(lo+hi, 2)))
                difference += sign * (left.eval(hi)-left.eval(lo)-smooth.eval(hi)+smooth.eval(lo))
            jumps = sum(2 * test.subs(m, root) * abs(sp.diff(p, m).subs(m, root))
                        for root in roots)
            assert difference == jumps


def check_swap():
    weights = (1, 2, 3, 1)
    p, q = (1, -4, 9, 0), (0, 9, -1, 4)
    zp = sum(w*abs(v) for w, v in zip(weights, p))
    zq = sum(w*abs(v) for w, v in zip(weights, q))
    affinity_squared = F(sum(w*isqrt(abs(s*t)) for w, s, t in zip(weights, p, q))**2, zp*zq)
    mean = second = F(0)
    for i, j in product(range(len(weights)), repeat=2):
        a, b = abs(p[i]*q[j]), abs(q[i]*p[j])
        assert isqrt(a)**2 == a and isqrt(b)**2 == b
        statistic = F((isqrt(a)-isqrt(b))**2, a+b) if a+b else F(0)
        probability = F(weights[i]*weights[j]*a, zp*zq)
        mean += probability * statistic
        second += probability * statistic**2
    assert 0 < mean == 1-affinity_squared < 1
    assert 0 < second-mean**2 <= affinity_squared*(1-affinity_squared)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_linear_crossing()
    check_distribution()
    check_swap()
    print("Linear crossing coefficients 1/4 and 1/2, nine root-distribution tests,"
          " and all sixteen unequal-weight swap pairs passed.")
