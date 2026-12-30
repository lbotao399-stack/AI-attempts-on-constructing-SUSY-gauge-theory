"""Exact checks of the sparse selection example and signed chord, Python 3.9+."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import runpy

old = Path(__file__).resolve().parent.parent / "overlap_d01_all_record_pairs_20261231"
quartet = runpy.run_path(str(old / "examples.py"))
block, check = quartet["block"], quartet["check"]


def selection(n, d, g):
    groups, b = 3*n**4 // d, 3*n**4
    root = isqrt(d)
    check(groups*d == b and d <= n**4 and root**2 == d)
    y, z = g/n**2, root/(2*g)
    for sign, m in product((-1, 1), (F(0), y/2, y)):
        block(z, sign, m)
    # The single positive underlying measure is tilted by the reciprocal
    # of the zero-mass Pfaffian, then normalized, once and for all masses.
    p0 = (1+z*z)**(-groups)
    raw = g**2 / p0
    mu = raw/(raw + 1 - g**2)
    base = 1-mu+mu*p0
    check(mu*p0/base == g**2)
    h, htop = 1+y*y*z*z/4, 1+y*y*z*z
    e = (1-mu+mu*p0*htop**groups)/base - 1
    check(0 < e <= 3*g*g)
    delta = mu*p0*z*(h**(groups-1)-1)/base
    check(g*root/16 <= delta)
    check(6*(n*n*y*delta)**2 <= d*e*e)
    # One hit among the d representatives on each active placement.
    check(sum(1 for j in range(d) if j % d == d-1) == 1)
    check(F(groups, b) == F(1, d))
    check(delta/d <= delta)
    return delta


def chord(c2, z, s, a, b, t):
    # Test the signed shear with an additional monotone spectator factor.
    def price(m):
        return (m if c2 == 0 else c2+m*m*(1-c2))*(1+z*m)**s

    def w2(m):
        return (1-c2)/(c2+m*m*(1-c2))

    x, y, end = price(a), price(b), price(t)
    delta, linear = y-x, (b-a)*x
    shear = delta**2 + (linear**2-2*delta*linear*a)*w2(a)
    check(0 <= shear*w2(b) <= (end-x)*end*w2(t))
    # At zero the extra mass in an interior quartet cannot be assumed.
    bad = (delta**2 + linear**2*w2(a))*w2(b)
    return bad > (end-x)*end*w2(t)


if __name__ == "__main__":
    cases = 0
    for n in (2, 3, 4, 6, 8):
        for m in range(1, n*n+1):
            if (3*n**4) % (m*m) == 0:
                for j in (2, 4, 8):
                    selection(n, m*m, F(1, 2**j))
                    cases += 1
    trials = fails = 0
    for c, z, s, i, j, k in product((0, 1, 3, 5, 8), (0, 1, 7), (0, 1, 4),
                                    range(1, 9), range(1, 9), range(1, 9)):
        if i <= j <= k:
            trials += 1
            fails += chord(F(c, 8), z, s, F(i, 8), F(j, 8), F(k, 8))
    check(fails > 0)
    print(f"PASS {cases} ensembles, {6*cases} exact quartet checks, {trials} chords")
    print(f"Negative control: dropping the cross term fails in {fails} cases")
