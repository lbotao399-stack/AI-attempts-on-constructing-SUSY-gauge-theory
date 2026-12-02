"""Exact clipped determinants, skew Wick weights and conjugate-pair factors."""
from fractions import Fraction
from itertools import combinations, product
from math import prod

import sympy as sp


def paired_factors():
    x, y = sp.symbols("x y", real=True)
    for k in (1, 2, 3, 4, 5, 6):
        factors = [x**2 - 2*y*sp.cos(sp.pi*(2*j+1)/k)*x + y**2 for j in range(k//2)]
        if k % 2:
            factors.append(x+y)
        assert sp.expand(prod(factors) - x**k-y**k).simplify() == 0
    c = sp.symbols("c")
    assert sp.expand(2*(x*x-2*c*y*x+y*y) - (1-c)*(x+y)**2 - (1+c)*(x-y)**2) == 0


def skew_pairs():
    b, t = Fraction(1,2), Fraction(1,8)
    spectra = ((0, -1, 2), (t, -b, 3), (-b, -2*b, 3*b), (b/2, 1, 2))
    tested = 0
    for k, amplitudes in product((1, 2, 5, 9), spectra):
        amplitudes = tuple(map(Fraction, amplitudes))
        sigma = tuple(map(abs, amplitudes))
        p = prod(amplitudes)
        hard_t = prod(max(s, t) for s in sigma)
        hard_b = prod(max(s, b) for s in sigma)
        smooth_power = prod(s**(2*k)+t**(2*k) for s in sigma)
        assert hard_t**(2*k) <= smooth_power <= hard_b**(2*k)*(1+(t/b)**(2*k))**len(sigma)
        bad = p <= 0 or min(sigma) < b/2
        if bad:
            assert hard_b-p >= hard_b/2
        else:
            assert smooth_power <= p**(2*k)*(1+Fraction(1,2)**(2*k))**len(sigma)
        for l in range(len(sigma)+1):
            for marked in combinations(range(len(sigma)), l):
                cofactor = prod(v for j,v in enumerate(amplitudes) if j not in marked)
                regularized = prod(amplitudes[j]**(2*k-1)/(amplitudes[j]**(2*k)+t**(2*k))
                                   for j in marked)
                assert t**l*abs(cofactor) <= hard_t
                assert t**l*abs(regularized) <= 1
                if not bad:
                    assert t**l*abs(cofactor/p - regularized) <= 1/(Fraction(2)**(2*k-1)-1)
                tested += 1
    return tested


def charge_conversion():
    # A nonnormal real skew-congruence fixture for the original charge end.
    charge = sp.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
    skew = sp.Matrix([[0,2,1,3],[-2,0,0,2],[-1,0,0,-1],[-3,-2,1,0]])
    for target in (skew, sp.diag(1,1,0,0)*skew*sp.diag(1,1,0,0)):
        d = charge.inv()*target
        for k in (1, 2, 3):
            gram = d*d.T
            reg = d.T*gram**(k-1)*(gram**k + sp.eye(4)*sp.Rational(1,4)**(2*k)).inv()
            native = reg*charge.inv()
            assert native + native.T == sp.zeros(4)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    paired_factors()
    count = skew_pairs()
    charge_conversion()
    print(f'{count} marked pair tests, six root factorizations and six charge conversions passed.')
