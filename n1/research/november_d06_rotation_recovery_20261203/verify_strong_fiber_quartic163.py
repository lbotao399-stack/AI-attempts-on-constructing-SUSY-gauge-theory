"""Exact wick/geometric polynomial check for the strong-fiber quartic discriminator."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial


def normal(k):
    return 0 if k % 2 else factorial(k)//(2**(k//2)*factorial(k//2))


def shifted_monomial(e):
    # Compute the Gaussian expectation of (Z_1+w)^e1 Z_2^e2 ... exactly.
    return [comb(e[0], k)*normal(e[0]-k)
            * prod_normal(e[1:]) for k in range(e[0]+1)]


def prod_normal(exponents):
    res = 1
    for k in exponents:
        res *= normal(k)
    return res


def shifted_radius(d, power):
    coeff = [0]*(2*power+1)
    for terms in product(range(d), repeat=power):
        e = tuple(2*terms.count(i) for i in range(d))
        for k, val in enumerate(shifted_monomial(e)):
            coeff[k] += val
    return coeff


for dim in range(1, 10):
    assert shifted_radius(dim, 1) == [dim, 0, 1]
    assert shifted_radius(dim, 2) == [dim*(dim+2), 0, 2*(dim+2), 0, 1]

# Take w=i*t in even terms, then subtract the normalization constants.
sq = shifted_radius(3, 1)
quart = shifted_radius(3, 2)
coeff = [(F(quart[2*k], 24) - (F(sq[2*k], 3) if k < 2 else 0)) *
         ((-1)**k) for k in range(3)]
coeff[0] = 0
assert coeff == [0, F(-1,12), F(1,24)]


def logmod(t, g, g2, h):
    return -(h+g2-g*g)*t*t/2+sum(c*t**(2*k) for k,c in enumerate(coeff))


def dlogmod(t, g, dg, dg2, dh):
    return -(dh+dg2-2*g*dg)*t*t/2


checks = 0
for g, g2, h, t in product((F(-2,3), F(0), F(3,5)), repeat=4):
    assert logmod(2*t, g, g2, h)-4*logmod(t, g, g2, h) == t**4/2
    for dg, dg2, dh in product((F(-5,7), F(1,3)), repeat=3):
        assert dlogmod(2*t, g, dg, dg2, dh)==4*dlogmod(t, g, dg, dg2, dh)
        checks += 1
print(f"Exact check passed: 18 Gaussian radius moments, 3 geometric coefficients, "
      f"81 quartic and {checks} differentiated quadratic cancellations.")
