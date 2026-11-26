"""Independent high-precision checks of the tuned periodic null and finite-box constants."""

from fractions import Fraction
from itertools import product
import mpmath as mp


def inverse_symbol(p, mass):
    scalar = mp.mpf(1)/3
    vector = [mp.mpf(0) for _ in range(4)]
    for alias in product((-1,0,1), repeat=4):
        k = [(u+2*mp.pi*l)/3 for u,l in zip(p,alias)]
        cos = [mp.cos(t) for t in k]
        sin = [mp.sin(t) for t in k]
        weight = mp.fprod(((1+2*c)/3)**2 for c in cos)
        raw = mass + sum(1-c for c in cos)
        denominator = raw**2 + sum(c*c for c in sin)
        scalar += weight*raw/(3*denominator)
        for i in range(4):
            vector[i] -= weight*sin[i]/(3*denominator)
    return scalar, vector


def check_null(mass):
    values = {}
    for i,j in product((-1,0,1),repeat=2):
        values[i,j] = inverse_symbol((0,2*mp.pi*i/3,2*mp.pi*j/3,0),mass)
    r0 = (1+mass)/(3*mass)
    assert abs(values[0,0][0]-r0)<mp.mpf('1e-45')
    avg = sum(a for k,(a,v) in values.items() if k!=(0,0))/8
    w0 = (1+avg)/(avg-r0)
    cosine = (9*mp.sqrt(w0)-1)/8
    weights = {k: w0 if k==(0,0) else (1-w0)/8 for k in values}
    constant = 1+sum(weights[k]*a for k,(a,v) in values.items())
    coeff = [sum(weights[k]*v[i] for k,(a,v) in values.items()) for i in range(4)]
    assert max(abs(x) for x in [constant,*coeff])<mp.mpf('1e-45')
    assert -mp.mpf(1)/8 < cosine < 1
    print('mass',mp.nstr(mass,10),'cos(theta) at singular mode',mp.nstr(cosine,20))


def check_sine(side):
    s = [mp.sin(mp.pi*j/(side+1)) for j in range(1,side+1)]
    fine = [v for v in s for _ in range(9)]
    gradient = sum((b-a)**2 for a,b in zip([0]+fine,fine+[0]))
    lam = 2-2*mp.cos(mp.pi/(side+1))
    assert abs(gradient/sum(x*x for x in fine)-lam/9)<mp.mpf('1e-45')


if __name__ == '__main__':
    mp.mp.dps = 60
    assert Fraction(1,54)-Fraction(1,2592) == Fraction(47,2592)
    for m in (-mp.mpf(1)/2592, -mp.mpf(1)/10000):
        check_null(m)
    for side in (1,2,5,17):
        check_sine(side)
    print('Dirichlet product-sine constants and all four Clifford components passed.')
