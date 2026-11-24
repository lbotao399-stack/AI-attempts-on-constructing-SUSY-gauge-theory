"""Integer Fourier quadrature for the polynomial part of the iterated mass bound."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import lcm

import numpy as np
import sympy as sp


def filter_coefficients(order, ceiling, variable_factor):
    # The variable is twice the Wilson denominator or once the gauge denominator.
    x = sp.symbols('x')
    z = sp.Poly(1-2*x/(ceiling*variable_factor), x)
    old, cur = sp.Poly(1, x), z
    result = order*old
    for j in range(1, order):
        result += 2*(order-j)*cur
        old, cur = cur, 2*z*cur-old
    f = (result/order**2).as_poly(x)
    polynomial, rem = sp.div((1-f**3)*variable_factor, sp.Poly(x, x))
    assert rem == 0
    coeff = polynomial.all_coeffs()
    scale = lcm(*(int(c.q) for c in coeff))
    return [int(c*scale) for c in coeff], scale


def canonical(x):
    return tuple(sorted(map(abs, x)))


def lattice_polynomial(coeff, link, last_radius):
    degree = len(coeff)-1
    reach = 2 if link else 1
    radius = (reach*degree + last_radius)//2 + 1
    extent = min(degree, radius)
    points = [p for p in combinations_with_replacement(range(extent+1), 4) if sum(p) <= radius]
    index = {p: i for i, p in enumerate(points)}
    zero = (0, 0, 0, 0)
    index0 = index[zero]
    boundary = len(points)
    shifts = []
    for i in range(4):
        for s in (-1, 1):
            d = [0]*4
            d[i] = s
            shifts.append((d, -8 if link else -1))
    if link:
        for i, j in combinations(range(4), 2):
            for si, sj in product((-1, 1), repeat=2):
                d = [0]*4
                d[i], d[j] = si, sj
                shifts.append((d, 1))
    neighbors = [(np.array([index.get(canonical(a+b for a,b in zip(p,d)), boundary)
                            for p in points]), w) for d,w in shifts]
    sizes = np.array([sum(p) for p in points])
    maxcoord = np.array([p[-1] for p in points])
    old = np.zeros(boundary+1, dtype=object)
    old[index0] = coeff[0]
    for t, ct in enumerate(coeff[1:], 1):
        active = np.flatnonzero((sizes <= min(reach*t, last_radius + reach*(degree-t))) & (maxcoord <= t))
        value = (40 if link else 8)*old[active]
        for neighbors_i, weight in neighbors:
            value += weight*old[neighbors_i[active]]
        new = np.zeros(boundary+1, dtype=object)
        new[active] = value
        new[index0] += ct
        old = new
    return {p: int(old[n]) for p,n in index.items() if sum(p) <= last_radius}


def multiply(left, right):
    result = Counter()
    for p, a in left.items():
        for q, b in right.items():
            result[tuple(x+y for x,y in zip(p,q))] += a*b
    return {p:v for p,v in result.items() if v}


def ingredients():
    zero = (0, 0, 0, 0)
    factors = {'1': {zero: 1}, 'w': {zero: 8}}
    for i in range(4):
        e = tuple(int(i==j) for j in range(4))
        em = tuple(-a for a in e)
        factors[f'c{i}'] = {e:1, em:1}
        factors[f's{i}'] = {e:1, em:-1}
        factors['w'].update({e:-1, em:-1})
    return factors


def polynomial_integrals():
    pc, ds = filter_coefficients(16, 64, 2)
    qc, qs = filter_coefficients(8, 16, 1)
    qmax = len(qc)-1
    pd = lattice_polynomial(pc, True, qmax+5)
    qd = lattice_polynomial(qc, False, qmax)
    zero = (0, 0, 0, 0)
    factors = ingredients()
    points = [p for p in product(range(qmax+1), repeat=4) if sum(p)<=qmax]
    weight = [qd.get(canonical(p),0)*(1 << sum(x>0 for x in p)) for p in points]
    cache = {}

    def product_kernel(names):
        kernel = factors['1']
        for name in names:
            kernel = multiply(kernel, factors[name])
        return kernel

    def array(names):
        key = tuple(sorted(names))
        if key not in cache:
            kernel = product_kernel(key)
            cache[key] = [sum(v*pd.get(canonical(x-y for x,y in zip(p,k)),0)
                              for k,v in kernel.items()) for p in points]
        return cache[key]

    def pair(f, h):
        nf = sum(t.startswith('s') for t in f)
        nh = sum(t.startswith('s') for t in h)
        assert (nf+nh)%2 == 0
        for axis in range(4):
            assert (f.count(f's{axis}')+h.count(f's{axis}')) % 2 == 0
        # (-i)^(nf+nh) from replacing each sine by its two real Laurent coefficients,
        # then (-1)^nh from evaluating the second Fourier coefficient at -x.
        sign = (-1)**((nf+nh)//2+nh)
        total = sum(v*a*b for v,a,b in zip(weight,array(f),array(h)))
        return F(sign*total, ds*ds*qs*(1 << (len(f)+len(h))))

    a, c, v, w = 's0', 'c0', 's1', 'w'
    result = F(0)
    for f,h in (((a,a),(c,)), ((a,c),(a,))):
        result += pair(f+(v,), h+(v,))-pair(f,h+(v,v))
    for f,h,sign in (((),(w,),1), ((c,),(c,w),1), ((a,),(a,w),-1)):
        result += sign*(pair(f+(v,v),h)-pair(f+(v,),h+(v,)))
    # sin² = (2-z²-z^-²)/4.
    b = F(2*(pd[zero]-pd[(0,0,0,2)]),ds)
    return b, 12*result, F(pd[zero], ds)


if __name__ == '__main__':
    b, t, j = polynomial_integrals()
    print('Denominator times 10^10, lower and upper', b*10**10//1, -((-b*10**10)//1))
    print('Numerator times 10^10, lower and upper', t*10**10//1, -((-t*10**10)//1))
    print('Scalar propagator integral times 10^10, lower and upper', j*10**10//1, -((-j*10**10)//1))
    assert b*10**10//1 == 1510846010
    assert t*10**10//1 == 135116485
    assert j*10**10//1 == 839762001
