"""Independent 80-point product-grid Fourier check of the two Fejer-filter integrals."""

from functools import lru_cache

import numpy as np
from scipy.fft import dct, dst


def reciprocal(x, order, ceiling):
    """The polynomial (1-F_order(x)^3)/x, including its exact value at zero."""
    angle = np.arcsin(np.sqrt(np.clip(x/ceiling, 0, 1)))
    value = np.empty_like(x)
    nz = x != 0
    ratio = np.sin(order*angle[nz])/(order*np.sin(angle[nz]))
    value[nz] = (1-ratio**6)/x[nz]
    value[~nz] = (order**2-1)/ceiling
    return value


def check():
    period = 80
    half = period//2
    coordinate = np.arange(half+1) * (2*np.pi/period)
    axes = np.ix_(*([coordinate]*4))
    cosines, sines = [np.cos(x) for x in axes], [np.sin(x) for x in axes]
    wilson = sum(1-x for x in cosines)
    sin_sq = sum(x*x for x in sines)
    d_poly = reciprocal(wilson**2 + sin_sq, 16, 64)
    q_poly = reciprocal(2*wilson, 8, 16)
    extent = 21  # The gauge reciprocal has Fourier support of total degree <=20.

    def transform(data, odd):
        trans = np.array(data, copy=True)
        for axis in range(4):
            if axis in odd:
                interior = [slice(None)]*4
                interior[axis] = slice(1, -1)
                interior = tuple(interior)
                target = np.zeros_like(trans)
                target[interior] = dst(trans[interior], type=1, axis=axis)
                trans = target
            else:
                trans = dct(trans, type=1, axis=axis, overwrite_x=True)
            # Higher frequencies along this axis never feed a later transform.
            selected = [slice(None)]*4
            selected[axis] = slice(extent)
            trans = np.ascontiguousarray(trans[tuple(selected)])
        return trans / period**4

    gauge = transform(q_poly, set())
    sites = np.ogrid[tuple(slice(extent) for _ in range(4))]
    multiplicity = 2**sum((x>0).astype(int) for x in sites)
    gauge *= multiplicity
    weight = {'a': sines[0], 'c': cosines[0], 'v': sines[1], 'w': wilson}

    @lru_cache(maxsize=None)
    def coeff(names):
        value = d_poly.copy()
        for x in names:
            value *= weight[x]
        odd = {i for i,key in [(0,'a'),(1,'v')] if names.count(key)%2}
        return transform(value, odd)

    def correlation(left, right):
        assert all((left.count(x)+right.count(x))%2 == 0 for x in 'av')
        # In each odd direction the opposite-frequency coefficients have factors -i and +i.
        return np.sum(gauge*coeff(''.join(sorted(left)))*coeff(''.join(sorted(right))))

    b = transform(d_poly*sin_sq, set())[0,0,0,0]
    j = transform(d_poly, set())[0,0,0,0]
    t = 0.
    for left, right in [('aa','c'),('ac','a')]:
        t += correlation(left+'v',right+'v')-correlation(left,right+'vv')
    for left,right,sgn in [('', 'w',1),('c','cw',1),('a','aw',-1)]:
        t += sgn*(correlation(left+'vv',right)-correlation(left+'v',right+'v'))
    return b, 12*t, j


if __name__ == '__main__':
    b, t, j = check()
    print('80-point Fourier grid; filtered denominator, numerator and tadpole', b, t, j)
    from pathlib import Path
    from runpy import run_path
    polynomial_integrals = run_path(str(Path(__file__).with_name("certify_iterated_mass_distinction.py")))["polynomial_integrals"]
    exact = list(map(float, polynomial_integrals()))
    np.testing.assert_allclose([b,t,j], exact, atol=3e-15, rtol=3e-15)
