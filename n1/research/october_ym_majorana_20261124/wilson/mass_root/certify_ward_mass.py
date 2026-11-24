"""Certified one-loop coefficient in Taniguchi's 16*pi^2 units.

Python 3, NumPy (binary64), and SymPy. All certification errors, including
the directed rounding of the final integer sum, are included in the result.
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import inf, nextafter
from time import monotonic

import numpy as np
import sympy as sp


ORDER = 21
GRID = 2**52


def qeval(coeff, x):
    v = Q(0)
    for c in coeff:
        v = v*x+c
    return v


def imul(a, b):
    vals = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return min(vals), max(vals)


def ipoly(coeff, x):
    v = (Q(0), Q(0))
    for c in coeff:
        a, b = imul(v, x)
        v = a+c, b+c
    return v


def binary_interval(a, b):
    return nextafter(float(a), -inf), nextafter(float(b), inf)


def gauss():
    z = sp.Symbol("z")
    poly = sp.Poly(sp.legendre(ORDER, z), z)
    rational = lambda v: Q(int(v.p), int(v.q))
    coeff = [rational(k) for k in poly.all_coeffs()]
    deriv = [rational(k) for k in poly.diff().all_coeffs()]
    data = []
    for guess in np.polynomial.legendre.leggauss(ORDER)[0]:
        a, b = Q(float(guess))-Q(1, 2**38), Q(float(guess))+Q(1, 2**38)
        fa, fb = qeval(coeff, a), qeval(coeff, b)
        assert fa*fb < 0
        while b-a > Q(1, 2**100):
            mid = (a+b)/2
            fm = qeval(coeff, mid)
            if not fm:
                a = b = mid
            elif fa*fm < 0:
                b, fb = mid, fm
            else:
                a, fa = mid, fm
        if data:
            assert data[-1][1] < a
        dl, du = ipoly(deriv, (a, b))
        assert dl*du > 0 and -1 < a <= b < 1
        maxab, minab = max(abs(a), abs(b)), max(0, a, -b)
        wl = 2/((1-minab**2) * max(dl**2, du**2))
        wh = 2/((1-maxab**2) * min(dl**2, du**2))
        data.append((a, b, wl, wh))
    assert len(data) == ORDER
    return data


def composite(data, panels):
    nodes, weights = [], []
    for j in range(panels):
        for a, b, wl, wh in data:
            nodes.append(binary_interval((2*j+1+a)/(2*panels), (2*j+1+b)/(2*panels)))
            weights.append(binary_interval(wl/(2*panels), wh/(2*panels)))
    return np.array(nodes).T, np.array(weights).T


def atan_bounds(q):
    terms = [Q(1, (2*k+1)*q**(2*k+1)) for k in range(36)]
    low = sum(x if k % 2 == 0 else -x for k, x in enumerate(terms))
    return low, low + Q(1, 73*q**73)


def pi_bounds():
    v, w = atan_bounds(5), atan_bounds(239)
    return binary_interval(16*v[0]-4*w[1], 16*v[1]-4*w[0])


def low(x):
    return np.nextafter(x, -np.inf)


def high(x):
    return np.nextafter(x, np.inf)


def sinc_squared_u(x, t, pi):
    # Shape arrays with rigorous alternating lower/upper sinc polynomials.
    zl = low(low(x[0][:, None]*t[0][None, :])*pi[0]) / 2
    zu = high(high(x[1][:, None]*t[1][None, :])*pi[1]) / 2
    zzl, zzu = low(zl*zl), high(zu*zu)
    terml, termu = np.ones_like(zl), np.ones_like(zu)
    sl, su = np.ones_like(zl), np.ones_like(zu)
    for k in range(1, 14):
        d = (2*k)*(2*k+1)
        terml = low(low(terml*zzl)/d)
        termu = high(high(termu*zzu)/d)
        if k % 2:
            sl = low(sl-termu)
            if k != 13:
                su = high(su-terml)
        else:
            sl = low(sl+terml)
            su = high(su+termu)
    assert np.all(np.isfinite(sl)) and np.all(np.isfinite(su)) and np.min(sl) > 0
    ul = low(low(t[0][None, :]*sl)**2)
    uu = high(high(t[1][None, :]*su)**2)
    assert np.all(0 < ul) and np.all(ul <= uu)
    return ul, uu


def integrate():
    data, pi = gauss(), pi_bounds()
    x, wx = composite(data, 16)
    t, wt = composite(data, 4)
    # The first coordinate is the largest momentum. All other three are symmetric.
    t = np.column_stack([t, [1., 1.]])
    ul, uu = sinc_squared_u(x, t, pi)
    assert min(x[0]) > 2**-20 and min(wx[0]) > 2**-20
    assert min(wt[0]) > 2**-20 and np.min(ul) > 2**-35 and np.max(uu) < 2
    ix, iy, iz = np.array(list(combinations_with_replacement(range(wt.shape[1]), 3))).T
    mult = np.where(ix == iz, 1, np.where((ix == iy) | (iy == iz), 3, 6))
    wl = wt[0][ix]*wt[0][iy]*wt[0][iz]*mult
    wu = wt[1][ix]*wt[1][iy]*wt[1][iz]*mult

    def evaluate(row, x_for_denom, pi_for_denom, numerator, weights):
        # Positive rational expression, no cancellation. Every intermediate
        # is normal. Its final relative rounding envelope is proved in the note.
        u0 = row[-1]
        u1, u2, u3 = row[ix], row[iy], row[iz]
        last = u2+u3
        rest = u1+last
        g = u0+rest
        pairs = u0*rest+u1*last+u2*u3
        hh = g+(pi_for_denom*pi_for_denom/2)*(x_for_denom*x_for_denom)*pairs
        return numerator*weights*(1/g+2/hh)

    lower = upper = 0
    for j in range(x.shape[1]):
        l = evaluate(uu[j], x[1,j], pi[1], 64*x[0,j]*wx[0,j], wl)
        u = evaluate(ul[j], x[0,j], pi[0], 64*x[1,j]*wx[1,j], wu)
        # The factor 2^-42 covers 64 rounded operations with slack.
        lower_grid = np.floor(l*(1-2.0**-42)*GRID)
        upper_grid = np.ceil(u*(1+2.0**-42)*GRID)
        assert np.all(np.isfinite(lower_grid)) and np.all(np.isfinite(upper_grid))
        assert np.min(lower_grid) >= 0 and np.max(upper_grid) < 2**62 // len(u)
        assert np.all(lower_grid <= upper_grid)
        lb = lower_grid.astype(np.int64)
        ub = upper_grid.astype(np.int64)
        assert lb.min() >= 0 and ub.max() < 2**62 // len(ub) and np.all(lb <= ub)
        lower += int(lb.sum())
        upper += int(ub.sum())
    # In one coordinate one may truncate the Chebyshev series at degree 2n-1.
    # Summed coefficients beyond it are at most 2M*2^{1-2n} for rho=2.
    # Integral and positive normalized Gauss rule each cost that tail, times 4 axes.
    analytic = Q(16*2048, 2**(2*ORDER-1))
    return Q(lower, GRID)-analytic, Q(upper, GRID)+analytic


if __name__ == "__main__":
    start = monotonic()
    a, b = integrate()
    # Print decimal *outward*, without trusting formatted binary floats.
    prec = 10**9
    assert a > 0 and a < b
    n0, n1 = a.numerator*prec//a.denominator, -((-b.numerator*prec)//b.denominator)
    print(f"EXACT rational interval [{a}, {b}]")
    print(f"OUTWARD Decimal [{n0//prec}.{n0%prec:09d}, {n1//prec}.{n1%prec:09d}]")
    print(f"elapsed {monotonic()-start:.2f} seconds")
