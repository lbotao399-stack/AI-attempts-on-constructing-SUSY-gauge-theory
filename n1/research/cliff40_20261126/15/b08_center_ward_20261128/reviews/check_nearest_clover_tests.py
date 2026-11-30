"""Dyadic interval cubature for the two zero-momentum clover tests on the full mass cap."""

from fractions import Fraction
from math import isqrt

import numpy as np


# Every endpoint and final sum is an integer; the square root is verified by squaring.
scale = 1 << 18
cells = 512


def cosine_grid(count):
    bounds = [(scale, scale), (0, 0), (-scale, -scale)]
    while len(bounds) - 1 < count:
        previous = len(bounds) - 1
        new = [None] * (2*previous + 1)
        new[::2] = bounds
        for j in range(1, previous, 2):
            low, high = bounds[j]
            left = isqrt(scale*(scale+low)//2)
            right = isqrt((scale*(scale+high)+1)//2) + 1
            new[j] = (left, min(right, scale))
            new[-1-j] = (-min(right, scale), -left)
        bounds = new
    return np.array(bounds, dtype=np.int64)


def mul_low(a, b):
    return a*b//scale


def mul_high(a, b):
    return (a*b + scale - 1)//scale


def sqrt_interval(z):
    n = z*scale
    candidate = np.sqrt(n.astype(np.float64)).astype(np.int64)
    # These comparisons certify the integer root independently of floating-point accuracy.
    assert np.all(candidate*candidate <= n)
    assert np.all((candidate+1)*(candidate+1) > n)
    return candidate, candidate+1


def div_high(a, b):
    # A zero lower denominator is handled by an independently bounded upper integrand.
    return np.where(b > 0, (a*scale+np.maximum(1, b)-1)//np.maximum(1, b), 8*scale)


grid = cosine_grid(cells)
cl = grid[1:, 0]
ch = grid[:-1, 1]
vl, vh = scale-ch, scale-cl
sl = np.maximum(0, scale-mul_high(np.maximum(abs(cl), abs(ch)), np.maximum(abs(cl), abs(ch))))
min_abs = np.maximum(0, np.maximum(cl, -ch))
sh = scale-mul_low(min_abs, min_abs)
vlo = vl[:, None]+vl[None, :]
vhi = vh[:, None]+vh[None, :]
snlo = sl[:, None]+sl[None, :]
snhi = sh[:, None]+sh[None, :]
numlo = 3*mul_low(mul_low(scale+cl[:, None], scale+cl[None, :]), vlo)
numhi = 3*mul_high(mul_high(scale+ch[:, None], scale+ch[None, :]), vhi)
cap = (scale+2591)//2592
totals = [[0]*4, [0]*4]

for k in range(cells):
    wlo, whi = 2*(vlo+vl[k]), 2*(vhi+vh[k])
    blo, bhi = scale-cap+wlo//2, scale+cap+whi//2
    snl, snh = snlo+sl[k], snhi+sh[k]
    near = np.maximum(0, np.maximum(blo-scale, scale-bhi))
    far = np.maximum(abs(blo-scale), abs(bhi-scale))
    dlo = mul_low(mul_low(near, near)+snl, mul_low(blo+scale, blo+scale)+snl)
    dhi = mul_high(mul_high(far, far)+snh, mul_high(bhi+scale, bhi+scale)+snh)
    el = numlo*scale//sqrt_interval(dhi)[1]
    eh = np.minimum(div_high(3*sqrt_interval(snh)[1], blo),
                    div_high(numhi, sqrt_interval(dlo)[0]))
    bl = numlo*scale//mul_high(bhi, sqrt_interval(mul_high(whi, whi+4*scale))[1])
    bh = np.minimum(div_high(3*sqrt_interval(whi)[1], blo),
                    div_high(numhi, mul_low(blo, sqrt_interval(mul_low(wlo, wlo+4*scale))[0])))
    assert np.all((0 <= el) & (el <= eh) & (eh <= 8*scale))
    assert np.all((0 <= bl) & (bl <= bh) & (bh <= 8*scale))

    x, y = cl[k], ch[k]
    lower = [el, bl, mul_low(x, eh if x < 0 else el), mul_low(x, bh if x < 0 else bl)]
    upper = [eh, bh, mul_high(y, el if y < 0 else eh), mul_high(y, bl if y < 0 else bh)]
    for result, entries in zip(totals, [lower, upper]):
        for index, val in enumerate(entries):
            result[index] += int(val.sum(dtype=np.int64))

# Equal-size octant cells and reflection symmetries of the zero-momentum integrands.
bounds = [[Fraction(x, cells**3*scale) for x in row] for row in totals]
el, bl, ec_l, bc_l = bounds[0]
eh, bh, ec_h, bc_h = bounds[1]
assert min(bounds[0]) > 0
determinant_lower = el*bc_l - bh*ec_h
assert determinant_lower > Fraction(1, 560)
assert sum(x*x for x in bounds[1]) < Fraction(9, 64)
assert bh + bc_h < Fraction(4, 15)
print(f"octant grid = {cells}^3; dyadic scale = {scale}; masses = [-1/2592,1/2592]")
for label, low, high in zip(["E(0)", "B(0)", "E(e3)", "B(e3)"], *bounds):
    print(f"{label}: [{low}, {high}]")
print(f"determinant >= {determinant_lower} > 1/560")
print("Response Frobenius norm < 3/8; two-test covariance norm < 4/15.")
assert el/bh > Fraction(3, 2)
assert eh/bl < Fraction(13, 8)
print("Original unpropagated electric-magnetic response ratio is between 3/2 and 13/8.")
