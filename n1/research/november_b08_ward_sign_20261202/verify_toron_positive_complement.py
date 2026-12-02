#!/usr/bin/env python3
"""Exact dyadic interval covering of every spatial twist, 36<=N<96.

No quadrature or sampled holonomy is used. Each shifted momentum is
enclosed in its complete half-cell; the positive-x folded contribution
is bounded above before summing every momentum with its multiplicity.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, isqrt
import hashlib
import json
from pathlib import Path
import time

BITS = 160
SCALE = 1 << BITS

def ceil_div(a, b):
    return -((-a) // b)

def mul_up(a, b):
    assert a >= 0 and b >= 0
    return ceil_div(a * b, SCALE)

def mul_down(a, b):
    assert a >= 0 and b >= 0
    return a * b // SCALE

def div_up(a, b):
    assert a >= 0 and b > 0
    return ceil_div(a * SCALE, b)

def div_down(a, b):
    assert a >= 0 and b > 0
    return a * SCALE // b

def pow_up(a, n):
    assert a >= 0 and n >= 0
    result = SCALE
    while n:
        if n & 1:
            result = mul_up(result, a)
        n >>= 1
        if n:
            a = mul_up(a, a)
    return result

def sqrt_down(a):
    assert a >= 0
    return isqrt(a * SCALE)

class Interval:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert self.lo <= self.hi
    @classmethod
    def rational(cls, n, d=1):
        return cls(n * SCALE // d, ceil_div(n * SCALE, d))
    def __add__(self, rhs):
        return Interval(self.lo + rhs.lo, self.hi + rhs.hi)
    def __sub__(self, rhs):
        return Interval(self.lo - rhs.hi, self.hi - rhs.lo)
    def __mul__(self, rhs):
        products = [a * b for a in (self.lo, self.hi)
                    for b in (rhs.lo, rhs.hi)]
        return Interval(min(products) // SCALE,
                        ceil_div(max(products), SCALE))

def atan_inverse(q, terms):
    total = sum((Fraction((-1)**k, (2*k+1)*q**(2*k+1))
                 for k in range(terms)), Fraction())
    tail = Fraction(1, (2*terms+1)*q**(2*terms+1))
    low, high = total-tail, total+tail
    return Interval(low.numerator*SCALE//low.denominator,
                    ceil_div(high.numerator*SCALE, high.denominator))

PI = Interval.rational(16)*atan_inverse(5, 90) - Interval.rational(4)*atan_inverse(239, 25)
assert 3*SCALE < PI.lo <= PI.hi < 22*SCALE//7
assert (4**66)*SCALE < factorial(66)

def cosine(x):
    assert 0 <= x.lo <= x.hi < 4*SCALE
    xx = x*x
    result = Interval.rational(1, factorial(64))
    for k in range(31, -1, -1):
        result = result*xx + Interval.rational((-1)**k, factorial(2*k))
    # Taylor remainder is at most 4^66/66! < one dyadic unit.
    return Interval(result.lo-1, result.hi+1)

def cell(period, index):
    left = PI * Interval.rational(max(0, 2*index-1), period)
    right = PI * Interval.rational(min(period, 2*index+1), period)
    cl, cr = cosine(left), cosine(right)
    low, high = max(0, SCALE-cl.hi), min(2*SCALE, SCALE-cr.lo)
    multiplicity = 1 if index == 0 or 2*index == period else 2
    return low, high, multiplicity

def positive_mode_bound(period, triple, cells):
    lo = [cells[i][0] for i in triple]
    hi = [cells[i][1] for i in triple]
    wl, wh = sum(lo), sum(hi)
    # Positive spin x forces w>9/10: 2w^2-w-3/4<0 for w<=9/10.
    if wh <= 9*SCALE//10:
        return 0
    wl = max(wl, 9*SCALE//10)
    numerator = mul_up(wh, wh)-wl+sum(mul_up(y,y) for y in hi)-3*SCALE//4
    if numerator <= 0:
        return 0
    # cosh(E_f)=5/4+(w/2+2*sum_(i<j)y_i*y_j)/(1+2w).
    cross_lo = sum(mul_down(lo[i], lo[j]) for i,j in ((0,1),(0,2),(1,2)))
    cf = 5*SCALE//4 + max(div_down(wl, 2*SCALE+4*wl),
                          div_down(wl//2+2*cross_lo, SCALE+2*wh))
    sf = sqrt_down(mul_down(cf,cf)-SCALE)
    sg = sqrt_down(mul_down(wl,2*SCALE+wl))
    qf, qg = cf+sf, SCALE+wl+sg
    q = mul_down(qf,qg)
    assert sf > 0 and sg > 0 and q > 8*SCALE
    spin_upper = min(SCALE, div_up(div_up(numerator,SCALE+2*wl),sf))
    clover_e = mul_up(2*SCALE+wh,
        sum(mul_up(SCALE-lo[i]//2,hi[(i+1)%3]+hi[(i+2)%3]) for i in range(3)))
    clover_b = 2*sum(mul_up(mul_up(SCALE-lo[i]//2,SCALE-lo[j]//2),hi[i]+hi[j])
                    for i,j in ((0,1),(0,2),(1,2)))
    # The same bound is returned for E and B, retaining the larger budget.
    clover = max(clover_e,clover_b)
    alo = SCALE//2+wl
    denominator = mul_down(8*alo,sg)
    value = div_up(mul_up(spin_upper,clover),denominator)
    t = period//3
    invq = div_up(SCALE,q)
    value = mul_up(value,pow_up(invq,t-1))
    value = mul_up(value,SCALE+pow_up(invq,t))
    winding = mul_down(SCALE-pow_up(div_up(SCALE,qg),period),
                      SCALE-pow_up(div_up(SCALE,qf),period))
    assert winding > 0
    value = div_up(value,winding)
    return value * period * (1 << t)

def period_bound(period):
    cells = [cell(period,i) for i in range(period//2+1)]
    assert sum(c[2] for c in cells) == period
    total = 0
    boxes = 0
    nonzero_boxes = 0
    full_count = 0
    for triple in combinations_with_replacement(range(len(cells)),3):
        perm = 1 if triple[0] == triple[2] else (3 if triple[0] == triple[1] or triple[1] == triple[2] else 6)
        mult = perm*cells[triple[0]][2]*cells[triple[1]][2]*cells[triple[2]][2]
        full_count += mult
        term = positive_mode_bound(period,triple,cells)
        total += mult*term
        boxes += 1
        nonzero_boxes += term > 0
    assert full_count == period**3
    assert 20*total < SCALE, (period, Fraction(total,SCALE))
    return {'N':period,'symmetric_boxes':boxes,'nonzero_upper_boxes':nonzero_boxes,
            'full_spatial_modes':full_count,
            'upper_bound':str(Fraction(total,SCALE)),
            'strictly_below_1_over_20':True}

def main():
    start = time.monotonic()
    scalar_checks = []
    def check(name, proposition):
        assert proposition, name
        scalar_checks.append(name)
    check('analytic tail at N=96',
          sum((Fraction(32**k,factorial(k)) for k in range(101)),Fraction())
          > 20*24192*96**4)
    check('low full coefficient lower',
          Fraction(199*399,10000)-Fraction(2*401,1400) > 7)
    check('low full coefficient upper',
          Fraction(201*401,10000)+Fraction(2*401,1400) < 9)
    check('electric coefficient error',
          Fraction(401,100)*(Fraction(1,100)+Fraction(1,14)) < Fraction(1,3))
    u = Fraction(31,600)
    check('low centered derivative upper',
          Fraction(3,4)*u*u+Fraction(5,4)*u/(1-u*u/6) < Fraction(7,100))
    check('low centered derivative lower',Fraction(150,2399) < Fraction(7,100))
    check('neutral single-mode floor',Fraction(56,3*36*2*81) > Fraction(1,512))
    check('N=4096 tail exponent',Fraction(4096,45)-81 > 10)
    check('Frobenius cone',2*Fraction(3,40)**2+Fraction(3,25)**2+Fraction(1,20)**2 < Fraction(1,25))
    check('neutral negative floor after complement',Fraction(3,35)-Fraction(1,20) == Fraction(1,28))
    check('all-period numerator margin',8*Fraction(1,30)*Fraction(1,28) == Fraction(1,105))
    shell = 1160*(27*Fraction(5,2)+150*Fraction(9,2)*Fraction(705,8))+6
    check('fractional shell budget',shell == 69080181 and shell < 2**27)
    check('differentiated shell budget',63*70000000 < 2**33)
    rows = [period_bound(n) for n in range(36,96,3)]
    receipt = {'claim':'Positive-x complement below (1/20) N^-4 2^(-N/3) for both folded L rows, every spatial holonomy',
               'arithmetic':'integer dyadic outward intervals','precision_bits':BITS,
               'periods':rows,'period_count':len(rows),
               'exact_scalar_checks':scalar_checks,
               'sampled_holonomies':False,'temporal_quadrature':False,
               'all_spatial_modes_retained':True,
               'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'elapsed_seconds':round(time.monotonic()-start,3)}
    print(json.dumps(receipt,indent=2))

if __name__ == '__main__':
    main()
