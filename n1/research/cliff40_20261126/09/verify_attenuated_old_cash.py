#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import sympy as s

# Finite rooted nonnegative label restriction and replacement. The changed
# warning price is not bounded by a multiple of a possibly zero old price.
restrict = 0
for ws in product(range(3), repeat=5):
    for mask in product((False, True), repeat=5):
        old = sum(ws)
        nonwarn = sum(w for w,m in zip(ws,mask) if not m)
        assert nonwarn <= old
        restrict += 1
census = 0
for ws in product(range(4),repeat=4):
    for m in range(4,8):
        assert sum(ws) <= m*max(ws)
        census += 1
# Weakening the one joint event never multiplies independent probabilities.
# For h=1/256, h^(1/8)=1/2, sqrt h=1/16, all terms rational exact.
packing = 0
for union in range(10):
    for old in range(union+1):
        for bad in range(4*union+1):
            assert F(1,256)**union <= F(1,16)**old * F(1,2)**bad
            packing += 1
margins = 0
for B, delta, dp in product(range(1,6), (F(1,4),F(1),F(3)), (F(1,3),F(2),F(4))):
    v = (2*B+1)**4
    theta = min(F(1,8),delta/(64*v),dp/(128*v))
    for fractions in product((F(0),F(1,2),F(1)),repeat=5):
        old,scalar,src,score,packet=(q*theta for q in fractions)
        opt=old+scalar+src+score
        gamma=opt+packet
        q=4*v*gamma/delta
        assert opt <= delta/(16*v) and q <= F(5,16)
        b = gamma/(1-F(5,16))
        assert b < 8*theta and 4*v*b/dp <= F(1,4)
        margins += 1
# Original cap=1: exact monotone rebooking exponent identity, not an
# assertion of arbitrary independent cold factors or repeated warnings.
sp,fee,gain,shares=s.symbols('sp fee gain shares', real=True)
assert s.expand((sp-gain)*shares + fee*shares - (sp+fee-gain)*shares)==0
# Negative controls: old warning zero, nonwarning saturating tolerance; no
# multiplication of original alarm and no tighter old margin at fixed x.
old_alarm=F(0); replacement=F(1,16)
assert all(replacement > m*old_alarm for m in range(10))
theta=F(1,64); tolerance=4*theta
assert tolerance > theta
print(f'PASS {restrict} rooted restrictions; {census} census; {packing} shared-event allocations; {margins} combined quotes; exact packet exponent + 2 negative controls')
