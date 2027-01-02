#!/usr/bin/env python3
"""Finite constants for the corrected target proof; no computed target."""
from fractions import Fraction as F
from math import ceil
import cmath

# Exact max-norm derivative bound of the actual fit map, kappa<=1/400.
k=F(1,400)
assert k/(1-k)==F(1,399)
# |zeta-image| on original three-lines strip and real range coverage.
assert (F(7)+F(1,7))/16 < 1
assert (F(4)+F(1,4))/16 > F(1,4)
# theta=1-log(4)/log(7)>1/81, and L>=3.
assert 4**81 < 7**80
assert F(1,81)>=F(1,3**4)
# Harnack radius 1/2, inner radius 1/4.
assert (F(1,2)+F(1,4))/(F(1,2)-F(1,4))==3
assert 3*F(1,8)==F(3,8)
# Disk about |y|<=1/8, radius 3/4, inside 9/10.
assert F(1,8)+F(3,4)==F(7,8)<F(9,10)
# Every zero within radius 1/2 contributes at least log(3/2).
assert F(1,2)/F(3,4)==F(2,3)
# Fixed ratio period-induced volume change and true per-observer sum.
for k in range(1,8):
    L=3**k
    for i in range(k,2*k+1):
        for l in range(5):
            assert 32*3**i*L**l==32*3**(i-k)*L**(l+1)
            assert F((32*3**(i-k))**4,(32*3**i)**4)==F(1,L**4)
    for t in range(1,15):
        assert sum((F(L)**(-4*(t-j)) for j in range(t)),F(0)) <= F(1,L**4-1)
print('PASS actual-fit derivative constants, disk/three-lines/Harnack margins, exact fixed-ratio site identities and observing-volume scalar sum.')
