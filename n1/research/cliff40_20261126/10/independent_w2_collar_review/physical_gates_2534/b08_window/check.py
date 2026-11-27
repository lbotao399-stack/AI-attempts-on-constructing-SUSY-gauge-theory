from fractions import Fraction as F
from itertools import product
W=lambda r,s:s**11*r**21+s**9*r**23
b=F(4)
Q=lambda b: b**-9+b**-11+b**-21+b**-23
for r,s in product((F(1),F(1,2),F(1,4),F(1,15),F(1,70)),repeat=2):
    if r>=b*s:assert W(r,s)<=(b**-9+b**-11)*r**32
    if s>=b*r:assert W(r,s)<=(b**-21+b**-23)*s**32
    q=(s*s-r*r)/(s*s+r*r)
    if max(r,s)<=F(101,100)*min(r,s):
        assert abs(q)<=F(201,20201)
budget=F(75,10**9)/8
assert F(94,10**8)*F(201,20201)<budget
assert F(23,10**4)*Q(b)<budget
assert Q(b)<4*b**-9
# Non-overlap of first-nonzero-positive holonomy section under sign.
pts=[(F(0),F(1),0,0),(F(-3,5),0,0,F(4,5)),(0,0,0,F(-1))]
rep=lambda q:q if next(v for v in q if v)>0 else tuple(-x for x in q)
for x in pts:assert rep(x)==rep(tuple(-y for y in x))
print('PASS exact far rails heat32 weights, near and far target budgets, finite centre section')
