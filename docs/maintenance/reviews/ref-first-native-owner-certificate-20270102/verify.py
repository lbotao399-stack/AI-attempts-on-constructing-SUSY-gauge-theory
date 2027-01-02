from itertools import product
from fractions import Fraction as Q
# Mechanical check of actual local/native weaker constant, summation over
# disjoint inner components and one weighted annular loss. Synthetic exact
# arithmetic is a diagnostic only, not a physical parameter witness.
n=0
for c,t,mu,mags,counts in product((Q(1,13),Q(3,5)),(Q(1,23),Q(2,7)),(Q(0),Q(4,11)),
    ((Q(0),Q(3,8)),(Q(1,13),Q(5,12))),((0,0),(1,3),(8,2))):
    m=sum(counts); M=sum(mags)
    E=sum(c/8*t*t*x+mu/8*t*y for x,y in zip(counts,mags))
    assert E==c/8*t*t*m+mu/8*t*M
    for l in (Q(0),c/64*t*t*m,c/32*t*t*m):
        assert E-l >= c/16*t*t*m+mu/8*t*M
        assert E-l-(c/16*t*t*m+mu/8*t*M)>=c/32*t*t*m
        n+=1
print(f'PASS: {n} exact reserve identities; magnitude not spent on ancillary')
