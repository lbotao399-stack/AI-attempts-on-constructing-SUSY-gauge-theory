#!/usr/bin/env python3
"""Finite exact controls of simultaneous position-measure domination.
The continuous-Haar and physical source identities are proved in the note.
"""
from fractions import Fraction as Q
from itertools import product

checks=0
# Several pre-noise history states with distinct actual position weights.
# The chart conditional indicator factors k_j vary by state but lie in [c,C].
for c,C in [(Q(1,5),Q(4,5)),(Q(1,9),Q(1)),(Q(3,7),Q(4,7)),(Q(1,2),Q(1,2))]:
    for k in product((c,(c+C)/2,C), repeat=3):
        for values in [(0,1,2),(1,3,2),(2,0,0)]:
            vacuum=(Q(1,2),Q(1,3),Q(1,6))
            numerator=[[Q(values[j]*(1+(h+j)%3),6) for j in range(3)] for h in range(3)]
            v=sum(vacuum); vf=sum(a*b for a,b in zip(vacuum,k))
            s=[]; sf=[]
            for j in range(3):
                x=sum(numerator[h][j] for h in range(3)); y=sum(numerator[h][j]*k[h] for h in range(3))
                assert c*x<=y<=C*x
                s.append(x/v); sf.append(y/vf)
            # Every nonnegative test follows from componentwise domination.
            assert all(c*b/C<=a<=C*b/c for a,b in zip(s,sf))
            # Exact pre-optimization L1 bound on normalized source laws.
            p=[a/sum(s) for a in s]; q=[b/sum(sf) for b in sf]
            L=[sum(numerator[h][j]*k[h] for h in range(3))/sum(numerator[h][j] for h in range(3)) if p[j] else c for j in range(3)]
            m=sum(a*b for a,b in zip(L,p)); l1=sum(abs(a-b) for a,b in zip(p,q))
            upper=2*(C-m)*(m-c)/(m*(C-c)) if C!=c else 0
            assert l1<=upper
            checks+=1
# Pointwise common determinant/scalar cancellation can be retained under arbitrary positive chart weight.
for u,a,r in product((Q(1,11),Q(1),Q(2)), repeat=3):
    vacuum=u*a*r; pair=u*a*Q(3,7)
    assert pair==Q(3,7)*vacuum/r
print(f'PASS: {checks} simultaneous exact positive-position measure cases; 27 exact common scalar/determinant cancellations')
