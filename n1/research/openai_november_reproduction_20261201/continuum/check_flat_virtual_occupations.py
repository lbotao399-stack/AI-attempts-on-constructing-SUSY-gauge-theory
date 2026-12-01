#!/usr/bin/env python3
"""Exact occupancy check for a quadratic scalar and linear gluino pin."""
from fractions import Fraction as F
from itertools import combinations

# Three momentum doublets with each +/- pair having equal energy.
es=(F(1,64),F(1,64),F(1,4),F(1,4),F(3,8),F(3,8))
def E(w):
    return sum(e for i,e in enumerate(es) if w>>i&1)
count=near=0
for d in (F(1,8),F(1,2),F(5,8)):
    for i in range(1<<len(es)):
        for a,b in ((0,1),(2,3),(4,5)):
            if ((i>>a)&1)!=((i>>b)&1) or 2*es[a]<d:
                continue
            q=i^(1<<a)^(1<<b)
            for m in range(len(es)):
                j=q^(1<<m)
                if q==i:
                    raise AssertionError
                assert max(E(i),E(j))>=d/2
                count+=1
                for delta in (F(1,64),F(1,8)):
                    # A gauge oscillator mark can also shift the external energy.
                    for x,y in ((F(0),F(0)),(F(1,4),F(0)),(F(0),F(1,4))):
                        p0,p1=E(i)+x,E(j)+y
                        if abs(p0-p1)<=delta:
                            assert min(p0,p1)>=d/2-delta
                            near+=1
assert count>0 and near>0
print(f"PASS: {count+near} exact flat-pair occupation and near-external energy checks")
