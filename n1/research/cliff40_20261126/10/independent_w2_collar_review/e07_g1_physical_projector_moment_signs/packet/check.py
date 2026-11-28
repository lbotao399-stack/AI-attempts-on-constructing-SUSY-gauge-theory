from fractions import Fraction as F
from itertools import product
from random import Random
co={0:F(-128),1:F(1,4)-F(128,3),**{k:1-F(128,3**k) for k in (2,3,4)}}
assert all(x<0 for x in co.values())
assert 648*128==82944
R=Random(160)
for _ in range(601):
    q=F(R.randrange(1,301),R.randrange(1,101))
    sectors={k:F(R.randrange(500),R.randrange(1,101)) for k in range(1,5)}
    Q1=co[0]*q+sum(co[k]*v for k,v in sectors.items())
    ov=[]
    for i in range(2):
        j,k=F(R.randrange(100),13),F(R.randrange(100),43)
        ov.append(3*j+k/3)
    F2=F(R.randrange(10**6),7)
    b=F2/2+648*Q1-1296*ov[0]-2592*ov[1]
    assert Q1<=-128*q and min(ov)>=0 and b<=F2/2-82944*q
print("PASS exact directed local coefficient signs and 601 physical-sector bookkeeping controls")
