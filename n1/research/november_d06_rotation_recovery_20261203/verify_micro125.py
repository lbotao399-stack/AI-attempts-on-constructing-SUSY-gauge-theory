"""Exact fixed/growing large lowpass fee and actual raw-word bandlimit guards."""
from fractions import Fraction as F
from math import comb
from itertools import product
import random
for m in [200001,200002,200010,201000,300001,1000000,10**7]:
    assert F(comb(m,4),10**8)>m*m
    assert m*(m-1)*(m-2)*(m-3)>=F(m**4,8)
assert F(13668,100000)*F(101,100)<F(14,100)
assert F(491,10**8)*F(101,100)<F(5,10**6)
assert 20*F(491,10**8)+F(1,100)<F(3,100)
assert (64000+160)*F(5,10**6)==F(3208,10000)
# Exact path degree bound and fee count after projection: no extra volume.
rng=random.Random(125);n=0
for J in [200000,500000,1000000]:
  for _ in range(1000):
    a=[rng.randrange(2*J+1) if rng.random()<.1 else rng.randrange(41) for __ in range(30)]
    b=[rng.randrange(2*J+1) if rng.random()<.1 else rng.randrange(41) for __ in range(30)]
    l=sum(a)+sum(b);k=sum(x>J for x in a);k2=sum(x>J for x in b)
    assert (k+k2)*(J+1)<=l
    aa=[min(x,J) for x in a];bb=[min(x,J) for x in b]
    assert sum(x*(x+y) for x,y in zip(aa,b))<=J*l
    assert sum(x*(x+y) for x,y in zip(aa,bb))<=J*l
    n+=1
# Exact finite true-label union before literal restoration
m=0
for a,b in product(product(range(4),repeat=3),repeat=2):
  for J in (0,1,2,3):
    p=int(max(a)<=J);q=int(max(b)<=J)
    assert p+q-p*q==int(p or q)
    m+=1
print(f"PASS: binomial and padded length guards, {n} actual path visit-band caps, {m} exact global label union cases")
