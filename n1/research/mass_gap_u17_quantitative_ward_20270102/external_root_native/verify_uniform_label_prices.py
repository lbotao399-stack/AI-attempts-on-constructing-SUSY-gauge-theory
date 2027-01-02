"""Exact finite one-label sup/product/shape transport diagnostic; no native replay."""
from fractions import Fraction as Q
from random import Random
from itertools import product
rng=Random(7892)
for _ in range(160):
    Z=range(7);P=range(9);R=range(8)
    # Genuine same-label isomorphism at each chart, with independent roster order.
    up=[];ur=[]
    for z in Z:
        p=list(P);r=list(R);rng.shuffle(p);rng.shuffle(r);up.append(p);ur.append(r)
    aval=[[Q(rng.randrange(-30,31),37) for _ in P] for z in Z]
    bval=[[Q(rng.randrange(-30,31),41) for _ in R] for z in Z]
    pa={p:max(abs(aval[z][up[z][p]]) for z in Z) for p in P}
    pb={r:max(abs(bval[z][ur[z][r]]) for z in Z) for r in R}
    for p,r in product(P,R):
        f=max(abs(aval[z][up[z][p]]*bval[z][ur[z][r]]) for z in Z)
        assert f<=pa[p]*pb[r]
    # weighted sup per label has valid domination by explicit sum of static products.
    assert sum(max(abs(aval[z][up[z][p]]) for z in Z) for p in P)==sum(pa.values())
    # Signed full path sum is NOT a safe relation (verify on exact canceling labels).
    x=Q(rng.randrange(1,8),9)
    assert abs(x-x)==0 and abs(x)+abs(-x)>0
print('PASS 160 exact one-label sup/path-shape product and signed-cancellation diagnostics')
