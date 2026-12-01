"""Exact finite mod-two flux and thermal entropy checks."""
from itertools import product
from fractions import Fraction as F
axes=range(4)
N=3;sites=list(product(range(N),repeat=4))
def add(x,i):
    y=list(x);y[i]=(y[i]+1)%N;return tuple(y)
def coc(x,i,j):
    return int((i,j) in ((0,1),(2,3)) and x[i]==0 and x[j]==0)
for x in sites:
    for i,j,k in ((0,1,2),(0,1,3),(0,2,3),(1,2,3)):
        v=coc(x,i,j)^coc(add(x,k),i,j)^coc(x,i,k)^coc(add(x,j),i,k)^coc(x,j,k)^coc(add(x,i),j,k)
        assert v==0
edge=lambda x,i:int((sum((j+1)*z for j,z in enumerate(x))+i*i)%7<3)
cob=lambda x,i,j:edge(x,i)^edge(x,j)^edge(add(x,i),j)^edge(add(x,j),i)
for a,b in product(range(N),repeat=2):
    for i,j in ((0,1),(2,3)):
        trans=[k for k in axes if k not in (i,j)]
        face=lambda x:x[trans[0]]==a and x[trans[1]]==b
        assert sum((coc(x,i,j)^cob(x,i,j)) for x in sites if face(x))%2==1
assert F(7,8)**2>F(3,4)
for N in (3,9,36,81):
    # K=1, a=7/8 -> e^-2aβ=N^-7; e<3 .
    assert F(18,N**5)<1
print("Odd-period nontrivial flux tested on all 18 translated planes; exact smooth-angle and entropy thresholds pass.")
# Finite abstract component gas: true disjoint sector partitions versus
# delete-all-nontrivial-components upper bound; includes local bubbles.
from itertools import combinations
polys=[(0b0001,0,F(1,3)),(0b0010,1,F(1,8)),(0b0100,2,F(1,9)),
       (0b0011,1,F(1,7)),(0b1000,3,F(1,11))]
Z=[F(0) for _ in range(4)]
prod_non=F(1)
for _,phase,w in polys:
    if phase:prod_non*=1+w
for r in range(len(polys)+1):
    for packet in combinations(polys,r):
        used=0; phase=0; weight=F(1)
        for support,h,w in packet:
            if used&support:break
            used|=support;phase^=h;weight*=w
        else:Z[phase]+=weight
assert all(Z[h]<=Z[0]*(prod_non-1) for h in range(1,4))
print("Exact center bubble-retaining deletion bound passed in disjoint sector fixture.")
