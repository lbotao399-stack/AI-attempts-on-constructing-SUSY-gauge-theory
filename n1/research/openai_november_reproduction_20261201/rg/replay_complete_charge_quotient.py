"""Exact local decomposition and six-spoke integer cutoff."""
from collections import Counter
from itertools import product
from fractions import Fraction as F
def fusion(a,b):
    return range(abs(a-b),a+b+1)
f={0:8,1:12,2:4}
for j,expected in [(1,{0:12,1:24,2:16,3:4}),(2,{0:4,1:16,2:24,3:16,4:4})]:
    cs=Counter()
    for i,n in f.items():
        for k in fusion(i,j): cs[k]+=n
    assert cs==expected
    assert sum((2*k+1)*n for k,n in cs.items())==64*(2*j+1)
    assert (2+j) not in f
for k,smin in [(3,F(9,2)),(4,F(7))]:
    # Any minimizing label has sum exactly 2k (each term increases).
    ms=min(sum(n*(n+2) for n in ns) for ns in product(range(2*k+1),repeat=6)
           if sum(ns)==2*k)
    assert F(ms,4)==smin
m=F(-1,2592)
assert 4+m-F(3,2)/(1+m)>2
print("2 exact full Fock quotient decompositions and 2 exhaustive six-spoke electric minima; 1 onsite b Schur invoice")
