"""Exact incidence and overlap-witness graph count; no probability model."""
from itertools import combinations,product
from math import prod
ORI=tuple(combinations(range(4),2))
RES=tuple(product(range(3),repeat=4))
D=set(d for d in product(range(-3,4),repeat=4) if sum(abs(x)==3 for x in d)<=2)
SUBSETS=tuple(s for k in range(3) for s in combinations(range(4),k))
def mask(ori,r):
    return tuple(int(j in ori and r[j]==2) for j in range(4))
def local_indices(m):
    return tuple(product(*(range(-2+x,1) for x in m)))
def count(m,m2):
    w=[9-i-j for i,j in zip(m,m2)]
    return sum(2**len(s)*prod(w[i] for i in range(4) if i not in s) for s in SUBSETS)
def row_degree(ori,r):
    m=mask(ori,r)
    return sum(count(m,mask(o,s)) for o in ORI for s in RES)-1

by_incidence={}
for o in ORI:
    for r in RES:
        m=mask(o,r); k=len(local_indices(m))
        by_incidence.setdefault(k,set()).add(row_degree(o,r))
assert set(by_incidence)=={36,54,81}
# Independently enumerate patch shifts and coarse witness offsets for two boundary cases.
for m,m2 in [((0,0,0,0),)*2, ((1,1,0,0),(0,0,1,1))]:
    # Minkowski additions via coordinate-wise dilation.
    off=set(D)
    for j in range(4):
        off={x[:j]+(x[j]+s,)+x[j+1:] for x in off for s in range(-2+m[j],3-m2[j])}
    assert len(off)==count(m,m2)
F=len(ORI)*8**2*9**2
print("witnesses per patch",F)
print("patch incidences -> exact witness graph degrees",sorted((k,sorted(v)) for k,v in by_incidence.items()))
Dw=max(max(v) for v in by_incidence.values())
print("max witness degree",Dw,"sufficient p <",1/(4*Dw),"at zero deterministic weight")
print("fine-site root candidate witness union upper",189*F)
def by_species(ori,r):
    m=mask(ori,r)
    return {k:sum(count(m,mask(o,s)) for o in ORI for s in RES
                  if prod(3-j for j in mask(o,s))==k)
             - int(prod(3-j for j in m)==k) for k in (36,54,81)}
species=[by_species((0,1),r) for r in [(2,2,0,0),(2,0,0,0),(0,0,0,0)]]
assert all(by_species(o,r)==species[(36,54,81).index(prod(3-j for j in mask(o,r)))]
           for o in ORI for r in RES)
print("adjacent witness multiplicities (rows/cols 36, 54, 81):",species)
