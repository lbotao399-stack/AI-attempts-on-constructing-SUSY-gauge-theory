#!/usr/bin/env python3
"""Exact algebra check of ordinary one-background u-square coefficient.
Uses only Python standard library, no physical lattice integration."""
from fractions import Fraction as F
from itertools import product
def eps(a,b,c):
    if len({a,b,c})<3:return 0
    return (-1)**sum(x>y for i,x in enumerate((a,b,c)) for y in (a,b,c)[i+1:])
n=(-1j,-1,0,0);m=(0,0,1j,-1)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
assert dot(n,n)==dot(m,m)==dot(n,m)==0
assert [n[i]*m[j]-n[j]*m[i] for i in range(4) for j in range(i+1,4)]==[0,1,1j,-1j,1,0]
# Exact color coefficient for (-g/2π²) times 4 root allocations and 1/4 sphere average.
# Slots: differentiated n, differentiated m, undifferentiated.
from collections import defaultdict
out=defaultdict(F);target=defaultdict(F)
for a,c,b in product(range(3),repeat=3):
    e=eps(a,c,b)
    out[a,c,b]+=F(-1,2)*4*F(1,4)*e
    out[c,a,b]-=F(-1,2)*4*F(1,4)*e
    target[a,c,b]-=e
assert dict(out)==dict(target)
assert sum(v!=0 for v in out.values())==6
# Convert raw F=8b and two raw input squares=64².
converted={k:v*F(8**3,64**2) for k,v in out.items()}
abstract=defaultdict(F)
for a,c,b in product(range(3),repeat=3):
    e=eps(a,c,b)
    abstract[a,c,b]-=F(1,16)*e
    abstract[c,a,b]+=F(1,16)*e
assert converted==dict(abstract)
assert converted[0,1,2]==-F(1,8)
# Identical undifferentiated spectator pair and same-root pair cannot couple
# to antisymmetric linear background in SU2: sum unordered/symmetric color slots.
for c in range(3):
    for a,b in product(range(3),repeat=2):
        assert eps(a,c,b)+eps(b,c,a)==0
    assert sum(eps(c,a,a) for a in range(3))==0
# S^3 second-moment fixture: exact discrete coordinate-axis average of x_i x_j
# equals δij/4, which equals Haar second moment by SO4 invariance + trace=1.
for i,j in product(range(4),repeat=2):
    assert sum(F(s*(i==a)*s*(j==a),8) for a in range(4) for s in (-1,1))==F(i==j,4)
print("PASS isotropic plane + exact 27 color allocations + 6 nonzero color components + dotted form conversion + 16 sphere moments; coefficient -g/(8π²) expanded = -g/(16π²) abstract")
