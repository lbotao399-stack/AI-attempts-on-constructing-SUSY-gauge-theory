"""Exact target/mixture identities on a finite stand-in. No chains or Pf solves."""
from fractions import Fraction as F
from itertools import product

# Cells have different Pf zeros for each target. Cell 3 has zero weight in all targets.
p=((0,2,6),(1,0,2),(3,4,0),(0,0,0))
q=tuple(F(x,8) for x in (1,3,2,2))
f=((-2,1,-1),(3,0,2),(1,3,0),(0,0,0))
g=list(map(sum,p))
Z=sum(x*y for x,y in zip(q,g))
assert Z>0
pi=[x*y/Z for x,y in zip(q,g)]
for i in range(3):
    z=sum(q[k]*p[k][i] for k in range(4))
    mu=sum(q[k]*p[k][i]*f[k][i] for k in range(4))/z
    a=[F(p[k][i],g[k]) if g[k] else F(0) for k in range(4)]
    assert all(0<=x<=1 for x in a)
    z_alt=sum(pi[k]*a[k] for k in range(4))
    assert z_alt==z/Z>0
    assert sum(pi[k]*a[k]*f[k][i] for k in range(4))/z_alt==mu

# Independent q-proposal is reversible under q; correcting only mixture ratio is exact.
# States of zero g are excluded as starting points, have zero accepted target mass.
for x,y in product(range(3),range(4)):
    if x==y:continue
    fwd=pi[x]*q[y]*min(1,F(g[y],g[x]))
    rev=pi[y]*q[x]*min(1,F(g[x],g[y])) if g[y] else F(0)
    assert fwd==rev

# Omitting the mixture ratio would generally break detailed balance.
assert pi[0]*q[1] != pi[1]*q[0]
print("3 direct-vs-shared absolute moments exactly matched; detailed-balance and zero-weight guard passed")
