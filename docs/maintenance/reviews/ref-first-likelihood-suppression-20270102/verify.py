from fractions import Fraction as F
from itertools import product
cnt=0
# Exact original suppression before intact default expansion.
for D,vals,required in product([F(0),F(1),F(2,5)],product([F(0),F(1),F(3)],repeat=3),product([False,True],repeat=3)):
 if D and any(not h and v!=1 for v,h in zip(vals,required)):continue
 def prod_(xs):
  q=F(1)
  for x in xs:q*=x
  return q
 suppress=[v if h else F(1) for v,h in zip(vals,required)]
 assert D*prod_(vals)==D*prod_(suppress);cnt+=1
# If one uses the unsuppressed expansion after suppression,
# one changes the individual selected activity off intact sector.
ell=F(3)
assert (F(1)+(ell-1))!=1
# Physical projection 2 then centered L on a periodic ring:
# a raw unit step moves parent at most one, even across seam.
for L in (3,5,7):
 M=5;n=2*L*M
 def mid(x):return ((x-1)//2)%(L*M)
 def coarse(x):return ((mid(x)+(L-1)//2)//L)%M
 def dist(x,y):return min((x-y)%M,(y-x)%M)
 for x in range(n):
  assert dist(coarse(x),coarse((x+1)%n))<=1;cnt+=1
 for y in range(M):
  assert coarse((2*L*y+1)%n)==y;cnt+=1
# Original true raw tag root H1 support: projected actual
# seed vertex within r implies required; contrapositive no
# selected nondefault face belongs to actual proof patch.
for r in (1,2,3):
 M=7;dist=lambda x,y:min((x-y)%M,(y-x)%M)
 for seeds in product([False,True],repeat=M):
  for y in range(M):
   req=any(seeds[x] and dist(x,y)<=r for x in range(M))
   patch=[x for x in range(M) if dist(x,y)<=r]
   if not req:assert not any(seeds[x] for x in patch);cnt+=1
print('PASS',cnt,'H1 intact product and physical patch/parent checks')
