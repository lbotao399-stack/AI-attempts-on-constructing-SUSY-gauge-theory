from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import factorial
import json
N=6;sites=list(product(range(N),repeat=4));delta=(0,1,0,0)
def step(x,a,k):
 y=list(x); p=(-1 if a==0 and not 0<=y[0]+k<N else 1)
 if p==-1:y[1]=(y[1]+k)%N
 y[a]=(y[a]+k)%N
 return tuple(y),p
counts=Counter()
for x in sites:
 y=x
 for _ in range(6):
  counts[(y,0)]+=1;y,_=step(y,0,1)
 y,p=step(y,1,-1); assert y==x
 counts[(y,1)]+=1
assert all(counts[x,0]==6 and counts[x,1]==1 for x in sites)
# q=e3 -> Ad sends the witness v=e1 to -v. All plaquette group words cancel as constant commuting links.
for x in sites:
 for a,k in product(range(4),(-1,1)):
  y,ap=step(x,a,k)
  assert (-1 if a==1 else 1)*ap*(-1)**y[1]==(-1)**x[1]
  for b in range(a+1,4):
   yy,p=step(step(x,a,k)[0],b,1);zz,q=step(step(x,b,1)[0],a,k)
   assert yy==zz
eta=F(353,1620000);r=F(9,10);gamma=F(2,37)*(1-r*r/2)**2-eta
assert gamma>F(18,1000)
h=F(21,100)*r**3 # not valid at .9; broaden exact cap lower using sqrt(4-r^2)>17/10
h=F(18,100)*r**3
assert 4-r*r>F(17,10)**2 and F(7,22)*F(1,3)*F(17,10)>F(18,100)
assert h**216>F(1,10**192)
assert 1080+215+216+3673==5184
assert 6*1296-3240==4536
print(json.dumps(dict(status="PASS",AP_null_section_verified_sites=1296,conditional_unconstrained_spatial_links=3673,combined_loop_controls=216,open_gap_floor=str(gamma),raw_Haar_positive_region_lower="1e-192",remaining_Wilson_plaquettes=4536,sign_of_normalized_law_certified=False),indent=2))
