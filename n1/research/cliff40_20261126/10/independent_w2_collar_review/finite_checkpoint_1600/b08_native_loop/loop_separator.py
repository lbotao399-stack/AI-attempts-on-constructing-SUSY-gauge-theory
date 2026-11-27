from fractions import Fraction as F
from itertools import product,combinations
from math import factorial
from collections import Counter
import json
L=6;pts=list(product(range(L),repeat=4))
def step(x,a):
 y=list(x);y[a]=(y[a]+1)%L;return tuple(y)
pins={((0,0,0,0),0):0,((0,1,0,0),0):1,((0,1,1,0),0):2,((0,0,1,0),0):3}
twist=((0,0,0,0),1)
solo=Counter();pair=Counter();flipped=[]
for x in pts:
 for a,b in combinations(range(4),2):
  es=((x,a),(step(x,a),b),(step(x,b),a),(x,b))
  ids=tuple(sorted(pins[y] for y in es if y in pins))
  if not ids:continue
  if len(ids)==1:solo[ids[0]]+=1
  elif len(ids)==2:pair[ids]+=1
  else:raise AssertionError
  if twist in es:flipped.append(ids)
assert solo=={i:4 for i in range(4)} and pair=={(0,1):1,(1,2):1,(2,3):1,(0,3):1}
assert flipped==[(0,1)]
unmarked=F(1,4)**3
marked=F(1,4)**2*(4*F(1,12)**2)
assert unmarked==F(1,64) and marked==F(1,576)
T=4*F(8**201,factorial(201))/(1-F(8,202))
assert T<F(1,10**190)
def zz(h,N=180):
 u=sum(v*v for v in h)/4
 assert u<=576
 A=F(1);S=A
 for n in range(1,N+1): A*=u/F(n*(n+1));S+=A
 R=A*u/F((N+1)*(N+2))/(1-u/F((N+2)*(N+3)))
 return S,S+R
r=(F(3,5),F(4,5),F(0),F(0));s=(F(3,5),F(0),F(4,5),F(0));e=(F(1),F(0),F(0),F(0))
plus=tuple(32*x+8*(y+z) for x,y,z in zip(e,r,s))
minus=tuple(32*x+8*(-y+z) for x,y,z in zip(e,r,s))
u,v=zz(plus); x,y=zz(minus)
rat=(u/y,v/x);assert rat[0]>1
print(json.dumps(dict(native_shared_cycle=sorted(pair),sole_flipped_shared_pair=flipped[0],
 solo_counts=dict(solo),loop_moment=str(unmarked),two_native_R00_loop_moment=str(marked),
 local_unmarked_frustration_difference_lower='128 exp(-160) > 128·10^-80',
 shared_exp_all_edges_degree200_absolute_error_upper='10^-190',
 strict_conditional_ratio_Z_all_plus_over_frustrated_rounded=list(map(float,rat)),
 scope='fixed spatial spectator boundary, four-link loop only; no marked sign or full integral'),indent=2))
