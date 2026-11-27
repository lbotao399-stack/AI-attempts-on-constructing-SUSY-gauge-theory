from fractions import Fraction as F
from itertools import product
from collections import Counter
import json
N=36; Vs=N**3; eta=F(1,12*N**4)
edges=Counter(); length=0
for target in product(range(N),repeat=3):
 x=[0,0,0]; p=0
 for j,t in enumerate(target):
  forward=t<=N//2; ticks=t if forward else N-t
  for _ in range(ticks):
   if forward:
    e=(tuple(x),j); x[j]=(x[j]+1)%N
   else:
    x[j]=(x[j]-1)%N; e=(tuple(x),j)
   edges[e]+=1; p+=1
 assert tuple(x)==target
 length=max(length,p)
congestion=max(edges.values())
assert (length,congestion)==(54,23328)
r=F(1,5); assert 4*r*r/(1-r*r)<F(21,50)**2
phase=(F(157,50)-F(21,50))/N
gap=phase**2/2-phase**4/24
time_coeff=F(6,5)*Vs
space_coeff=12*length*congestion
acc=min(gap/time_coeff,F(1,space_coeff))-eta
assert acc>F(1,800000000)
assert F(99,101)**2+F(20,101)**2==1 and F(20,101)<r
free_support={35,0,1,*range(9,16)}
assert not ({20,21}&free_support)
# Temporal AP branch signs and affine k-dependence with remote holonomy endpoints.
for t in set(range(N))-free_support:
 for d in (1,-1):
  for rev in (False,True):
   arr=[]
   for k in (10,12,14):
    a,b=(t,k) if rev else (k,t)
    j=d*(b-a)%N
    arr.append((N-1-j, (-1)**abs((a+d*j-b)//N)))
   assert len({s for _,s in arr})==1
   assert arr[0][0]+arr[2][0]==2*arr[1][0]
print(json.dumps(dict(N=N,Vs=Vs,all_but_anchor_holonomies=Vs-1,anchor_Haar_lo=str(r**3/6),
 temporal_gauge_Haar_variables=(N-1)*Vs,free_spatial_variables=26*3*Vs,
 max_path_hops=length,max_edge_uses=congestion,space_coefficient=space_coeff,
 temporal_gap_display=float(gap), accretive_lower_display=float(acc),
 raw_identity_all_holonomies=True, ambient_claim=False),indent=2))
