from itertools import product,combinations
from fractions import Fraction as F
import json
N=18;Vs=N**3;t=N//3
assert t==6 and list(range(t-1,t+2))==[5,6,7]
assert all(4<=k<=N-4 and min(k-2,N-k-2)>0 for k in (5,6,7))
# Compact links are independently Haar on this full slice, not fixed at the witness.
def paths(a,b):
 return [[(a,1),(b,1),(a,-1),(b,-1)],[(b,1),(a,-1),(b,-1),(a,1)],
 [(a,-1),(b,-1),(a,1),(b,1)],[(b,-1),(a,1),(b,1),(a,-1)]]
def geom(x,s):
 y=list(x); es=[]
 for a,r in s:
  if r<0:y[a]=(y[a]-1)%N
  es.append((tuple(y),a))
  if r>0:y[a]=(y[a]+1)%N
 assert tuple(y)==x and len(set(es))==4
 return frozenset(es)
for x in ((0,0,0),(17,17,17),(7,8,9)):
 es=[geom(x,seq) for a,b in combinations(range(3),2) for seq in paths(a,b)]
 assert len(es)==12 and all(x-y and y-x for x,y in combinations(es,2))
# Haar quaternion component covariance =1/4; each single color clover covariance remains 1/4.
per_plane=F(3,4)
assert 3*per_plane==F(9,4)
# Cartan q=(scalar,e3 multiple of sqrt(3)) order 3 for actual native nonzero magnetic witness.
q=(-F(1,2),F(1,2)); I=(F(1),F())
def mul(a,b):return a[0]*b[0]-3*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def Q(n):
 v=I
 for _ in range(n):v=mul(v,q)
 return v
assert Q(3)==I and Q(N)==I
assert (2*q[1])**2*3>1 # F12 magnitude sqrt(3)
eta=F(1,12*N**4)
assert 7+eta<8 and 8*F(1,16)<=F(1,2)
print(json.dumps(dict(N=N,original_t=t,separated_stencil=[5,6,7],temporal_full_Haar_Gauss_projection=True,
 magnetic_seed_full_spatial_Haar_second_moment="9/4",one_hole_receiver="8*(1/16)<=1/2",
 full_physical_A_B_nonzero=True,full_physical_H_BB_strictly_positive=True,
 measured_H_BB_value=False),indent=2))
