from itertools import product
from fractions import Fraction as F
import json
N=6
space=list(product(range(N),repeat=3))
tau={x:((x[0]+1)%N,x[1],x[2]) for x in space}
cycles=set();seen=set()
for x in space:
 if x in seen:continue
 y=x;c=[]
 while y not in seen:c.append(y);seen.add(y);y=tau[y]
 assert y==x and len(c)==6;cycles.add(tuple(c))
assert len(cycles)==36
rank=2*2*3*(len(space)-len(cycles))
assert rank==2160
plaquettes=3*len(space);assert plaquettes==648 and 8*2*plaquettes==10368
def pf(A):
 n=len(A)
 if n==0:return 1
 return sum((-1)**(j+1)*A[0][j]*pf([[A[i][k] for k in range(1,n) if k!=j] for i in range(1,n) if i!=j]) for j in range(1,n))
# On skew singular A=diag(0J,2J), compressed U J U^T changes the first pair.
for x in (0,3,-3):
 A=[[0,x,0,0],[-x,0,0,0],[0,0,0,2],[0,0,-2,0]]
 U=[[1,0],[0,1],[0,0],[0,0]]
 for v in (F(1,7),F(2,5),F(-1,3)):
  Jinv=[[0,-1/v],[1/v,0]]
  M=[row+u for row,u in zip(A,U)]+[[ -U[i][j] for i in range(4)]+Jinv[j] for j in range(2)]
  assert pf(M)/pf(Jinv)==2*(x+v)
 R=[[0]*4 for _ in range(4)];R[0][1]=1
 def mark(A,t): return [[A[i][j]+t*(R[i][j]-R[j][i]) for j in range(4)] for i in range(4)]
 assert pf(mark(A,1))-pf(mark(A,0))==2
print(json.dumps(dict(status='PASS',spatial_translation_cycle_count=len(cycles),native_odd_twist_full_skew_update_rank=rank,raw_native_BB_source_rank_cap=4,raw_native_BB_skew_mark_rank_cap=8,changed_native_Wilson_plaquettes=plaquettes,relative_gauge_log_factor_abs_cap=10368,singular_base_bordered_Pf_test=True,actual_BB_sign_established=False),indent=2))
