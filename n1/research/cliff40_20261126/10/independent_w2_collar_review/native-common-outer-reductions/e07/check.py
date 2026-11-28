from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from hashlib import sha256
import argparse,json
ap=argparse.ArgumentParser();ap.add_argument('ward',type=Path);ap.add_argument('gauge',type=Path);a=ap.parse_args()
for p,h in [(a.ward,'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'),(a.gauge,'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')]:
 assert sha256(p.read_bytes()).hexdigest()==h
N=6; xyz=list(product(range(N),repeat=3));sites=list(product(range(N),repeat=4));V=len(sites)
links=[(x,k) for x in sites for k in range(4)]
idx={e:i for i,e in enumerate(links)}
raw={e:(-1 if (idx[e]*73+idx[e]//29)%11<5 else 1) for e in links}
def mv(s,k,j):
 v=list(s);v[k]+=1;q,r=divmod(v[0],N);v[0]=r;v[1]+=q*j
 return tuple(x%N for x in v)
tree={(x,1) for x in xyz if x[0]<5}|{(x,2) for x in xyz if x[0]==0 and x[1]<5}|{(x,3) for x in xyz if x[:2]==(0,0) and x[2]<5}
assert len(tree)==215
at={(0,0,0):1}
while len(at)<216:
 for x,k in tree:
  y=mv((0,*x),k,0)[1:]
  if x in at:at[y]=at[x]*raw[((0,*x),k)]
assert len(at)==216
g={(0,*x):at[x] for x in xyz}
for t in range(5):
 for x in xyz:
  v=(t,*x);g[(t+1,*x)]=g[v]*raw[(v,0)]
def pla(s,i,k,j):
 return [(s,i),(mv(s,i,j),k),(mv(s,k,j),i),(s,k)]
def mul(xs):
 out=1
 for x in xs:out*=x
 return out
ss=sets=None
for j in range(6):
 f={e:raw[e]*g[e[0]]*g[mv(e[0],e[1],j)] for e in links}
 assert all(f[(x,0)]==1 for x in sites if x[0]<5)
 assert all(f[((0,*x),k)]==1 for x,k in tree)
 spatial={e:f[e] for e in links if e[1]!=0}
 if ss is not None:assert spatial==ss
 else:ss=spatial
 for x in sites:
  for i,k in combinations(range(4),2):
   p=pla(x,i,k,j)
   assert mul(raw[e] for e in p)==mul(f[e] for e in p)
   if i==0 and x[0]==5:
    h1,h2=p[0],p[-2]
    assert h1[1]==h2[1]==0 and h1[0][0]==h2[0][0]==5
    assert h2[0]==mv(x,k,0)
    assert p[1][0]==(0,(x[1]+j)%6,x[2],x[3])
 assert sum(e[1]==0 and e[0][0]==5 for e in links)==216
assert 3*V-215==3673 and V*12==15552
assert F(5,2)**2>5 # 1-cos(pi/5)>1/8
# Skew Schur marked cutoff algebra including S singular but Pf*inverse nonzero.
def cofactor(A,i,j):
 if i==j:return F(0)
 if i>j:return -cofactor(A,j,i)
 k,l=[k for k in range(4) if k not in [i,j]]
 return (-1)**(i+j)*A[k][l]
b=F(3);c=[[F(1),F(2)],[F(3),F(4)]];det=c[0][0]*c[1][1]-c[0][1]*c[1][0]
Bi=[[F(0),-1/b],[1/b,F(0)]]
K=[[sum(Bi[i][j]*c[j][k] for j in range(2)) for k in range(2)] for i in range(2)]
for d in (F(4),det/b):
 A=[[0,b,*c[0]],[-b,0,*c[1]],[-c[0][0],-c[1][0],0,d],[-c[0][1],-c[1][1],-d,0]]
 s=d-det/b;assert b*s==b*d-det
 # Pf(S) S^-1 is [0,-1;1,0] with either sign of S, also at S singular by continuation.
 P=[[0,-1],[1,0]]
 for i,k in product(range(2),repeat=2):
  assert cofactor(A,i,k+2)==-b*sum(K[i][l]*P[l][k] for l in range(2))
print(json.dumps(dict(exact_geometry=dict(all_twists=6,plaquettes_per_twist=7776,raw_center=5184,internal_temporal_fixed=1080,spatial_tree_fixed=215,spatial_center_remaining=3673,seam_Ising_spins=216,seam_Ising_edges=648),maj_interior_dim=10368,maj_boundary_dim=5184,Dirichlet_W_lower='1/8',tested_Pf_cofactor_at_singular=True,thermal_weight_inputs_needed=['M0','Re M1','Re M2','M3'],actual_phase_dominance='UNKNOWN')))
