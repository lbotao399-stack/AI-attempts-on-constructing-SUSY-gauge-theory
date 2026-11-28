from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import prod,isqrt
import importlib.util,json,itertools
import numpy as np
from scipy.linalg import qr
src=Path('middle-reduction.py')
assert sha256(src.read_bytes()).hexdigest()=='13c02100a05a60dc9e97fb095b70b2da576d867fe01b44b221e3a782378cc4f2'
assert sha256(Path('broad-marked-plan.json').read_bytes()).hexdigest()=='b67c93990f2d2a6addf561554e72560b6c22ebd1c2d8897769ea7e9abcb0baf6'
assert sha256(Path('allw-bank.jsonl').read_bytes()).hexdigest()=='dedac4073d3d759760a4716e21820e0153336618660f443c5a5d3f33aece3d49'

expected=Path('middle-reduction.pinned.sha256').read_text().strip()
assert sha256(Path('middle-reduction.json').read_bytes()).hexdigest()==expected
spec=importlib.util.spec_from_file_location('midplan',src);A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
M=json.loads(Path('middle-reduction.json').read_text())
B=[json.loads(x) for x in Path('allw-bank.jsonl').read_text().splitlines()]
plan=json.loads(Path('broad-marked-plan.json').read_text())
n0=np.array(M['nodes_int'])
nb=np.array([b['point_numerators_den16'] for b in B])
inbank={tuple(x) for x in nb}
assert len(inbank)==8
Z=np.unique(np.vstack([A.candidate(),n0]),axis=0)
def squarec(P):
 x,a,y,b,d=map(int,P)
 return F((256-x*x-a*a)*(256-y*y-b*b)-(16*d)**2,16**4)
Z=np.array([u for u in Z if squarec(u)>=F(1,64) or tuple(u) in inbank])
assert all(squarec(x)>0 for x in Z)
def basis(e,v):
 U=set()
 for i,j,k,l,e1,m,u,v1 in plan['feature_order']:
  if e1==e and v1==v:U.add((i,j,k,l,m))
 return sorted(U)
def matrix(P,E):
 return np.array([[F(prod(int(x)**p for x,p in zip(z,e)),16**sum(e)) for e in E] for z in P],dtype=object)
def condition(P,E):
 T=matrix(P,E)
 V=np.array(T,dtype=float)
 R0=np.linalg.inv(V)
 R=[[F(float(a)) for a in row] for row in R0]
 D=max(x.denominator for row in R for x in row)
 Z=np.array([[int(x*D) for x in row] for row in R],dtype=object)
 ex=[16**sum(q) for q in E];K=np.array([[int(z*d) for z,d in zip(v,ex)] for v in T],dtype=object)
 W=Z@K
 ep=max(sum(F(abs(int(z)-int(i==j)*D*ex[j]),D*ex[j]) for j,z in enumerate(row)) for i,row in enumerate(W))
 assert ep<F(1,10**6)
 ro=max(sum(map(abs,row)) for row in R)/(1-ep)
 vr=max(sum(map(abs,row)) for row in T)
 return ep,ro,vr*ro
def choose(e,v,E):
 n=len(E)
 if (e,v)==(0,0):
  assert len(n0)==n and inbank.issubset(set(map(tuple,n0)))
  return n0
 cand=np.array([x for x in Z if tuple(x) not in inbank])
 def V(x):
  return np.stack([np.prod((x/16.)**e,axis=1) for e in E],axis=1)
 vc, vb=V(cand),V(nb)
 scl=np.sqrt(np.sum(vc**2,axis=0)+np.sum(vb**2,axis=0))
 Vc,Vb=vc/scl,vb/scl
 Q,R=qr(Vb.T,mode='full',pivoting=False)
 assert np.min(abs(np.diag(R[:8])))>1e-9
 a=np.einsum('ji,jk->ik',Q[:,8:],Vc.T,optimize=False)
 _,_,I=qr(a,mode='economic',pivoting=True)
 return np.vstack([nb,cand[I[:n-8]]])
S=[]
for e,v in itertools.product(range(2),repeat=2):
 E=basis(e,v);T=choose(e,v,E)
 ep,z,c=condition(T,E)
 least=min(squarec(t) for t in T)
 assert inbank.issubset(set(map(tuple,T)))
 S.append(dict(c_parity=e,axis_parity=v,node_count=len(T),selected_nodes_den16=T.tolist(),monomials=E,
  exact_dyadic_inverse_residual_inf=str(ep),certified_inv_infinity_norm_upper=str(z),certified_condition_infty_upper=str(c),cond_upper_display=float(c),
  c_abs_sq_exact_min=str(least),reused_first_bank_exact_nodes=8))
def inv_small(X):
 A=[[F(x) for x in row]+[F(i==j) for j in range(len(X))] for i,row in enumerate(X)]
 for i in range(len(A)):
  j=next(j for j in range(i,len(A)) if A[j][i]);A[j],A[i]=A[i],A[j]
  z=A[i][i];A[i]=[x/z for x in A[i]]
  for j in range(len(A)):
   if j!=i:
    q=A[j][i];A[j]=[a-q*b for a,b in zip(A[j],A[i])]
 return [u[len(A):] for u in A]
EE=[[F(1),z*z,z**4] for z in [F(0),F(3,5),F(1)]]
OO=[[z*t,z**3*t] for z,t in [(F(3,5),F(4,5)),(F(5,13),F(12,13))]]
angle=[]
for X in [EE,OO]:
 Y=inv_small(X)
 e=max(sum(map(abs,t)) for t in Y)
 angle.append(dict(matrix=[[str(v) for v in row] for row in X],exact_inverse=[[str(v) for v in row] for row in Y],infinity_gain=str(e)))
for x in S:
 m=F(x['certified_inv_infinity_norm_upper']);m*=F(angle[x['axis_parity']]['infinity_gain'])
 if x['c_parity']:
  # strict proved sqrt lower for extraction factor 1/c
  u=F(x['c_abs_sq_exact_min']);C=1<<120
  sqrtlo=F(isqrt(u.numerator*C*C//u.denominator),C)
  m/=sqrtlo
 x['tensor_maximum_node_radius_amplification_upper_display']=float(m)
print(json.dumps(dict(status='CERTIFIED_REAL_710_TENSOR_INTERPOLATION_MATRICES_NOT_MARK_VALUES', angular_factors=angle,blocks=S,
  coefficient_count=sum(a['node_count']*(3-a['axis_parity']) for a in S),requires_native_full_rest=True)))
