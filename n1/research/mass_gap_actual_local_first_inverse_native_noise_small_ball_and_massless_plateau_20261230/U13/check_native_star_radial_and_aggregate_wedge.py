"""Exact finite algebra tests for raw-star radial factor and disjoint ANOVA wedges.
The signed-permutation adjoint twirl is a moment regression, not a model for the
actual continuous radial law or physical conditional occurrence.
"""
from fractions import Fraction as F
from itertools import permutations, product, combinations
import numpy as np
import random
random.seed(1716)

def qm(a,b):
 x,u=a[0],a[1:];y,v=b[0],b[1:]
 return (x*y-sum(i*j for i,j in zip(u,v)),x*v[0]+y*u[0]+u[1]*v[2]-u[2]*v[1],x*v[1]+y*u[1]+u[2]*v[0]-u[0]*v[2],x*v[2]+y*u[2]+u[0]*v[1]-u[1]*v[0])
def qi(a):return (a[0],-a[1],-a[2],-a[3])
def unitq():
 v=[F(random.randint(-3,3),5) for _ in range(3)]; n=sum(x*x for x in v);return ((1-n)/(1+n),*(2*x/(1+n) for x in v))
checks=0
for _ in range(100):
 g=unitq();Rs=[(F(1),F(0),F(0),F(0))]+[unitq() for j in range(7)];Qs=[unitq() for j in range(8)]
 U=[qm(g,r) for r in Rs]; C=tuple(sum(qm(r,qi(q))[i] for r,q in zip(Rs,Qs)) for i in range(4))
 assert tuple(sum(qm(u,qi(q))[i] for u,q in zip(U,Qs)) for i in range(4))==qm(g,C)
 assert all(qm(qi(g),u)==r for u,r in zip(U,Rs));checks+=9
rots=[]
for perm in permutations(range(3)):
 parity=(-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
 for signs in product((-1,1),repeat=3):
  if parity*signs[0]*signs[1]*signs[2]==1:
   R=np.zeros((3,3),dtype=np.int64)
   for i,j in enumerate(perm):R[i,j]=signs[i]
   rots.append(R)
rots=np.array(rots);assert len(rots)==24 and np.all(rots.sum(0)==0)
flat=rots.reshape(24,9);assert np.array_equal(flat.T@flat,8*np.eye(9,dtype=np.int64));checks+=2
# 3 disjoint site variables, exact uniform 24-point twirl; integer wedge coordinates.
for seed in range(6):
 rng=np.random.default_rng(seed); mats=[rng.integers(-2,3,size=(5,3),dtype=np.int64) for z in range(3)];vs=[rng.integers(-2,3,size=3,dtype=np.int64) for z in range(3)];ws=[rng.integers(-2,3,size=3,dtype=np.int64) for z in range(3)]
 v=[np.einsum('ij,kjl,l->ki',M,rots,x) for M,x in zip(mats,vs)];w=[np.einsum('ij,kjl,l->ki',M,rots,x) for M,x in zip(mats,ws)]
 ij=np.array(list(combinations(range(5),2)))
 def wedge(a,b):return a[...,ij[:,0]]*b[...,ij[:,1]]-a[...,ij[:,1]]*b[...,ij[:,0]]
 pairs=[(0,1),(0,2),(1,2)]; mixed=[]
 for z,t in pairs:
  x=wedge(v[z][:,None,:],w[t][None,:,:])+wedge(v[t][None,:,:],w[z][:,None,:]);assert np.all(x.sum(0)==0) and np.all(x.sum(1)==0)
  dim=[1,1,1,10];dim[z]=dim[t]=24;mixed.append(np.broadcast_to(x.reshape(dim),(24,24,24,10)));checks+=2
 for a,b in combinations(mixed,2):assert int(np.sum(a*b))==0;checks+=1
 # Orthogonal single-site and constant pieces add a nonnegative norm.
 vv=v[0][:,None,None,:]+v[1][None,:,None,:]+v[2][None,None,:,:];ww=w[0][:,None,None,:]+w[1][None,:,None,:]+w[2][None,None,:,:]
 full=wedge(vv,ww);sum_m=sum(mixed);assert int(np.sum(full*full))>=sum(int(np.sum(x*x)) for x in mixed);assert int(np.sum((full-sum_m)*sum_m))==0;checks+=2
print(f'{checks} exact rational quaternion and integer adjoint-twirl ANOVA orthogonality checks passed; finite algebra only.')
