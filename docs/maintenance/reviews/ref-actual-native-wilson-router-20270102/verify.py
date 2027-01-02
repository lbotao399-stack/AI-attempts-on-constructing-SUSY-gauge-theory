from itertools import product
from random import Random
import numpy as np
rng=Random(20270102)
# Exact signed integer arithmetic. Small spin/color dimensions are diagnostic.
def step(x,i,N):
 y=list(x);y[i]=(y[i]+1)%N;return tuple(y)
def node(x,N):return tuple((2*a+1)%(2*N) for a in x)
def child(x,i,b,N):
 return (node(x,N) if b else step(node(x,N),i,2*N),i)
def build(N,U,V):
 sites=list(product(range(N),repeat=4))
 idx={x:k for k,x in enumerate(sites)}
 # 2-spin 2-col diagnostic, matrices exact integers
 spin=[np.array([[0,1],[1,0]],dtype=np.int64),np.array([[0,-1],[1,0]],dtype=np.int64),
       np.array([[1,0],[0,-1]],dtype=np.int64),np.array([[0,1],[-1,0]],dtype=np.int64)]
 grading=np.array([[1,0],[0,-1]],dtype=np.int64)
 def insert(H,x,y,A):
  k,l=idx[x]*4,idx[y]*4;H[k:k+4,l:l+4]+=A
 def localH(H,x,y,i,F):
  insert(H,x,y,np.kron(grading@(spin[i]-np.eye(2,dtype=np.int64)),F))
  insert(H,y,x,np.kron(grading@(-spin[i]-np.eye(2,dtype=np.int64)),F.T))
 H=np.zeros((4*len(sites),4*len(sites)),dtype=np.int64)
 D={}
 for x in sites:
  for i in range(4):
   y=step(x,i,N);e1=child(x,i,1,N);e2=child(x,i,0,N);sig=-1 if x[i]==N-1 else 1
   u1,u2=U[e1],U[e2];v1,v2=V[e1],V[e2]
   localH(H,x,y,i,2*sig*(u1@u2-v1@v2))
   C1=(u1-v1)@(u2+v2); C2=(u1+v1)@(u2-v2)
   assert np.array_equal(C1.T,(u2.T+v2.T)@(u1.T-v1.T))
   assert np.array_equal(C2.T,(u2.T-v2.T)@(u1.T+v1.T))
   for e,A in [(e1,C1),(e2,C2)]:
    if e not in D:D[e]=np.zeros_like(H)
    localH(D[e],x,y,i,sig*A)
 assert np.array_equal(H,sum(D.values(),np.zeros_like(H)))
 for e,K in D.items():
  if np.array_equal(U[e],V[e]): assert not np.any(K)
 return len(D)
checks=0
for N in [1,2]:
 edges=list(product(product(range(2*N),repeat=4),range(4)))
 for _ in range(10):
  U={e:np.array([[rng.randrange(-2,3) for _ in range(2)] for _ in range(2)],dtype=np.int64) for e in edges}
  V={e:a.copy() if rng.randrange(2) else np.array([[rng.randrange(-2,3) for _ in range(2)] for _ in range(2)],dtype=np.int64) for e,a in U.items()}
  checks+=build(N,U,V)
print('PASS',checks,'exact literal hard-child defect checks (native seam, including periodic coincidences)')
