"""Exact path and shift identities, and independent numerical flat mode/minor checks."""
from verify_hard2_clover_bridge import *
import numpy as np
from math import pi
import random
random.seed(345)
# Axial tree/root gauge: exact transport of stored links.
N=4
U={(x,i):vals[(sum((k+1)*v for k,v in enumerate(x))+2*i)%4] for x in product(range(N),repeat=4) for i in range(4)}
z=(0,0,0,0)
def canon(x):return [(i,1) for i,v in enumerate(x) for _ in range(v)]
g={x:path(U,z,canon(x),N)[0] for x in product(range(N),repeat=4)}
W={(x,i):Q(g[x],U[x,i],inv(g[step(x,i,1,N)])) for x,i in U}
for x in g:assert path(W,z,canon(x),N)[0]==idq
L=[path(W,z,[(i,1)]*N,N)[0] for i in range(4)]
def qsub(a,b):return tuple(x-y for x,y in zip(a,b))
def qadd(a,b):return tuple(x+y for x,y in zip(a,b))
zero=(F(0),)*4
# Compare two positive direction words via exact ordered plaquette swap sum.
def compare(A,B):
 cur=A[:];out=zero;count=0
 for k,d in enumerate(B):
  j=cur.index(d,k)
  while j>k:
   a,b=cur[j-1:j+1];assert a!=b
   T,x=path(W,z,[(i,1) for i in cur[:j-1]],N)
   S,y=path(W,x,[(b,1),(a,1)]+[(i,1) for i in cur[j+1:]],N)
   out=qadd(out,Q(T,qsub(face(W,x,a,b,N=N),idq),S))
   cur[j-1:j+1]=[b,a];j-=1;count+=1
 assert cur==B
 return out,count
nt=0
for x,i in W:
 A=[j for j,v in enumerate(x) for _ in range(v)]+[i]
 y=step(x,i,1,N)
 B=([i]*N if x[i]==N-1 else [])+[j for j,v in enumerate(y) for _ in range(v)]
 diff,n=compare(A,B)
 assert diff==qsub(W[x,i],L[i] if x[i]==N-1 else idq)
 assert n<=(6*N*N if x[i]==N-1 else 3*N)
 nt+=1
for i,j in combinations(range(4),2):
 diff,n=compare([i]*N+[j]*N,[j]*N+[i]*N)
 assert diff==qsub(Q(L[i],L[j]),Q(L[j],L[i])) and n==N*N
# Exact affected plaquette formula; root seam shift depends on unchanged L_1.
# Test fixed R then inverse and unchanged reference axis (algebra independent of n).
R=vals[1]
W2={(x,i):Q(R,u) if i==0 and x[0]==N-1 else u for (x,i),u in W.items()}
assert path(W2,z,[(1,1)]*N,N)[0]==L[1]
assert {(x,i):Q(inv(R),u) if i==0 and x[0]==N-1 else u for (x,i),u in W2.items()}==W
nshift=0
for x in g:
 for i,j in combinations(range(4),2):
  P=face(W,x,i,j,N=N);P2=face(W2,x,i,j,N=N)
  if i==0 and x[0]==N-1:
   other=W[x,j]
   assert P2==Q(R,P,other,inv(R),inv(other))
   nshift+=1
  else:assert P2==P
print("PASS",nt,"exact axial near-flat path identities; six commutator tilings;",nshift,"affected seam plaquette identities")
# Flat spectrum: joint phases from actual AP winding of neutral,+,- adjoint color.
# Use Wilson w=-1+sum(1-cos p), sigma^2=(1+w/r)/2, stable near zero.
def sigma(p):
 w=-1+np.sum(1-np.cos(p),axis=-1);ss=np.sum(np.sin(p)**2,axis=-1);rr=np.sqrt(w*w+ss)
 return np.sqrt(np.where(w<0,ss/(2*rr*(rr-w)+1e-300),(1+w/rr)/2))
def spec(N,th):
 k=np.array(list(product(range(N),repeat=4)))
 ps=[(2*pi*k+pi+j*2*np.array(th))/N for j in [0,1,-1]]
 out=[]
 for color,p in enumerate(ps):
  p=(p+pi)%(2*pi)-pi
  q=sigma(p)
  assert np.all(q+1e-13>=np.minimum(1/np.sqrt(2),np.linalg.norm(p,axis=-1)/(13*pi)))
  assert np.count_nonzero(np.linalg.norm(p,axis=-1)<pi/(2*N))<=(0 if color==0 else 1)
  out.extend(np.repeat(q,4))
 return np.sort(np.array(out))
cases=0
for N in range(2,10):
 for j in range(6):
  D=0.002
  th=np.array([random.choice([-1,1])*pi/2+random.uniform(-2,2)*D for _ in range(4)])
  a=spec(N,th);b=spec(N,th+np.array([8*D,0,0,0]))
  assert max(a[:8])<=5*D/N and min(b)>=D/(13*pi*N)
  assert a[8]>=1/(26*N) and b[8]>=1/(26*N)
  m=D/N;sm=np.sqrt(m*m+(1-m*m)*a*a)
  assert np.max(sm[:8]/b[:8])<30
  cases+=1
  far=np.array([0,0,0,0]) if j<3 else np.array([0.2,-1.4,1.1,2.6])
  a=spec(N,far);assert a[0]>=D/(13*pi*N) and a[8]>=1/(26*N)
  cases+=1
# Direct gamma singular spectrum consistency for random real p.
I=1j
gam=[np.array([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),np.array([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),np.array([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),np.array([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
for k in range(64):
 p=np.array([random.uniform(-pi,pi) for i in range(4)])
 Wp=(-1+sum(1-np.cos(p)))*np.eye(4)+1j*sum(np.sin(p[i])*gam[i] for i in range(4))
 r=np.sqrt(np.trace(Wp.conj().T@Wp).real/4)
 Dp=(np.eye(4)+Wp/r)/2
 assert np.max(abs(np.linalg.svd(Dp,compute_uv=False)-sigma(p)))<1e-12
print("PASS",cases,"independent neutral,+,- AP flat mode grids; 64 literal gamma singular checks")
# Principal minor singular bound for random real skew matrices, Pf obtained by determinant.
nminor=0
for d in [4,6,8,10]:
 for _ in range(20):
  a=np.random.default_rng(random.randrange(2**32)).normal(size=(d,d))
  A=a-a.T;A/=max(1,np.linalg.norm(A,2));ss=np.linalg.svd(A,compute_uv=False)
  for k in range(0,d+1,2):
   ids=np.array(random.sample(range(d),d-k),dtype=int)
   M=A[np.ix_(ids,ids)]
   minor=np.sqrt(abs(np.linalg.det(M)))
   m=.13
   sm=np.sqrt(m*m+(1-m*m)*ss*ss)
   assert minor<=np.sqrt(np.prod(sm))*m**(-k/2)+1e-10
   nminor+=1
print("PASS",nminor,"independent massive singular principal minor majorants")
