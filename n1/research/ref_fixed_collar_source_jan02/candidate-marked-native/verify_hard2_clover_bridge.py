from fractions import Fraction as F
from itertools import product,combinations
# exact a I+i b.Pauli: vector cross carries minus
def qmul(q,r):
 a,*v=q;b,*w=r
 cross=[v[1]*w[2]-v[2]*w[1],v[2]*w[0]-v[0]*w[2],v[0]*w[1]-v[1]*w[0]]
 return (a*b-sum(x*y for x,y in zip(v,w)),)+tuple(a*w[i]+b*v[i]-cross[i] for i in range(3))
def inv(q):return (q[0],)+tuple(-x for x in q[1:])
idq=(F(1),F(0),F(0),F(0))
def Q(*qs):
 r=idq
 for q in qs:r=qmul(r,q)
 return r
def conj(t,q):return Q(t,q,inv(t))
vals=[idq,(F(3,5),F(4,5),F(0),F(0)),(F(5,13),F(0),F(12,13),F(0)),(F(7,25),F(0),F(0),F(24,25))]
def step(x,i,k,N):return tuple((v+(k if j==i else 0))%N for j,v in enumerate(x))
def path(U,x,ls,N):
 r=idq
 for i,k in ls:
  if k<0:
   x=step(x,i,-1,N);r=qmul(r,inv(U.get((x,i),idq)))
  else:
   r=qmul(r,U.get((x,i),idq));x=step(x,i,1,N)
 return r,x
def face(U,x,i,j,si=1,sj=1,n=1,N=8):
 return path(U,x,[(i,si)]*n+[(j,sj)]*n+[(i,-si)]*n+[(j,-sj)]*n,N)[0]
def tree4(U,z,i,j,N):
 u=step(z,i,1,N);v=step(z,j,1,N);w=step(v,i,1,N)
 Ai=U.get((z,i),idq);Aj=U.get((z,j),idq);At=U.get((v,i),idq)
 return (conj(Ai,face(U,u,i,j,N=N)),face(U,z,i,j,N=N),
         conj(Q(Aj,At),face(U,w,i,j,N=N)),conj(Aj,face(U,v,i,j,N=N)))
def fermionlinks(U,N):
 V={}
 for x in product(range(N//2),repeat=4):
  z=tuple(2*v+1 for v in x)
  for i in range(4):V[x,i]=Q(U.get((z,i),idq),U.get((step(z,i,1,N),i),idq))
 return V
n=0
for N in (4,6,8):
 U={(z,i):vals[(sum((k+1)*v for k,v in enumerate(z))+2*i)%4] for z in product(range(N),repeat=4) for i in range(4)}
 V=fermionlinks(U,N)
 for x in [(0,0,0,0),(N//2-1,)*4,tuple((i+1)%(N//2) for i in range(4))]:
  z=tuple(2*v+1 for v in x)
  for i,j in combinations(range(4),2):
   for si,sj in product([1,-1],repeat=2):
    coarse=face(V,x,i,j,si,sj,N=N//2)
    fine=face(U,z,i,j,si,sj,n=2,N=N)
    assert coarse==fine
    # Rebase coarse orientation to ascending positive rectangle at lower corner.
    route=([(i,-1)]*2 if si<0 else [])+([(j,-1)]*2 if sj<0 else [])
    t,u=path(U,z,route,N)
    tiles=tree4(U,u,i,j,N)
    rect=Q(*tiles)
    assert rect==face(U,u,i,j,n=2,N=N)
    ori=conj(t,rect)
    assert coarse==(ori if si*sj==1 else inv(ori))
    # Each tile's adjoint by common rebase gives whole product of same order.
    assert Q(*(conj(t,p) for p in tiles))==ori
    n+=1
# Weak exact mismatch: unused transverse-even fine edge.
for N in (4,6,8):
 for x in [(0,0,0,0),(N//2-1,)*4]:
  z=tuple(2*v+1 for v in x)
  for i,j in combinations(range(4),2):
   m=10000;A=(F(m*m-1,m*m+1),F(2*m,m*m+1),F(0),F(0))
   U={(step(z,i,1,N),j):A}
   V=fermionlinks(U,N)
   assert all(q==idq for q in V.values())
   assert face(U,z,i,j,N=N)==A
   assert A[1]>0
   # All local fine plaquettes have at most that one link, at N>=4.
   assert 2*(1-A[0])<F(1,1000000)
print("PASS",n,"exact hard2 rectangle/ordered transported tile/seam identities; 36 strict weak mismatches invisible to all coarse links")
