"""Exact geometry for weak coarse plaquette conditional source."""
from verify_hard2_clover_bridge import *
from verify_hard2_flat_conditional import active_set,root_bits
from collections import Counter
# arbitrary noncommuting coarse V, including winding.
def bar(Ucoarse,N):
 ans={}
 for z in product(range(N),repeat=4):
  r,b=root_bits(z,N);x=tuple((j-1)//2 for j in r)
  for i in range(4):
   ans[z,i]=Ucoarse.get((x,i),idq) if b[i] else idq
 return ans
def pathword(U,r,dirs,N):return path(U,r,[(i,1) for i in dirs],N)[0]
def qsub(a,b):return tuple(x-y for x,y in zip(a,b))
def qadd(a,b):return tuple(x+y for x,y in zip(a,b))
zero=(F(0),)*4
nf=ns=0
N=4
V={(x,i):vals[(sum((k+1)*v for k,v in enumerate(x))+2*i)%4] for x in product(range(N//2),repeat=4) for i in range(4)}
B=bar(V,N)
assert fermionlinks(B,N)==V
for z in product(range(N),repeat=4):
 r,b=root_bits(z,N);x=tuple((j-1)//2 for j in r)
 for i,j in combinations(range(4),2):
  p=face(B,z,i,j,N=N)
  assert p==(face(V,x,i,j,N=N//2) if b[i] and b[j] else idq)
  nf+=1
_,tree,forced,active=active_set(N)
U=B.copy()
for z,i in active:U[z,i]=qmul(vals[(sum(z)+i)%4],B[z,i])
assert fermionlinks(U,N)==V
# Exact path adjacent swap identity including suffix and all transported V.
for x,i in sorted(active):
 r,b=root_bits(x,N);y=step(x,i,1,N);s,c=root_bits(y,N)
 A=[j for j,k in enumerate(b) if k]+[i]
 D=([i,i] if b[i] else [])+[j for j,k in enumerate(c) if k]
 assert pathword(U,r,A,N)==U[x,i]
 assert pathword(B,r,A,N)==B[x,i]
 assert pathword(U,r,D,N)==pathword(B,r,D,N)==B[x,i]
 diff=qsub(U[x,i],B[x,i])
 out=zero;cur=A[:]
 for k,d0 in enumerate(D):
  j0=cur.index(d0,k)
  while j0>k:
   a,b2=cur[j0-1:j0+1]
   T,p=path(U,r,[(j,1) for j in cur[:j0-1]],N)
   Tb,pb=path(B,r,[(j,1) for j in cur[:j0-1]],N)
   assert p==pb
   P=face(U,p,a,b2,N=N);Pb=face(B,p,a,b2,N=N)
   S,y0=path(U,p,[(b2,1),(a,1)]+[(j,1) for j in cur[j0+1:]],N)
   Sb,y1=path(B,p,[(b2,1),(a,1)]+[(j,1) for j in cur[j0+1:]],N)
   assert y0==y1
   term=qsub(Q(T,qsub(P,idq),S),Q(Tb,qsub(Pb,idq),Sb))
   out=qadd(out,term)
   cur[j0-1:j0+1]=[b2,a];j0-=1
 assert out==diff
 ns+=1
# Affine one-color coarse v, fine integrated link affine solution exact.
L=[[F((i+2)*(j+3)-i*j,7) for j in range(4)] for i in range(4)]
c=[F(i+1,3) for i in range(4)]
def v(i,x):return c[i]+sum(L[i][k]*x[k] for k in range(4))
def A(i,z):return v(i,[F(z[k]-1,2)-F(1,4)*(k==i) for k in range(4)])/2
def ss(x,i):return tuple(u+(k==i) for k,u in enumerate(x))
nlin=0
for x in product(range(-2,3),repeat=4):
 z=tuple(2*u+1 for u in x)
 for i in range(4):
  assert A(i,z)+A(i,ss(z,i))==v(i,x)
  for j in range(i+1,4):
   fine=A(j,ss(z,i))-A(j,z)-A(i,ss(z,j))+A(i,z)
   assert fine==(L[j][i]-L[i][j])/4
   nlin+=1
print("PASS",nf,"exact block repetition plaquette identities;",ns,"nonflat ordered path-swap differences;",nlin,"affine curvature normalization checks")
