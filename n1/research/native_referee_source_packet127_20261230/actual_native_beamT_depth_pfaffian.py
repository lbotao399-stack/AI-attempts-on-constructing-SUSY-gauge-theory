"""Actual ordered exterior transfer composition, no inverse.
Finite formal fixed-history source jets over Q[g]/g^3.
Each stage is native issue×exp(boat), complete occurrence order.
"""
from fractions import Fraction as F
from random import Random
from itertools import combinations
from functools import lru_cache
rng=Random(812)
Z=(F(0),)*3; U=(F(1),F(0),F(0))
def jet():return tuple(F(rng.randrange(-3,4),rng.randrange(1,5)) for _ in range(3))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(c,a):return tuple(c*x for x in a)
def mul(a,b):return tuple(sum(a[j]*b[i-j] for j in range(i+1)) for i in range(3))
def pf(A):
 @lru_cache(None)
 def go(I):
  if not I:return U
  if len(I)%2:return Z
  v=Z
  for j in range(1,len(I)):
   v=add(v,sc((-1)**(j-1),mul(A[I[0]][I[j]],go(I[1:j]+I[j+1:]))))
  return v
 return go(tuple(range(len(A))))
def sign(m):return (-1)**(m*(m-1)//2)
def skew(n):
 A=[[Z]*n for _ in range(n)]
 for i,j in combinations(range(n),2):A[i][j]=jet();A[j][i]=sc(-1,A[i][j])
 return A
def setup(n,d):return skew(n),[[jet() for _ in range(n)] for _ in range(d)],skew(d)
def term(M,J,I):
 P,L,K=M;m=len(J);n=len(I)
 A=[[Z]*(m+n) for _ in range(m+n)]
 for i,j in combinations(range(m),2):A[i][j]=sc(-1,K[J[i]][J[j]]);A[j][i]=sc(-1,A[i][j])
 for i in range(m):
  for j in range(n):A[i][m+j]=L[J[i]][I[j]];A[m+j][i]=sc(-1,A[i][m+j])
 for i,j in combinations(range(n),2):A[m+i][m+j]=P[I[i]][I[j]];A[m+j][m+i]=sc(-1,A[m+i][m+j])
 return sc(sign(m),pf(A))
def subsets(n):return [S for d in range(n+1) for S in combinations(range(n),d)]
def direct(Ms,ds,J):
 states={tuple(range(ds[0])):U}
 for k,M in enumerate(Ms):
  N={}
  for R in ([J] if k==len(Ms)-1 else subsets(ds[k+1])):
   c=Z
   for S,v in states.items():c=add(c,mul(term(M,R,S),v))
   N[R]=c
  states=N
 return states[J]
def block(Ms,ds,J):
 # reversed stage order [output J, input W_next, output W_prev, ..., original I]
 pieces=[]
 for k in reversed(range(len(Ms))):
  R=J if k==len(Ms)-1 else tuple(range(ds[k+1]))
  I=tuple(range(ds[k]))
  P,L,K=Ms[k];m=len(R);n=len(I)
  A=[[Z]*(m+n) for _ in range(m+n)]
  for i,j in combinations(range(m),2):A[i][j]=sc(-1,K[R[i]][R[j]]);A[j][i]=sc(-1,A[i][j])
  for i in range(m):
   for j in range(n):A[i][m+j]=L[R[i]][I[j]];A[m+j][i]=sc(-1,A[i][m+j])
  for i,j in combinations(range(n),2):A[m+i][m+j]=P[I[i]][I[j]];A[m+j][m+i]=sc(-1,A[m+i][m+j])
  pieces.append((A,m,n))
 N=sum(len(A) for A,_,_ in pieces)
 B=[[Z]*N for _ in range(N)]
 off=0
 for k,(A,m,n) in enumerate(pieces):
  for i in range(len(A)):
   for j in range(len(A)):B[off+i][off+j]=A[i][j]
  if k+1<len(pieces):
   assert n==pieces[k+1][1]
   for j in range(n):B[off+m+j][off+m+n+j]=U;B[off+m+n+j][off+m+j]=sc(-1,U)
  off+=len(A)
 sg=sign(len(J))
 for d in ds[1:-1]:sg*=sign(d)
 return sc(sg,pf(B))
checks=0
for depth in (2,3,4):
 for _ in range(35):
  ds=[rng.randrange(0,4) for k in range(depth+1)]
  Ms=[setup(ds[k],ds[k+1]) for k in range(depth)]
  for J in subsets(ds[-1]):
   assert direct(Ms,ds,J)==block(Ms,ds,J),(depth,ds,J)
   checks+=1
print("PASS",checks,"all-depth block Pfaffian exact rational second-jet coefficient compositions, including empty intermediates, arbitrary quadratic births and seats")
# Extra actual appended raw word list E at later stage (native cue put++bell).
# Keep distinct occurrence positions; identity bank W2↔W1 sign (-1)^len(E).
def direct_extra(Ms,ds,bs,J):
 states={tuple(range(ds[0])):U}
 for k,M in enumerate(Ms):
  N={}
  for R in ([J] if k==len(Ms)-1 else subsets(ds[k+1])):
   c=Z
   for S,v in states.items():
    I=S+tuple(range(ds[k],ds[k]+bs[k]))
    c=add(c,mul(term(M,R,I),v))
   N[R]=c
  states=N
 return states[J]
def block_extra(Ms,ds,bs,J):
 pieces=[]
 for k in reversed(range(len(Ms))):
  R=J if k==len(Ms)-1 else tuple(range(ds[k+1]))
  I=tuple(range(ds[k]+bs[k]))
  P,L,K=Ms[k];m=len(R);n=len(I)
  A=[[Z]*(m+n) for _ in range(m+n)]
  for i,j in combinations(range(m),2):A[i][j]=sc(-1,K[R[i]][R[j]]);A[j][i]=sc(-1,A[i][j])
  for i in range(m):
   for j in range(n):A[i][m+j]=L[R[i]][I[j]];A[m+j][i]=sc(-1,A[i][m+j])
  for i,j in combinations(range(n),2):A[m+i][m+j]=P[I[i]][I[j]];A[m+j][m+i]=sc(-1,A[m+i][m+j])
  pieces.append((A,m,n,ds[k],bs[k]))
 N=sum(len(A) for A,*_ in pieces)
 B=[[Z]*N for _ in range(N)]
 off=0
 for k,(A,m,n,d,b) in enumerate(pieces):
  for i in range(len(A)):
   for j in range(len(A)):B[off+i][off+j]=A[i][j]
  if k+1<len(pieces):
   assert d==pieces[k+1][1]
   for j in range(d):
    B[off+m+j][off+m+n+j]=sc((-1)**b,U)
    B[off+m+n+j][off+m+j]=sc(-(-1)**b,U)
  off+=len(A)
 sg=sign(len(J))
 for d in ds[1:-1]:sg*=sign(d)
 return sc(sg,pf(B))
checks=0
for depth in (2,3):
 for _ in range(35):
  ds=[rng.randrange(0,4) for k in range(depth+1)]
  bs=[rng.randrange(0,3) for k in range(depth)]
  Ms=[setup(ds[k]+bs[k],ds[k+1]) for k in range(depth)]
  for J in subsets(ds[-1]):
   assert direct_extra(Ms,ds,bs,J)==block_extra(Ms,ds,bs,J),(depth,ds,bs,J)
   checks+=1
print("PASS",checks,"all-depth exact second-jet block Pf compositions with appended actual raw word occurrences, including odd appended lengths")
