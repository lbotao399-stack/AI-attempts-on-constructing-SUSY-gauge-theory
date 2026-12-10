"""Finite native geometry and Bayesian sewing guards, not a mixing simulation."""
from fractions import Fraction as F
from itertools import product,combinations
from math import prod
from functools import lru_cache
import random
rr=random.Random(126735)
def conj(q):return (q[0],-q[1],-q[2],-q[3])
def mul(q,r):
 a,b,c,d=q;w,x,y,z=r
 return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
def dot(q,r):return sum(x*y for x,y in zip(q,r))
def sph(v):
 z=sum(x*x for x in v);return tuple(x/(1+z) for x in [1-z,*[2*y for y in v]])
def sign(q,s):return tuple(s*x for x in q)
def add(qs):return tuple(map(sum,zip(*qs)))
def shift(x,k,v):return tuple((a+(v if k==i else 0))%4 for i,a in enumerate(x))
n=good=wrong=0
for scale in [2,27]:
 fld={}
 def U(x,a):
  if (x,a) not in fld:
   fld[x,a]=sph([F(rr.randrange(-2,3),scale) for z in range(3)])
  return fld[x,a]
 for mu in range(4):
  for j in range(8):
   x=tuple(rr.randrange(4) for i in range(4));xm=shift(x,mu,1)
   S=[];Is=[]
   for nu in range(4):
    if nu==mu: continue
    xt=shift(x,nu,-1)
    plus=mul(U(x,nu),mul(U(shift(x,nu,1),mu),conj(U(xm,nu))))
    minus=mul(conj(U(xt,nu)),mul(U(xt,mu),U(shift(xt,mu,1),nu)))
    S += [plus,minus];Is += [1-mul(U(x,mu),conj(k))[0] for k in [plus,minus]]
   assert sum(Is)==6-dot(U(x,mu),add(S))
   gram=[[dot(a,b) for b in S] for a in S]
   def sq(pattern):return 6+2*sum(pattern[i]*pattern[j]*gram[i][j] for i,j in combinations(range(6),2))
   patterns=[(1,)+a for a in product([-1,1],repeat=5)]
   actual=sq((1,)*6)
   assert actual==dot(add(S),add(S))
   alt=max(sq(a) for a in patterns if a!=(1,)*6)
   if actual<=alt:wrong+=1;assert actual<=26
   if actual>26:good+=1;assert actual>alt
   initial=tuple(rr.choice([-1,1]) for s in S)
   assert max(sq(tuple(a*b for a,b in zip(k,initial))) for k in patterns)==max(map(sq,patterns))
   n+=1
assert good>0 and wrong>0
assert F(4)*F(31,32)*(6-F(51,10))*F(7,8)>F(61,20)
# Real, even quaternion polynomials of separate degree <=4; t=0 finite read model.
y=[sph([F(rr.randrange(-3,4),4) for j in range(3)]) for i in range(13)]
rows=[]
for i in range(5):
 a,b,c,d=(rr.randrange(-3,4) for _ in range(4))
 f=lambda q:abs(1+a*q[0]*q[1]+b*q[2]**2+c*q[1]*q[2]*q[3]*q[0]+d*q[3]**4)
 r=[f(q) for q in y];assert r==[f(sign(q,-1)) for q in y]
 rows.append([x/sum(r) for x in r])
delta=max(sum(abs(a-b) for a,b in zip(p,q))/2 for p in rows for q in rows)
assert 0<delta<1
bcount=0
for k in range(64):
 w=[F(rr.randrange(1,9)) for p in rows];w=[t/sum(w) for t in w]
 v=[rr.randrange(-9,10) for p in rows];mean=dot(v,w);v=[z-mean for z in v]
 nz=[sum(w[i]*rows[i][j] for i in range(5)) for j in range(13)]
 M=[sum(w[i]*rows[i][j]*v[i] for i in range(5))/nz[j] for j in range(13)]
 assert sum(nz[j]*M[j]**2 for j in range(13))<=delta*sum(w[i]*v[i]**2 for i in range(5))
 bcount+=1
# A finite antisymmetric cut with two actual boundary generators on each side.
def pf(A):
 @lru_cache(None)
 def p(ix):
  if not ix:return 1
  return sum((-1)**(j+1)*A[ix[0]][ix[j]]*p(ix[1:j]+ix[j+1:]) for j in range(1,len(ix)))
 return p(tuple(range(len(A))))
def rank(A):
 B=[list(map(F,r)) for r in A]; i=0
 for j in range(len(B[0])):
  q=next((t for t in range(i,len(B)) if B[t][j]),None)
  if q is None:continue
  B[i],B[q]=B[q],B[i];v=B[i][j];B[i]=[z/v for z in B[i]]
  for u in range(i+1,len(B)):
   v=B[u][j];B[u]=[z-v*y for z,y in zip(B[u],B[i])]
  i+=1
  if i==len(B):break
 return i
def skew4():
 A=[[0]*4 for _ in range(4)]
 for i,j in combinations(range(4),2):A[i][j]=rr.randrange(-5,6);A[j][i]=-A[i][j]
 return A
L=[skew4() for j in range(13)];R=[skew4() for j in range(13)]
C=[[2,1],[1,3]]
H=[]
for l in L:
 line=[]
 for r in R:
  a=[[0]*8 for _ in range(8)]
  for i,j in product(range(4),repeat=2):a[i][j]=l[i][j];a[4+i][4+j]=r[i][j]
  for i,j in product(range(2),repeat=2):a[2+i][4+j]=C[i][j];a[4+j][2+i]=-C[i][j]
  z=pf(a)
  assert z==pf(l)*pf(r)-l[0][1]*r[2][3]*(C[0][0]*C[1][1]-C[0][1]*C[1][0])
  line.append(z)
 H.append(line)
assert rank(H)==2 and rank([[abs(x) for x in r] for r in H])>2
# Finite check: connected four-neighbor micro-sets inject into rooted return words.
V=list(product(range(4),repeat=2)); root=(0,0)
def adj(u,v):return sum(min((u[i]-v[i])%4,(v[i]-u[i])%4) for i in range(2))==1
valid=0;words=set()
for size in range(1,6):
 for others in combinations(V[1:],size-1):
  S={root,*others};vis={root};seq=[]
  def dfs(v):
   for w in sorted(S):
    if w not in vis and adj(v,w):
     vis.add(w);seq.append(w);dfs(w);seq.append(v)
  dfs(root)
  if len(vis)==size:
   assert len(seq)==2*(size-1) and tuple(seq) not in words
   words.add(tuple(seq));valid+=1
print(f'PASS {n} genuine periodic noncommuting six-staple stars ({good} uniquely strong, {wrong} rejected), {bcount} exact even-polynomial posterior variance guards, {len(L)*len(R)} antisymmetric Pf cut tests including absolute-rank veto, {valid} connected return-walk encodings.')
