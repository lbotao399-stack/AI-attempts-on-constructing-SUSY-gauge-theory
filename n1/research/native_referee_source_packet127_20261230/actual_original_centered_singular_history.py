"""Exact arbitrary-ket original Words/Chain and Rectangular pairing, no rank/inverse.
Paired plus-before-minus ordering, site-spin color simplified to one color per site solely for algebra audit.
Random rational S spin-blind, including zero/rank deficient, arbitrary physical ket and raw insertions.
"""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from functools import lru_cache
rng=Random(852)
def accum(D,k,v):
 if v:D[k]=D.get(k,F(0))+v
def addD(A,B,s=1):
 D=A.copy()
 for k,v in B.items():accum(D,k,s*v)
 return {k:v for k,v in D.items() if v}
def create(A,j):
 return {tuple(sorted((j,)+I)):v*(-1)**sum(i<j for i in I) for I,v in A.items() if j not in I}
def remove(A,j):
 return {tuple(i for i in I if i!=j):v*(-1)**I.index(j) for I,v in A.items() if j in I}
def X(A,j,p,adj=False):
 if j<p:
  # J_12=+1,J_21=-1; X=P+ J a†.
  v=create(A,j^1) if not adj else remove(A,j^1)
  return {I:c*(-1)**(j%2) for I,c in v.items()}
 return create(A,j) if adj else remove(A,j)
def right_mul(A,j):
 return {tuple(sorted(I+(j,))):v*(-1)**sum(i>j for i in I) for I,v in A.items() if j not in I}
def right_der(A,j):
 return {tuple(i for i in I if i!=j):v*(-1)**sum(i>j for i in I) for I,v in A.items() if j in I}
def subsets(n):return [I for d in range(n+1) for I in combinations(range(n),d)]
def phi(A,n,p):
 D={};Om=tuple(range(p))
 for I in subsets(n):
  v=A
  for j in reversed(I):v=X(v,j,p)
  accum(D,I,v.get(Om,F(0)))
 return D
def det(A):
 m=len(A);B=[r.copy() for r in A];d=F(1)
 for i in range(m):
  k=next((k for k in range(i,m) if B[k][i]),None)
  if k is None:return F(0)
  if k!=i:B[i],B[k]=B[k],B[i];d=-d
  t=B[i][i];d*=t
  for k in range(i+1,m):
   q=B[k][i]/t
   if q:
    for j in range(i+1,m):B[k][j]-=q*B[i][j]
 return d
def spinblind(site):
 # order all + pairs across sites first then all - pairs.
 nf=len(site[0]);ng=len(site);pf=2*nf;pg=2*ng
 S=[[F(0)]*(4*nf) for _ in range(4*ng)]
 for c in (0,1):
  for i in range(ng):
   for j in range(nf):
    for s in (0,1): S[c*pg+2*i+s][c*pf+2*j+s]=site[i][j]
 return S
def C_rect(A,S,pf,pg):
 nf=len(S[0]);ng=len(S);m=pf+ng-pg
 AF=[[F(i==j) if i<pf else S[pg+i-pf][j] if j>=pf else F(0) for j in range(nf)] for i in range(m)]
 AG=[[S[j][i] if j<pg else F(0) for j in range(ng)] if i<pf else [F(j==pg+i-pf) for j in range(ng)] for i in range(m)]
 out={}
 for J in subsets(ng):
  K=tuple(j for j in range(ng) if j not in J)
  sg=(-1)**sum(i>j for i in J for j in K)
  for I,v in A.items():
   if len(I)+len(K)!=m:continue
   mat=[[AF[r][i] for i in I]+[AG[r][j] for j in K] for r in range(m)]
   accum(out,J,sg*v*det(mat))
 return {I:v for I,v in out.items() if v}
def subst(A,S):
 out={}
 for I,v in A.items():
  a={():v}
  for j in I:
   b={}
   for I0,c in a.items():
    for i,r in enumerate(S):
     if i not in I0:accum(b,tuple(sorted(I0+(i,))),c*r[j]*(-1)**sum(k>i for k in I0))
   a={I0:c for I0,c in b.items() if c}
  out=addD(out,a)
 return out
def word(A,x,y,p,center=False):
 out={}
 for j in range(len(x)):
  b=(right_der(A,j) if center else X(A,j,p));out=addD(out,b,x[j])
  b=(right_mul(A,j) if center else X(A,j,p,True));out=addD(out,b,y[j])
 return out
def rnd(n):return [F(rng.randrange(-2,3),rng.randrange(1,4)) for _ in range(n)]
def ket(n):return {I:c for I,c in zip(subsets(n),rnd(2**n)) if c}
for n in (4,8):
 p=n//2
 for _ in range(5):
  v=ket(n);a=phi(v,n,p)
  for j in range(n):
   assert phi(X(v,j,p),n,p)==right_der(a,j)
   assert phi(X(v,j,p,True),n,p)==right_mul(a,j)
# full fixed history comparing raw physical all-slot Eq 2 with centered updates
for k in range(8):
 v=ket(8);x=phi(v,8,4)
 for j in range(3):
  n=8 if j==0 else 4
  a,b=rnd(n),rnd(n)
  v=word(v,a,b,n//2);x=word(x,a,b,n//2,True)
  assert phi(v,n,n//2)==x
  S=spinblind([[F(0),F(0)] if k==0 else rnd(2)] if j==0 else [[F(0) if k==1 else rnd(1)[0]]])
  v=C_rect(v,S,n//2,2);x=subst(x,S)
  assert phi(v,4,2)==x,(k,j)
print("PASS actual fixed-plus centered X/X† signs, Rectangular arbitrary wedge determinants vs Φ substitution, 8 three-stage ordered raw insertion histories including zero/rank-deficient S")
