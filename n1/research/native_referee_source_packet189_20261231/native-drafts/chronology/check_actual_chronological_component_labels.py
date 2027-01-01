from fractions import Fraction as F
from random import Random
from itertools import product
R=Random(432)
def wedge(a,b):
 if set(a)&set(b):return None,0
 return tuple(sorted(a+b)),(-1)**sum(i>j for i in a for j in b)
def mul(A,B):
 C={}
 for a,x in A.items():
  for b,y in B.items():
   k,s=wedge(a,b)
   if s:C[k]=C.get(k,0)+s*x*y
 return {k:v for k,v in C.items()if v}
def add(A,B):
 C=A.copy()
 for k,v in B.items():C[k]=C.get(k,0)+v
 return {k:v for k,v in C.items()if v}
def wick(l,c,owner=None):
 if not l:return {():F(1)}
 i,*tail=l
 ans=mul({(i,):F(1)},wick(tail,c,owner))
 for k,j in enumerate(tail):
  val=c[i][j]
  if owner is not None and owner[i]!=owner[j]:val=0
  other=tail[:k]+tail[k+1:]
  ans=add(ans,{s:(-1)**k*val*v for s,v in wick(other,c,owner).items()})
 return ans
checks=0
for n in range(2,8):
 for _ in range(50):
  l=list(range(n));m=R.randrange(1,n)
  owner=[0]*m+[1]*(n-m)
  c=[[F(R.randrange(-3,4),5)for j in range(n)]for i in range(n)]
  mask=[[c[i][j] if owner[i]==owner[j] else F(0)for j in range(n)]for i in range(n)]
  assert wick(l,c,owner)==wick(l,mask)
  assert wick(l,c,owner)==mul(wick(l[:m],c),wick(l[m:],c))
  checks+=1
# Component support at physical site level; multiple Gaussian coordinates
# per site and inactive entries. All window coordinates kept on owner.
for _ in range(300):
 n=R.randrange(1,7);m=R.randrange(3,10)
 S=[set(R.sample(range(m),R.randrange(1,m+1)))for _ in range(n)]
 parent=list(range(n))
 def find(i):
  while parent[i]!=i:i=parent[i]
  return i
 for i,j in product(range(n),repeat=2):
  if S[i]&S[j]:parent[find(i)]=find(j)
 P=[find(i)for i in range(n)]
 full=[(x,q)for x in range(m)for q in range(3)]
 G={p:{g for g in full if any(P[i]==p and g[0] in S[i]for i in range(n))}for p in P}
 for c,d in product(G,repeat=2):
  if c!=d:assert not G[c]&G[d]
 # Every site coordinate of each actual selected patch remains inside owner.
 patches={i:{g for g in full if g[0] in S[i]}for i in range(n)}
 for i,j in product(range(n),repeat=2):
  if P[i]!=P[j]:assert not patches[i]&patches[j]
 checks+=1
print('PASS',checks,'selected no-cross Wick sum and complete physical support Gaussian-coordinate lift; full kernel factorization not assumed')
