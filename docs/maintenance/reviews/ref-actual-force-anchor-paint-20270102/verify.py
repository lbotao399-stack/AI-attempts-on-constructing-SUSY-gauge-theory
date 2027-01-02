from fractions import Fraction as F
from itertools import combinations, product
import random
import sympy as s
I=s.I
def add(*fs):
 d={}
 for f in fs:
  for k,v in f.items(): d[k]=s.expand(d.get(k,0)+v)
 return {k:v for k,v in d.items() if v!=0}
def mulc(f,c): return {k:s.expand(v*c) for k,v in f.items() if v*c!=0}
def wedge(f,j):
 return {tuple(sorted((j,)+k)):s.expand(v*(-1)**sum(i<j for i in k)) for k,v in f.items() if j not in k}
def der(f,j):
 return {tuple(i for i in k if i!=j):s.expand(v*(-1)**k.index(j)) for k,v in f.items() if j in k}
def action(P,q,i,f):
 n=P.rows
 if q: return add(wedge(f,i),*[mulc(der(f,n+j),P[j,i]) for j in range(n)])
 return add(wedge(f,n+i),*[mulc(der(f,j),(s.eye(n)-P)[i,j]) for j in range(n)])
def paint(f,U,b,r):
 n=U.rows; out={}
 for k,v in f.items():
  g={():s.conjugate(v) if b^r else v}
  for i in reversed(k):
   q=i<n; j=i%n
   V=U if q else U.conjugate()
   if r: V=(-I)*U.conjugate() if q else I*U
   outq=q^r
   g=add(*[mulc(wedge(g,l if outq else n+l),V[l,j]) for l in range(n)])
  out=add(out,g)
 return out
rng=random.Random(20270102); checks=0
# dense rational complex unitary, non-real P
U=s.Matrix([[3,4*I],[4*I,3]])/5
w=s.Matrix([3,4*I])/5
P=w*w.conjugate().T
for b,r in product((0,1),repeat=2):
 Q=U*(P.conjugate() if b else P)*U.conjugate().T
 if r: Q=s.eye(2)-Q
 for k in [v for m in range(5) for v in combinations(range(4),m)]:
  f={k:rng.randrange(-3,4)+I*rng.randrange(-3,4)}
  for q,i in product((0,1),range(2)):
   V=U if q else U.conjugate()
   if r: V=(-I)*U.conjugate() if q else I*U
   a=paint(action(P,q,i,f),U,b,r)
   h=paint(f,U,b,r)
   z=add(*[mulc(action(Q,q^r,j,h),V[j,i]) for j in range(2)])
   assert a==z,(b,r,k,q,i,a,z)
   checks+=1
# exact arbitrary disjoint-support cover anchor count
for n in range(1,6):
 for _ in range(40):
  sizes=[rng.randrange(1,5) for i in range(n)]
  c=[F(rng.randrange(-9,10),rng.randrange(1,10)) for i in range(n)]
  total=F(0)
  for A in product(*[range(k) for k in sizes]):
   q=F(1)
   for v,k in zip(c,sizes): q*=v/k
   total+=q
  q=F(1)
  for v in c: q*=v
  assert total==q
  checks+=1
print('PASS',checks,'exact semilinear recursion and native root-cover checks')
