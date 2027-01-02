from fractions import Fraction as F
from itertools import product,permutations,combinations
from random import Random
rng=Random(20270102);n=4
Z=(F(0),)*3;I=(F(1),*Z)
def mul(a,b):
 x=a[1:];y=b[1:]
 return (a[0]*b[0]-sum(u*v for u,v in zip(x,y)),*(a[0]*y[i]+b[0]*x[i]-x[(i+1)%3]*y[(i+2)%3]+x[(i+2)%3]*y[(i+1)%3] for i in range(3)))
def inv(a):return (a[0],*(-v for v in a[1:]))
def add(a,b):return tuple((x+y)%n for x,y in zip(a,b))
def sub(a,b):return tuple((x-y)%n for x,y in zip(a,b))
def step(x,i,s=1):return tuple((v+(j==i)*s)%n for j,v in enumerate(x))
def chord2(q):return 2*(1-q[0])
sites=list(product(range(n),repeat=4));U={}
for x in sites:
 for i in range(4):
  v=[F(0)]*3;v[rng.randrange(3)]=rng.choice([-1,1])*F(4,5);U[x,i]=(F(3,5),*v)
def face(U,x,i,j):
 return mul(mul(mul(U[x,i],U[step(x,i),j]),inv(U[step(x,j),i])),inv(U[x,j]))
planes=list(combinations(range(4),2));p=(3,1,3,1);cnt=0
for h in permutations(range(4)):
 for signs in product([-1,1],repeat=4):
  def mapx(x):
   y=[0]*4
   for i in range(4):y[h[i]]=signs[i]*(x[i]-p[i])%n
   return add(p,y)
  def pull(x,i):
   y=mapx(x);j=h[i]
   return U[y,j] if signs[i]==1 else inv(U[step(y,j,-1),j])
  def pf(x,i,j):
   y=mapx(x)
   if signs[i]==-1:y=step(y,h[i],-1)
   if signs[j]==-1:y=step(y,h[j],-1)
   return y,min(h[i],h[j]),max(h[i],h[j])
  def pullface(x,i,j):
   return mul(mul(mul(pull(x,i),pull(step(x,i),j)),inv(pull(step(x,j),i))),inv(pull(x,j)))
  # bijection from reference positive faces to raw physical positive faces
  assert len({pf(x,i,j) for x in sites for i,j in planes})==6*len(sites)
  for _ in range(3):
   x=rng.choice(sites);i,j=rng.choice(planes);y,a,b=pf(x,i,j)
   assert chord2(pullface(x,i,j))==chord2(face(U,y,a,b))
   cnt+=1
  cnt+=1
# central raw touched faces union: each positive face once
# for selected disjoint original flag-owner components
flags={rng.choice(sites) for _ in range(8)}
faces=[(x,i,j) for x in sites for i,j in planes]
def corners(p):
 x,i,j=p;return {x,step(x,i),step(x,j),step(step(x,i),j)}
touched=[p for p in faces if corners(p)&flags]
# join true flags that meet any same face (conservative complete
# real halo would join at least these); no independent duplicate
groups=[{x} for x in flags]
for q in touched:
 ids=[A for A in groups if A&corners(q)]
 if len(ids)>1:
  groups=[A for A in groups if A not in ids]+[set.union(*ids)]
seen=set()
for A in groups:
 own={q for q in touched if A&corners(q)}
 assert not seen&own;seen|=own
assert seen==set(touched)
def prod_(vs):
 v=F(1)
 for x in vs:v*=x
 return v
c={q:rng.choice([F(0),F(1),F(3,5),F(4,5)]) for q in touched}
assert prod_(c.values())==prod_(prod_(c[q] for q in touched if A&corners(q)) for A in groups);cnt+=1
# weight from original whole input word bounds output degree
for L in range(12):
 for d in range(L+1):
  for rho in [F(1,3),F(1),F(3)]:
   assert rho**d<=max(1,rho)**L;cnt+=1
print('PASS',cnt,'mixed raw signed face/cutoff packing and output radius checks')
