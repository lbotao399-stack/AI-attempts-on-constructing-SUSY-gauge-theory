from fractions import Fraction as F
from itertools import product,combinations
from math import comb
from random import Random
rng=Random(20270102)
checks=0
# Toy periodic 2D complete path geometry (physical proof uses 4D).
def dist(x,y,N):
 return max(min((a-b)%N,(b-a)%N) for a,b in zip(x,y))
def ball(p,r,N):
 return {((p[0]+a)%N,(p[1]+b)%N) for a in range(-r,r+1) for b in range(-r,r+1)}
for N in (7,13,29):
 for B in (2,4,7):
  J=max(1,B//2)
  for k in range(50):
   path=[(rng.randrange(N),rng.randrange(N))]
   for j in range(rng.randrange(1,60)):
    a,b=rng.choice(((1,0),(-1,0),(0,1),(0,-1)))
    x,y=path[-1]; path.append(((x+a)%N,(y+b)%N))
   centers=[path[j] for j in range(0,len(path),J)]
   if centers[-1]!=path[-1]: centers.append(path[-1])
   X=set().union(*(ball(p,2*B,N) for p in centers))
   reads=set().union(*(ball(p,1,N) for p in path))
   assert reads<=X
   assert all(dist(a,b,N)<=4*B for a,b in zip(centers,centers[1:]))
   assert len(set(centers))<=2+(len(path)-1)//J
   # arbitrary tested site root in support has an eligible center.
   assert all(any(dist(x,p,N)<=2*B for p in centers) for x in X)
   checks+=1
# Exact binomial seed-count bound (before using (1+a)^n<=exp).
for V in (4,9,25):
 for m in range(1,10):
  n=V*m
  for d in range(min(n,8)+1):
   assert F(comb(n,d),V**d)<=F(V+1,V)**n
   checks+=1
# Coefficientwise majorant from radius H, uniformly over different arrays.
for slots in range(1,10):
 subsets=[tuple(i for i in range(slots) if mask>>i&1) for mask in range(1<<slots)]
 H=3*slots; h=2
 arrays=[{S:F(rng.randrange(0,9),rng.randrange(1,8)*H**len(S)) for S in subsets} for z in range(20)]
 total=max(sum(abs(v)*H**len(S) for S,v in a.items()) for a in arrays)
 sums=sum(max(a[S] for a in arrays)*h**len(S) for S in subsets)
 assert sums<=total*(1+F(h,H))**slots
 checks+=1
print('PASS',checks,'periodic path-box coverage, binomial and uniform-radius checks')
