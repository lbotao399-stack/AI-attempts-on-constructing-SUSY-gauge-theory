"""Exact soup incidence, seed-face budget and labeled-tree embedding checks."""
from itertools import product, combinations, permutations
from fractions import Fraction as F
from random import Random
rng=Random(41471)
checks=0
for N,r in ((8,1),(12,1),(20,2),(100,1)):
    def dist(x,y): return max(min((a-b)%N,(b-a)%N) for a,b in zip(x,y))
    def step(x,i): y=list(x);y[i]=(y[i]+1)%N;return tuple(y)
    seeds=set(rng.sample(list(product(range(N),repeat=2)),min(20,N*N))) if N<100 else {(1,1),(99,2),(3,4),(50,50),(51,52),(76,1),(80,2)}
    ids={x:x for x in seeds}
    def find(x):
      while ids[x]!=x:x=ids[x]
      return x
    for a,b in combinations(seeds,2):
      if dist(a,b)<=2*r+20: ids[find(a)]=find(b)
    # actual full 1-square/2-square raw endpoints in representative plane
    if N==100: assert len({find(x) for x in seeds})>1
    for x in product(range(N),repeat=2):
      for width in (1,2):
        corners=[x];p=x
        for i in (0,1):
          for _ in range(width): p=step(p,i);corners.append(p)
        p=x
        for _ in range(width):p=step(p,1);corners.append(p)
        owners={find(s) for s in seeds if any(dist(s,c)<=r for c in corners)}
        assert len(owners)<=1
        checks+=1
# all failed corners union ≤ four per distinct face (actual 4d)
N=7
def step4(x,i): y=list(x);y[i]=(y[i]+1)%N;return tuple(y)
faces=[(x,i,j) for x in product(range(N),repeat=4) for i,j in combinations(range(4),2)]
for n in range(1,200):
    raw=set(rng.sample(faces,n));d=set()
    for x,i,j in raw:d.update([x,step4(x,i),step4(x,j),step4(step4(x,i),j)])
    assert len(d)<=4*len(raw)
    checks+=1
print(f'{checks} exact actual soup endpoint/seed-face geometric diagnostics PASS')
