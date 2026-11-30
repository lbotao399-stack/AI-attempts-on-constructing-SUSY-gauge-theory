"""Exact positive local Taylor root carrier; no inference on actual effective W."""
from random import Random
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
rng=Random(1431938)
n=0
for _ in range(150):
 r=Q(3); sites=range(5); words={}
 for i in sites:
  words[i]=[(frozenset([i,j]),Q(rng.randrange(1,4),20)) for j in rng.sample(list(sites),2)]
 A=max(sum(v for _,v in words[i]) for i in sites); q=A/r; assert q<1
 B=max(sum(v for i in sites for Y,v in words[i] if x in Y) for x in sites)
 vertices=[]
 for k in range(7):
  m=rng.randrange(5); I=[rng.choice(list(sites)) for j in range(m)]; Y=frozenset(I or [rng.choice(list(sites))]); c=Q(rng.randrange(1,5),7)
  vertices.append((Y,I,c))
 G=max(sum(c*r**len(I) for Y,I,c in vertices if x in Y) for x in sites)
 out=defaultdict(Q);diff=defaultdict(Q)
 for Y,I,c in vertices:
  for seq in product(*[words[i] for i in I]):
   Z=set(Y);v=c
   for S,a in seq:Z|=S;v*=a
   for x in Z:
    out[x]+=v
    if I:diff[x]+=v
 assert max(out.values())<=G*(1+B/(r*(1-q)**2))
 assert max(diff.values(), default=Q(0))<=G*(q+B/(r*(1-q)**2))
 n+=1
reserve=0
for q,m in product([Q(0),Q(1,4),Q(1,2),Q(9,10)],range(1,20)):
 assert m*q**(m-1)*(1-q)<=1
 assert q**m<=q
 reserve+=1
# Check exact finite binomial product majorants at rational r/R and dimension.
for d,C,c,R in product(range(1,4),range(1,4),range(1,6),(Q(1),Q(5,3))):
 r=min(R/2,Q(d)*R/(2*C));m=C*c
 assert 2*m*r/R<=d*c
 reserve+=1
print('PASS',n,'exact broad-support shifted and difference root sums,',reserve,'geometric and native Cauchy reserve controls')
