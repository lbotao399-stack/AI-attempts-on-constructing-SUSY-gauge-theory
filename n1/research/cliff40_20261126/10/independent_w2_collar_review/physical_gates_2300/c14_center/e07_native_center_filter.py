from fractions import Fraction as Q
from itertools import product, combinations
from math import factorial
N=6
sites=list(product(range(N), repeat=3)); ids={x:i for i,x in enumerate(sites)}
edge=lambda x,a:3*ids[x]+a
def shift(x,a):
 y=list(x);y[a]=(y[a]+1)%N;return tuple(y)
plaquettes={}
incidence=[[] for _ in range(3*len(sites))]
for x in sites:
 for a,b in combinations(range(3),2):
  es=(edge(x,a),edge(shift(x,a),b),edge(shift(x,b),a),edge(x,b))
  mask=sum(1<<e for e in es)
  assert mask not in plaquettes
  plaquettes[mask]=(x,a,b)
  for e in es:incidence[e].append(mask)
assert len(plaquettes)==648 and all(len(z)==4 for z in incidence)
p=sum(1<<e for e in (edge((0,0,0),0),edge((1,0,0),1),edge((0,1,0),0),edge((0,0,0),1)))
assert plaquettes[p]==((0,0,0),0,1)
assert sum((q^p)==0 for q in plaquettes)==1
# Neighbor-pair boundary first appears at beta^2, not at beta^0 or ^1.
near=next(q for q in incidence[edge((0,0,0),0)] if q!=p)
xor=p^near; assert bin(xor).count('1')==6 and xor not in plaquettes
assert any(t^xor in plaquettes for t in plaquettes)
# Exact beta=8 character-series ratios a_1/a_0 at actual single-plaquette factor.
def I(n,N=128):
 t=Q(4**n,factorial(n));s=t
 for j in range(1,N+1): t*=Q(16,j*(n+j));s+=t
 return s,s+t*Q(16,(N+1)*(N+1+n))/(1-Q(16,(N+2)*(N+2+n)))
a,b=I(2),I(1); ratio=(2*a[0]/b[1],2*a[1]/b[0])
assert Q('1.63849882071124')<ratio[0]<=ratio[1]<Q('1.63849882071125')
print(len(plaquettes),'actual unique spatial plaquette center boundaries; each bond touches exactly 4')
print('lowest Taylor support: fundamental plaquette 1; adjacent two-plaquette boundary 2')
print('actual beta8 Wilson plaquette a1/a0',float(ratio[0]))
print('m=0 lower first coefficient <-> 0.5*4^-1296 = 2^-2593 >0')
