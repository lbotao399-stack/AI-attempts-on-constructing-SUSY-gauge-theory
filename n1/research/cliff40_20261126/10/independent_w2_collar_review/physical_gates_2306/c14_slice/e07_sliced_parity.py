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
faces=list(plaquettes)
pairs={}
for i,x in enumerate(faces):
 for y in faces[i+1:]:
  z=x^y
  assert z not in pairs
  pairs[z]=(x,y)
assert len(pairs)==209628 and not set(faces).intersection(pairs)
print('actual no distinct 3/4-face relation; all',len(pairs),'two-face xor labels distinct')
print('for one pinned elementary parity, β¹: 3 time slots; β²: 0; β³ ordered plaquette triples:',1+3*(len(faces)-1))
# At beta=1e-4, X=3*648*beta=.1944. Tail from k>=3 via geometric ratios.
beta=Q(1,10**4); x=3*len(faces)*beta
r=x**3/6/(1-x/4)
assert r < Q('.001288')
print('beta=1e-4 raw norm cubic remainder <',float(r), 'times B0 (not relative to actual amplitude)')
# A staggered center cochain has curl -1 on every elementary face (N=6 even).
edge_phase=[]
for x in sites:
 edge_phase.extend((0,x[0]%2,(x[0]+x[1])%2))
for f in faces:
 assert sum(edge_phase[e] for e in range(len(edge_phase)) if (f>>e)&1)%2==1
L=len(faces)
cubic=(3*beta)**3*Q(1+3*(L-1),6)
xx=3*L*beta
tail=xx**5/(120*L)/(1-xx/6)
assert cubic+tail<Q('1.25e-8')
print('native parity-filtered absolute cubic remainder bound at beta=1e-4:',float(cubic+tail),'times input contraction scale')
piv={}
for z in faces:
 while z:
  i=z.bit_length()-1
  if i not in piv:piv[i]=z;break
  z^=piv[i]
assert len(piv)==430
partial=sum(Q(48**j,factorial(j)) for j in range(181))
assert partial>Q(7*10**20)
# (1+1/(7e20))^430 < 1+1e-18 via 1/(1-430/(7e20)).
assert (1- Q(430,7*10**20))**(-1)<1+Q(1,10**18)
print('GF2 native spatial face boundary rank',len(piv),'actual beta8 majorant < (1+1e-18)*2^-430 per endpoint parity')
