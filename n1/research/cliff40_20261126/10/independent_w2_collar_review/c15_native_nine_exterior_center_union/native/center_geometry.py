from pathlib import Path
from hashlib import sha256
for q,a in {
 'halo.py':'8f8aa8ee778322a3e837c0e79ce52bcde84159e44a18e03f42714623d857f6df',
 'halo.log':'eeb711ad4cf205abf5561e0c27b10dc2f0b619989f69f31e8729f8d7bdbc3d34',
 'c15_native_nine_positive_haar_halo.md':'453d6a3849b10fdbded7384dbc1b9ad4dca34771805da4357a971128825262d7',
}.items(): assert sha256(Path(q).read_bytes()).hexdigest()==a,q
from itertools import product,combinations
sites=list(product(range(6),repeat=4))
sh=lambda x,a:tuple((u+(i==a))%6 for i,u in enumerate(x))
E={(x,a)for x in sites for a in range(4)}
I={e for e in E if e[0][e[1]]%3==1}
A=[((0,1,0,0),1),((3,4,3,3),1),((3,4,2,3),1),((3,4,4,3),1),((3,3,4,5),2),((3,3,1,1),2),((0,3,1,3),2),((5,3,1,3),2),((0,3,1,4),2)]
assert set(A)<=I
F=[{(x,a),(sh(x,a),b),(sh(x,b),a),(x,b)}for x in sites for a,b in combinations(range(4),2)]
inc=[p for p in F if p.intersection(A)]
X=I.difference(set.union(*inc))
assert not set(A)&X and len(I)==1728 and len(inc)==50 and len(X)==1662
print('faces, active incident, switched eligible intercell',len(F),len(inc),len(X))
for a in range(4):
 for s in (1,4):
  C={e for e in I if e[1]==a and e[0][a]==s}
  assert len(C)==216 and all(len(p&C)%2==0 for p in F)
  print('cut',a,s,'forbidden actual exterior',len(C-X-set(A)))
outside=sorted(I-X-set(A))
outidx={e:i for i,e in enumerate(outside)}
def encode(v):return sum(1<<i for e,i in outidx.items() if e in v)
def rank(vs):
 d={}
 for a in vs:
  while a and a.bit_length() in d:a^=d[a.bit_length()]
  if a:d[a.bit_length()]=a
 return len(d)
cuts=[{e for e in I if e[1]==a and e[0][a]==4} for a in range(4)]
cell=lambda x:tuple(int(z in (2,3,4))for z in x)
cells=list(product(range(2),repeat=4))
gauges=[{(x,a) for x,a in I if (cell(x)==c) != (cell(sh(x,a))==c)}for c in cells]
assert all(len(p&G)%2==0 for p in F for G in gauges)
assert rank(map(encode,cuts))==4
n=rank(map(encode,cuts+gauges))
print('physical forbidden edge count',len(outside),'monodromy rank 4 and sector rank incl coarse residual gauge',n)
print('all flags direct distinct rooted sector count exponent',len(X)+n)
print('actual central plaquette flux dimension lower',len(X)-(19-n))
assert n>=4
# Directly verify actual distinct gauge-invariant flux (no cohomology assumption).
ix={e:i for i,e in enumerate(sorted(X))}
fluxrows=[sum(1<<ix[e] for e in p.intersection(X)) for p in F]
fluxrank=rank(fluxrows)
assert fluxrank==1655 and n==12
# Four winding holonomies are physically inequivalent central sheets:
# closed signs, and one nontrivial period per axis with other periods unchanged.
for a,C in enumerate(cuts):
 for b in range(4):
  orb={((tuple(t if i==b else 0 for i in range(4))),b) for t in range(6)}
  assert len(orb&C)%2==int(a==b)
from fractions import Fraction as Q
R=Q(2,10**9);d=3895;t=Q(39,10000)
Z=((1+t)/(1-t))**2
vol=(Q(1,5)*(R/d)**3)**d
M=Q('.98')*vol*2**(len(X)+n)/Q(20**7776*3**124416)
assert M>Q(1,10**215300)
assert 2**12/Z**2>3960 and 16/Z**2>Q('15.5')
lo,hi=0,300000
while hi-lo>1:
 k=(lo+hi)//2
 if M>Q(1,10**k):hi=k
 else:lo=k
print('direct original flux rank',fluxrank)
print('at least 2^%d disjoint union collars, actual measured absolute probability >1e-%d'%(len(X)+n,hi))
print('exact relative weighted gain including residual gauge, winding only',float(2**12/Z**2),float(16/Z**2))
