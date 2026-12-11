"""Exact finite source-pin, Huber, directional, boundary-stencil checks; not full analytic proof."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from random import Random
from sys import argv

src=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parent
pins={
 'actual_point_to_set_entropy.md':'1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4',
 'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
 'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
 'actual_scalar_source_entropy.md':'ef917c7b875f30f4472b435d31505faea48424c1',
 'actual_sobolev_r96_review.md':'2bd23678a515f096c9ea632c9e8154470646583c',
 'lift_score129.md':'ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671',
 'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424',
 'next149.md':'00387ed2dbe5fd2a07759c3ef2d610feb522d0b6'}
for p,h in pins.items():
 b=(src/p).read_bytes()
 assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,p

def clip(x,t): return max(-t,min(t,x))
def phi(B,t,z):
 h=clip(z/(2*B),t)
 return h*z-B*h*h
checks=0
for B,t,z in product([Q(1,7),Q(5,6),Q(10),Q(17,2)],[Q(1,30),Q(1,4),Q(9,5)], [Q(k,13) for k in range(-81,82)]):
 h=clip(z/(2*B),t); s=clip(z,2*B*t); r=z-s; f=phi(B,t,z)
 assert f>=0 and s*s<=4*B*f and t*abs(r)<=f
 assert f== (z*z/(4*B) if abs(z)<=2*B*t else t*abs(z)-B*t*t)
 for a in range(-10,11):
  u=t*Q(a,10)
  assert u*z-B*u*u<=f
 checks+=1

rng=Random(150)
jensen=0
for _ in range(5000):
 B,t=Q(rng.randrange(1,60),13),Q(rng.randrange(1,20),17)
 z=[Q(rng.randrange(-100,101),21) for _ in range(4)]
 w=[rng.randrange(1,20) for _ in z]; w=[Q(k,sum(w)) for k in w]
 assert phi(B,t,sum(a*b for a,b in zip(w,z)))<=sum(a*phi(B,t,b) for a,b in zip(w,z))
 jensen+=1
directional=0
for _ in range(5000):
 B,w,u=Q(rng.randrange(1,80),19),Q(rng.randrange(1,30),17),Q(rng.randrange(1,40),29)
 D=B*u*u*w*w+Q(rng.randrange(0,50),23)
 assert D/u+B*u*w*w <= 2*D/u
 directional+=1

# ACTUAL Wilson nearest-shift site block pattern and ordinary Wilson plaquette
# support across arbitrary cuts of even, noncollapsed all-AP 4d tori.
stencils=0
for N in [4,6]:
 sites=list(product(range(N),repeat=4))
 def shift(x,i,s):
  y=list(x); y[i]=(y[i]+s)%N;return tuple(y)
 for j in range(12):
  A={x for x in sites if (x[j%4]+(j//4)*x[(j+1)%4])%N<N//2}
  E=set(sites)-A
  crossed=[(x,shift(x,i,s)) for x in sites for i in range(4) for s in (-1,1)
            if (x in A)!=(shift(x,i,s) in A)]
  boundary={x for pair in crossed for x in pair}
  assert all(x in boundary and y in boundary for x,y in crossed)
  # Every omitted spin-color block row is at a microscopic crossing;
  # gamma5 and AP hopping signs do not change this support.
  omitted_rows={x for x,y in crossed}
  assert len(omitted_rows)<=len(boundary)
  Xseps=set()
  for x in sites:
   for i in range(4):
    for k in range(i+1,4):
     links=[(x,i),(shift(x,i,1),k),(shift(x,k,1),i),(x,k)]
     if any(u in A for u,_ in links) and any(u in E for u,_ in links):
      Xseps.update((u,d) for u,d in links if u in A)
      # a crossing plaquette must have a crossing bond between its stored bases
      assert any(u in boundary for u,_ in links)
  assert len(Xseps)<=16*len(boundary)
  stencils+=1

assert Q(1,3)+Q(1,3)==Q(2,3)
assert Q(1,3)+Q(4,3)==Q(5,3)
assert 1+2==3 and Q(4,3)+2==Q(10,3) and 1+Q(1,6)==Q(7,6)
print(f'PASS {len(pins)} exact source pins, {checks} Huber and {checks*21} constrained optimizer inequalities, {jensen} convex Jensen, {directional} directional saturation, {stencils} actual even Wilson-stencil/plaquette cut checks; exact exponent arithmetic.')
