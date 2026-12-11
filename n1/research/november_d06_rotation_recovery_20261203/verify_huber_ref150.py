"""Independent exact tests of the finite Huber/source/projection algebra; no lattice-law simulation."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from pathlib import Path
from hashlib import sha1
from sys import argv

base=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parent
pinned={
 'actual_point_to_set_entropy.md':'1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4',
 'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
 'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
 'actual_scalar_source_entropy.md':'ef917c7b875f30f4472b435d31505faea48424c1',
 'actual_sobolev_r96_review.md':'2bd23678a515f096c9ea632c9e8154470646583c',
 'lift_score129.md':'ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671',
 'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424',
 'next149.md':'00387ed2dbe5fd2a07759c3ef2d610feb522d0b6'}
for p,h in pinned.items():
 b=(base/p).read_bytes()
 assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,p

def clip(x,T): return min(T,max(-T,x))
def Phi(x,B,t):
 return x*x/(4*B) if abs(x)<=2*B*t else t*abs(x)-B*t*t

# The weaker minimum used in R134(7) is not convex and cannot enter the tower Jensen.
lower=lambda x:min(x*x/4,abs(x)/2)
assert lower(Q(2))>(lower(Q(3,2))+lower(Q(5,2)))/2
assert Phi(Q(2),Q(1),Q(1))<=(Phi(Q(3,2),Q(1),Q(1))+Phi(Q(5,2),Q(1),Q(1)))/2

# Finite rational Gibbs analogue. q_x depends only on core X; Y is exterior.
# Pressure derivative is the exact coefficient at first order of exp(t q_x).
# Further coarsen exterior (Y0,Y1)->Y0. All identities are tested on correlated laws.
rng=Random(918150)
count=0
states=list(product(range(2),repeat=4))
for _ in range(128):
 w={x:Q(rng.randint(1,40)) for x in states}
 Z=sum(w.values())
 w={x:v/Z for x,v in w.items()}
 qdict={x:Q(rng.randint(-30,30),7) for x in product(range(2),repeat=2)}
 q={x:qdict[x[:2]] for x in states}
 Ef=sum(w[x]*q[x] for x in states)
 f={x:q[x]-Ef for x in states}
 fine={}; coarse={}
 for key in product(range(2),repeat=2):
  a=[x for x in states if x[2:]==key]
  norm=sum(w[x] for x in a)
  dZdt=sum(w[x]*q[x] for x in a)
  fine[key]=dZdt/norm-Ef
  assert fine[key]==sum(w[x]*f[x] for x in a)/norm
 for key in range(2):
  a=[x for x in states if x[2]==key]
  norm=sum(w[x] for x in a)
  coarse[key]=sum(w[x]*f[x] for x in a)/norm
  assert coarse[key]==sum(w[x]*fine[x[2:]] for x in a)/norm
  for B,t in product([Q(2,3),Q(7,4)],[Q(1,8),Q(5,8)]):
   assert Phi(coarse[key],B,t)<=sum(w[x]*Phi(fine[x[2:]],B,t) for x in a)/norm
   for v in [coarse[key],*[fine[k] for k in fine]]:
    T=2*B*t
    s=clip(v,T); r=v-s
    assert s*s<=4*B*Phi(v,B,t) and t*abs(r)<=Phi(v,B,t)
    h=clip(v/(2*B),t)
    for z in [t*Q(j,9) for j in range(-9,10)]:
     assert Phi(v,B,t)>=z*v-B*z*z
    assert Phi(v,B,t)==h*v-B*h*h
  count+=1
 B,t=Q(1,2),Q(1,7)
 S={x:clip(fine[x[2:]],2*B*t) for x in states}
 R={x:fine[x[2:]]-S[x] for x in states}
 # Any far observable depending on same exterior. Compare true covariance
 # to Huber split and the exact positive/negative normalized weighted tilts.
 gdict={x:Q(rng.randint(-40,40),11) for x in fine}
 g={x:gdict[x[2:]] for x in states}
 Eg=sum(w[x]*g[x] for x in states)
 g={x:g[x]-Eg for x in states}
 assert sum(w[x]*f[x]*g[x] for x in states)==sum(w[x]*(S[x]+R[x])*g[x] for x in states)
 bias=Q(0)
 L=max(abs(b) for b in R.values())
 for sign in (1,-1):
  pos={x:max(0,sign*R[x]) for x in states}
  m=sum(w[x]*pos[x] for x in states)
  if m:
   dens={x:pos[x]/m for x in states}
   assert sum(w[x]*dens[x] for x in states)==1
   assert max(dens.values())<=L/m
   bias+=sign*m*sum(w[x]*dens[x]*g[x] for x in states)
 assert bias==sum(w[x]*R[x]*g[x] for x in states)

# Clipped directional minimizer, exact by constructing a rational sqrt(D/B).
for B,V,T,U in product((Q(1,7),Q(2)),(Q(5,3),Q(1)),(Q(7,8),Q(1,13)),(Q(4,9),Q(3))):
 D=B*V*V*U*U
 z=min(T,U)
 cost=D/z+B*z*V*V
 if U<=T: assert cost==2*B*V*V*U
 else: assert cost<=2*D/T

# Physical annular exponent bookkeeping under ||v||_2~a^4 r^6 and sup~a^4r^4.
assert Q(1)+Q(1,6)==Q(7,6)
assert Q(1,3)+Q(1,3)==Q(2,3)
assert Q(1,3)+Q(4,3)==Q(5,3)
assert Q(1)+2==3 and Q(4,3)+2==Q(10,3)
assert 6-1==5 and 4-1==3 and 6-Q(1,2)==Q(11,2)
print(f'PASS {len(pinned)} actual pins, {count} rational nested conditional-pressure/Huber tests, 128 signed weighted bias identities, 16 directional minimizers, nonconvex guard, and exact power arithmetic.')
