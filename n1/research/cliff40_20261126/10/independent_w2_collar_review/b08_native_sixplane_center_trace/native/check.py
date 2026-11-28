from itertools import combinations,product
from fractions import Fraction as F
from math import prod
dims=range(4); pair=tuple(combinations(dims,2))
def sh(x,mu,R):return tuple((z+(k==mu))%R for k,z in enumerate(x))
def lift(ss,mu,x):return prod(ss[a,mu][x[a]] for a in range(mu))
def flip(ss,p,q,x,R):
 return lift(ss,p,x)*lift(ss,q,sh(x,p,R))*lift(ss,p,sh(x,q,R))*lift(ss,q,x)
R=4
for sign_family in pair:
 for bits in product((1,-1),repeat=R-1):
  ss={p:(1,)*R for p in pair};ss[sign_family]=(1,)+bits
  for p,q in pair:
   for x in product(range(R),repeat=4):
    out=1 if (p,q)!=sign_family else ss[p,q][x[p]]*ss[p,q][(x[p]+1)%R]
    assert out==flip(ss,p,q,x,R)
# Exhaust all 4096 six-plane parity products on a small exact arithmetic control.
R=3
eps=[z for z in product((1,-1),repeat=R) if prod(z)==1]
t={p:[F(((-1)**(j+p[0]))*(j+1+p[1]),9) for j in range(R)] for p in pair}
marks=( (pair[1],0),(pair[-1],1),(pair[-1],2) )
def one(p,I):
 return (prod(t[p][j] for j in I)+prod(t[p][j] for j in range(R) if j not in I))/(1+prod(t[p]))
D=X=F(0)
for z in product(eps,repeat=6):
 a=dict(zip(pair,z));w=prod(1+u*v for p in pair for u,v in zip(t[p],a[p]))
 D+=w; X+=w*prod(a[p][j] for p,j in marks)
assert X/D==one(pair[1],{0})*one(pair[-1],{1,2})
N=36;Vs=N**3
Jmin=F(4)*Vs*F(3,5) # running beta>4, original actual nonzero tilted 01 energies
assert 4*Jmin-(N-1)>1000+20
p_single=2**(N-1)
assert 6*(N-1)==210
# Prior actual exact retained ±π/2 P bound < -2.8577685e-8 at tau1=4/75.
# The added 01 orbit can change only tau1 (electric remains p_space=0 and tau2 exactly 0).
tau1=F(4,75)
assert tau1-F(1,2**1000)>0
p0upper=F(-28577,10**12)
assert p0upper*(tau1-F(1,2**1000))/tau1<F(-285,10**10)
print(dict(genuine_full_torus_pairs=len(pair),native_bits=210,weighted_center_orbit='2^210',
 crossed_plane_rational_checks=R**0*4096,prior_anchor_01_failure_upper='2^-1020',
 six_plane_genuine_restricted_anchor_P_upper='-2.85e-8'))
