"""Exact finite sanity checks; not continuum Hodge or original Wilson verification."""
from fractions import Fraction as F
from itertools import product, permutations
from pathlib import Path
from hashlib import sha1
from math import prod
here=Path(__file__).resolve().parent
D='n1/research/november_d06_rotation_recovery_20261203'
ps={'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767','clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4','collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96','near_angular_window.md':'42dd68ec970da91dcce4d638c9515416465b43cd','mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424'}
for name,h in ps.items():
    v=next(p for p in (here/name,here.parent/'r138_leads/replay_repo'/D/name) if p.is_file()).read_bytes()
    b=sha1(b'blob '+str(len(v)).encode()+b'\0'+v).hexdigest()
    assert b==h
# Exact spatial Fourier/site-source normalized energy via length-four translations,
# cyclic difference d q is NOT a field invariant. Real/imag physical mass profile.
raw=[F(1),F(-1,3),F(1,5),F(2,7)]
phases=[(1,0),(0,-1),(-1,0),(0,1)]
for k in range(4):
    re=[F(phases[(k*x)%4][0],2) for x in range(4)]
    im=[F(phases[(k*x)%4][1],2) for x in range(4)]
    assert sum(v*v for v in re+im)==1
    g=lambda h,j:sum(h[x]*raw[(j-x)%4] for x in range(4))
    de=sum(g(re,j)**2+g(im,j)**2 for j in range(4))
    assert de==sum(raw[x]*raw[y]*phases[k*(x-y)%4][0] for x,y in product(range(4),repeat=2))
    assert de<=sum(map(abs,raw))**2
# Rational surrogate e^(-tλ): (1+tλ/L)^-L, exact Bernoulli companion.
it=0
for L,t,cap in product((1,2,4,9),(F(1,3),F(2),F(5)),(F(1,2),F(3),F(6))):
  for q in range(1,31):
    u=F(q,6)
    s=lambda v:(1+t*v/L)**(-L)
    removed=1-(s(u) if u<=cap else 0)
    assert 0<=removed<=1 and removed<=t*u+s(cap)
    it+=1
# Average quartic monomial on proper signed permutations, literal 192-element group.
group=[]
for p in permutations(range(4)):
  sgn=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
  for eps in product((-1,1),repeat=4):
    if sgn*prod(eps)==1:group.append((p,eps))
assert len(group)==192
mon=[e for e in product(range(5),repeat=4) if sum(e)==4]
def orbit(e,x):
 return F(sum(prod((sign[i]*x[p[i]])**e[i] for i in range(4)) for p,sign in group),len(group))
def radial(x):return sum(i*i for i in x)**2
def harm(x):return sum(i**4 for i in x)-F(radial(x),2)
n=0
# Spherical average coefficients on S^3: E x1^4=1/8, E x1^2x2^2=1/24.
for e in mon:
 m=F(1,8) if 4 in e else F(1,24) if e.count(2)==2 else F(0)
 gamma=2*(orbit(e,(1,0,0,0))-m)
 for x in ((1,2,-3,1),(2,1,1,0),(-2,2,-1,3),(1,0,0,0),(1,1,1,1)):
    assert orbit(e,x)-m*radial(x)==gamma*harm(x)
    n+=1
# Angular source power and explicit one-contact accounting after steps for actual scaling.
fin=0
for l,b in product((2,3,4,6,9),range(1,7)):
 a=F(1,l**6);r0=l**2;r1=l**3;r2=l**4
 assert a*a*r0**6==a**4*r1**8==a**4*r2**6==1
 for h in ((1,1,0,0),(3,-2,1,0)):
  gamma=F(l,b)
  p6=lambda x:sum(y**6 for y in x)
  psi=lambda x:gamma*harm(x)+p6(x)
  assert psi([a*i for i in h])/a**2==gamma*a**2*harm(h)+a**4*p6(h)
  fin+=1
print(f'fourier=4 heat_envelope={it} quartic_orbit={n} scaling_contacts={fin}')
