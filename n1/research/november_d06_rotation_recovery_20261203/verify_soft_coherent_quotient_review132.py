"""Independent finite conditional-quotient regression for final shift §4.
Toy finite orbit law isolates the old-good-event logic; not physical Wilson.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from pathlib import Path
from hashlib import sha1
here=Path(__file__).resolve().parent
pins={'soft_coherent_shift132.md':('r132_research','71fafcafa0c4f2c379ba549f4ad796552355ec0f'),
      'soft_strip_quotient131.md':('r131_research','ee6192af574ff36153a6149be9fdf55751875626'),
      'soft_stratified131.md':('r131_research','8bc1b281ea2124c2008916a222205a0f822f16e2')}
def blob(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,pin) in pins.items():
 assert any(p.is_file() and blob(p.read_bytes())==pin for p in (here/name,here.parent/folder/name)),name
rng=Random(13284)
n=0
keys=list(product(range(5),range(2),range(2),range(2)))
# k=(adjoint x, relative winding w, face syndrome chi, latent flat orbit eta).
Z=lambda k:k[:2]
G=lambda k:k[2]==0
C=lambda k:(*k[:3],k[3]^1)
# bijection on all raw coordinates and commutes with C. Importantly T can
# change syndrome, and the new reduced label may depend on the OLD syndrome.
def T(k):
 x,w,chi,eta=k
 return ((x+1)%5,w^chi,chi^int(x%2==0),eta)
inv={T(k):k for k in keys}
assert len(inv)==len(keys)
assert all(T(C(k))==C(T(k)) for k in keys)
assert any(G(k) and not G(T(k)) for k in keys)
assert any(Z(T(k))!=Z(T(l)) for k in keys for l in keys if Z(k)==Z(l))
assert all(Z(T(k))==Z(T(l)) for k in keys for l in keys if Z(k)==Z(l) and G(k) and G(l))
for _ in range(100):
 # strictly positive density invariant under hidden flat-center action.
 # create weights on x,w,chi exactly; eta uniformly lifted.
 weights={k:rng.randrange(1,30)*(100 if k[2]==0 else 1) for k in product(range(5),range(2),range(2))}
 total=sum(weights[k[:3]] for k in keys)
 p={k:F(weights[k[:3]],total) for k in keys}
 def E(fun,cond=lambda k:True):
  mass=sum(p[k] for k in keys if cond(k)); assert mass>0
  return sum(p[k]*fun(k) for k in keys if cond(k))/mass
 def PZ(fun,k):return E(fun,lambda l:Z(l)==Z(k))
 f0={k:F(rng.randrange(-9,11)) for k in weights}
 f=lambda k:f0[k[:3]]
 fh={k:PZ(f,k) for k in keys}
 Q=lambda k:fh[T(k)]
 Qh={k:PZ(Q,k) for k in keys}
 bad=E(lambda k:int(not G(k)))
 gate_error=E(lambda k:(Q(k)-Qh[k])**2)
 # q1=4: exact square for <=5 ||Q||_4² p_bad^(1/2).
 assert gate_error**2<=25*E(lambda k:Q(k)**4)*bad
 # h transported by correct inverse likelihood; q=p=8, theta=1/6.
 h=lambda k:f(k)-fh[k]
 lam=lambda k:p[inv[k]]/p[k]
 shifted=E(lambda k:h(T(k))**2)
 assert shifted==E(lambda k:lam(k)*h(k)**2)
 assert shifted**24<=E(lambda k:lam(k)**8)**3 * E(lambda k:h(k)**2)**20 * E(lambda k:h(k)**8)
 # (||Q||_4²<=||lam||_8^(1/2)||fhat||_(32/7)²<=...||fhat||_8²)
 assert E(lambda k:Q(k)**4)**8<=E(lambda k:lam(k)**8) * E(lambda k:fh[k]**8)**4
 # Stronger exact norm triangle via rational square comparisons.
 a=E(lambda k:(f(T(k))-f(k)-(Qh[k]-fh[k]))**2)
 b=shifted;c=E(lambda k:h(k)**2);d=gate_error
 assert a<=3*(b+c+d)
 n+=1
print('PASS',len(pins),'source pins;',n,'exact old-gate center-orbit shifted-projection/interpolation fixtures')
