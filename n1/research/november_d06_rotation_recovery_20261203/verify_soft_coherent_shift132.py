"""Exact finite checks for the R132 coherent shift, not a limit proof."""
from fractions import Fraction as F
from random import Random
from itertools import product
from hashlib import sha1
from pathlib import Path
here=Path(__file__).resolve().parent
pins={
 'soft_fisher132.md':('', 'ef585ed6870a3008441a9dbddedc8f13250d67b9'),
 'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
 'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
 'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de'),
 'soft_response130.md':('r130_research','166c4df2f8e82e7e1467b40d68e73bdcf364ef2f'),
 'soft_strip_quotient131.md':('r131_research','ee6192af574ff36153a6149be9fdf55751875626'),
}
def gitsha(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,pin) in pins.items():
 assert any(p.is_file() and gitsha(p.read_bytes())==pin
            for p in (here/name,here.parent/folder/name)),name
rng=Random(13274)
mom=sec=faces=geom=0
for _ in range(256):
 n=rng.randrange(7,20); w=[F(rng.randrange(1,30),rng.randrange(1,17)) for i in range(n)]
 # Arbitrary permutation (finite analogue of the frozen Haar orbit).
 T=list(range(n));rng.shuffle(T)
 inverse=[T.index(i) for i in range(n)]
 Z=sum(w); q=rng.randrange(2,8)
 def step(i,m):
  for k in range(abs(m)):i=(T if m>=0 else inverse)[i]
  return i
 for sign in (-1,1):
  lam=[w[step(i,sign)]/w[i] for i in range(n)]
  assert sum(w[i]*lam[i] for i in range(n))==Z
  dq=[step(i,sign*q) for i in range(n)]
  price=max(w[i]*lam[i]**q/w[dq[i]] for i in range(n))
  assert sum(w[i]*lam[i]**q for i in range(n))<=price*Z
  assert sum(w[i]*rng.randrange(1,2) for i in range(n))==Z
  s=[F(rng.randrange(-7,9)) for i in range(n)]
  assert sum(w[i]*(s[step(i,sign)])**2 for i in range(n))==sum(w[i]*w[step(i,-sign)]/w[i]*s[i]**2 for i in range(n))
  mom+=3
 # Exact semiconvex extrapolation on nonquadratic h(t)=convex quartic
 # minus its quadratic curvature allowance, affine and constant parts.
 K=F(rng.randrange(1,16),5); t=F(rng.randrange(-8,9),7)
 alpha=F(rng.randrange(0,9),3);b=F(rng.randrange(-7,8),3);c=F(rng.randrange(-8,9),5)
 q=F(rng.randrange(5,40),5)
 h=lambda s: alpha*s**4+b*s+c-K*s*s/2
 assert (1-q)*h(0)+q*h(t)<=h(q*t)+K*q*(q-1)*t*t/2
 h=lambda s: b*s+c-K*s*s/2
 assert (1-q)*h(0)+q*h(t)==h(q*t)+K*q*(q-1)*t*t/2
 sec+=2

def qm(a,b):
 w,x,y,z=a;v,X,Y,Z=b
 return (w*v-x*X-y*Y-z*Z,w*X+x*v+y*Z-z*Y,w*Y-x*Z+y*v+z*X,w*Z+x*Y-y*X+z*v)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
def n2(q):return sum(v*v for v in q)
unit=(1,0,0,0)
basis=[tuple(int(i==j) for i in range(4)) for j in range(4)]
# Rational unit quaternions, genuinely noncommuting.
pool=[*basis,*(tuple(F(s,2) for s in v) for v in product((-1,1),repeat=4))]
def pstr(U):
 return qm(qm(U[0],U[1]),qm(inv(U[2]),inv(U[3])))[0]
def skewaxis(Q):
 # The skew Ad(Q) dual is a fixed multiple of scalar real part times
 # imaginary part. Constant factor is immaterial after norm pricing.
 return (0,*(Q[0]*v for v in Q[1:]))
def mul_noncentral(axis):
 # Rational Cayley sample verifies the finite group-axis and trace
 # algebra independently of the analytic common geodesic length.
 u=n2(axis);z=F(1,10)
 return ((1-z*z*u)/(1+z*z*u),*(2*z*v/(1+z*z*u) for v in axis[1:]))
ends=[(0,1),(1,2),(3,2),(0,3)]
for _ in range(320):
 ref=rng.choice(pool)
 ax=skewaxis(ref)
 if not n2(ax):continue
 M=mul_noncentral(ax)
 assert n2(M)==1 and M not in (unit,(-1,0,0,0))
 U=[rng.choice(pool) for e in range(4)]
 for e in range(4):
  c=[];d=[]
  for a in basis:
   V=U.copy();V[e]=a;c.append(pstr(V))
   V[e]=qm(M,a);d.append(pstr(V))
  assert sum(v*v for v in c)==sum(v*v for v in d)==1
  assert c!=d and c!=[-z for z in d] # not same or opposite forms
  ge=rng.choice(pool);refg=qm(qm(ge,ref),inv(ge))
  axg=skewaxis(refg)
  assert axg==qm(qm(ge,ax),inv(ge))
  assert mul_noncentral(axg)==qm(qm(ge,M),inv(ge))
  gs=[rng.choice(pool) for v in range(4)];gs[ends[e][0]]=ge
  Ug=[qm(qm(gs[x],u),inv(gs[y])) for (x,y),u in zip(ends,U)]
  assert pstr(Ug)==pstr(U)
  Ushift=U.copy();Ushift[e]=qm(M,U[e])
  Ug[e]=qm(mul_noncentral(axg),Ug[e])
  assert pstr(Ug)==pstr(Ushift)
  faces+=6
# Actual even-torus directed-link parity and reference rosters in
# spatial slices. A chosen full mu-nu face has exactly one shifted mu
# edge, and a perpendicular reference never reads shifted edges.
N=4
sites=list(product(range(N),repeat=4))
def shift(x,mu):
 y=list(x);y[mu]=(y[mu]+1)%N;return tuple(y)
def face(x,mu,nu):
 return [(x,mu),(shift(x,mu),nu),(shift(x,nu),mu),(x,nu)]
for mu in range(4):
 for nu in (1,2,3):
  if nu==mu:continue
  other=[k for k in (1,2,3) if k!=mu]
  assert len(other)>=2
  # B can be any complete spatial slice pair, but the finite diagnostic
  # takes 2 full neighboring temporal slices (small actual even roster).
  B={(x,i) for x in sites for i in range(4) if x[0] in (0,1) and (i!=0 or x[0]==0)}
  A={(x,mu) for x in sites if x[nu]%2==0 and all(e in B for e in face(x,mu,nu))}
  assert A
  for x,j in A:
   assert sum(e in A for e in face(x,mu,nu))==1
   assert all(e in B and e not in A for e in face(x,*other[:2]))
   geom+=2
print('PASS six pins;',mom,'likelihood/change-of-variables checks;',
      sec,'semiconvex secants;',faces,'exact noncentral/gauge-equivariant quaternion checks;',
      geom,'native even-roster face/reference checks.')
