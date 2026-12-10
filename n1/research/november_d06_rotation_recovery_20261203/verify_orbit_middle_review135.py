#!/usr/bin/env python3
"""Independent exact algebra/finite group checks; not a proof of continuous Gibbs estimates."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import hashlib

HERE=Path(__file__).resolve().parent
SCOPE='n1/research/november_d06_rotation_recovery_20261203'
PINS={
 'observation134.md':'85075931978ed840c8ded1a6905d6971b9dc17e0',
 'observation_review134.md':'9deed0288f35e99bc727e06d567de1c7c54e3c7a',
 'actual_noise_localization.md':'5bfded6d3b6d93a0eddba199b4398323e53ac015',
 'center_quotient_covariant_transport.md':'cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9',
 'actual_scalar_source_entropy.md':'ef917c7b875f30f4472b435d31505faea48424c1',
 'lift_score129.md':'ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671',
 'compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43',
 'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
 'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
}
def blob(p):
 b=p.read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,h in PINS.items():
 paths=[HERE/name,HERE.parent/'r134_leads/replay_repo'/SCOPE/name,HERE.parent/'r134_research'/name]
 assert any(p.is_file() and blob(p)==h for p in paths),name

# Exact rational guards for the native exponential estimate via
# exp(x)<=1/(1-x) on [0,1). The latter analytic fact is independent.
ng=0
for k in range(1,128):
 r=Q(k,1024)
 assert r<Q(1,8)
 lower=1-2*r; upper=1/(1-2*r)
 p=8*r
 assert 1+(lower-1)/p>=Q(1,2)
 assert 1+(upper-1)/p<=Q(3,2)
 for j in range(9):
  kval=lower+(upper-lower)*Q(j,8)
  h=1+(kval-1)/p
  assert (1-p)+p*h==kval and Q(1,2)<=h<=Q(3,2)
  ng+=1

# Quaternion Q8 fixture, exact finite subgroup Haar. h=1+c dot(theta,u)
# is a normalized polynomial surrogate for continuous residual, not an
# assertion of finite sampling quadrature for original exponential.
ONE=(1,0,0,0)
Q8=tuple(tuple(s if i==j else 0 for i in range(4)) for j in range(4) for s in (1,-1))
def conj(a):return (a[0],-a[1],-a[2],-a[3])
def mul(a,b):
 w,x,y,z=a; p,q,r,s=b
 return (w*p-x*q-y*r-z*s,w*q+x*p+y*s-z*r,w*r-x*s+y*p+z*q,w*s+x*r-y*q+z*p)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def k(theta,u,c=Q(1,3)):return 1+c*dot(theta,u)
for q in Q8:
 assert mul(q,conj(q))==ONE
 assert sum(k(q,u) for u in Q8)==8
 assert sum(k(u,q) for u in Q8)==8

# Use independent transfer summation by matrices for a path/cycle.
def emat(theta,u,rev=False,jet=None):
 def e(g,h):
  if rev: g,h=h,g
  if jet is not None: return Q(1,3)*dot(theta,mul(mul(g,jet),conj(h)))
  return k(theta,mul(mul(g,u),conj(h)))
 return [[e(g,h) for h in Q8] for g in Q8]
def mm(A,B): return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def trace(A): return sum(A[i][i] for i in range(8))
def prodm(ms):
 A=ms[0]
 for B in ms[1:]: A=mm(A,B)
 return A
ntree=ncycle=njet=0
for i in range(8):
 for j in range(8):
  us=[Q8[i],Q8[j],Q8[(i+j)%8],Q8[(i+2*j)%8]]
  th=[Q8[(i+3*j)%8],Q8[(i+1)%8],Q8[(j+2)%8],Q8[(i+j+3)%8]]
  # Every alternating stored orientation is allowed.
  rev=[False,True,False,True]
  mats=[emat(a,b,r) for a,b,r in zip(th,us,rev)]
  P=prodm(mats)
  assert sum(map(sum,P))==8**5 # Haar path normalization
  ntree+=1
  # Tree-fixed full cycle likelihood; independent site gauge change must
  # give exact same function for frozen directions.  Choose arbitrary g's.
  gs=[Q8[(i+k*j)%8] for k in range(4)]
  us2=[]
  for e,u in enumerate(us):
   g,h=gs[e],gs[(e+1)%4]
   if rev[e]:g,h=h,g
   us2.append(mul(mul(g,u),conj(h)))
  P2=prodm([emat(a,b,r) for a,b,r in zip(th,us2,rev)])
  assert trace(P)==trace(P2)
  assert trace(P)>0
  ncycle+=1
  # Three tangent directions at all flat chords, independent chord
  # derivative. Global conjugation in Q8 already negates each basis tangent.
  flat=[emat(a,ONE,r) for a,r in zip(th,rev)]
  for X in [(0,1,0,0),(0,0,1,0),(0,0,0,1)]:
   for e in range(4):
    a=flat[:];a[e]=emat(th[e],ONE,rev[e],jet=X)
    assert trace(prodm(a))==0
    njet+=1

# Exact algebraic log Hessian identity at a fixed finite integral of
# positive weights, arbitrary real jets (surrogate for (6)).
nhess=0
for w in product([Q(1,5),Q(2,3),Q(5,4)],repeat=3):
 for a in product([Q(-1,2),Q(1,3),Q(3,2)],repeat=3):
  b=[Q(1,7),Q(-2,5),Q(3,2)];Z=sum(w)
  Zp=sum(x*y for x,y in zip(w,a));Zpp=sum(x*(y*z+v) for x,y,z,v in zip(w,a,a,b))
  lhs=Zpp/Z-Zp**2/Z**2
  mean=Zp/Z;mean2=sum(x*y*y for x,y in zip(w,a))/Z
  var=mean2-mean**2;assert var>=0 and var<=mean2
  rhs=sum(x*y for x,y in zip(w,b))/Z+var
  assert lhs==rhs and abs(lhs)<=max(map(abs,b))+max(map(abs,a))**2
  nhess+=1

# Independent finite radius/flag fixture. Each edge radius is one of two
# exact rational values, including a large radius with p=1. Verify true
# component membership factor bound in (11), with a boundary neighbor
# and unrelated edge; not a Gaussian tail test.
radii=[Q(1,32),Q(3,2)];rw=[Q(7,8),Q(1,8)]
states=[]
for r,w in zip(radii,rw):
 p=min(1,8*r)
 states.extend([(r,0,w*(1-p)),(r,1,w*p)])
mu=sum(p for r,a,p in states if a); weighted=sum(p*(1+r)**4 for r,a,p in states if a)
m=4
# edges 0..3 cycle; 4 touches the cycle, 5 entirely separated
LHS=Q(0);LHSall=Q(0);sep=Q(0)
for entries in product(states,repeat=6):
 r,a,prob=zip(*entries); w=Q(1)
 for v in prob:w*=v
 if all(a[e] for e in range(m)):
  LHSall+=w*(1+max(r[:m]))**4
  if not a[4]:LHS+=w*(1+max(r[:m]))**4
 if a[5]:sep+=w
assert sep==mu
assert LHS==(1-mu)*LHSall
assert LHS<=LHSall<=m*weighted*mu**(m-1)
print(f'PASS {len(PINS)} true source pins, {ng} exact low-radius/mixture guards, {ntree} path normalization, {ncycle} gauge-transformed cycle checks, {njet} independent flat tangent cancellations, {nhess} exact log Hessian controls, finite activated-radius component overcount on 6 edges')
