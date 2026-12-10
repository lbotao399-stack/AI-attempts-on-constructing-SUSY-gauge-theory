"""R135 exact finite source-entropy cap and true moment tradeoff checks.
Finite guards, not a proof of posterior disintegration/interacting estimates.
"""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha1
from itertools import product
from random import Random
here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
pins={
 'variance_endpoint_candidate.md':('r96_research','fe2de8ad9142b770af4af3c92f6054351554e8e0'),
 'lift_score129.md':('r129_research','ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671'),
 'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
 'collective134.md':('r134_research','97ad7d945335f44be0571344c4142ff9559f9e96'),
 'clip_entropy134.md':('r134_research','910b34a068585baa255d1135b4571d86ac7204f4'),
 'clipped_review134.md':('r134_research','3d2afd859b6965f711ce96196d5779229464fe05'),
 'observation134.md':('r134_research','85075931978ed840c8ded1a6905d6971b9dc17e0')}
def gitblob(p):
 b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,pin) in pins.items():
 native='actual_variance_endpoint.md' if name=='variance_endpoint_candidate.md' else name
 paths=[here/native,here/name,here.parent/folder/name,here.parent/'r134_leads/replay_repo'/scope/native]
 assert any(x.is_file() and gitblob(x)==pin for x in paths),name
# Check the exact finite threshold theorem and the tighter actual cap split,
# with rational x square and thus x^(5/2) all exactly rational.
rng=Random(135)
nscalar=nrows=nmass=nexp=0
for B,c,r in product([Q(1,9),Q(3,7),Q(2)], [Q(1,19),Q(2,7),Q(1)], [Q(1,13),Q(3,8),Q(4,3)]):
 R=r*r
 for i in range(70):
  z=Q(i,21); x=z*z; cost=min(x*x/(4*B),c*x/2)
  assert x*x<=R*x+x*x*z/r
  assert (x*x/(4*B)<=c*x/2)==(x<=2*B*c) if x else True
  assert x*x<=(4*B+2*R/c)*cost+x*x*z/r
  nscalar+=1
 for rep in range(15):
  Z=[Q(rng.randrange(0,15),17) for _ in range(30)]
  raw=[Q(rng.randrange(0,20),27) for _ in Z]
  weights=[w/sum(raw) for w in raw]; X=[z*z for z in Z]
  I=sum(w*min(x*x/(4*B),c*x/2) for x,w in zip(X,weights))
  S=sum(w*x*x for x,w in zip(X,weights)); P=sum(w*x*x*z for x,z,w in zip(X,Z,weights))
  small=sum(w*x*x for x,w in zip(X,weights) if x<=2*B*c)
  L1=sum(w*x for x,w in zip(X,weights) if x>2*B*c)
  L2=S-small; L5=sum(w*x*x*z for x,z,w in zip(X,Z,weights) if x>2*B*c)
  assert small<=4*B*I and L1<=2*I/c
  # theta=1/3, 1-theta=2/3; cube both sides of Holder.
  assert L2**3<=L1*L5**2
  assert S<=(4*B+2*R/c)*I+P/r
  nrows+=1
# Truncated pressure maximal-function layer-cake: deterministic finite grid,
# exact expectation and exact survival integration, not an empirical claim.
for rep in range(250):
 a=[Q(rng.randrange(0,100),13) for _ in range(20)];w=[Q(1,len(a))]*len(a)
 M=Q(rng.randrange(0,120),13); grid=sorted(set([Q(0),M]+[v for v in a if v<M]))
 truncated=sum(p*x for p,x in zip(w,a) if x<=M)
 survival=sum((v-u)*sum(p for p,x in zip(w,a) if x>(u+v)/2) for u,v in zip(grid,grid[1:]))
 assert survival==sum(p*min(x,M) for p,x in zip(w,a))>=truncated
 nmass+=1
for p in [Q(21,10),Q(7,3),Q(5,2),Q(8,3),Q(29,10),Q(299,100)]:
 theta=(p-2)/(p-1);bp=2*p/5+Q(3,10);eta=theta+bp/(p-1)
 assert 2==theta+p*(1-theta) and eta==(7*p/5-Q(17,10))/(p-1)
 assert Q(11,10)<eta<Q(5,4)
 if p==Q(5,2):assert theta==Q(1,3) and bp==Q(13,10) and eta==Q(6,5)
 for L in [1,2,5,10]:
  assert Q(11,10)+L-Q(1,3)==Q(23,30)+L
  nexp+=1
# Explicit exact integer-exponent calendar for the p=5/2 threshold beta=b^30;
# beta i ~ b^-30, second term moment ~ b^-39, R=b^-6, sqrt R=b^-3.
for b in [Q(2),Q(3),Q(5)]:
 beta=b**30; R=b**-6; sr=b**-3; i=beta**-2; B0=b**10; c=beta**-1; Qp=b**-39
 assert (4*B0+2*R/c)*i+Qp/sr<=7*(b**-36)
 nexp+=1
print(f'PASS {len(pins)} authentic source pins; {nscalar} exact scalar cap/threshold guards, {nrows} finite weighted Holder/cap traces, {nmass} exact truncation layer-cake checks, {nexp} rational exponent controls')
