#!/usr/bin/env python3
"""Finite exact replay of R135 flag/positive log and quaternion component algebra.
Curved Gaussian likelihood information, prior curvature moments, and uniform
large-volume bounds are analytic derivations, not proved by these fixtures.
The rational linear density fixture has exact Haar moments on the tested graphs;
it is not the original exponential vMF channel numerically discretized.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as Q
from itertools import product
from random import Random
here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
pins={
 'observation134.md':('r134_research','85075931978ed840c8ded1a6905d6971b9dc17e0'),
 'observation_review134.md':('r134_research','9deed0288f35e99bc727e06d567de1c7c54e3c7a'),
 'actual_noise_localization.md':('d06_r85','5bfded6d3b6d93a0eddba199b4398323e53ac015'),
 'center_quotient_covariant_transport.md':('d06_r84','cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9'),
 'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
 'lift_score129.md':('r129_research','ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671'),
 'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
 'collective134.md':('r134_research','97ad7d945335f44be0571344c4142ff9559f9e96'),
 'clip_entropy134.md':('r134_research','910b34a068585baa255d1135b4571d86ac7204f4')}
for name,(folder,pin) in pins.items():
 cand=(here/name,here.parent/folder/name,here.parent/'r134_leads/replay_repo'/scope/name)
 b=next(x for x in cand if x.is_file()).read_bytes()
 assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin,name

# Positive flag mixture exactly reconstructs the density; independent subsets
# factor. Use an arbitrary rational kernel value within the proved small-r
# bound and arbitrary positive values when p=1.
mixture=0
for r in (Q(1,1000),Q(1,48),Q(1,12),Q(1,8),Q(7,5)):
 p=min(Q(1),8*r)
 ks=[1+p*Q(i,20) for i in range(-10,11)] if p<1 else [Q(i,7) for i in range(1,29)]
 for k in ks:
  h=1+(k-1)/p
  assert h>0 and ((1-p)+p*h==k)
  if p<1: assert Q(1,2)<=h<=Q(3,2)
  mixture+=1
rng=Random(1352026)
products=0
for n in range(1,9):
 for _ in range(16):
  ps=[Q(rng.randint(1,10),10) for i in range(n)]
  hs=[Q(rng.randint(1,12),8) for i in range(n)]
  k=[1-p+p*h for p,h in zip(ps,hs)]
  def prod(xs):
   r=Q(1)
   for x in xs:r*=x
   return r
  v=sum(prod(p*h if a else 1-p for p,h,a in zip(ps,hs,flags))
        for flags in product((0,1),repeat=n))
  assert v==prod(k)
  products+=1

# Exact quaternion unit coordinate design: actual Haar terms of polynomial
# degree <=3 in each independent site variable. All odd moments are zero;
# all degree-two moments agree with normalized S^3 Haar.
def qmul(a,b):
 w,x,y,z=a; W,X,Y,Z=b
 return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def conj(a):return (a[0],-a[1],-a[2],-a[3])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
Qbasis=[tuple(s if j==i else 0 for j in range(4)) for i in range(4) for s in (-1,1)]
for n in (1,2,3):
 for inds in product(range(4),repeat=n):
  m=sum(prod(Q(u[i]) for i in inds) for u in Qbasis)/8
  expected=Q(1,4) if n==2 and inds[0]==inds[1] else Q(0)
  assert m==expected
# density linear fixture h(theta,u)=1+(c/den) theta.u, each coefficient |c|<den.
# Edges (site tail, site head, stored hidden quaternion, direction, c).
# All edges local to the explicit finite component; gauge transforms and
# orientation reversal are native quaternion algebra.
def likelihood(edges, derivative_edge=None, tangent=None, den=8):
 vertices=tuple(sorted(set(x for e in edges for x in e[:2])))
 pos={x:i for i,x in enumerate(vertices)}; total=0
 for g in product(Qbasis,repeat=len(vertices)):
  val=1
  for j,(a,b,u,th,c) in enumerate(edges):
   if j==derivative_edge:
    val*=c*dot(th,qmul(qmul(g[pos[a]],tangent),conj(g[pos[b]])))
   else:
    val*=den+c*dot(th,qmul(qmul(g[pos[a]],u),conj(g[pos[b]])))
  total+=val
 return Q(total,8**len(vertices)*den**len(edges))
Id=(1,0,0,0); tree_count=cycle_count=factor_count=0
for trial in range(6):
 def row(a,b):return (a,b,rng.choice(Qbasis),rng.choice(Qbasis),rng.randint(1,7))
 tree=[row(0,1),row(1,2),row(1,3)]
 assert likelihood(tree)==1
 tree_count+=1
 square=[row(0,1),row(1,2),row(2,3),row(3,0)]
 # Leaf attached to a real cycle contributes exactly no dependence, even if
 # residual has large coefficient and orientation reversed.
 assert likelihood(square+[row(4,1)])==likelihood(square)
 cycle_count+=1
 # Two connected components with independent gauge vertices, one edge each.
 e1=row(0,1);e2=row(2,3)
 assert likelihood([e1,e2])==likelihood([e1])*likelihood([e2])==1
 factor_count+=1
 # Tree-fixed chord first derivative on the genuine square tangent; degree
 # at each site <=2 so this is exact continuous Haar, not only finite group.
 square=[(a,b,Id,th,c) for a,b,u,th,c in square]
 for T in ((0,1,0,0),(0,0,1,0),(0,0,0,1)):
  assert likelihood(square,derivative_edge=3,tangent=T)==0
  cycle_count+=1

# Exact log-integral Hessian identity, positive weighted finite analog of
# differentiating the smooth quaternion gauge average.
log_hess=0
for m in range(1,21):
 for _ in range(20):
  w=[Q(rng.randint(1,9),rng.randint(1,9)) for i in range(m)]
  d=[Q(rng.randint(-10,10),rng.randint(1,10)) for i in range(m)]
  h=[Q(rng.randint(-10,10),rng.randint(1,10)) for i in range(m)]
  z=sum(w); zp=sum(x*y for x,y in zip(w,d)); zpp=sum(x*(y*y+v) for x,y,v in zip(w,d,h))
  mean=lambda a:sum(x*y for x,y in zip(w,a))/z
  assert zpp/z-(zp/z)**2 == mean(h)+mean([x*x for x in d])-mean(d)**2
  assert mean([x*x for x in d])-mean(d)**2==mean([(x-mean(d))**2 for x in d])>=0
  log_hess+=1

# Actual independent-radius/conditional activation bookkeeping. This finite
# sample radius law includes large radii with p=1; it models exactly the
# overcounted component-probability argument, not the Gaussian moment integral.
rad=((Q(1,40),Q(1,2)),(Q(1,10),Q(1,3)),(Q(3),Q(1,6)))
prob=lambda x:min(1,8*x)
pa=sum(w*prob(r) for r,w in rad); pw=sum(w*prob(r)*(1+r)**4 for r,w in rad)
weights=0
for n in range(4,8):
 # Candidate whole component with m internal links; add one active-boundary
 # mask outside (two potential boundary edges). Whole component membership
 # can be highly non-independent; requiring all internal active overcounts.
 for m in range(4,n+1):
  actual=Q(0); activated=Q(0); weighted_sum=Q(0)
  for rr in product(rad,repeat=n):
   a=prod(w for r,w in rr)*prod(prob(r) for r,w in rr[:m])
   M=max(1+r for r,w in rr[:m])**4
   boundary=prod(1-prob(r) for r,w in rr[m:])
   actual+=a*boundary*M
   activated+=a*M
   weighted_sum+=a*sum((1+r)**4 for r,w in rr[:m])
  assert actual<=activated<=weighted_sum==m*pw*pa**(m-1)
  weights+=1
# Cycle-size and uniform extraction of four sqrt(t) factors.
tails=0
for y in [Q(1,2),Q(1,10),Q(1,99)]:
 for m in range(4,60):
  assert y**m==y**4*y**(m-4) <= y**4*Q(1,2)**(m-4)
  tails+=1
print(f'PASS {len(pins)} immutable input pins; {mixture} scalar and {products} product mixtures; {tree_count} actual Haar tree, {cycle_count} cycle/zero-first-jet and {factor_count} component fixtures; {log_hess} exact normalized log Hessian identities; {weights} all-radius whole component weight fixtures, {tails} four-factor tail guards.')
