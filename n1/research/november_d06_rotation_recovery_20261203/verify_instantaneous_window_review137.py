#!/usr/bin/env python3
"""Independent exact controls for the actual R137 instantaneous spectral window.
Finite matrix fixtures check placement and cutoff algebra, not Wilson dynamics.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
from math import comb
import hashlib
import sympy as sp

here=Path(__file__).resolve().parent
scope="n1/research/november_d06_rotation_recovery_20261203/"
pins={
"haar_ball_wilson_graphs.md":"be4e1b97b58210697fd03a5f1034b26dd486e17d",
"original_electric_spin_exponential_moments.md":"e51c0833e60f793290b59e3047ee3a8de7168916",
"electric_fsum_lead113.md":"1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b",
"physical_tangent135.md":"5ce06f93e14920da28523e5bf823a72d3ac6d4fa",
"charged_gram136.md":"e6219c249cee8ee7da9c8d82ed39b19a4d770c14",
"flip117.md":"2f262908c32852321d5754cd941755124641bc73",
"ward127.md":"b2632951aa62365ef79267b0f9095ae3464ac8be",
"sandwich117.md":"e91501096e72978cbbaed5c09857360d7c7a5d45",
"electric_candidate115.md":"7fdc2384262321fa4505acdc919eee24a08baf0c",
"source_transfer_theorem.md":"75324f1cb1179284b54652d2eb2dc8f16e2087a5",
"all_slab_majorana_transfer.md":"e43f6139774cd87ca54f764fa8f9705667c8726c",
"critical_mass_subpole_signed_chessboard.md":"f2f17d338387bba7ef075c905fcffe116fae9151",
}
def blob(p):
 b=p.read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
roots=[here,here.parent/'r137_leads/replay_repo',here.parent/'r136_leads/replay_repo']
for name,sha in pins.items():
 paths=[]
 for r in roots:
  if (r/name).is_file():paths.append(r/name)
  if (r/scope/name).is_file():paths.append(r/scope/name)
  if name in ['source_transfer_theorem.md','all_slab_majorana_transfer.md','critical_mass_subpole_signed_chessboard.md']:
   if r.resolve()!=here.resolve():paths.extend(r.rglob(name))
   else:
    p=here.parents[2]
    if (p/'n1').is_dir():paths.extend((p/'n1').rglob(name))
 assert any(blob(p)==sha for p in paths), (name,sha)

rng=Random(137120300)
c=Counter()
def block(a,b): return sp.diag(a,b)
def raw(m,n): return sp.Matrix(m,n,lambda i,j:rng.randint(-3,3))
def pos(n): 
 M=raw(n,n);return M*M.T+sp.eye(n)
# Exact two-sector positive transfer and charged operators. Central k acts
# equally on the color sectors. J preserves the sectors, with no commutation
# of actual spin/Fock factors or C with k required.
for rep in range(12):
 J=block(pos(2),pos(2)); k=sp.diag(2,3,2,3);K=k*k
 C=J*J.T; Y=J.T*k; X=k*C*k; T=Y*Y.T
 P=sp.diag(1,1,0,0)
 assert X==Y.T*Y and T==J.T*K*J
 # A single charged, skew generator commuting with k in this fixture.
 H=sp.diag(rng.randint(1,3),rng.randint(1,3))
 O=sp.zeros(4);O[2:4,0:2]=H;O[0:2,2:4]=-H
 assert O*k==k*O
 Orel=J.inv()*O*J
 assert O*Y.T==Y.T*Orel
 c['capped midpoint relative intertwiner']+=1
 for N in range(5,9):
  for t in range(1,N-1):
   val=sp.trace(P*X**(N-t)*O.T*X**t*O)
   native=sp.trace(P*C*(K*C)**(N-t-1)*K*O.T*C*(K*C)**(t-1)*K*O)
   assert val==native and val>=0
   c['two genuine midpoint marked cuts']+=1
   W=-J.T*O*J.T.inv()
   assert W*Y==-Y*O
   site=sp.trace(P*T**(N-t)*W.T*T**t*W)
   if t+1<N: assert site==sp.trace(P*X**(N-t-1)*O.T*X**(t+1)*O)
   c['relative derivative one-clock shift']+=1
   # General bounded odd b commuting k, not assumed commuting C or J.
   b=sp.zeros(4);b[0:2,2:4]=H
   U=J.T*b.T*J.T.inv()
   assert U*Y==Y*b.T
   site=sp.trace(P*T**(N-t)*U.T*T**t*U)
   mid=sp.trace(P*X**(N-t-1)*b*X**(t+1)*b.T)
   assert site==mid and site>=0
   c['odd relative one-clock shift']+=1
# Elementary source ratio and strict near-energy-bin geometry, using
# rational thresholds q=e^-d and all ties/boundaries explicitly.
for q in [F(1,2),F(4,5),F(9,10),F(99,100)]:
 for reps in range(40):
  n,m=5,7;N=8;t=3
  lam=[q**rng.randint(0,9)*rng.choice([F(1),(1+q)/2]) for i in range(n)]
  mu=[q**rng.randint(0,16)*rng.choice([F(1),(1+q)/2]) for i in range(m)]
  O=[[F(rng.randint(-2,2)) for i in range(n)] for z in range(m)]
  p=[x**N/sum(y**N for y in lam) for x in lam]
  S=sum(p[i]*(mu[z]/lam[i])**t*O[z][i]**2 for i in range(n) for z in range(m))
  near=[sum(O[z][i]**2 for z in range(m) if mu[z]>=q**3*lam[i]) for i in range(n)]
  assert sum(p[i]*near[i] for i in range(n))<=q**(-3*t)*S
  c['positive short moment Markov']+=1
  def bn(x):
   b=0
   while x<=q**(b+1):b+=1
   return b
  normsq=sum(x*x for row in O for x in row)
  pairerr=F(0); higherr=F(0); hi=[sum(O[z][i]**2 for z in range(m) if mu[z]<q**(bn(lam[i])+7)) for i in range(n)]
  for i,j in product(range(n),repeat=2):
   if not(q*lam[i]<=lam[j]<lam[i]):continue
   bi,bj=bn(lam[i]),bn(lam[j])
   assert bj in (bi,bi+1)
   qi={z for z in range(m) if mu[z]>q**(bi+2)}
   qj={z for z in range(m) if mu[z]>q**(bj+2)}
   assert qi<=qj
   assert all(mu[z]>=q**3*lam[i] for z in qj)
   assert all(mu[z]<=q*lam[i] for z in range(m) if z not in qi)
   raw=sum(O[z][j]*O[z][i] for z in range(m))
   kept=sum(O[z][j]*O[z][i] for z in range(m) if z not in qi|qj)
   err=sum(O[z][j]*O[z][i] for z in qj)
   assert raw-kept==err
   pairerr+=p[i]*err**2
   Hi={z for z in range(m) if mu[z]<q**(bi+7)}
   Hj={z for z in range(m) if mu[z]<q**(bj+7)}
   assert Hj<=Hi and not(Hi&qj)
   assert all(mu[z]/lam[i]<=q**6 for z in Hi)
   kept_both=sum(O[z][j]*O[z][i] for z in range(m) if z not in qi|qj|Hi|Hj)
   high=sum(O[z][j]*O[z][i] for z in Hi)
   assert raw-kept_both==err+high
   assert all(q**7*lam[i]<=mu[z]<=q*lam[i] for z in range(m) if z not in qi|Hi)
   higherr+=p[i]*high**2
   c['adjacent strict-bin Gram identity']+=1
   c['two-sided strict Gram identity']+=1
  assert pairerr<=2*normsq*sum(p[i]*near[i] for i in range(n))
  assert higherr<=normsq*sum(p[i]*hi[i] for i in range(n))
  c['dimension-free near cutoff control']+=1
print(len(pins),'immutable source pins')
for k,v in sorted(c.items()):print(v,k)
