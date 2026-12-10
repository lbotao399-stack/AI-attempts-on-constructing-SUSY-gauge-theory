#!/usr/bin/env python3
"""Finite exact checks of the conditional decomposition / held-source and
sparse collar support algebra. The finite positive spin fixture is not a
Wilson/continuum simulation; the proof uses real SU(2) Haar and actual pins.
"""
from hashlib import sha1
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
pins={
'sparse_orbit_localization.md':('d06_r86','b5b5aa9f52cb3fc5ff15c431c7a3e720039d9a6a'),
'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
'actual_noise_localization.md':('d06_r85','5bfded6d3b6d93a0eddba199b4398323e53ac015'),
'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
'collective134.md':('r134_research','97ad7d945335f44be0571344c4142ff9559f9e96'),
'clip_entropy134.md':('r134_research','910b34a068585baa255d1135b4571d86ac7204f4'),
'observation_hessian133.md':('r133_research','3d25529a605e121e014d93266f109938d5c48ca5'),
'observation_hessian_review133.md':('r133_research','1076a7df40f08dd34033e45dd55a41426332c449')}
for name,(folder,pin) in pins.items():
 candidates=(here/name,here.parent/folder/name,here.parent/'r134_leads/replay_repo'/scope/name)
 raw=next(p for p in candidates if p.is_file()).read_bytes()
 assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==pin,name

def prod(xs):
 p=1
 for x in xs:p*=x
 return p
# Exact compact graph analog: local positive nearest neighbor interactions
# on a circle. H is the two separating points; S thickens each by one.
# Conditionally held observation weight O_h cancels in the derivative.
n=12; H=(0,6); S=(0,1,5,6,7,11); ext=tuple(i for i in range(n) if i not in S)
states=list(product((-1,1),repeat=n))
def qx(u):return u[0]*u[1]+u[1]
def qy(u):return u[6]*u[7]+u[7]
def Lw(u):return prod(2+u[i]*u[(i+1)%n] for i in range(n))
def obs(u,j):return prod(3+j[k]*u[e] for k,e in enumerate(S))
def group(rows,key):
 d=defaultdict(list)
 for u,p in rows:d[tuple(u[i] for i in key)].append((u,p))
 return d
def mean(rows,f):return Q(sum(p*f(u) for u,p in rows),sum(p for u,p in rows))
def cov(rows,f,g):return mean(rows,lambda u:f(u)*g(u))-mean(rows,f)*mean(rows,g)
key=lambda u,T:tuple(u[i] for i in T)
checks=0; mismatch=0; slope=0; scores=0
for j in ((1,)*6,(-1,)*6,(1,-1,1,-1,1,-1),(-1,1,1,1,-1,1)):
 rows=[(u,Lw(u)*obs(u,j)) for u in states]
 hh=group(rows,H); ss=group(rows,S); ee=group(rows,ext)
 # Exact two conditional factorizations qx,qy given either separator.
 for rr in tuple(hh.values())+tuple(ss.values()):
  assert cov(rr,qx,qy)==0
  checks+=1
 fx={h:mean(rr,qx) for h,rr in hh.items()}; fy={h:mean(rr,qy) for h,rr in hh.items()}
 f=lambda u:fx[key(u,H)]; g=lambda u:fy[key(u,H)]
 sx={h:mean(rr,qx) for h,rr in ss.items()}; sy={h:mean(rr,qy) for h,rr in ss.items()}
 fs=lambda u:sx[key(u,S)]; gs=lambda u:sy[key(u,S)]
 # Fixed-time sparse endpoint: with conditional residual on S zero,
 # cov(qx,qy|J)=cov(E(qx|S),E(qy|S)|J), same for H.
 assert cov(rows,qx,qy)==cov(rows,f,g)==cov(rows,fs,gs)
 z=sum(p for _,p in rows)
 # Outer exterior total covariance, using *same* fixed f(H), not E(qx|H,v).
 cp=sum(Q(sum(p for _,p in rr),z)*cov(rr,f,g) for rr in ee.values())
 mx=lambda u:mean(ee[key(u,ext)],f); my=lambda u:mean(ee[key(u,ext)],g)
 assert cov(rows,f,g)==cp+cov(rows,mx,my)
 checks+=2
 for h,rr in hh.items():
  # At each held h, direct log derivative of true prior is sum adjacent
  # rational contributions. Observation on held e is a common scalar.
  e=0; k=S.index(e)
  dp=lambda u:Q(u[-1],2+u[0]*u[-1])+Q(u[1],2+u[0]*u[1])
  do=Q(j[k],3+j[k]*h[0]); dq=lambda u:u[1]
  A=sum(p*qx(u) for u,p in rr); B=sum(p for _,p in rr)
  Ap=sum(p*(dq(u)+qx(u)*(dp(u)+do)) for u,p in rr)
  Bp=sum(p*(dp(u)+do) for u,p in rr)
  assert (Ap*B-A*Bp)/B**2==mean(rr,dq)+cov(rr,qx,dp)
  slope+=1
  for _,sub in list(group(rr,ext).items())[:8]:
   mismatch+=mean(sub,qx)!=fx[h]
 # Every e farther than one edge from unobserved exterior has identical
 # prior link score for arbitrary frozen exteriors, on the same S config.
 sample=states[0]
 for e in H:
  rr=[u for u in states if key(u,S)==key(sample,S)]
  def score(u):return Q(u[(e-1)%n],2+u[e]*u[(e-1)%n])+Q(u[(e+1)%n],2+u[e]*u[(e+1)%n])
  assert len(set(map(score,rr)))==1
  scores+=1
assert mismatch>0

# Literal cut-neighborhood geometry on a two-coordinate periodic cross
# section; use endpoints to classify stored links. Check margin including
# wrapped cuts in nearest-neighbor coordinate distances (fine max norm).
geom=0
for n,ell,R,w in ((32,16,1,5),(48,24,2,9),(64,32,2,12)):
 def circle(a,b):return min((a-b)%n,(b-a)%n)
 def cutd(v):return min(circle(a,b) for a in v for b in range(0,n,ell))
 def nodes(e):
  x,y,i=e;return ((x,y),((x+(i==0))%n,(y+(i==1))%n))
 links=list(product(range(n),range(n),range(2)))
 Hlinks=[e for e in links if min(map(cutd,nodes(e)))<=3*R]
 Slinks={e for e in links if min(map(cutd,nodes(e)))<=w}
 assert set(Hlinks)<=Slinks
 # Min distance from an H endpoint near a cut to any endpoint outside S
 # costs at least w-3R; the opposite endpoint can add one stored-link offset.
 for e in Hlinks:
  assert min(map(cutd,nodes(e)))<=3*R
  assert max(map(cutd,nodes(e)))<=3*R+1
  geom+=1
 for e in links:
  if e not in Slinks:assert min(map(cutd,nodes(e)))>=w+1
  geom+=1
print(f'PASS {len(pins)} immutable source pins; {checks} exact separator/outer total covariance and endpoint fixtures; {slope} held-observation derivative cancellations, {mismatch} nonidentification controls, {scores} exterior score locality, {geom} periodic stored-link margin guards.')
