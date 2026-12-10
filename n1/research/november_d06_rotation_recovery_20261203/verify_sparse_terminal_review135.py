#!/usr/bin/env python3
"""Independent exact finite geometry and conditioning checks for sparse terminal.
No numerical claim about the Wilson Gibbs infinite-scale Hessian is made.
"""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict
import hashlib
HERE=Path(__file__).resolve().parent
SCOPE='n1/research/november_d06_rotation_recovery_20261203'
PINS={
 'sparse_orbit_localization.md':'b5b5aa9f52cb3fc5ff15c431c7a3e720039d9a6a',
 'actual_noise_localization.md':'5bfded6d3b6d93a0eddba199b4398323e53ac015',
 'actual_scalar_source_entropy.md':'ef917c7b875f30f4472b435d31505faea48424c1',
 'compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43',
 'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
 'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
 'observation_hessian133.md':'3d25529a605e121e014d93266f109938d5c48ca5',
 'observation_hessian_review133.md':'1076a7df40f08dd34033e45dd55a41426332c449',
}
def blob(p):
 b=p.read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for f,h in PINS.items():
 assert any(p.is_file() and blob(p)==h for p in [HERE/f,HERE.parent/'r134_leads/replay_repo'/SCOPE/f,HERE.parent/'r134_research'/f]),f

# Explicit stored (positive oriented) link graph geometry in a 2D periodic
# box; no Wilson probabilistic estimate inferred from this finite fixture.
N=64; cuts=(0,32);R=1;w=10
xs=list(product(range(N),repeat=2));links=[(x,i) for x in xs for i in range(2)]
def step(x,i):x=list(x);x[i]=(x[i]+1)%N;return tuple(x)
def ends(e): x,i=e; return (x,step(x,i))
def circle(a,b):return min((a-b)%N,(b-a)%N)
def dcut(x):return min(circle(a,c) for a in x for c in cuts)
def strip(e,r):return min(dcut(x) for x in ends(e))<=r
H={e for e in links if strip(e,3*R)};S={e for e in links if strip(e,w)}
assert H<S
O=set(links)-S
# Boundary-reading variables in S must be at a distance from H. Verify
# by triangle through actual two-endpoint periodic metric; expand all
# graph-neighbor links whose anchors are within R+2.
def nearlinks(x,r):return [(( (x[0]+dx)%N,(x[1]+dy)%N),i) for dx,dy in product(range(-r,r+1),repeat=2) for i in range(2)]
for e in H:
 assert all(f not in O for f in nearlinks(e[0],w-3*R-2))
B={e for e in S if any(f in O for f in nearlinks(e[0],R+2))}
assert B.isdisjoint(H)
for e in B:
 assert min(dcut(x) for x in ends(e))>=w-R-3
# Read radius R centered on site x meets at most one H^c cell. No
# actual action support assertion made; this tests separation premise.
def cell(e):
 a,b=ends(e);g=lambda x:tuple(i//32 for i in x)
 assert g(a)==g(b);return g(a)
for x in xs:
 assert len({cell(f) for f in nearlinks(x,R) if f not in H})<=1

# Exact conditioning and total covariance on a finite ring with actual
# positive local pair interactions and positive one-site observation factors.
L=16;H1=(0,4,8,12);S1=tuple(sorted({(h+d)%L for h in H1 for d in (-1,0,1)}));O1=tuple(i for i in range(L) if i not in S1)
assert O1==(2,6,10,14)
J={i:(1 if i%3 else -1) for i in S1}
def prior(z):
 ans=1
 for i in range(L):ans*=2+(z[i]==z[(i+1)%L])
 return ans
def lik(z):
 ans=1
 for i in S1:ans*=1+(z[i]==J[i])
 return ans
def mark(z,i):return 2*z[i-1]+z[i]*z[i+1]-z[i+2]
def key(z,ids):return tuple(z[i] for i in ids)
D=defaultdict(lambda:[0,0,0,0]);E=defaultdict(lambda:[0,0,0,0]);H_and_O=defaultdict(int)
for z in product((-1,1),repeat=L):
 W=prior(z)*lik(z); qx,qy=mark(z,1),mark(z,9)
 h,s,o=key(z,H1),key(z,S1),key(z,O1)
 for F,k in ((D,h),(E,s)):
  a=F[k];a[0]+=W;a[1]+=W*qx;a[2]+=W*qy;a[3]+=W*qx*qy
 H_and_O[h,o]+=W
Z=sum(a[0] for a in D.values());EX=Q(sum(a[1] for a in D.values()),Z);EY=Q(sum(a[2] for a in D.values()),Z);EXY=Q(sum(a[3] for a in D.values()),Z)
fullcov=EXY-EX*EY
# q_x reads the H^c cell {1,2,3} and H=0, q_y reads cell {9,10,11} and H=8.
# These factor exactly conditional on H, and also conditional on S.
for F in (D,E):
 assert all(a[0]*a[3]==a[1]*a[2] for a in F.values())
 assert sum(Q(a[1]*a[2],a[0]*Z) for a in F.values())-EX*EY==fullcov
# Core conditional q means depend only on relevant H boundary (first or
# last endpoint of the unique cell) and fixed J, not other H or actual O.
FX={h:Q(a[1],a[0]) for h,a in D.items()};FY={h:Q(a[2],a[0]) for h,a in D.items()}
for h,hp in product(FX,repeat=2):
 if h[:2]==hp[:2]:assert FX[h]==FX[hp]
 if h[2:]==hp[2:]:assert FY[h]==FY[hp]
# Total covariance conditioning on unobserved exterior, for F_x,F_y.
Dc=defaultdict(lambda:[0,Q(0),Q(0),Q(0)])
for (h,o),W in H_and_O.items():
 a=Dc[o];a[0]+=W;a[1]+=W*FX[h];a[2]+=W*FY[h];a[3]+=W*FX[h]*FY[h]
inner=sum(Q(a[0],Z)*(a[3]/a[0]-(a[1]/a[0])*(a[2]/a[0])) for a in Dc.values())
outer=sum(a[1]*a[2]/(a[0]*Z) for a in Dc.values())-EX*EY
assert inner+outer==fullcov
# Exact ratio of endpoint prior weights depends only on S boundary links.
# Observation factors depend only on S and therefore disappear in the ratio.
old=(1,1,1,1); new=(-1,1,-1,1);byboundary={};B1=tuple(i for i in S1 if (i-1)%L in O1 or (i+1)%L in O1)
assert set(B1).isdisjoint(H1)
for s in product((-1,1),repeat=len(S1)):
 def glue(o):
  z=[0]*L
  for i,v in zip(S1,s):z[i]=v
  for i,v in zip(O1,o):z[i]=v
  return z
 zo,zn=glue(old),glue(new)
 ratio=Q(prior(zn),prior(zo));assert Q(prior(zn)*lik(zn),prior(zo)*lik(zo))==ratio
 k=key(zo,B1)
 assert byboundary.setdefault(k,ratio)==ratio
print(f'PASS {len(PINS)} actual source pins, {len(links)} periodic-link geometry guards ({len(H)} core, {len(S)} observed, {len(B)} boundary), {len(D)} core and {len(E)} full-S conditioning cells, {len(Dc)} exterior covariance fibers, {2**len(S1)} exact exterior-potential ratio guards')
