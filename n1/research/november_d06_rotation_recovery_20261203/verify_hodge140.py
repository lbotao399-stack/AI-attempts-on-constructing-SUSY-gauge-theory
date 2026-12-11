"""Arithmetic fixtures and immutable source pins, not a Wilson-D06 simulation."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product,permutations
from pathlib import Path
from math import prod
d=Path(__file__).resolve().parents[1]/'r139_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203'
pins=dict(line.split() for line in """hodge139.md 7951a9720f66e1c92a2437038609ba90fe35262b
hodge_review139.md 6d5aad00d5847d926b03b47ca105660880556aa8
shell138.md 6bf754a651082b9ff57b44d850b4f1259549b767
clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4
collective134.md 97ad7d945335f44be0571344c4142ff9559f9e96
near_angular_window.md 42dd68ec970da91dcce4d638c9515416465b43cd
mass_selected_variance.md 6e375e82bda22bd6461ccc709a09c4aae4006424""".splitlines())
for p,h in pins.items():
 s=next(f for f in (Path(__file__).resolve().parent/p,d/p) if f.is_file()).read_bytes(); assert sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest()==h
G=[(p,s) for p in permutations(range(4)) for s in product((-1,1),repeat=4)
   if (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))*prod(s)==1]
assert len(G)==192
nj=0
for x in product(range(-1,2),repeat=4):
 terms=[((2*s[0]*x[p[0]]),sum(si*x[i] for si,i in zip(s,p))) for p,s in G]
 H=sum(y**4 for y in x)-Q(sum(y*y for y in x)**2,2)
 for j in (0,1,2,3,4,5):
  w=Q(sum(a**j-z**j for a,z in terms),len(G))
  assert w == (6*H if j==4 else 0)
  nj+=1
# Ordinary 6^4 torus. Real cos in both orbits is nonself-conjugate so
# its covariance at unit RMS agrees with the Fourier eigenvalue.
X=list(product(range(6),repeat=4));V=len(X)
C=[Q(c,2) for c in (2,1,-1,-2,-1,1)]
count=release=0
for k in ((2,0,0,0),(1,1,1,1)):
 def co(x): return C[sum(a*b for a,b in zip(x,k))%6]
 g=list(map(co,X))
 assert sum(g)==0 and sum(v*v for v in g)==V//2
 for h in ((0,0,0,0),(1,0,0,0),(1,1,-1,0),(5,3,0,5),(2,1,2,1)):
  assert 2*sum(v*co(tuple(i+j for i,j in zip(x,h))) for x,v in zip(X,g))==V*co(h)
  count+=1
 # Auxiliary lazy cubic walk & genuine smooth rational-positive weight
 # 1+e*g+e²*g²/2 = exp(F_e), F'_0=g. Check 2-release time levels.
 l=(1+Q(sum(C[i%6] for i in k),4))/2
 assert 0<l<1
 for e in (Q(1,5),Q(1,17),Q(1,64)):
  w=[1+e*v+e*e*v*v/2 for v in g]
  for s,t in ((0,1),(1,2),(2,9)):
   Qobs=(l**s-l**t)*sum(v*ww for v,ww in zip(g,w))/(e*sum(w))
   truth=(l**s-l**t)/2
   assert abs(Qobs-truth)<=e and 0<truth<1
   release+=1
# On genuine fixed-P and joint P=sqrt N calendars choose squares for integer P.
np=0
for h in range(2,16):
 N=h*h;V=N**4;e=Q(1,N**9)
 for P in (1,h):
  a=Q(P,N);assert e*N**6/a**2==Q(1,N*P*P)
  for p in (Q(1,3),Q(8,3),Q(5,2)):
   assert (4/p**4/a**2)*((a*p)**4/4)==a*a
   np+=1
print(f'pins={len(pins)} proper_rotations={len(G)} orbit_jets={nj} real_mode_pairs={count} release={release} calendar={np}')
