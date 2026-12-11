"""Exact finite conditional-integral checks, no model substitution in proof."""
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha1
import sys
h=Path(__file__).resolve().parent;scope=Path('n1/research/november_d06_rotation_recovery_20261203')
roots=[h.parent/'r145_lanes/input'/scope,h.parent/'r147_input'/scope] if len(sys.argv)==1 else [Path(sys.argv[1]),Path(sys.argv[1])/scope]
for n,v in {'good_domain141.md':'bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0','clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4','ward_locality_split142.md':'f50d2d14176a51ef8f130b0529c3809096e87ad4'}.items():
 assert any(sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()==v for p in roots if (p/n).is_file() for d in [(p/n).read_bytes()])
N=12
states=list(product((-1,1),repeat=N))
def weight(s):return 2**sum(s[j]==s[(j+1)%N] for j in range(N))
prob={s:weight(s) for s in states}; Z=sum(prob.values())
def E(fun):return Q(sum(w*fun(s) for s,w in prob.items()),Z)
def Y(s,j):return s[j]*s[(j+1)%N]
def key(s,i):return tuple(s[j] for j in range(N) if j not in ((i-1)%N,i,(i+1)%N))
def collar(s,i):return (s[(i-2)%N],s[(i+2)%N])
def predictor(i):
 n={};d={};cs={}
 for s,w in prob.items():
  k=key(s,i);n[k]=n.get(k,0)+w*Y(s,i);d[k]=d.get(k,0)+w
 for s in prob:
  k=key(s,i);u=collar(s,i);r=Q(n[k],d[k])
  assert cs.setdefault(u,r)==r
 return lambda s:cs[collar(s,i)]
p=predictor(0);r=predictor(6)
assert E(lambda s:Y(s,0)*Y(s,6))==E(lambda s:p(s)*Y(s,6))==E(lambda s:p(s)*r(s))
assert E(lambda s:(Y(s,0)-p(s))**2)>0
assert E(lambda s:Y(s,0)*Y(s,6))!=E(lambda s:Y(s,0))*E(lambda s:Y(s,6))
for s in states: assert p(s)==p(tuple(-v for v in s))
# Conditional derivative for arithmetic positive reweighting 1+t*score at t=0.
for a,b in product((-1,1),repeat=2):
 sub=[s for s in states if collar(s,0)==(a,b)]; zz=sum(prob[s] for s in sub)
 def integ(fun):return sum(prob[s]*fun(s) for s in sub)
 score=lambda s:s[0]*s[2];nn=integ(lambda s:Y(s,0));dn=integ(lambda s:Y(s,0)*score(s));dz=integ(score)
 assert Q(dn*zz-nn*dz,zz**2)==Q(dn,zz)-Q(nn,zz)*Q(dz,zz)
print('3 immutable source pins; 4096 exact finite Gibbs states, collar equality/two conditional towers, positive innovation, nonzero distant covariance, 4096 center-flip checks, four conditional score identities. Algebra only.')
