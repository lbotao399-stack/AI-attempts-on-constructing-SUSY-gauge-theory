"""Actual N6 original q/e Wilson log ratio; exact rational identity fixture."""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
import json
from hashlib import sha256
n=6
pts=list(product(range(n),repeat=4))
edges=lambda x,d:tuple((v+int(j==d))%n for j,v in enumerate(x))
P=[]
for x in pts:
 for a,b in combinations(range(4),2):
  P.append(((x,a),(edges(x,a),b),(edges(x,b),a),(x,b)))
sp=Path('e07_outer_anisotropic_ports.json')
d=json.loads(sp.read_text())
decode=lambda v:(tuple(v[0]),v[1])
q,c,e,b=map(decode,d['true_marked_plaquette'])
assert q==((5,0,0,0),0) and e==((5,0,0,1),0)
whole=[z for z in P if q in z]
assert len(whole)==6 and all(z.count(q)==1 for z in whole)
shared=[z for z in whole if e in z]
assert shared==[(q,c,e,b)]
active=[decode(s)for s in d['active']]
k=((0,2,3,2),3);l=((0,4,3,4),3);p=((2,0,0,0),3);r=((4,3,0,0),3)
assert not (set([k,l,p,r])&{ed for z in whole for ed in z})
I=(F(1),F(0),F(0),F(0)); inv=lambda aa:(aa[0],-aa[1],-aa[2],-aa[3])
def mx(x,y):
 a,b,c,d=x;e,f,g,h=y
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def u(v):
 sc=sum(x*x for x in v)
 return ((1-sc)/(1+sc),*(2*x/(1+sc) for x in v))
def ax(axis,x):
 v=[F(0)]*3;v[axis-1]=x
 return u(v)
w0=(F(644,725),F(0),F(0),F(333,725))
w1=mx(ax(1,F(1,10**8)),w0)
rad=F(1,10**7)
assert sum((a-b)**2 for a,b in zip(w0,w1))<rad**2
nodes=[I,u((F(1,5),F(3,7),F(0))),u((F(4,9),F(-5,7),F(3,12))),u((F(1),F(0),F(2)))]
basis=[tuple(F(int(i==j))for i in range(4))for j in range(4)]
res=[]
for t in range(6):
 old={ed:ax(j%3+1,F(j+1,37))for j,ed in enumerate(active)}
 def field(ed,w,z):
  if ed==q:return mx(w,z)
  if ed==e:return z
  if ed in old:return old[ed]
  s,a=ed
  if a==1:return ax(1,F(-1 if s[0]==t or s==(5,0,0,0) else 1,200))
  if a==2:return ax(2,F(1,200))
  return I
 def val(z,w,p):
  x=I
  for j,ed in enumerate(p): x=mx(x,field(ed,w,z) if j<2 else inv(field(ed,w,z)))
  return x[0]
 coeff=[8*sum(val(z,w1,p)-val(z,w0,p)for p in whole if p not in shared)for z in basis]
 constant=8*(w1[0]-w0[0])
 for z in nodes:
  assert val(z,w1,shared[0])==w1[0] and val(z,w0,shared[0])==w0[0]
  exact=8*sum(val(z,w1,p)-val(z,w0,p)for p in whole)
  assert exact==constant+sum(a*b for a,b in zip(z,coeff))
  assert abs(exact)<48*rad
 res.append(dict(sheet=t,axis1_fixture_affine_4=list(map(str,coeff)),mark_constant=str(constant)))
print('actual six ordered Wilson q words with sole marked q/e repeat, exactly affine in e: verified')
Path('e07_native_w_tilt_affine_exact.json').write_text(json.dumps(dict(actual_native_read_set='fixed original N6 q; six plaquettes; no other active p,r,k,l',pin=sha256(sp.read_bytes()).hexdigest(),sheets=res),indent=2))
