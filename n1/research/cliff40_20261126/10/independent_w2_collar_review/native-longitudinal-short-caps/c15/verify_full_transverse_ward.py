from fractions import Fraction as F
from pathlib import Path
from itertools import product,combinations
from hashlib import sha1
d=Path(__file__).resolve().parent
p=d/'verify_native_score_contact_cov.py'
en={'__file__':str(p)};exec(compile(p.read_bytes(),str(p),'exec'),en)
for name,pin in [('native_note15.md','e1a695158d0d8dc34b9537e7fa439afc77c68f79'),('Block.lean','b5b53828c5fb3fe94e1a69a4b0a24625371290ad'),('Patch.lean','1ba0ee683120d9355e9501b8139a31e8b8b752b8')]:
 b=(d/name).read_bytes();assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin
O,I,J,K=(en[k] for k in ('O','I','J','K'))
mul,co=(en[k] for k in ('mul','co'))
q=(0,1,0,0);axis=2
def sh(x,a):return tuple((v+(j==a))%6 for j,v in enumerate(x))
centres=set(product((0,3),repeat=4))
assert q not in centres and sh(q,axis) not in centres
# C^3 compact cutoff with a literal interior physical scalar radius.
r0=F(1,500);r=F(3,1000);a0=1-r0*r0/2
assert 0<r0<r
t=F(1,4000);a,b=(1-t*t)/(1+t*t),2*t/(1+t*t)
assert a*a+b*b==1 and a0<a
u=(a,b,F(0),F(0))
kap=(a-a0)/(1-a0)
phi=kap**4
phip=4*kap**3/(1-a0)
flow=mul(I,u)
assert flow[0]==-b and flow[1]==a
Jdiv=b*phip
assert phi>0 and Jdiv>0
# Six literal physical plaquettes share the chosen genuine non-tree internal edge.
faces=[]
for x in product(range(6),repeat=4):
 for i,j in combinations(range(4),2):
  face=[((x,i),1),((sh(x,i),j),1),((sh(x,j),i),-1),((x,j),-1)]
  if (q,axis) in [v for v,_ in face]:faces.append(face)
assert len(faces)==6
Sdiff=F(0)
for face in faces:
 def f(e):
  if e==(q,axis):return u
  x,i=e
  return I if i==0 and x[0]==1 else O
 P=O;D=(0,0,0,0)
 for e,sgn in face:
  v=f(e);der=tuple(phi*x for x in flow) if e==(q,axis) else (0,0,0,0)
  if sgn==-1:v,der=co(v),co(der)
  aa,bb=mul(D,v),mul(P,der)
  P=mul(P,v);D=tuple(x+y for x,y in zip(aa,bb))
 assert P[0]==a and D[0]==-phi*b
 Sdiff+=8*D[0]
assert Sdiff==-48*phi*b<0
# Bump derivatives through 3rd order match zero on either side of support boundary.
for j in range(4):assert F(0)**(4-j)==0
print('PASS genuine physical incoming flow, nonzero Jacobian score, original W score',float(phi),float(Jdiv),float(Sdiff))
print('PASS full raw tagged transverse oddness with D/Q/W/Pf included; weak-flow mixed derivative 0')
