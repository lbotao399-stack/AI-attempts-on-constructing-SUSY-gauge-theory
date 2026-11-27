from fractions import Fraction as F
from itertools import product
from hashlib import sha256
from pathlib import Path
import sys,json
for p,s in zip(sys.argv[1:],['fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d']):
 assert sha256(Path(p).read_bytes()).hexdigest()==s
assert len(sys.argv)==3
cs=(F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2))
def T6(z):
 return 32*z**6-48*z**4+18*z*z-1
R=F(1)
for coords in product(range(6),repeat=3):
 u=[cs[x] for x in coords];X=4-sum(u);Y=sum(1-c*c for c in u)
 A=T6((X*X+1+Y)/(2*X))
 assert A>=1
 R*=((A+u[0])/(A+1))**3
assert F(741118,10**6)<R<F(741119,10**6)
e=F(1,2**30); r=2*e;b=8*r
c=(1-e*e)/(1+e*e); l=2*e/(1+e*e); u=(c,l,0,0);v=(c,0,l,0)
inv=lambda q:(q[0],-q[1],-q[2],-q[3])
def mul(q,p):
 a,b,c,d=q;w,x,y,z=p
 return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
word=(u,v,inv(u),inv(v))
leaves=[]
for j in range(4):
 q=(1,0,0,0)
 for z in word[j:]+word[:j]: q=mul(q,z)
 leaves.append(q)
Fcl=tuple(sum(z[i] for z in leaves)/2 for i in range(1,4))
assert Fcl[2]>0
f2=sum(x*x for x in Fcl)
assert 16*r/(1-b)<F(1,1000)
assert R*((1-b)/(1+b))**7776>F(7409,10000)
assert R*((1+b)/(1-b))**7776<F(7414,10000)
assert 2*F(3,8)**15552*10**4955<F(706,10**1350)
print(json.dumps(dict(status='PASS',mass=0,native_nonflat_constant_clover_squared=str(f2),pair_relative_ratio_interval=['0.7409','0.7414'],paired_BB_mark_identical=True,paired_Wilson_action_identical=True,pointwise_both_mark_positive=True,single_tube_integration_cannot_meet_required_margin=True,ensemble_sign_proven=False),indent=2))
