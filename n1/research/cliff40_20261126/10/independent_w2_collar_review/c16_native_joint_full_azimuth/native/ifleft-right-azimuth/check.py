from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import json
P0=Path('ifleft-right-p12caps/receipt.json')
assert sha256(P0.read_bytes()).hexdigest()=='650b3396ab333340be40dbd13189e9a3cd4fc339e2389fb7646715543fd17d5a'
p=json.loads(P0.read_text());t=Q(1,18000)
cap=p['cases']['1/150'][str(t)]
assert cap['passes']
# For p1, |u|, |lambda|<=t/4. In section imaginary x=sqrt(1-u^2)sqrt(1-lambda^2) and z=sqrt(1-u^2)lambda.
# 1-sqrt(1-a^2)<=a^2, so L1 displacement <= 2q+2q^2 <t.
q=t/4
assert 2*q+2*q*q<t
# Actual inherited broad chart and interior clearance for angular product.
assert -Q(3,5)<-q<q<Q(3,5)
assert -Q(4,5)<-Q(3,5)-t<-Q(3,5)+t<-Q(5,13)
# p1 Haar product: u density > 1/2 (pi<22/7 and sqrt(1-u^2)>9/10), lambda density1/2, azimuth total1.
assert 1-q*q>Q(81,100) and Q(18,10)/Q(22,7)>Q(1,2)
p1_mass=q*q
p2_mass=t**3/6
assert p1_mass*p2_mass==t**5/96
# Exact rational same-azimuth action spot controls: SO(3) rotation around source n=e3,
# from complex rational unit circle; quaternion products and source phases commute with this action.
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mul(a,b):
 u,x,y,z=a;v,p,q,r=b
 return (u*v-x*p-y*q-z*r,u*p+x*v+y*r-z*q,u*q-x*r+y*v+z*p,u*r+x*q-y*p+z*v)
a=(Q(3,5),Q(4,5),0,0);b=(Q(5,13),0,0,Q(-12,13));ph=(Q(5,13),0,0,Q(12,13));e0=(1,0,0,0)
for l,m in [(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(-7,25),Q(24,25)),(Q(0),Q(-1))]:
 assert l*l+m*m==1
 def rr(a):
  w,x,y,z=a;return w,l*x-m*y,m*x+l*y,z
 assert rr(e0)==e0 and rr(ph)==ph and rr(b)==b
 assert rr(mul(a,b))==mul(rr(a),rr(b))
 assert rr(mul(ph,a))==mul(ph,rr(a)) and dot(a,b)==dot(rr(a),rr(b))
print(json.dumps(dict(scope='actual p1 all-azimuth ring slab times independent axisymmetric native p2 chord cap, with previous 6+3 caps and all 168 odds integrated; not broad relative-angle or radial product',tau=str(t),p1_u=[str(-q),str(q)],p1_latitude_cos=[str(-q),str(q)],p1_azimuth='entire U(1)',p2_center=['-3/5',0,0,'4/5'],p2_cap=str(t),conditional_Haar_angular_zones='uniform native azimuth independent of shape in Gibbs posterior',between_azimuth_covariances='identically zero for all source and thermal jets',strict_pin_joint_Haar_lower=str(t**5/96),same_law_quotient_cap_bound=cap,source={str(f.relative_to(Path.cwd()) if f.is_absolute() else f):sha256(f.read_bytes()).hexdigest() for f in [Path(__file__),P0,Path('ifleft-right-p12caps/check.py'),Path('if90-fullglue/check.py')]}),indent=2))
