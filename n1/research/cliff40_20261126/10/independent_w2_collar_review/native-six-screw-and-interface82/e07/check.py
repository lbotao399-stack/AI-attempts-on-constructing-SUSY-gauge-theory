from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import factorial
import argparse,json
ap=argparse.ArgumentParser()
for x in ('screw_signed','screw_widened','ward','gauge'):ap.add_argument(x,type=Path)
a=ap.parse_args()
def load(p,h,as_json=False):
 s=p.read_bytes();assert sha256(s).hexdigest()==h
 return json.loads(s) if as_json else s
S=load(a.screw_signed,'066eca494d04070b8dc63bacb09ed2b00b922ec0270592802d17298376ef98aa',True)
B=load(a.screw_widened,'3f9d48dbac11b507372a35b35bbf89cc23ab1a077bdd24474a4f908b19c4fc19',True)
load(a.ward,'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d')
load(a.gauge,'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')
eta=F(S['mass_cap']);rho=F(B['spectral_widening'])
assert eta==F(353,1620000) and rho==F(1,10**7)
assert B['widened_W_event_Wilson_mass_upper']=='1e-14262'
assert S['consequent_Zsigned_lower']=='1e-8732'
assert S['negative_operator_cofactor_upper']=='1e-9310'
C=8*(1+eta/rho)+eta**2/rho
assert C<17500
d=sum((j+1)**2 for j in range(13));r=F(1,8*d);assert d==819
e=F(271829,100000)
assert sum(F(1,factorial(j)) for j in range(13))+F(1,factorial(13))*F(14,13)<e and e**96<10**42
assert ((4+eta)**2+4)**3888<10**5060
Ze=8732
E=(F(r*r,2*10**42)-F(2592,10**(14262-5060-Ze)))/(216*17500)-F(2592,216*10**(9310-Ze))
assert E>F(3,10**57)
# Actual homogeneous native four-leaf source, with midpoint instead of adjacent.
h=F(1,2**30); c=(1-h*h)/(1+h*h);ell=2*h/(1+h*h)
def mul(q,p):
 a,b,c,d=q;w,x,y,z=p
 return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
def inv(q):return(q[0],-q[1],-q[2],-q[3])
u=(c,ell,0,0);v=(c,0,ell,0)
def clover(q):
 w=(u,q,inv(u),inv(q));P=[]
 for k in range(4):
  x=(1,0,0,0)
  for y in w[k:]+w[:k]:x=mul(x,y)
  P.append(x)
 return tuple(sum(x[i] for x in P)/2 for i in range(1,4))
F0=clover(v);F3=clover(inv(v))
assert F0==(0,0,4*c*c*ell*ell) and F3==tuple(-x for x in F0)
# Exact AP wrap signs in the zero-spatial-momentum mode of the genuine screw.
def source_time(start,step,count):
 t=start; s=1
 for k in range(count):
  z=t+step;s*=(-1 if z not in range(6) else 1);t=z%6
 return t,s
assert source_time(3,1,3)==(0,-1) and source_time(3,-1,3)==(0,1)
assert F(7,4)**2>3 # zero mode gap^2=2-sqrt(3)>1/4
norm=eta+8*h;err=4*norm/(1-2*norm)
assert err<F(1,1000) and 2-4*err>F(199,100)
print(json.dumps(dict(original_screw_interval=['-353/1620000','0'],same_signed_twisted_coincident_E_lower=float(E),genuine_midpoint_negative_field_multiple_lt=-1.99,genuine_midpoint_positive_control_multiple_gt=1.99,free_to_field_inverse_error_upper=float(err),twisted_global_midpoint_sign='UNKNOWN')))
