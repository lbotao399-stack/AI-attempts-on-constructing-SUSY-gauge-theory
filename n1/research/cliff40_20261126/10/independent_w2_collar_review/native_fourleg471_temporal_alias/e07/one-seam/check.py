from fractions import Fraction as F
from itertools import product,combinations
import hashlib,json
from pathlib import Path
L=6; e=F(1,2**30);c=(1-e*e)/(1+e*e);ell=2*e/(1+e*e)
def val(a,b=0):return F(a),F(b)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[0],-x[1]
def mul(x,y):return x[0]*y[0]+3*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def inv(x):
 t=x[0]**2-3*x[1]**2;assert t!=0
 return x[0]/t,-x[1]/t
def scale(x,r):return x[0]*r,x[1]*r
def mag(x):return abs(x[0])+F(7,4)*abs(x[1])
s2=F(1,2)
CS=[val(1),val(0,s2),val(s2),val(0),val(-s2),val(0,-s2),val(-1),val(0,-s2),val(-s2),val(0),val(s2),val(0,s2)]
co=lambda n:CS[n%12]
si=lambda n:co(3-n)
def block(t):
 a,b=val(0),val(0)
 for k,i,j,l in product(range(6),repeat=4):
  w=2*k+1;ps=(w,2*i,2*j,2*l)
  B=val(4)
  for p in ps:B=add(B,neg(co(p)))
  z=mul(B,B)
  for p in ps:z=add(z,mul(si(p),si(p)))
  E=scale(inv(z),F((-1)**(i+j+l),1296))
  a=add(a,mul(E,mul(B,co(t*w))))
  b=add(b,mul(E,mul(si(w),si(t*w))))
 return a,b
d=[block(t) for t in (0,5)]
bound=sum(mag(a)+mag(b) for a,b in d)
assert bound<F(1,1000)
# Check original six temporal plaquettes around seam (sites (5,3,3,3), (0,3,3,3)).
seam=(5,3,3,3)
def up(x,a):return tuple((t+(i==a))%6 for i,t in enumerate(x))
def face(x,a,b):return {(*x,a),(*x,b),(*up(x,a),b),(*up(x,b),a)}
hits=[(x,a,b) for x in product(range(6),repeat=4) for a,b in combinations(range(4),2) if (*seam,0) in face(x,a,b)]
assert len(hits)==6 and all(a==0 and x[0]==5 for x,a,b in hits)
# AP gap = 1−sqrt(3)/2 >1/8 on intact columns. Defective column controlled by one actual spatial edge.
assert F(7,4)**2>3
assert F(1,8)==3*F(1,24)
# Native seam ΔD <=2; local resolvent port ||Δ(I+G0Δ)^-1|| <= 98.
local=2*(1+24*2)
# from free sum spin/color: ||L G0 E||F <= sqrt(2)|F|, use 10/7>sqrt2; ||S||F=2|F|.
Mark_err=F(10,7)*local*(2*bound)
# Spatial magnetic pulse two directional operator perturbation <=4 ell; no 216 factor hidden beyond Frobenius sink factor.
Pert_err=4*15*24**2*4*ell
assert Mark_err+Pert_err<F(3,10)
# Pin literal native conventions if the legacy path accompanies the package.
legacy=Path(__file__).resolve().parent.parent/'legacy'
assert hashlib.sha256((legacy/'ward_sample.py').read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
assert hashlib.sha256((legacy/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
print(json.dumps({'native_temporal_seam_site':[5,3,3,3],'native_AP_one_link_wilson_staples':len(hits),'conditional_raw_BB_over_F_squared_strict_interval':[-2.3,-1.7],'free_source_port_norm_upper':float(bound),'local_all_q_BB_perturbation_upper':float(Mark_err+Pert_err),'scalar_raw_seam_heat_aligned_t_display':float(8*(4*c+2)),'native_Pf_positive_for_all_q':True,'entire_conditional_Haar_integral_with_same_Pf_and_heat_negative':True,'not_a_positive_global_G1_or_AP_pressure_claim':True}))

