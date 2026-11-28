from fractions import Fraction as F
from math import factorial
from pathlib import Path
from hashlib import sha256
import argparse,json
ap=argparse.ArgumentParser();ap.add_argument('mask',type=Path);ap.add_argument('signed',type=Path);ap.add_argument('bad',type=Path)
a=ap.parse_args()
def load(p,h):
 b=p.read_bytes();assert sha256(b).hexdigest()==h;return b
mask=json.loads(load(a.mask,'462c967c5db70c6daccba2cb2f6a551d77865725911a022b55a0c7c98d66638b'));assert mask['original_selected_center']==1026
sig=json.loads(load(a.signed,'066eca494d04070b8dc63bacb09ed2b00b922ec0270592802d17298376ef98aa'))
assert sig['linked_prior_Zplus_lower']=='1e-8731' and sig['consequent_Zsigned_lower']=='1e-8732'
b=load(a.bad,'8070ccffdf0379d4b2743c41e7f4237eabadad7fe7976913f7d2667728e9b582')
assert b'net**V*(Q/4)**E*10**11015<factorial(E)' in b and b"widened_W_event_Wilson_mass_upper='1e-14262'" in b
# SU2 characters of exterior powers on V_1 and V_1 direct sums; weight differences.
from collections import Counter
from itertools import combinations
ww=[-1,0,1]*2; cap=[]
for k in range(7):
 m=Counter(sum(x) for x in combinations(ww,k));c={i:m[i]-m[i+1] for i in range(4)}
 assert c[3]==0 and sum((2*i+1)*v for i,v in c.items())==sum(m.values())
 cap.append(max(i for i in c if c[i]))
assert max(cap)==2
# Exact meridian interpolation constants, actual Haar S3, no asymptotic fit.
L=F(1,300);R=4*L**-5*F(2**4,factorial(4))*100000
assert R==648000000000000000
t0=F(1,120);t1=F(1,24)
assert t1-t0==10*L and (1+t1*t1)**2<2
assert F(7,11)*t0*t0/(1+t1*t1)**2>F(1,50000)
assert t1<=F(1,20)
# Exact matched potential bracket. Both conjugate caps are inside event, only one used.
z=F(4,10**24)
assert 2*F(11,4)**12*R*z<1
assert F(3,5)-F(1,20)>F(1,2) and F(4,5)-F(1,20)==F(3,4)
bad_abs=F(1,10**(14262-5060-8731))
bad_signed=F(1,10**(14262-5060-8732))
assert z**20-bad_abs>F(1,10**469)
assert 1+bad_signed-(z-bad_abs)/16<1-F(1,10**25)
assert 1-F(10,162*16)<F(997,1000)
# Whole 324-edge stronger curvature class from raw Haar and true unmarked min bound.
assert F(7,11)**2*(1-F(7,8)**2)>F(1,16)
assert 2*16**324<10**400 and 10**11015>2*16**324
assert F(11,4)**9<10**4 and 400+55296+54432+5060==115188
eta=F(353,1620000);assert ((4+eta)**2+4)**3888<10**5060
print(json.dumps(dict(one_native_Pf_link_max_SU2_spin=2,one_link_conditional_p_strict_lower='4e-24',same_native_regular_mass_for_10_plus_10_edges_gt='1e-469',both_B_allowed_upper_on_that_class=float(1-F(10,162*16)),same_signed_Z_normalized_good_B_moment_lt='1-1e-25',whole_324_visible_strong_B_upper='55/64',whole_324_native_thermal_mass_gt='1e-115188',global_midpoint_sign='UNKNOWN')))
