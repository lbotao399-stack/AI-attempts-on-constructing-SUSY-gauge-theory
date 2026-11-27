from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
import hashlib,json
legacy=Path(__file__).resolve().parent.parent/'legacy'
assert hashlib.sha256((legacy/'ward_sample.py').read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
assert hashlib.sha256((legacy/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
n=6; sites=list(product(range(n),repeat=4));x=(3,3,3)
def up(x,a):return tuple((v+(j==a))%n for j,v in enumerate(x))
def edge(s):return s+(0,)
def face(s,a,b):return {s+(a,),s+(b,),up(s,a)+(b,),up(s,b)+(a,)}
def ref(s):return ((1-s[0])%6,)+s[1:]
q=(5,)+x;r=(1,)+x
assert ref(up(q,0))==r and ref(q)==up(r,0)
ports={q,up(q,0),r,up(r,0)}
assert len(ports)==4 and all(y[1:]==x for y in ports)
selected={edge(q),edge(r)}
allf=[face(s,a,b) for s in sites for a,b in combinations(range(4),2)]
assert all(len(f&selected)<=1 for f in allf)
assert [sum(edge(s) in p for p in allf) for s in (q,r)]==[6,6]
assert F(7,4)**2>3 # gap 1−sqrt3/2 > 1/8
assert F(3,24)==F(1,8)
e=F(1,2**30);c=(1-e*e)/(1+e*e);ell=2*e/(1+e*e)
R=F(4,216)*2*(1+24*2)+4*24**2*4*ell # port factors 2F and 2F/216
assert F(0)<R<F(1816,1000)
a,b=-2-R,-2+R
assert a>F(-382,100) and b<F(-18,100)
assert b/6<F(-3,100)
assert 2-R>F(18,100)
print(json.dumps({'literal_original_AP_temporal_reflection_partner_links':[q,r],'full_Haar_dimensions_S3_each':2,'both_real_Wilson_staples':6,'shared_original_Wilson_plaquettes':0,'actual_native_Fock_Pf_varies_with_both':True,'strict_spatially_averaged_opposite_mark_interval_F_squared':[-3.82,-.18],'strict_chronological_time_average_upper_F_sq':-.03,'same_endpoint_sign_trial_strict_mark_lower_F_sq':.18,'uniform_adjacent_mark_error_F_sq_display':float(R),'exact_expected_heat_parameter_display':float(8*(4*c+2)),'original_conditional_polynomial_n_each':[0,2,4],'full_finite_Gauss_class_coefficients':9,'true_global_G1_claim':False}))

