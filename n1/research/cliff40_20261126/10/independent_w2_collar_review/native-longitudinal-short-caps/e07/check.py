from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import product
import argparse,json
ap=argparse.ArgumentParser()
for a in ['witness','odd_signed','odd_widened']:ap.add_argument(a,type=Path)
a=ap.parse_args()
def load(p,h,as_json=True):
 d=p.read_bytes();assert sha256(d).hexdigest()==h
 return json.loads(d) if as_json else d
# File identity of prior native witness and two actual signed screw enclosures.
w=load(a.witness,'ad18e443637345a7033e5f5ae472746c41efeae508aae1f49d87c915d1c520d3')
s=load(a.odd_signed,'066eca494d04070b8dc63bacb09ed2b00b922ec0270592802d17298376ef98aa')
b=load(a.odd_widened,'3f9d48dbac11b507372a35b35bbf89cc23ab1a077bdd24474a4f908b19c4fc19')
eta=F(s['mass_cap']);assert w['original_screw_interval']==['-353/1620000','0']
assert s['consequent_Zsigned_lower']=='1e-8732' and b['widened_W_event_Wilson_mass_upper']=='1e-14262'
assert s['negative_operator_cofactor_upper']=='1e-9310'
h=F(1,2**30); rr=h**4
c=(1-h*h)/(1+h*h);ell=2*h/(1+h*h)
assert c*c+ell*ell==1
v=(c,0,ell,0)
def mul(q,p):
 a,b,c,d=q;w,x,y,z=p
 return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
iv=(c,0,-ell,0);p=mul(iv,iv)
assert mul(p,v)==iv
assert sum((x-y)**2 for x,y in zip(p,(1,0,0,0)))==(2*ell)**2 <(4*h)**2
sites=list(product(range(6),repeat=4))
assert sum(t==3 for t,*_ in sites)==216
rank=12*216; volume=6**4; links=4*volume
F0=4*c*c*ell*ell
assert h*h<F0<16*h*h
diag=eta+8*h+8*rr
assert F(1,2)-diag>F(1,3)
mark_center_skew=4*9*8*h
cap=384*rr/F0+3072*(rr/F0)**2+288*rr
assert cap<F(1,10**14)
assert mark_center_skew+2*cap<F(3,10**7)
assert 4*(4*(eta+8*h)/(1-2*(eta+8*h)))+cap<F(1,100)
detlog=F(rank,2)*48*h
wlog=8*6*216*4*h
ratio_abs=(detlog+wlog)/(1-detlog-wlog)
assert ratio_abs<F(1,10**4)
pair=(F(3,10**7)+F(201,100)/10**4)/F(199,100)
assert pair<F(11,10**5)
assert 8*(volume*6)*72*h*h<F(1,2)
assert ((4+eta)**2+4)**3888<10**5060
# Exact binary thresholds from Haar r³/64 <= cap probability <= r³.
low=366*links+15552+1+120+16867
high=360*links+110-45974
assert (low,high)==(1929884,1820376)
assert 10**3<2**10 and 5060*10<=16867*3 and 13792*10<=45974*3
print(json.dumps(dict(covered_interval=['-353/1620000','0'],match_count_affected_raw_links=216,determinant_perturbation_rank_upper=rank,pointwise_Wilson_Pf_weight_ratio_absolute_error=float(ratio_abs),paired_signed_residual_over_positive_branch_strict=float(pair),normalized_positive_negative_cap_each_strict_binary_exponents=[-low,-high],regular_negative_contributions_global_control='UNKNOWN')))
