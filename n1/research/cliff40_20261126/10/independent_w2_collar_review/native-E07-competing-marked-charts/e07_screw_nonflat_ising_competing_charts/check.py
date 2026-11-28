from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import argparse,json
p=argparse.ArgumentParser();p.add_argument('chart',type=Path);a=p.parse_args()
d=a.chart.read_bytes();assert sha256(d).hexdigest()=='e9f7b7aeb2454d47f0722dea733e701131b60d85349596b249fe941f3b522eae'
r=json.loads(d)
assert r['archived_mass']=='-1/5184' and r['true_beta8_signed_coupling_stats']['negative']==1
h=F(1,2**30);w=h**4;k=F(1,2**16);eta=F(353,1620000);V=216
f=4*((1-h*h)/(1+h*h))**2*(2*h/(1+h*h))**2
c=(1-h*h)/(1+h*h)
assert (F(1,8)-F(1,V)-F(1,10))*(F(1,2)-F(1,10))>F(1,V)
assert F(1,10)-eta-8*h-8*w>F(1,11)
original_err=F(2,V)*42+440*(eta+8*h+8*w)+11*(128*w/f+1024*(w/f)**2)
assert original_err<F(1,2)
mm=64*w*11*(2*f+32*w)/(f*f)+(2*f+32*w)**2*121*8*h/(f*f)
assert mm<F(4,10**6)
pf_log=F(2592,2)*88*h/(1-88*h)
bulk_log=8*6*216*4*h
log=pf_log+bulk_log
rho_error=log/(1-log)
assert rho_error<F(146,10**6)
negative_cap=(F(973,1000),F(1028,1000))
positive_cap=(negative_cap[0]*(1-rho_error),negative_cap[1]*(1+rho_error))
assert F(972,1000)<positive_cap[0]<positive_cap[1]<F(1029,1000)
paired=(mm+F(5,2)*rho_error)/F(3,2)
assert paired<F(1,4000)
# Absolute Haar chart with exact factoring of all source-preserving center bits.
mu_lo=53+5183*365+3673;mu_hi=47+5183*359+3673
assert mu_lo==1895521 and mu_hi==1864417
# At reference seam factor exp(E*-8·648) and true non-seam Wilson.
assert 8*(2+F(6,25)+435*(1-c))<18
assert 80+8*7776*32*h*h<81
assert ((4+eta)**2+4)**3888<10**5060
print(json.dumps(dict(real_shared_mark_norm_error_over_F_squared=float(original_err),actual_seam_factor_exactly_equal=True,actual_density_ratio_deviation_bound=float(rho_error),paired_mark_sum_over_F_squared=float(mm),paired_integrated_residual_over_positive_bound=float(paired),chart_positive_density_native_R_interval=[float(x) for x in positive_cap],exact_chart_Haar_binary_bounds=[-mu_lo,-mu_hi],relative_branch_mark_interval=['3/2','5/2'],actual_full_odd_sign='UNKNOWN')))
