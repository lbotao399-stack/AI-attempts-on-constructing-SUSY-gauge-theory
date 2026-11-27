from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import factorial
import json,sys
def certify(lower_samples, j, alpha):
 # Exact integer upper ln(1/alpha_j) < .7*ceil(log2(1/alpha_j)).
 assert j>=1 and 0<alpha<1 and lower_samples
 assert all(-1<=x<=1 for x in lower_samples)
 a=alpha/(2*j*(j+1))
 n=len(lower_samples); mean=sum(lower_samples)/n
 b=0
 while 2**b*a<1:b+=1
 return mean>0 and n*mean*mean>F(7,5)*b
if len(sys.argv)==3 and sys.argv[1]=='--inputs':
 z=json.loads(Path(sys.argv[2]).read_text())
 assert z['fixture_only'] is True  # standalone arithmetic only, do not certify unsupplied iid
 print(json.dumps(dict(arithmetic_threshold_passes=certify(list(map(F,z['lower_samples'])),z['checkpoint'],F(z['total_alpha'])),qualified_confidence=False)));raise SystemExit
assert len(sys.argv)==2
p=Path(sys.argv[1]); assert sha256(p.read_bytes()).hexdigest()=='1a9cf396e26da2443c4561623c74477896a1a1d40bcc72b6bd41ee20c3c7bc58'
orig=json.loads(p.read_text())
F2=F(orig['native_nonflat_constant_clover_squared'])
assert (F(1,2)-F(1,1000))*4*F2>F(3,10**37)
assert sum(F(7,10)**j/factorial(j) for j in range(8))>2
assert not certify([F(1)]*9,1,F(1,20))
assert certify([F(1)]*20,1,F(1,20))
assert not certify([F(0)]*100,3,F(1,20))
d=7776
g1=3**2*8;g2=2*3**3*8**2+3**2*16
assert g1==72 and g2==3600
mark2=706*(64*3+16*g1+g2)
lograw2=8*16*d +d*(3*16+(3*8)**2)
s=F(1,2**80)
mark_rel=mark2*s*s/2/F(3,10**37)
assert mark_rel<F(1,10**5)
assert lograw2*s*s<F(1,10**6)
assert (1+F(1,10**5))/(1-F(1,10**5))*(1+F(2,10**6))<1+F(1,10**4)
assert (1-F(1,10**5))/(1+F(1,10**5))*(1-F(1,10**6))>1-F(1,10**4)
print(json.dumps(dict(status='PASS',proposal='two genuine raw oriented marks plus two Pf weights',no_normalizer_required_for_ratio_sign=True,operator_norm_D_second=16,marked_source_second_derivative_upper=mark2,log_weight_second_bound=lograw2,zero_mean_symmetric_perturbation_radius=str(s),paired_raw_ratio_relative_error_lt='1e-4',actual_iid_confidence_run=False,actual_ensemble_sign=False),indent=2))
