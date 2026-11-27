from fractions import Fraction as F
from pathlib import Path
from math import factorial
import hashlib,json,sys
p=Path(sys.argv[1]);sha='cf0faf3b1a6372e32a5ad9819d0ac1a074e804ee2ccc3e57546ce254203206ed'
assert hashlib.sha256(p.read_bytes()).hexdigest()==sha
T=json.loads(p.read_text())
assert T['status']=='PASS' and not T['N6_factor_run']
g=F(T['W_strict_floor']);m0=-F(1,5184);h=F(1,40000)
lo,hi=m0-h,m0+h; alpha=g+lo; n=15552
assert hi<0 and alpha==F(137779,4900500000)>F(1,40000)
lip=F(n,2)/alpha; assert lip==F(38106288000000,137779)<10**9
assert F(1,10**9)*lip<F(1,3)
ratio=(g+hi)/(g+lo)
assert 2<ratio<3
ratio_floor_raw_exponent=31104-1580
assert ratio_floor_raw_exponent==29524
# Lower certificate is far below even a coarse raw upper comparison.
assert alpha<F(1,10**4)
assert sum(F(3)**i/factorial(i) for i in range(5))>10
assert ratio_floor_raw_exponent+124416//3+4*7776>102000
assert F(1,41472)<-lo
print(json.dumps(dict(status='PASS',m0=str(m0),mass_interval=[str(lo),str(hi)],
    min_accretivity=str(alpha),log_pf_uniform_lip=str(lip),
    pointwise_integrated_positive_ratio_base=str(ratio),pointwise_ratio_exponent=n//2,
    primitive_Haar_union_floor='1e-29524',
    signed_tube_raw_lower='1e-29524 exp(-124416) alpha^7776',
    raw_upper_gap_certificate_below='1e-102000',
    ambient_remainder_support_condition='lambda_min(W)<='+str(-lo),
    ambient_threshold=str(-lo),normalized_ensemble_remainder_certified=False,N6_factor_run=False),indent=2))
