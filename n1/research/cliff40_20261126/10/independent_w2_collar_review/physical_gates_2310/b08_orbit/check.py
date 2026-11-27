from pathlib import Path
from fractions import Fraction as F
import hashlib,json,itertools
p=Path(__file__).with_name('receipt.json')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='d695c286b726167ad70f5da5839b4dd13b42c1006b4fedd9dfe37604867b785b'
r=json.loads(p.read_text())
N=36; V=N**4; L=4*V; T=V-1; M=L-T
d=F(r['delta']); eps=F(r['pointwise_mark_drift']); e=F(4,5)
tau1=4*e**2*F(49,100)-eps
assert tau1>F(5,4)
assert 8*d<1 and 8*d<F(2,5) and 2*N*d<2
# Selected SO(3) axis rotations yield each ordered choice: electric axis and its distinct magnetic partner.
opts=set(itertools.permutations(range(1,4),2))
flux_signatures={(tuple(F(3,5) if i==a else F(1) for i in range(1,4)),
                  tuple(F(0) if {i,j}=={a,b} else F(1)
                     for i,j in [(1,2),(1,3),(2,3)]))
                 for a,b in opts}
assert len(flux_signatures)==6
center_signatures=set(itertools.product((-1,1),repeat=4))
k=F(13,10); p=F(r['certified_sign_endpoint_margin'])
qlo=F(9,10**8);qhi=F(1,10**7)
assert 4*k*qlo+2*qlo*qlo<p<4*k*qhi+2*qhi*qhi
assert F(5,4)/qhi==12_500_000
print(json.dumps(dict(gauge_orbits='root-fixed maximal tree exact Haar factorization, no FP factor',
  N=N,vertices=V,total_links=L,free_site_gauges=T,independent_quotient_links=M,
  Haar_floor_exponent_old=245*L,Haar_floor_exponent_quotient=245*M,
  actual_Haar_ratio_power_of_two_strict_lower=239*T,
  disjoint_mark_preserving_images=len(flux_signatures)*len(center_signatures),
  restricted_tau1_lower=str(tau1),patch_relative_tau1_raw_lower='5/4',
  necessary_complement_threshold_interval=[str(qlo),str(qhi)],
  guaranteed_ratio_absolute_complement_to_sufficiency_threshold_strict_lower='12500000',
  scope='only one-patch absolute-complement obstruction; no lower bound on magnitude of genuinely signed total complement'),indent=2))
