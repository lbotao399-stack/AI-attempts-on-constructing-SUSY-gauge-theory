import json
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import factorial
from opposite import Ib
D=Path('allw-block01-integrate.json')
assert sha256(D.read_bytes()).hexdigest()=='2fc0682d0a1a32e9fb3c41c98ae8c641ec8783cf3c433156f1fe22fdc381bc75'
q0=Path('broad-pf.json')
assert sha256(q0.read_bytes()).hexdigest()=='8712eb7643f9a0ef4b3976e261787914740c41329648c15fb74cb46d070a3c91'
d=json.loads(D.read_text())
lo,hi=map(F,d['full_harmonic_exact']); slo,shi=map(F,d['known_416_coeff_partial_raw_exact'])
pf=F(json.loads(q0.read_text())['uniform_Pf_ratio_upper'])
i0=Ib(1,24)[0];k0=Ib(1,40)[0]
Hup=F(0)
for n in range(43):
 a,b,c=[Ib(n+1,t)[1] for t in [8,24,40]]
 Hup+=F((n+1)**2,4)*a*b*c*c/(i0*k0*k0)
Hup+=2*F(44**2*4**44,4*factorial(44))
Z0=Hup*pf
assert Z0<1659
# Uniform perturbation of original omitted 5180 raw link chord eps;
# reference includes fully arbitrary q,s,r,w and D^-1<57 from actual full-support gap.
eps=F(1,2**50);q=57*8*eps;N=15552
W=512*eps+64*7754*eps*eps
L=(48*(57+2)*8*eps+165888*eps*eps+N*q*q/(2*(1-q)))/2
R=W+L;assert R<F(1,10**8)
# Literal true clover change and resolvent; physical positive Pf transported via true arcs.
f=720*eps; dg=57**2*8*eps/(1-q)
delta=(f*57/(1-q)*(7+f)+7*dg*(7+f)+7*57*f)/216
# p'=old Pf/reference * (e^(-beta Delta S) Pfnew/Pfold) * mark_new.
# The mark_old magnitude <=1/20 uniformly from exact 48-port source cap.
loss=Z0*(F(1,20)*R+delta)/(1-R)
Z=Z0/(1-R)
new=(lo-loss,hi+loss);known=(slo-F(3,2)*loss,shi+F(3,2)*loss)
assert new[1]<0 and known[0]>0
def fmt(a):
 return [float(x) for x in a]
print(json.dumps(dict(status='SIGNED_WEIGHTED_PARITY_PROJECTIONS_STABLE_IN_MATCHED_PHYSICAL_OUTSIDE_BOX_NOT_FULL_MARK',
 outside_5180_quaternion_chord=str(eps),positive_original_weight_relative_interval=[str(1-R),str(1/(1-R))],
 all_physical_spheres_integrated='q,s,r,w full original Haar and actual weights, weighted projections based on old reference law',
 raw_one_projection_per_box_fibre_error_exact=str(loss),raw_one_projection_error_display=float(loss),
 c_even_axis_odd_weighted_projection_raw_display=fmt(new),c_even_axis_odd_weighted_projection_normalized_strict_upper_display=float(new[1]/Z),
 sum_known_three_weighted_projections_raw_display=fmt(known),
 sum_known_three_weighted_projections_normalized_strict_lower_display=float(known[0]/Z),
 exact_l1_projectors=['1','3/2'],genuine_same_law_denominator_cap_display=float(Z),
 scope='weighted parity projections have same sum as true mark; still missing c-even axis-even; not pretending polynomials survive arbitrary exterior')))
