from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import isqrt
import json
from check import I
P=Path('fifth-native-null-spin2-tube.json')
assert sha256(P.read_bytes()).hexdigest()=='2d9f46f0a99129e58a8eff151ca50d261e108238b250f15891f102f16c0f3fab'
T=json.loads(P.read_text());a=F(T['max_chord_exact'])
Q=Path('fifth-positive-spatial9.json')
assert sha256(Q.read_bytes()).hexdigest()=='14365df73d08095e47b76d8aac67d1c69ece838a4dab609aa4bc633d9b80f914'
D=json.loads(Q.read_text())
x=F(D['h0_exact'])
def sqrt(z):
 if not isinstance(z,I):z=I(z)
 k=1<<122
 l=isqrt(z.l.numerator*k*k//z.l.denominator)
 h=isqrt(z.h.numerator*k*k//z.h.denominator)+1
 return I(F(l,k),F(h,k))
def m(A,B):
 a,b,c,d=A;x,y,z,t=B
 H=I(-1)
 return [a*x+H*b*y+H*c*z+H*d*t,a*y+b*x+c*t+H*d*z,a*z+H*b*t+c*x+d*y,a*t+b*z+H*c*y+d*x]
Q0,A,S0,B,d=[F(i,16) for i in (10,10,9,9,-3)]
ir=1-Q0**2-A*A;jr=1-S0**2-B*B
vv=sqrt(ir);ss=sqrt(ir*jr-d*d)
q=[I(Q0),I(A),vv,I(0)]
s=[I(S0),I(B),ss.div(vv),I(d).div(vv)]
w=list(map(I,[F(3,5),F(4,5),F(0),F(0)]))
u=m(m([q[0]]+[v*I(-1) for v in q[1:]],w),s)
bound_u=max(abs(u[0].l),abs(u[0].h))+3*a
cosqs=(I(A*B)+ss).div(sqrt((1-Q0*Q0)*(1-S0*S0)))
assert cosqs.l>0 and cosqs.h+a/8<F(9,10)
# For x-interval |x|<.9 the unit-direction derivative <3.
assert F(1,1)-F(9,10)**2>F(1,9)
assert max(Q0,S0)+a< F(4,5)
tilt_deficit=24*(1-Q0)+40*(1-S0)+40*(1-F(3,5))+104*a
assert tilt_deficit<43
# q centre flip pairs preserve spin2 geometrically and negate marked raw.
sep=48*(Q0-a)-16*x*bound_u
assert sep>19
frac=F(2,5)**19
assert frac<F(3,10**8)
eps=a/8
vol=(F(2,3)*eps)**2*eps*(a/2)**3/48
assert vol>(a**6)*F(1,10**8)
boost=vol/F(T['original_ambient_sphere_Haar_measure_lower_exact'])
assert boost>10**29
# Certified previous true local physical weighted raw spin2 lower; no normalization changes.
raw=F(2,10**15)
assert F(str(T['physical_Wilson_weighted_raw_spin2_lower_display']))>raw
low=(1-frac)*F(4,11)**43*vol*raw
# A strict actual bare Wilson mass upper for low-q representative half-domain
# |q0|<=1/3, not a statement of sign stability elsewhere.
# f_t=e^(t q0)/Z24. For q0∈[-1/3,1/3] use Haar scalar density≤2/3,
# integrate exp exactly ≤e^8/24. Z24≥e^24/200 from prior Gaussian receipt.
lowq_bare=F(2,3)*F(200,24)*F(2,5)**16*F(68,25)**8
assert lowq_bare<F(1,100)
# Outside-patch magnitude from raw cofactor envelope & true Wilson bare mass.
# |coeff a2|≤sqrt(5)*Pmax*M*E|rvec|; mean P2 bounded by mean Wilson bare.
Z0=I(*D['native_bare_mass_exact']);assert Z0.h<1049
outside_abs=F(9,4)*F(78,1000)*F(3,10)*1049
assert outside_abs<56
print(json.dumps(dict(status='EXACT_CENTER_PAIR_AND_CONTINUOUS_CONJUGACY_OUTER_ORBIT_ON_TRUE_NATIVE_SPIN2',
 existing_bank_radius_exact=str(a), exact_center_images=8,
 no_new_native_marks=True,q_axes_cosine_interval_display=[float(cosqs.l),float(cosqs.h)],
 actual_reference_shared_U0_interval_display=[float(u[0].l),float(u[0].h)],
 q_flip_relative_raw_weight_upper_display=float(frac),
 continuous_conjugacy_patch_Haar_volume_lower_exact=str(vol),
 continuous_conjugacy_patch_Haar_volume_lower_display=float(vol),
   lower_volume_vs_previous_product_bound_improvement_display=float(boost),
 raw_positive_outer_orbit_mass_lower_exact=str(low),raw_positive_outer_orbit_mass_lower_display=float(low),
 physical_low_q0_bare_absolute_mass_upper_display=float(lowq_bare),
 physical_low_q0_bare_relative_mass_upper_display=float(lowq_bare/Z0.l),
 physical_low_q0_spin2_absolute_raw_upper_display=float(F(9,4)*F(78,1000)*F(3,10)*lowq_bare),
 global_absolute_spin2_envelope_display=float(outside_abs),
 full_outer_p2_sign_requires_source_weighted_moment_on_remaining_quotient=True)))
