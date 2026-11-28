import json
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
sources={'allw-block00-integrate.json':'2d3ddbe2ce9b3e831b7e97dc528184f77ae20c39e556f50cf60c5500fc646cfd',
 'allw-den-range.json':'52c4cc70a0e631c939f986918b49e937cf685803ab27884a807ded81aa6fc4dd',
 'allw-block01-box.json':'5e00d5ce5d03ba6a63cbc87025f35649ad03cd62876f3e1468ff21aec313cda4'}
B={}
for n,s in sources.items():
 p=Path(n);assert sha256(p.read_bytes()).hexdigest()==s
 B[n]=json.loads(p.read_text())
a,b=map(F,B['allw-block00-integrate.json']['full_710_raw_exact'])
d,e=map(F,B['allw-den-range.json']['true_native_unmarked_denominator_interval_exact'])
Qlo,Qhi=map(F,B['allw-block01-box.json']['positive_original_weight_relative_interval'])
R=1-Qlo;assert Qhi==1/(1-R)
# True unprojected identity mark: no need to assume spectator-field covariance
# or a surviving 710 polynomial away from exactly central exterior.
eps=F(1,2**50);q=57*8*eps
f=720*eps; dg=57**2*8*eps/(1-q)
delta=(f*57/(1-q)*(7+f)+7*dg*(7+f)+7*57*f)/216
loss=e*(F(1,20)*R+delta)/(1-R)
lw,up=a-loss,b+loss
assert lw>F(1,10**6)
dnew,enew=d*Qlo,e*Qhi
fixed=a/e,b/d;allbox=lw/enew,up/dnew
# Advertise whole signed-Z *patch contribution* separately from unconditioned sign.
# mu_outer>(epsilon^3/48)^5180. Actual full four-link Wilson constant
# before normalized tilts is e^-336: 8*24 + (24+40+32+40) + 8.
# Each S^3 tilt normalizer Z_t > e^(t/2)/20 from q0 in [1/2,3/4],
# normalized Haar density >=(7/11)/2 there. Thus product >e^40,
# and the effective normalized-tilt prefactor is >e^-296.
C=8*24+24+40+32+40+8
assert C==336 and F(7,11)*F(1,2)*F(1,4)>F(1,20)
assert (24+40+32+40)//2-40==28 and 2**28>20**4
# Pf_ref>2^-7776, known true Z_signed>0 and <=8^7776.
J=5180
assert 2**100000<10**30103
mass_exp2=156*J
patch_exp2=mass_exp2+31104+592
exponent=6+(patch_exp2*30103+99999)//100000
def high(x):
 Y=1<<130
 return F((x.numerator*Y+x.denominator-1)//x.denominator,Y)
def low(x):return -high(-x)
output=dict(status='STRICTLY_POSITIVE_COMPLETE_710_G4_FOR_ORIGINAL_MATCHED_FIBRES_AND_OUTSIDE_BOX_NOT_GLOBAL',
 true_same_nested_law='actual complete active q,s,r,w sphere Haar, independent reference tilts only as change of weight',
 frozen_complete_N_raw_exact=list(map(str,[a,b])),frozen_complete_N_raw_display=[float(a),float(b)],
 frozen_true_D_range_display=[float(d),float(e)],
 frozen_same_law_normalized_range_exact=list(map(str,[low(fixed[0]),high(fixed[1])])),
 frozen_same_law_normalized_range_display=list(map(float,fixed)),
 full_outside_5180_chord=str(eps),unprojected_full_raw_perturbation_cap_exact=str(high(loss)),
 unprojected_full_raw_perturbation_cap_display=float(loss),
 full_box_same_law_unmarked_denominator_display=[float(dnew),float(enew)],
 full_box_same_law_conditional_normalized_range_exact=list(map(str,[low(allbox[0]),high(allbox[1])])),
 full_box_same_law_conditional_normalized_range_display=list(map(float,allbox)),
 true_positive_box_contribution_over_full_signed_Z_gt_10_to=-exponent,
 full_unshifted_wilson_prefactor_exp=-C,normalized_tilt_product_proved_gt_exp40=True,
 remaining_open='all spectator raw fields outside matched positive box; global torus sign is not inferred')
print(json.dumps(output))
