import json
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import factorial
p=Path('six-center-geometry.json')
assert sha256(p.read_bytes()).hexdigest()=='5886cfc8a4f972874ff2b7f9d1d5ec99b4e07d305e86002d46eac4ec28546c23'
g=json.loads(p.read_text())
assert [s['unrelated_five_centre_sign_sum'] for s in g['spectators']]==[3,5,5,5,5,5]
b=Path('allw-full-box.json')
assert sha256(b.read_bytes()).hexdigest()=='77f7a74b4efd30c6ce3e04233b255a25e61c84c46025003c602f93a13f61a9b9'
o=json.loads(b.read_text())
nlo,nhi=map(F,o['frozen_complete_N_raw_exact'])
def eneg_up(t):return 1/sum(F(t**j,factorial(j)) for j in range(200))
L=(1+eneg_up(32))*(1+eneg_up(64))**5-1
Dlo,Dhi=F(1204),F(1366)
E=Dhi/20*L; d0=nlo-E;d1=nhi+E
assert d0>0
out=dict(status='STRICT_NATIVE_64_UNSHIFTED_6_SPECTATOR_CENTER_LIFTS_PAIRED_NOT_SO3_COMPLEMENT',
 caps_in_relative_original_density=[32,64,64,64,64,64],flipped_total_weight_relative_upper_display=float(L),
 original_zero_hats_center_orbit_full_q_s_r_w_same_law_normalized_display=[float(d0/(Dhi*(1+L))),float(d1/Dlo)],
 exact_center_pair_disintegration='dmu_SU2=(1/2)sum_lifts dmu_SO3 and weight product cosh(8 actual signed staple) since no face contains two selected spectators',
 centre_frozen_SO3_orbit_only=True,full_noncentral_spectator_quotient_marked_total_unproved=True)
print(json.dumps(out))
