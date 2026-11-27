from fractions import Fraction as F
from math import factorial
import json
# exact Taylor remainder at |x|<=48 through degree 130, even.
n=132
tail=F(48**n,factorial(n))/(1-F(48**2,(n+1)*(n+2)))
assert tail<F(9,1000)
K=142; dim=(K+1)*(K+2)*(2*K+3)//6
assert dim==984984 and dim*(1+tail)<10**6
# max 3-coordinate projection ball probability < 2 eps^(5/2): check analytic constant
assert F(4**2)*F(2)*F(7,6)/F(157,50)**2<4
eps=F(1,625); root=F(1,25)
bad=4*10**6*eps**2*root
lo=eps**2/4*(1-bad)
assert bad==F(256,625) and lo>F(37,10**8)
# bound 2L r/(1-r²) using a weaker r ≤1e-15, true from pinned N36 proof.
r=F(1,10**15); diff=8*r/(1-r*r)
one=lo-diff
assert one>F(37,10**8)
contact=F(3,8)*one
assert contact>F(138,10**9)
retained_at_99=contact*F(99,100)**12/8
print(json.dumps(dict(pfaffian_link_degree_bound=12,cosh_polynomial_degree=130,
 paired_density_upper=1000000, unpaired_density_upper=2000000,
 rank3_affine_bad_cap=float(bad),clover_square_native_signed_lower=float(one),
 thermal_magnetic_composed_row_anticommutator_lower=float(contact),
 illustrative_separated_floor_if_half_contact_in_ratio_99_band=float(retained_at_99),
 source_actual_separated_energy_band_measured=False),indent=2))
