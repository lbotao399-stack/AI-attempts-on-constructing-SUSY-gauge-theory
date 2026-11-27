import hashlib,json,sys
from pathlib import Path
from fractions import Fraction as F
from math import prod,isqrt
from ratio import load_pivot
b=Path(sys.argv[1]).read_bytes();p=load_pivot(b); zz=p["compressed_complex_centers"];rad=p["compressed_component_radii"]
top=[1+sum((abs(F(t))+F(rad[i][j]))**2 for j,v in enumerate(row) if i!=j for t in v) for i,row in enumerate(zz)]
# For E=[[Z,I],[-I,K]], Pf(E)^4=|det E|^2 <= prod squared row norms.
# Each K row is one complete 3-vector row/col of DeltaR, with norm<=2.
u=prod(top)*5**12
m=1
while m**4<u:m+=1
z2=sum(t-1 for t in top); scale=10000
i0=isqrt((z2*scale**2).numerator//(z2*scale**2).denominator)+1
r=F(i0,scale)
assert r*r>=z2 and 2*r<1
lo=(1-2*r)**6; hi=(1+2*r)**6
print(json.dumps(dict(Frobenius_Z_upper=str(r),all_quaternion_ratio_positive=True,all_quaternion_original_orientation=p["orientation_from_historical_attestation"],historical_attestation_conditional=True,
 uniform_ratio_lower_exact=str(lo),uniform_ratio_upper_exact=str(hi),uniform_ratio_lower=float(lo),uniform_ratio_upper=float(hi),
 rejection_acceptance_uniform_lower=float(lo/hi),rejection_acceptance_uniform_lower_exact=str(lo/hi),
 coarse_hadamard_upper=m,method="exact rational spectral norm via Frobenius; det(I+KZ)",target_global_maximum_identified=False),sort_keys=True))
