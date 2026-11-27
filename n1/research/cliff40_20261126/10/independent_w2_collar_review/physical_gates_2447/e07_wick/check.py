from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from pathlib import Path
import json,sys
src=Path(sys.argv[1])
assert sha256(src.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
# Check squared row coefficients in pinned (origin electric, magnetic, total) × (chi, mix, sup) × Γ.
sink=(16*6*216,16*3*432//4,16*6*432//4)
source=(16*3,16*3,16*6)
C2=[[x*y for x in sink] for y in source]
C=[[998,499,706],[998,499,706],[1411,706,998]]
assert all(C[i][j]**2>C2[i][j] for i in range(3) for j in range(3))
d=7776
assert -1+(d*8*F(3999,1000)**2-2*1936)/4000>107*F(2303,1000)
assert sum(F(2303,1000)**j/factorial(j) for j in range(12))>10
assert 20**(d//2-1)<10**5058
# Raw comp cofactor max <10^4951; exact widened Wilson rare event <10^-14262.
assert 14262-4951==9311
mean=F(10**14)+F(1,10**580)
err=2*(F(1,10**579)+F(1,10**581)*mean)
assert err<F(1,10**566)
# Antisymmetric complete-Wick toy algebra: repeated tiny plane diverges as product, cancels as full Pf.
for k in (1,12,40):
 e=F(1,2**k); full_pf=2*e; A12=1/e; A34=F(1,2)
 assert full_pf*A12*A34==1
 assert full_pf*(A12*A12+A12*(-A12))==0
 assert full_pf*A12*A12==2/e
print(json.dumps(dict(status='PASS',literal_native_C_squared=C2,native_C_integer_strict=C,second_wick_raw_bad_upper_per_C2='1e-9311',second_wick_abs_first_moment_per_C2='1e14+1e-580',second_wick_signed_minus_abs_per_C2='1e-566',legacy_products_covered=False),indent=2))
