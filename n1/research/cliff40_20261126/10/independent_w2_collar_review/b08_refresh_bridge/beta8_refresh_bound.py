from fractions import Fraction as F
from itertools import product
from math import isqrt
import json
sp=[F(0),F(1,2),F(3,2),F(2),F(3,2),F(1,2)]
ti=[F(133,1000),F(1),F(1866,1000),F(1866,1000),F(1),F(133,1000)]
P=F(1); eta=F(1,2592)
assert F(866,1000)**2<F(3,4)<F(867,1000)**2
for a in product(ti,sp,sp,sp):
 s=2*sum(a)+2*sum(a[i]*a[j] for i in range(4) for j in range(i+1,4))
 sigma=F(isqrt(int(s*10**8)),10000)-eta
 assert sigma>0
 P*=sigma**6
assert P>10**4700 and 27**648>10**927
assert 27**2 <16**2*3
assert ((4+eta)**2+4)**3888 <10**5059
stats={n:dict(proposal_mean=str(F(n,64)),no_proposal_probability=float(F(63,64)**n)) for n in (8,32)}
print(json.dumps(dict(free_Pf_lower='10^4700',abs_partition_upper='10^4132',sharp_Haar_refresh_minorization_upper='10^-568',raw_proposal_diagnostics=stats),indent=2))
