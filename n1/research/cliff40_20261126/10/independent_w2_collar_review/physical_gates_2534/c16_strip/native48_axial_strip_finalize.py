from fractions import Fraction as Q
from decimal import Decimal
from math import factorial
import json
from pathlib import Path
D=Path(__file__).parent
a=json.loads((D/'native48_axial_strip_dp.json').read_text(),parse_float=Decimal)
b=json.loads((D/'native48_axial_strip_mark_dp.json').read_text(),parse_float=Decimal)
n=17;t=Q(16**n,factorial(n)*factorial(n+1))
eps=t/(1-Q(16,(n+1)*(n+2)));d=n*t/(1-Q(16,n*(n+2)))
score=2*(d+2*eps)+2*((1+eps)**50-1)
assert score<Q(188,10**10)
n=23;t=Q(8*n**3*16**n,factorial(n)*factorial(n+1))
eps=t/(1-Q(16*(n+1)**3,(n+1)*(n+2)*n**3))
mixed=10**7*eps
assert mixed<Q(32,10**8)
def outer(raw,z):
 d=10**12
 return [str(Q((Q(raw[0])-z)*d//1,d)),str(Q(-(-(Q(raw[1])+z)*d//1),d))]
sa=outer(a['score_truncated'],score)
sb=outer(b['mixed_truncated'],mixed)
assert Q('1.45')<Q(sa[0]) and Q('1.1')<Q(sb[0])
print(json.dumps(dict(score_with_tail=sa,marked_k_mixed_with_tail=sb,scalar_tail=float(score),marked_tail=float(mixed),
 frozen_actual_native_open_strip=True,singlet_exact=True,odds=50,free_evens=8,pair_kernel_nodes=7*89*89*23,
 no_full_orbit_sign=True),indent=2))
