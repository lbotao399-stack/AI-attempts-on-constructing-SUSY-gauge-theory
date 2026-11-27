from itertools import product
from collections import Counter
import json
N=6;sites=list(product(range(N),repeat=3))
def p(x):return (x[0]*6+x[1])*6+x[2]
def st(x,j):y=list(x);y[j]=(y[j]+1)%6;return tuple(y)
def face(x,a,b):return frozenset((3*p(x)+a,3*p(st(x,a))+b,3*p(st(x,b))+a,3*p(x)+b))
fs=[face(x,a,b) for x in sites for a,b in ((0,1),(0,2),(1,2))]
s=set()
for i,P in enumerate(fs):
 for Q in fs[i:]:
  both=tuple(P&Q);dif=tuple(P^Q);B=[4*e+1 for e in dif]
  for mask in range(1<<len(both)):
   s.add(tuple(sorted(B+[4*e+2 for k,e in enumerate(both) if (mask>>k)&1])))
cnt=Counter((sum((e%4)==1 for e in a),sum((e%4)==2 for e in a)) for a in s)
dim=sum(n*4**i*9**j for (i,j),n in cnt.items())
assert dim<27291738240 and not any(i+j>8 for i,j in cnt)
D=15552
print(json.dumps(dict(status='PASS',unique_per_link_rep_patterns=len(s),exact_full_tensor_angular_dim_before_Gauss=dim,patterns_counts={f'n1={i},n2={j}':n for (i,j),n in sorted(cnt.items())},bare_gaussian_CAR_temporal_modes=6*216*6,full_native_Majorana_rows=D,dense_complex128_bytes=D**2*16,actual_thermal_cut_needs_Gauss_and_full_factor_retained=True,numeric_factors_performed=False),indent=2))
