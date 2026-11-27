from fractions import Fraction as F
from math import factorial, sqrt
from itertools import product
import json
N=36; Vs=N**3
def bess(n,kmax=48):
 terms=[F(4**(2*k+n),factorial(k)*factorial(k+n)) for k in range(kmax+1)]
 r=F(16,(kmax+1)*(kmax+n+1))
 return sum(terms),sum(terms)+terms[-1]*r/(1-r)
a,b=bess(3); c,d=bess(1)
Rlo,Rhi=a/d,b/c
assert F(59037,10**5)<Rlo<Rhi<F(59038,10**5)
def wind(dim):
 result=[]
 for i in range(N):
  x=[0]*3; x[dim]=i; result.append((tuple(x),dim))
 return result
def edge_signature(x,a):
 y=list(x); y[a]=(y[a]+1)%N
 return tuple(sorted((x,tuple(y))))
all_edges=[(x,a) for x in product(range(N),repeat=3) for a in range(3)]
assert len({edge_signature(*e) for e in all_edges})==len(all_edges)
out={}
for q in product(range(2),repeat=3):
 w=[e for a in range(3) if q[a] for e in wind(a)]
 assert len(set(w))==N*sum(q)
 C=F(3,2)*(len(all_edges)-len(w))
 R2lo=C*Rlo
 assert R2lo>351**2
 out[str(q)]=dict(far_link_count=len(all_edges)-len(w),CAR_pair_square=str(C),
   lower_leakage_over_kept_diagonal_display=sqrt(float(R2lo)))
print(json.dumps(dict(physical_N=36,no_sample=True,relative_to_kept_matrix_element_only=True,
                   original_source_Gram_closed=False,sectors=out),indent=2))
