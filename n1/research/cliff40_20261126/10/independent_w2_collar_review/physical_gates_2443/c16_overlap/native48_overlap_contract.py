from fractions import Fraction as Q
from itertools import product,combinations
from collections import Counter
from native48_polymer import nb
from native48_nonflat import qsign
from math import tanh
import json
Ds=list(product(range(4),(-1,1)))
def N(x):return {nb(x,d,s) for d,s in Ds}
DD=lambda x:{nb(nb(x,i,s),j,t) for i,j in combinations(range(4),2) for s,t in product((-1,1),repeat=2)}
x=(4,4,4,4)
c=Counter(a for y in N(x) for a in N(y)-{x})
affected=set()
for z in c:
 for y in DD(z):
  if x in (y,z):continue
  affected.add(tuple(sorted((y,z))))
cnt=Counter(sum(c[b] for b in B) for B in affected)
S=sum(k*n for k,n in cnt.items());n=len(affected);d=len(DD(x))
assert d==24 and n==sum(cnt.values())
# upper bound tanh ≤ identity at small k; k=.18 yields strict.
known=2*Q(18,100)**2*S/4
assert known<d
# At k=1 the actual Hessian-based majorant cannot meet the required cap
# even if only m=1 terms counted: tanh(1/4)>1/5 via e^.5>1.5.
assert 2*n*Q(1,5)>d
bench=max(affected,key=lambda B:(sum(c[y] for y in B),B))
B=set(bench);O=set().union(*(N(b) for b in B))
Y=set().union(*(N(o) for o in O))-B
cut={}
for o in sorted(O):
 links=[]
 for i,s in Ds:
  a=nb(o,i,s);e=o if s==1 else a
  links.append((a,qsign(e,i,0,1)))
 cut[str(o)]=links
assert x in Y
# Exact Laplace/cumulant sufficient certificate for the block transport:
# if global per-block TV upper is uniform θ, 2 n θ must be < d.
req=Q(d,2*n)
cap=.5*sum(k*z for k,z in cnt.items())
if __name__=="__main__":print(json.dumps(dict(sites=16**4//2,overlap_diagonal_blocks=16**4//2*d//2,
 deleted_disagreement_blocks=d,affected_external_blocks=n,multiplicity_histogram=cnt,
 multiplicity_sum=S,k1_complete_elementary_creation_upper=2*sum(z*tanh(k/4) for k,z in cnt.items()),
 target_uniform_TV_upper_strict=str(req),smallk_contracts_at_018_creation_upper=str(known),
 benchmark_block=bench,benchmark_boundary_changed=x,benchmark_multiplicity=sum(c[y] for y in bench),
 benchmark_conditional_centers=sorted(O),benchmark_cut_size=len(Y),benchmark_native_cut=cut),indent=2))
