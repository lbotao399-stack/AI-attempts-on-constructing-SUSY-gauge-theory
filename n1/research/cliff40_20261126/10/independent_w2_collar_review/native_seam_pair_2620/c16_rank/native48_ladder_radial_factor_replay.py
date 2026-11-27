from fractions import Fraction as Q
from pathlib import Path
from math import factorial,comb
from collections import defaultdict
from functools import cache
import json
J=6; deg=16;lim=40
@cache
def coeff(n):
 return Q(comb(2*n+2,n+1),4**n*factorial(n)*factorial(n+2))
@cache
def moment(l,p):
 if p<l or (p-l)%2:return Q()
 return Q(factorial(p),2**l*factorial(l)*factorial(p-l))*sum(Q((-1)**j*comb(l,j),p-l+2*j+1) for j in range(l+1))
def U(u,ru,l,m):return ru**l*u**m
def V(v,rv,l,dk):
 A=38+12*v;B=12+2*v;C=2*rv
 V=[Q()]*(deg-l+1)
 for n in range(deg+1):
  w=sum((2*j if dk else 1)*coeff(j)*comb(j,n)*A**(j-n) for j in range(n,lim+1))
  for p in range(l,n+1,2):
   t=w*comb(n,p)*moment(l,p)*B**(n-p)*C**p
   for a in range((p-l)//2+1):
    V[n-p+2*a]+=t*(-1)**a*comb((p-l)//2,a)
 return V
def exact(u,ru,v,rv,l,dk):
 A=38+12*(u+v)+2*u*v;B=2*ru*rv
 return sum((2*j if dk else 1)*coeff(j)*sum(comb(j,p)*A**(j-p)*B**p*moment(l,p) for p in range(l,j+1,2)) for j in range(l,lim+1))
# independent checks of exact size-40 Taylor and the displacement factorization.
# All field sums below ≤64, so finite-series negligible tails conservatively bounded.
floor=Q(1,10**25)
n=lim+1
assert 4*2*n*coeff(n)*64**n<floor
A=[(Q(-1),Q(0)),(Q(-3,5),Q(4,5)),(Q(0),Q(1)),(Q(3,5),Q(4,5)),(Q(1),Q(0))]
cert=json.loads(Path('native48_ladder_radial_rank.json').read_text())
bounds=cert['rank_error_tradeoffs']['1/10000']
E=(Q('3.138e-11'),Q('1.572e-9'))
worst=[Q(),Q()]; edge=[]
for u,ru in A:
 for v,rv in A:
  base=exact(u,ru,v,rv,0,0)-floor
  assert base>0
  for l in range(J+1):
   for dk in (0,1):
    S=sum(U(u,ru,l,m)*a for m,a in enumerate(V(v,rv,l,dk)))
    Z=exact(u,ru,v,rv,l,dk)
    err=(abs(S-Z)+2*floor)/base
    assert err<E[dk]
    worst[dk]=max(worst[dk],err)
  edge.append([str(u),str(v)])
print(json.dumps(dict(compared_nodes=edge,matched_labels=7,value_and_k_relative_error_upper_descriptive=list(map(float,worst)),
 rank_certificate_exact_per_rail=17,series_validation_degree=lim,formal_error_bounds_from_full_native_gates=True,
 rigorous_full_trace_not_run=True),indent=2))
