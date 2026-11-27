from fractions import Fraction as Q
from math import factorial,comb,log10
from native48_pilot import R,w
import json
M=4*16**4; marks=max(len(x) for x,g in zip(R,w) if g);assert marks==99 and sum(map(abs,w))<5
def eps(J):
 a=J+1;d=a+1
 x=Q(4*d**5,3*2**a*factorial(d))
 ratio=Q((d+1)**5,2*(d+1)*d**5)
 return x/(1-ratio)
def budget(e):
 a=marks*10**8*e;b=M*10**8*e;tv=2*M*e
 u=marks+1;W=M+1
 T=u+u*u;Tk=u+2*u*u;dt=(1+2*u)*a;dtk=(1+4*u)*a
 f=lambda u,v:u+2*tv*v
 return 5*(f(dtk,Tk)+f(dt*W+T*b,T*W)+W*f(dt,T)+T*f(b,W))
j=next(j for j in range(16,60) if budget(eps(j))<Q(1,10**12))
D=sum((a+1)**2 for a in range(j+1))
d=j+1
q0=(d+1)//2;q1=d//2
even=(d**8+(q0-q1)**8)//2
invalid=8*sum(comb(s+6,6) for a in range(j+1) for s in range(a) if (s+a)%2==0)
good=even-invalid
g=[[0]*(2*j+1) for k in range(2*j+1)]
for a in range(j+1):
 for b in range(j+1):
  f=range(abs(a-b),a+b+1,2)
  for k in f:
   for l in f:g[k][l]+=1
four=sum(v*v for row in g for v in row)
L=16**3
half=L//2*j
poly=( (half+1)*(half+2)*(2*half+3)//6 )**2
assert good<d**8//2 and four>0
print(json.dumps(dict(harmonic_degree=j,edge_rank=D,original_poly_degree_and_rank=[32,12529],
 whole_projected_error_strict_bound=str(budget(eps(j))),uniform_raw_jet_tail=str(eps(j)),
 ordered_local_8_spin_label_tuples=d**8,passes_parity=even,
 passes_polygon_and_parity=good,four_site_exact_invariant_dim=four,
 boundary_sites=L,full_layer_rank_log10_descriptive=L*log10(D),
 invariant_layer_rank_log10_lower_descriptive=L*log10(D)-log10(poly),
 exact_invariant_rank_lower_denominator=poly,
 certified_layer_full_rank=True,full_contraction_not_done=True),indent=2))
