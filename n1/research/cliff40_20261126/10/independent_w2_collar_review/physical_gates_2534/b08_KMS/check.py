from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
p=Path(__file__).parent
pins={'beta8.json':'fffb585f896c7d1cdab7564db6616a0002686d1509a00be71e6c2410d3ad1c0d',
 'physical.md':'aa2a8bceea2a7e4cd742820abcd86bb15d84f74126b8be89b7c3e31b9524c53a',
 'positive.md':'fbc737c16ad3400d4849adc680dea90e0c4f5531c03427d9efda097ccc8f0f08',
 'marks.md':'7cf0fa0b45f3aae967a5ec416c14dd34f62b8b1df9b0b91dd011d8c63e2345cb'}
for f,h in pins.items():assert sha256((p/f).read_bytes()).hexdigest()==h
N=36;t=12
ls=(F(1),F(999999,1000000),F(5,7),F(1,3))
Z=sum(x**N for x in ls);I=range(len(ls))
def ws(x,y,t):
 p=N-t-2;q=t-2
 return (x**p*y**q+y**p*x**q)/(2*Z)
def W(src,t):return sum(ws(x,y,t)*abs(src[i,j])**2 for i,x in enumerate(ls) for j,y in enumerate(ls))
a={(i,j):F(2*i-3*j+4,9) for i in I for j in I}
e={(i,j):F(1+i*i-j*j,11) for i in I for j in I}
for A in (a,e):
 U={k:W(A,k) for k in(10,11,12,13,14)}
 At={(i,j):A[j,i] for i in I for j in I}
 assert all(W(At,k)==U[k] for k in U)
 D=(U[10]+U[14])/2-U[12]
 D1=(U[11]+U[13])/2-U[12]
 g=lambda x,y:(x*x-y*y)/(2*x*y)
 direct2=sum(ws(x,y,t)*g(x,y)**2*A[i,j]**2 for i,x in enumerate(ls) for j,y in enumerate(ls))
 direct1=sum(ws(x,y,t)*abs(g(x,y))*A[i,j]**2 for i,x in enumerate(ls) for j,y in enumerate(ls))
 near=sum(ws(x,y,t)*abs((x-y)/(x+y))*A[i,j]**2 for i,x in enumerate(ls) for j,y in enumerate(ls) if abs((x-y)/(x+y))<=F(1,199))
 assert D==2*direct2 and D1>=0 and U[10]>=U[12]>=U[14]
 assert direct1**2<=U[12]*D/2 and near<=U[12]*F(1,199) and near**2<=U[12]*D/8
 assert (U[11]-U[13])/2 <= (U[10]-U[14])/4
 assert D<=(U[10]-U[14])/2
KMS_2=(W(a,10)-W(a,14))/2
KMS_3=(W(a,10)+W(a,14))/2-W(a,12)
for A in (a,e):
 # Auxiliary scalar original anti-shaped check, physical two-projection factor2 is additional.
 anti=sum(ws(x,y,t)*g(y,x)*A[i,j]*a[i,j] for i,x in enumerate(ls) for j,y in enumerate(ls))
 assert anti**2 <= W(A,12)*KMS_3/2 <= W(A,12)*KMS_2/2
# Exact cap for normalized interval endpoint arithmetic, never infer small from proof inputs.
def bounds(inputs,E_upper=None):
 x10,x14=inputs[10],inputs[14]
 if any(a<0 or a>b for a,b in inputs.values()):
  raise ValueError('bad positive KMS word')
 if x10[1]<x14[0]:raise ValueError('violates KMS monotonicity')
 if 12 in inputs:
  u=inputs[12]
  if x10[1]<u[0] or u[1]<x14[0]:raise ValueError('violates KMS monotonicity')
  delta=(x10[1]+x14[1])/2-u[0]
  if delta<0:raise ValueError('violates KMS convexity, no clipping')
  Uhi=u[1]
 else:
  delta=(x10[1]-x14[0])/2
  Uhi=x10[1]
 Emax=Uhi if E_upper is None else max(Uhi,E_upper)
 return (delta,2*Emax*delta)  # both-row absolute bound squared
eps=F(1,40_000_000);half=eps**2/4
D_hi,b_hi=bounds({10:(1-half,1+half),12:(1-half,1+half),14:(1-half,1+half)})
assert D_hi==2*half and b_hi>eps**2 # U upper must be independently certified ≤1
rational_ok=eps**2/(4*(1+half))
assert bounds({10:(1-rational_ok,1+rational_ok),12:(1-rational_ok,1+rational_ok),14:(1-rational_ok,1+rational_ok)})[1]<=eps**2
try:bounds({10:(2,2),12:(2,2),14:(1,1)})
except ValueError as ex:assert 'convexity' in str(ex)
else:raise AssertionError('impossible positive KMS input admitted')
print(json.dumps(dict(scope='real N36 beta8 physical KMS algorithm only, no matched physical norm values',pins=pins,
  all_new_words_lengths=[36],representative_kms_transfer_powers=[[24,8],[22,10],[20,12]],
  looser_positive_grouped_words_both_envelopes=3,tighter_positive_grouped_words_both_envelopes=4,
  full_χ_only_reuse='right reflected spin rotation exact; one χE word still needed without other upper bound',
  needed_curvature_upper_if_U_bound_one=str(eps**2/2),max_halfwidth_if_observed_zero_and_U_bound_one=str(half),
  auxiliary_exact_math_tests_ok=True,actual_native_kms_norm_receipts_present=False),indent=2,ensure_ascii=False))
