import json
from pathlib import Path
from fractions import Fraction as F
from math import factorial,comb,prod
from hashlib import sha256
from functools import lru_cache
import numpy as np
from check import I,tilt,iv
from opposite import Ib,overlap
assert sha256(Path('allw-condition.json').read_bytes()).hexdigest()=='02c524f6e12b0c946729cc2566e5d9a754fb46403eb8c9f44ccaa31d600cdb10'
m=json.loads(Path('allw-condition.json').read_text())
b=next(z for z in m['blocks'] if z['c_parity']==z['axis_parity']==1)
E=b['monomials'];P=b['selected_nodes_den16']
R=[json.loads(s) for s in Path('allw-block11.jsonl').read_text().splitlines()]
T=[p for p in R if p['kind']=='train'];H=[p for p in R if p['kind']=='holdout']
assert len(T)==44 and len(H)==8 and [p['native_pos_den16'] for p in T]==P
assert len({tuple(y['native_pos_den16']) for y in H})==8 and all(y['native_pos_den16'] not in P for y in H)
Z=lambda r:I(F(r[0]),F(r[1]))
maxab=lambda r:max(abs(r.l),abs(r.h))
ser=lambda r:[str(r.l),str(r.h)]
inv=[[F(c) for c in row] for row in m['angular_factors'][1]['exact_inverse']]
A=[[Z(yy) for yy in r['projected_c_odd_axis_odd']] for r in T]
Y=[[sum((I(v)*u for v,u in zip(rr,yy)),I(0)) for yy in A] for rr in inv]
def basis(p):
 return [F(prod(int(q)**int(a) for q,a in zip(p,e)),16**sum(e)) for e in E]
V=[basis(x) for x in P]
B0=np.linalg.inv(np.array([[float(v) for v in x] for x in V]))
B=[[F(float(v)) for v in x] for x in B0]
D=max(v.denominator for x in B for v in x);col=[16**sum(e) for e in E]
U=np.array([[int(v*D) for v in x] for x in B],dtype=object)
Vint=np.array([[int(v*c) for v,c in zip(x,col)] for x in V],dtype=object)
W=U@Vint
er=max(sum(F(abs(int(z)-int(i==j)*D*col[j]),D*col[j]) for j,z in enumerate(row)) for i,row in enumerate(W))
assert er<=F(b['exact_dyadic_inverse_residual_inf'])
CC=[];rad=[]
for yt in Y:
 c=[sum((I(v)*u for v,u in zip(r,yt)),I(0)) for r in B]
 ne=er/(1-er)*max(map(maxab,c))
 CC.append([I(q.l-ne,q.h+ne) for q in c]);rad.append(ne)
def pred(p,z,t):
 f=basis(p)
 r=[sum(v[i]*u for v,u in zip(B,f)) for i in range(len(f))]
 h=[sum((I(v)*u for v,u in zip(r,yt)),I(0)) for yt in Y]
 d=[rr*sum(map(abs,f)) for rr in rad]
 return I(h[0].l-d[0],h[0].h+d[0])*I(z*t)+I(h[1].l-d[1],h[1].h+d[1])*I(z**3*t)
M=[];nonzero=0
for i,q in enumerate(H):
 for j,((z,t),val) in enumerate(zip(q['angles'],q['projected_c_odd_axis_odd'])):
  pp=pred(q['native_pos_den16'],F(z),F(t));tt=Z(val)
  assert max(pp.l,tt.l)<=min(pp.h,tt.h),('FAIL_HELDOUT',i,j)
  if tt.l>0 or tt.h<0:nonzero+=1
  midres=(pp.l+pp.h-tt.l-tt.h)/2
  rx=(pp.h-pp.l+tt.h-tt.l)/2
  M.append(dict(index=i,angle=j,predicted=ser(pp),observed=ser(tt),
   observed_midpoint_residual=str(midres),propagated_total_residual_radius=str(rx)))
assert len(M)==16
L=sum(maxab(c)*2**(e[-1]+1) for arr in CC for c,e in zip(arr,E))
tail=sum(Ib(n+1,8)[1]/4*overlap(24,5,n)*overlap(40,4,n) for n in range(21,80))+F(11,4)**64*F(4**81,factorial(81))
@lru_cache(None)
def axis(t,i,j,h):
 if min(i,j,h)<0 or j%2:return I(0)
 a=j//2
 s=sum(F((-1)**p*comb(h,p),2*a+2*p+1) for p in range(h+1))
 z=sum((tilt(t,i+2*p)*I((-1)**p*comb(h+a,p)) for p in range(h+a+1)),I(0))
 return (I(s)*z).div(tilt(t,0))
def phi(e):
 i,j,k,l,m=e
 r=I(0)
 for di,dj,dk,dl,dm,sgn in [(0,1,1,0,0,1),(1,0,0,1,0,-1),(0,0,0,0,1,-1)]:
  M=m+dm
  if M%2:continue
  h=M//2+1
  f=F(comb(M,M//2),4**(M//2)*(M+2))
  r=r+I(sgn*f)*axis(24,i+di,j+dj,h)*axis(40,k+dk,l+dl,h)
 return r
# n=0,1 vanish by transverse c and axis parity; first physical n=2 only.
N2=I(0)
for u,C in zip([1,3],CC):
 wr=(tilt(40,u+1)+tilt(40,u+3)*I(-1)).div(tilt(40,0))
 N2=N2+wr*sum((v*phi(e) for e,v in zip(E,C)),I(0))
N2=N2*iv(3)*I(6)
maxrad=max((c.h-c.l)/2 for arr in CC for c in arr)
def dyup(x,n=130):
 D=1<<n;return F((x.numerator*D+x.denominator-1)//x.denominator,D)
out=dict(status='COMPLETE_REAL_C_ODD_AXIS_ODD_88_COEFFICIENT_BLOCK_ONLY',points=len(T),coefficient_count=88,
 independent_heldout_interval_overlaps=len(M),independent_nonzero_raw_heldouts=nonzero,actual_reused_bank_points=sum(t['midpoint_reference_reused'] for t in T),
 exact_inverse_residual=str(er),max_coefficient_radius_display=float(maxrad),max_coefficient_radius_exact=str(maxrad),
 largest_heldout_residual_display=float(max(abs(F(q['observed_midpoint_residual'])) for q in M)),
 largest_propagated_heldout_error_display=float(max(F(q['propagated_total_residual_radius']) for q in M)),
 exact_coefficients_by_angular_power={power:[ser(q) for q in A] for power,A in zip(['zt','z³t'],CC)},
 evidence=M,physical_n0_and_n1_exact_zero=True,physical_n2_only=ser(N2),physical_n2_only_display=[float(N2.l),float(N2.h)],
 weighted_coeff_l1_for_uniform_harmonic_tail_exact=str(dyup(L)),weighted_coeff_l1_display=float(L),
 uniform_abs_N20_tail_exact=str(dyup(tail*L)),uniform_abs_N20_tail_display=float(tail*L),
 scope='only the c-odd axis-odd block, not full 710 marked fit or whole G4 sign')
print(json.dumps(out))
