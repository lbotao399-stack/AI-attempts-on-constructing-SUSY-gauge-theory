import json
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
from math import factorial,comb
p=Path('allw-block11-join.py')
assert sha256(p.read_bytes()).hexdigest()=='302228daf556cd40a400d7ed674aaf7620ab0bf347bb6737dc3cf6bf3da9519f'
txt=p.read_text()
head=txt[:txt.index('def pred(p,z,t):')].replace("z['c_parity']==z['axis_parity']==1","z['c_parity']==1 and z['axis_parity']==0").replace("allw-block11.jsonl","allw-block10.jsonl").replace("['angular_factors'][1]","['angular_factors'][0]").replace("projected_c_odd_axis_odd","projected_c_odd_axis_even")
exec(compile(head,str(p),'exec'),globals())
assert len(CC)==3 and len(E)==44
def pred(p,z,t):
 f=basis(p)
 r=[sum(v[i]*u for v,u in zip(B,f)) for i in range(len(f))]
 h=[sum((I(v)*u for v,u in zip(r,yt)),I(0)) for yt in Y]
 d=[rr*sum(map(abs,f)) for rr in rad]
 return sum((I(h[i].l-d[i],h[i].h+d[i])*I(z**u) for i,u in enumerate([0,2,4])),I(0))
M=[];nzero=0
for i,q in enumerate(H):
 for j,((z,t),val) in enumerate(zip(q['angles'],q['projected_c_odd_axis_even'])):
  pp=pred(q['native_pos_den16'],F(z),F(t));tt=Z(val)
  assert max(pp.l,tt.l)<=min(pp.h,tt.h),('FAIL_HELDOUT',i,j)
  if tt.l>0 or tt.h<0:nzero+=1
  midres=(pp.l+pp.h-tt.l-tt.h)/2
  rx=(pp.h-pp.l+tt.h-tt.l)/2
  M.append(dict(index=i,angle=j,predicted=ser(pp),observed=ser(tt),
   observed_midpoint_residual=str(midres),propagated_total_residual_radius=str(rx)))
assert len(M)==16
L=sum(maxab(c)*2**(e[-1]+1) for arr in CC for c,e in zip(arr,E))
tail=sum(Ib(n+1,8)[1]/4*overlap(24,5,n)*overlap(40,4,n) for n in range(21,80))+F(11,4)**64*F(4**81,factorial(81))
block_axis=txt[txt.index('@lru_cache(None)\ndef axis'):txt.index('def phi(e):')]
exec(compile(block_axis,str(p),'exec'),globals())
def ph(e):
 i,j,k,l,m=e
 if m%2:return I(0)
 h=m//2+1;f=F(comb(m,m//2),4**(m//2)*(m+2))
 return I(f)*axis(24,i,j,h)*axis(40,k,l,h)
N1=I(0)
for u,coeff in zip([0,2,4],CC):
 wr=tilt(40,u+1).div(tilt(40,0))
 N1=N1+wr*sum((v*ph(e) for e,v in zip(E,coeff)),I(0))
N1=N1*iv(2)
maxrad=max((c.h-c.l)/2 for arr in CC for c in arr)
def dyup(x,n=130):
 D=1<<n;return F((x.numerator*D+x.denominator-1)//x.denominator,D)
from collections import Counter
counts=Counter(y for r in T+H for y in r['source_type'])
out=dict(status='COMPLETE_REAL_C_ODD_AXIS_EVEN_132_COEFFICIENT_BLOCK_ONLY',points=len(T),coefficient_count=132,
 independent_heldout_interval_overlaps=len(M),independent_nonzero_raw_heldouts=nzero,source_counts=counts,
 exact_inverse_residual=str(er),max_coefficient_radius_display=float(maxrad),max_coefficient_radius_exact=str(maxrad),
 largest_heldout_residual_display=float(max(abs(F(q['observed_midpoint_residual'])) for q in M)),
 largest_propagated_heldout_error_display=float(max(F(q['propagated_total_residual_radius']) for q in M)),
 exact_coefficients_by_angular_power={power:[ser(q) for q in A] for power,A in zip(['1','z²','z⁴'],CC)},
 evidence=M,physical_n0_exact_zero=True,physical_n1_only=ser(N1),physical_n1_only_display=[float(N1.l),float(N1.h)],
 weighted_coeff_l1_for_uniform_harmonic_tail_exact=str(dyup(L)),weighted_coeff_l1_display=float(L),
 uniform_abs_N20_tail_exact=str(dyup(tail*L)),uniform_abs_N20_tail_display=float(tail*L),
 scope='only the c-odd axis-even block, not full 710 marked fit or whole G4 sign')
print(json.dumps(out))
