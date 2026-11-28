from pathlib import Path
from hashlib import sha256
p=Path('allw-block11-join.py')
assert sha256(p.read_bytes()).hexdigest()=='302228daf556cd40a400d7ed674aaf7620ab0bf347bb6737dc3cf6bf3da9519f'
txt=p.read_text()
head=txt[:txt.index('@lru_cache(None)\ndef axis')].replace("z['c_parity']==z['axis_parity']==1","z['c_parity']==0 and z['axis_parity']==1").replace('allw-block11.jsonl','allw-block01.jsonl').replace('projected_c_odd_axis_odd','projected_c_even_axis_odd').replace('len(T)==44 and len(H)==8','len(T)==98 and len(H)==10').replace('})==8','})==10').replace('assert len(M)==16','assert len(M)==20').replace('2**(e[-1]+1)','2**e[-1]')
exec(compile(head,str(p),'exec'),globals())
block_axis=txt[txt.index('@lru_cache(None)\ndef axis'):txt.index('def phi(e):')]
exec(compile(block_axis,str(p),'exec'),globals())
def ph(e):
 i,j,k,l,m=e
 r=I(0)
 for di,dj,dk,dl,dm,sgn in [(0,1,1,0,0,1),(1,0,0,1,0,-1),(0,0,0,0,1,-1)]:
  M=m+dm
  if M%2:continue
  h=M//2
  r=r+I(sgn*F(comb(M,M//2),4**h))*axis(24,i+di,j+dj,h)*axis(40,k+dk,l+dl,h)
 return r
N1=I(0)
for u,co in zip([1,3],CC):
 wr=(tilt(40,u)+tilt(40,u+2)*I(-1)).div(tilt(40,0))
 N1=N1+wr*sum((v*ph(e) for e,v in zip(E,co)),I(0))
N1=N1*iv(2)
maxrad=max((c.h-c.l)/2 for arr in CC for c in arr)
def dyup(x,n=130):
 D=1<<n;return F((x.numerator*D+x.denominator-1)//x.denominator,D)
from collections import Counter
counts=Counter(y for r in T+H for y in r['source_type'])
out=dict(status='COMPLETE_REAL_C_EVEN_AXIS_ODD_196_COEFFICIENT_BLOCK_ONLY',points=len(T),coefficient_count=196,
 independent_fresh_heldout_interval_overlaps=len(M),independent_nonzero_raw_heldouts=nonzero,source_counts=counts,
 exact_inverse_residual=str(er),max_coefficient_radius_display=float(maxrad),max_coefficient_radius_exact=str(maxrad),
 largest_heldout_residual_display=float(max(abs(F(q['observed_midpoint_residual'])) for q in M)),
 largest_propagated_heldout_error_display=float(max(F(q['propagated_total_residual_radius']) for q in M)),
 exact_coefficients_by_angular_power={power:[ser(q) for q in A] for power,A in zip(['zt','z³t'],CC)},
 evidence=M,physical_n0_exact_zero=True,physical_n1_only=ser(N1),physical_n1_only_display=[float(N1.l),float(N1.h)],
 weighted_coeff_l1_for_uniform_harmonic_tail_exact=str(dyup(L)),weighted_coeff_l1_display=float(L),
 uniform_abs_N20_tail_exact=str(dyup(tail*L)),uniform_abs_N20_tail_display=float(tail*L),
 scope='only c-even axis-odd, not full 710 marked fit or whole G4 sign')
print(json.dumps(out))
