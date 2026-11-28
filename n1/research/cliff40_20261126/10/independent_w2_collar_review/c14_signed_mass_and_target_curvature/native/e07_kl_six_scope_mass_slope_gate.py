from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
read=lambda s:json.loads(Path(s).read_text())
num=lambda x:F(str(x))
paths=[f'e07_kl_six_scope_screen_bound_{i}.json' for i in range(6)]
A=[read(f) for f in paths]
for i,r in enumerate(A):
 assert r['case']==i and F(r['H_error'])<F('7e-13') and F(r['Ht_error'])<F('3e-12')
 # Conservative original directed source and tangent pads; margin in all
 # claims larger than projected/sparse finite error audited on each basis.
 for key,ub in [('ZF','.354'),('ZtF','.384'),('Bf','.000137'),('Btf','.000032')]:
  assert num(r[key])+F('1e-8')<F(ub)
 Y,Ym=r['Y_and_base_g']
 assert num(Y[0])+F('1e-8')<F('.095')
 assert num(Ym[0])+F('1e-8')<F('.071')
 assert num(Y[1])+F('1e-10')<F('1e-8')
 assert num(Ym[1])+F('1e-10')<F('1e-6')
 assert abs(num(r['defect_log_tangent']))+F('1e-8')<F('.0001')
 # includes actual geometry conversion and q variation within full w cap
 assert F('.18')<num(r['linear_trace_range'][0])-F('1e-6')
 assert num(r['linear_trace_range'][1])+F('1e-6')<F('.71')
s=F('.79'); assert 1-2*F('.104')>s
Zf=F('.354'); Ztf=F('.384'); B=F('.000137'); Bm=F('.000032')
X=2*B/s; Xm=(2*Bm+2*Ztf*X)/s
g=F('1e-8')+2*F('.095')*X
gm=F('1e-6')+2*(F('.071')*X+F('.095')*Xm)
# Re-trace first-order actual local fields, plus native all-ports Frobenius
# resolvent remainder, not a common unverified normalization.
ell_rem=F(1,2)*(2*Zf/s)*(2*Ztf)+F('.0001')
ell=(F('.18')/2-ell_rem,F('.71')/2+ell_rem)
h=F('.0064407164864')
main=h*gm;cov=h*g*(ell[1]-ell[0])/2
total=main+cov
split=read('e07_kl_mass_even_independent.json')
assert split['gate_sha']==sha256(Path('e07_full_kl_same_law_gate.json').read_bytes()).hexdigest()
assert total<F(split['needed_odd_slope_absolute'])
m=F(split['even_radius']); lo,hi=map(F,split['even_ratio_interval'])
# Same R'' bound controls individual Taylor remainder through |m|.
pair=(lo-m*total,hi+m*total)
assert pair[1]<0
print('certified same actual six-fiber slope cap',float(total),'source and covariance',float(main),float(cov))
print('individual inclusive mass interval',float(m),list(map(float,pair)))
z=dict(scope='actual original six frozen fibers, full e,p,r,k,l and actual moving marked w cap, same uncut signed positive law at each mass; no ambient exterior',Rprime_Linf_abs=str(total),slope_parts=list(map(str,(main,cov))),relative_density_tangent_range=list(map(str,ell)),both_signs_each_mass_abs_le=str(m),individual_normalized_ratio_range=list(map(str,pair)),source_sha256={p:sha256(Path(p).read_bytes()).hexdigest()for p in paths})
Path('e07_kl_six_scope_mass_slope_gate.json').write_text(json.dumps(z,indent=2))
