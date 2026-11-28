from fractions import Fraction as F
from pathlib import Path
import json, math
u = F(1,2**53)
ga=lambda n:n*u/(1-n*u)
# uniform strict port proof: original ||EΓ||<.207
j=F('.207'); w=j+j*j/(1-j)+F('1e-11')
assert w<F('.263') and w/(1-w)<F('.36')
L2=12+66*F('.36')**2; U2=12*(1+w)**2+66*w*w
assert L2*U2<36**2
implicit=ga(416)*36+F('1e-200')
assert implicit<F('1.7e-12')
# determinant log bound from line integral of inverse only (not a float log)
s=F('.77'); ldet=3*6*implicit/F('.7')
pfprod=ga(4*144+8)
assert ldet+pfprod<F('5e-11')
geo=[json.loads(Path(f'e07_kl_geometry_conversion_audit_{i}.json').read_text())for i in range(6)]
base=[json.loads(Path(f'e07_native_kl_residual_budget_tight_{i}.json').read_text())for i in range(6)]
dH=max(F(r['true_column_Frobenius_error']) for r in base)
d_geo=max(F(r[t])for r in geo for t in ('e_coord_linf','pr_coord_linf','kl_coord_linf'))
d_tilt=max(F(r['wilson_coeff_linf_str'])for r in geo)
d_weight=max(F(r['e_weight_l1'])+2*F(r['pr_weight_l1'])for r in geo)
assert d_geo<F('1e-14') and d_tilt<F('2e-13') and d_weight<F('5e-14')
print('all six immutable geometry',float(d_geo),float(d_tilt),float(d_weight),float(dH))
# Tight base uncertainty improves worst mark budget. These higher-level allowances
# still require original basis/source/QR runtime joins before issuing the gate receipt.
eG=dH+F('1e-12'); dE=20*d_geo+F('2e-13')
Y=F(13); S=F('.001'); B=F('.0003'); La=F('.15'); t=2/s
eY=2*Y*dH+F('2e-11')
eB=eG*S+F('2e-14')
dX=t*(eB+eG*t*B)+F('3e-12')
dg=2*(eY*S+eY*t*B+(La+eY)*dX)+F('2e-13')
dlogPf=72*(2*eG+dE)/s+F('5e-9')
dP=F('2')*dlogPf/(1-dlogPf)
# Wilson raw operator cap .001 is intentionally looser than summed observed Q.
dq=F('2')*dg+F('.001')*dP+F('2e-12')
assert dq<F('2e-11') and dP<F('8e-8')
print('strict norm budget if source/runtime subguards accepted; not yet packaged receipt:',float(dq),float(dP))
