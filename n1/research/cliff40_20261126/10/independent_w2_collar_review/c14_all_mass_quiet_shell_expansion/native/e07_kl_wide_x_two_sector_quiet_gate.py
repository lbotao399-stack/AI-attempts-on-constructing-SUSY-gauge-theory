from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
deps={}
def read(n):
 p=Path(n);deps[n]=sha256(p.read_bytes()).hexdigest();return json.loads(p.read_text())
full=read('e07_kl_wide_x_mass_full_target_gate.json')
quiet=read('e07_kl_wide_x_quiet_annuli.json')
bulk=read('e07_kl_wide_x_bulk_clover_annuli.json')
last=read('e07_kl_wide_x_last63_native.json')
assert quiet['count']==835 and quiet['incidence']==7 and last['radii']['remaining']==4e-13
a=F('1e-9');b=F('2.4e-9');h=F(1,41472);K=F(835);V=16*b+F('2e-12')
# Full true x, larger quiet states and updated small Pf/Pref continuation.
assert 2*F('.003601')+F('1.001e-6')+h+V<F('.0073')
nx=F('.297')+h*F('.115')/(1-2*h)
L0=sum(12*d/(1-3*d)for d in (F('.003601'),F('.003601'),F('1.001e-6')))
L=L0+7776*3*V/(1-3*V)
assert (1+2*nx)**4/(1-L)<8
# Revalidate two larger amplitude caps and unchanged last-axis phase bound.
assert F(str(quiet['pad']))<F('1.730858e-18')
assert F(str(bulk['bulk_averaged_pad']))<F('2.590679e-18')
assert F(str(last['pad']))<F('6.60636e-19')
upper=F(full['full_analytic_upper'])-F(full['all_axis_pads'])
pads=sum(map(F,('2.298125e-18','1.730858e-18','2.590679e-18','6.60636e-19')))
raw=upper+pads
assert raw<F('-3.99e-19')
ratio=F(4900,9)*raw
assert ratio<F('-2.17e-16')
# Property of true positivity, not an independently averaged law:
# conditional on all nonquiet fields incl. actual full x, quiet original
# denominator on any new cap is within exp(±ell) of its own frozen center.
v=14*b
ell_pf=7776*3*v/(1-3*v)
ell_W=8*6*K*b
ell=ell_pf+ell_W
assert ell<F('.001') and 1/(1-2*ell)<2
# Chord radial Haar density is const r² sqrt(1-r²/4). Compare exact ratios.
vol=(a/b)**3/(1-b*b/4)
bound=vol**835/(1-2*ell)
assert bound<F(10)**-951
out=dict(scope='835 true quiet radial blocks; every mixed cell strict sign full target mass',inner=float(a),outer=float(b),ratio_upper=float(ratio),raw_half_sum_upper=float(raw),denominator_inner_share_power10=951,law_log_transport=float(ell),inputs=deps)
Path('e07_kl_wide_x_two_sector_quiet_gate.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
