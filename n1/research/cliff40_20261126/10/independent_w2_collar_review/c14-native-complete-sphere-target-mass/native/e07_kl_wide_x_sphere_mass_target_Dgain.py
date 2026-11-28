from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
T=F(1,41472)
path=Path('e07_kl_wide_x_sphere_mass_target_real_guard.json')
assert F(json.loads(path.read_text())['physical_guard_mass'])==T
Jx=2+F('.115')*2/(1-2*F('.297'))
A=F('.004002')+F('4e-8')+T
assert F('.297')+F('.124')**2*2/(1-2*F('.297'))+Jx*Jx*A/(1-Jx*A)<F('.41')
# Physical chord to old ±r_0 at most .002+.001800001 up to
# conservative rounding; delta Dirac operator <=2 true SU2 chord.
d=F('.007603')
pf=4*F('.41')*d/(1-F('.41')*d)
# r seed faces are disjoint from p,q,x. Their other three original
# links differ from I by at most 2.4e-9 each in the named opened caps.
wire=48*(F('2e-6')+d/2*F('7.2e-9'))
ell=pf+wire
assert ell<F('.013')
# Two old true physical r cap branches vs original whole .002 r cap.
# Gauge-lifted control p/w/nonp other settings are conditioned equally.
s=F('.002');e=F('4e-13')
geom=(s/e)**3*(1-s*s/4)/2
ratio=geom*(1-2*ell)
assert ratio>F('6e28')
print('conditional native true full-r D / two old narrow-r caps ≥',float(ratio),'log weight drift bound',float(ell))
out=dict(scope='original same-law D mass comparison across real full target, complete physical r vs pair old narrow r caps, identical other controls, not ambient',old_r_chord=str(e),new_r_chord=str(s),native_log_density_guard=str(ell),same_D_gain_lower=str(ratio),real_guard_sha=sha256(path.read_bytes()).hexdigest())
Path('e07_kl_wide_x_sphere_mass_target_Dgain.json').write_text(json.dumps(out,indent=2)+'\n')
