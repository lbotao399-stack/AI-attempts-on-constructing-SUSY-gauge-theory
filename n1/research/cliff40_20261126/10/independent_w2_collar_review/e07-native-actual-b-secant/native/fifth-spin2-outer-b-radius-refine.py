"""Actual full-q sign radius refinement from exact stereographic angular derivative."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
p=Path('fifth-spin2-outer-b-fullq-continuation.json')
j=json.loads(p.read_text())
assert j['full_q_covered_at_each_b_in_interval']
rad=F(7,5*10**12);u=F(4,25)
L=F(j['angular_derivative_cap_exact'])
# Derive margin from exact old strict upper and subtract its old L*angle charge.
a=j['radii'][0]
center=F(a['G_true_upper_exact'])-L*F(a['angular_radius_upper'])
dt=2*rad/(1+(u-rad)**2)
hi=center+L*dt
assert hi<0
p0=Path('fifth-spin2-outer-qsb-density.py');s=p0.read_text();sc={}
assert sha256(p0.read_bytes()).hexdigest()=='5ded474b9588a880f704b123b9415f89b4a08ff2b4ac3e1e89bc09089a35e39a'
exec(compile(s[:s.index('bands=')],str(p0),'exec'),sc)
b=[(1-v*v)/(1+v*v)for v in (u+rad,u-rad)]
m,mm=sc['prob'](*b,1)
print(json.dumps(dict(status='ACTUAL_FULL_Q_RADIUS_REFINED_LOCAL_NOT_WHOLE_EXTERIOR',
 reference_mass_exact=m,reference_mass_display=mm,new_u_radius_exact=str(rad),
 conditional_true_upper_exact=str(hi),conditional_true_upper_display=float(hi),new_b_exact=list(map(str,b)),new_b_display=list(map(float,b)),
 lower_mass_gain=float(F(m[0])/F(a['true_b_measure'][1])),strict_whole_q_on_band=True)))
