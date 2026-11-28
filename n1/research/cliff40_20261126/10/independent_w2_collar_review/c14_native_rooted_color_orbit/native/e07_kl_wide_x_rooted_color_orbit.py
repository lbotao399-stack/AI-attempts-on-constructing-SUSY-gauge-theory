from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
# Reuse genuine read-set derivative computation, before choosing last radii.
P=Path('e07_kl_wide_x_last63_native.py')
S={};exec(P.read_text().split('# New chord radii')[0],S)
p=S['p'];Hp=S['terms'](p)[-1]
assert Hp==F('801429.1776')
a=F('4e-13');J=F(3)
vals=[v for k in S['X'] if k not in ('quiet','bulk_clover') for v in S['X'][k]]
Htot=sum(S['terms'](e)[-1]for e in vals)
lw=sum(8*sum(len(S['tags'](v)&s)for s in S['W'])for v in vals)
t=2*lw*a
# All ordinary physical caps retained, except p moved only radially at
# this stage, with the positive Haar first moment exactly balanced.
rpad=(Htot-Hp)*F(3,10)*a*a/(1-a*a/4)/(1-t)
ppad=Hp*a*a/2/(1-t)
last=rpad+ppad
assert last<F('6.86282e-19')
A=Path('e07_kl_wide_x_mass_full_target_gate.json')
B=Path('e07_kl_wide_x_two_sector_quiet_gate.json')
M=json.loads(A.read_text()); Q=json.loads(B.read_text())
assert Q['outer']==2.4e-9 and Q['inner']==1e-9
base=F(M['full_analytic_upper'])-F(M['all_axis_pads'])
new=base+sum(map(F,('2.298125e-18','1.730858e-18','2.590679e-18')))+last
assert new<F('-3.74e-19')
r=F(4900,9)*new
assert r<F('-2.03e-16')
# For Haar sin² theta dtheta, a unique right endpoint beta in [.99a,a]
# balances ∫_{-a}^{beta} u sin²(theta0+u)du=0. Existence is exact by
# monotonicity; .99 proof via dyadic Lipschitz sin and the exact Cayley center.
theta0_s=F(2)*F('.0009')/(1+F('.0009')**2)
lower=theta0_s-a;upper=theta0_s+a
assert (F('.99')*upper)**2<lower**2 and lower>F('.00179')
# True radial band lower Haar compared to old chord-a p ball
# in normalized SU2 measure; common (2/pi) cancels.
geo=3*F('1.99')*a*lower**2/a**3
ell=4*J*2*a/(1-J*2*a)+48*a
# Restrict all axes outside the unit-S² chord 1e-9 cap around e1:
# old chord-a cap in p must be within that angular cap.
cut=F('1e-9')
assert 2*a/lower<cut
sphere=1-cut**2/4
assert sphere*geo*(1-2*ell)>10**20
out=dict(scope='rooted global SU2 color orbit over new p axes disjoint from old, actual |m|<=1/41472 and 835 radial shell cells',new_p_radius=float(a),old_p_orient_exclusion_chord=float(cut),angular_fraction_lower=str(sphere),new_last_axes_pad=float(last),raw_upper=float(new),repaired_ratio_upper=float(r),denominator_gain_at_least=10**20,geometry_ratio=float(geo),same_law_p_log_transport=float(ell),inputs={x.name:sha256(x.read_bytes()).hexdigest()for x in (P,A,B)})
Path('e07_kl_wide_x_rooted_color_orbit.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
