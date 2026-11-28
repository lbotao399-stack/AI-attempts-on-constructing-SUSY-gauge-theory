from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
P=Path('e07_kl_wide_x_complete_pr_radial_gate.json')
D=json.loads(P.read_text())
def v(q):
 s,m,e,_=q;return (-1)**s*F(m)*F(2)**e
old=Path('e07_kl_wide_x_directed_cofactor.json')
new=Path('e07_kl_wide_x_directed_cofactor_radp_2.json')
ff=lambda p:max(abs(v(t))for t in json.loads(p.read_text())['even'])
x=lambda z:((1-z*z)/(1+z*z))**2
a=lambda z:(2*z/(1+z*z))**2*(1-z*z)/(1+z*z)
p0=F('.0009');p1=F('.00099');pm=F('.001000001')
tmax=max(abs((x(y)-x(p0))/(x(p1)-x(p0)))for y in (F(0),pm))
fr=a(pm)*((1+tmax)*ff(old)/a(p0)+tmax*ff(new)/a(p1))
assert fr<F('1.1e-16')
B=F('4.1e-13'); oldcap=F('4e-13'); radius=F('.002');Cone=F('1e-14')
# Old physical r chord caps imply distance of scalar angle to r0 < B.
assert oldcap/(1-oldcap**2/4)<B
# r derivative of raw F across the tiny excluded band, using literal
# C_r'≤10, S fixed, node guards from complete physical r plus Pfree log.
Pmax=F('1.032');C=F('1.72');Y=F('.000607');J=F('2.22');L=F('.68');gg=F('.000039')
rawr=Pmax*(2*(10*Y+C*J*2*Y)+gg*4*L*2)
assert rawr<F('.024')
absG=fr+rawr*B+F(D['transport_cost'])
assert absG<F('2e-14')
# Upper excluded radial probability, with original exp48(cos−1) and
# Haar sin²θ. Geometric full cap cardinal factor (2/pi) cancels.
theta_s=2*p0/(1+p0*p0)
lo_norm=radius**3/3*(1-radius**2/4)*(1-24*radius*radius)
exmass=2*B*(theta_s+B)**2/lo_norm
assert exmass<F('1.1e-9')
opened=v(D['complete_radial_opened_lower'][0])-absG*exmass
assert opened>F('2.084e-18')
ratio=F(4900,9)*opened
assert ratio>F('1.1346e-15')
# Genuine old/new denominator ratio at same old inner quiet shape and
# all nonr fields, both arms. Color direction measure normalized.
Jx=2+F('.115')*2/(1-2*F('.297'))
other=F('.004002')+F('2e-8')
Lp=F('.297')+F('.124')**2*2/(1-2*F('.297'))+Jx*Jx*other/(1-Jx*other)
assert Lp<F('.41')
dl=F('.003603')
lp=4*F('.41')*dl/(1-F('.41')*dl)
lw=48*(radius**2/2+radius*F('3e-9'))
ell=lp+lw
geo=(radius/oldcap)**3*(1-radius*radius/4)*(Cone*Cone/4)*(1-exmass)
gain=geo*(1-2*ell)
assert gain>3
out=dict(scope='m0 full p and axial r radial complement disjoint from prior small r caps; other real shapes as complete-pr proof',excluded_radial_halfwidth=str(B),excluded_prob_upper=float(exmass),excluded_possible_raw_upper=float(absG*exmass),opened_complement_raw_lower=float(opened),same_law_repaired_ratio_lower=float(ratio),conditional_denominator_gain_lower=float(gain),inputs={p.name:sha256(p.read_bytes()).hexdigest()for p in (P,old,new)})
Path('e07_kl_wide_x_complete_pr_disjoint_tail.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
