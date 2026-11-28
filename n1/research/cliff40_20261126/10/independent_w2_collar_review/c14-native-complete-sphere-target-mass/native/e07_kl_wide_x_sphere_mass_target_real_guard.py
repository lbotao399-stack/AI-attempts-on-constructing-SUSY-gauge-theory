from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
P=Path('e07_kl_wide_x_r_sphere_open_after_full_gate.json')
Z=json.loads(P.read_text())
J=F('2.22'); Y=F('.000612'); C=F('1.73'); g0=F('.000085'); R=F('.24')
Jz=J/(1-J*R)
Gfree_x=F('.297')+R*F('.115')/(1-2*R)
Prx=(1+F('1.06')*Gfree_x)**4
deltas=(F('.004002'),F('.004002'),F('1.001e-6'))
log=sum(4*Jz*d/(1-Jz*d)for d in deltas)
Pmax=Prx/(1-log)
gmax=g0+2*C*R*Jz*Y
M=Pmax*gmax
# Actual complex continuation of native exact positive x nodes, not
# U(1) mass-even: both G(m) and free G(m) invertible on the complex disk.
print('M guard',float(M)); assert M<F('.012')
b=F(1,41472)
first=M/(R-b); second=2*M/(R-b)**2
# Same original actual opened W′ support for all real ±b.
dr=F('.004002')+F('4e-8')+b
T=2+F('.115')*F('1.06')/(1-F('.297')*F('1.06'))
Lx=F('.297')+F('.470')**2*F('1.06')/(1-F('.297')*F('1.06'))
assert T/(1-T*dr)<J and Lx+T*T*dr/(1-T*dr)<F('.68')
Tx=2+F('.115')*2/(1-2*F('.297'))
assert Tx/(1-Tx*dr)<3
# Phase/Pf on true full-angle x relative to original SAME real mass free.
L0=F('.297')+b*F('.115')/(1-2*b)
lg=sum(12*d/(1-3*d)for d in deltas)+7776*3*F('4e-8')/(1-3*F('4e-8'))
assert (1+2*L0)**4/(1-lg)<8
# Named true real x Gauss nodes: same outer guards used by opened pad.
D=F('.00763')+b; yc=F('1.112');yo=F('.00054')
assert yc*(1+J*D)*yo<Y
assert yc*(F('2.2e-8')+2*F('1.69')*J*D*yo)+2*F('.0382')*Y<g0
Lp=F('.68')
ld=sum(4*Lp*d/(1-Lp*d)for d in (F('.00763'),F('.003603'),F('2.001e-6')))
Q=F('1.06'); GF=2/(1-2*b)
# The physical p/r/q/x perturbations are disjoint, rank total <=32.
# Relative log derivative Tr[K^-1 Δ Gf'] / 2 is finite rank.
ld+=16*(1+Q*J)*Q*GF**2*b
assert F('1.01')/(1-ld)<F('1.052')
# True w Cs derivative and cap Hessian geometries unaffected; use fixed pad.
pad=F(Z['result']['--wide-quiet']['pad'])
fr=Path('e07_kl_wide_x_r_sphere_true_full_gate.json')
D=json.loads(fr.read_text())
def get(v):
 s,m,e,_=v;return (-1)**s*F(m)*F(2)**e
lo=get(D['complete_sphere_raw'][0])
early=F('2e-16')
raw=lo-pad-early*first
assert raw>F('5e-18')
out=dict(scope='physical completely angular r/p/x native m0 exact then real mass analytic disk and preserving actual opened geometry',wide_opened_cap_pad=str(pad),complex_disk=str(R),complex_F_upper=str(M),physical_guard_mass=str(b),first_bound=str(first),second_bound=str(second),third_bound=str(6*M/(R-b)**3),fourth_bound=str(24*M/(R-b)**4),early_nonzero_mass=str(early),early_wide_open_raw_lower=str(raw),early_wide_repaired_ratio_lower=str(raw*F(4900,9)),inputs={p.name:sha256(p.read_bytes()).hexdigest()for p in (P,fr)})
Path('e07_kl_wide_x_sphere_mass_target_real_guard.json').write_text(json.dumps(out,indent=2)+'\n')
print('Cauchy disk',float(R),'M',float(M),'derivative guards',float(first),float(second))
print('actual opened nonzero ±',float(early),'raw lower',float(raw),'ratio lower',float(raw*4900/9))
