from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json,sys
rr=lambda f:json.loads(Path(f).read_text())
a,b=map(F,sys.argv[1:])
source=f'e07_kl_nonlinear_only_radial_{a.numerator}_{a.denominator}_{b.numerator}_{b.denominator}.json'
center=rr(source)
ref='e07_kl_mass_full_e_r_p_gate.json'; cur='e07_kl_mass_target_curvature_continuous_e.json'
base='e07_kl_outer_radial_mass_target.py'; ss=Path(base).read_text()
ss=ss[:ss.index('start=F(s')]
inputs=[]; deps=[source,ref,cur,base]
for i in range(6):
 env={}
 exec(ss.replace('_p_4.json',f'_p_{i}.json').replace('_1_4.json',f'_1_{i}.json').replace("==4 and old['count']",f"=={i} and old['count']"),env)
 inputs.append(env);deps.extend((env['ref'],env['prt']))
# All absolute quantities must use *joint* six-sheet maxima, not the
# maximum of results of separate same-sheet normalization.
p=lambda key:max(e[key]for e in inputs)
# Exact physical quaternion chord from identity of both old references
# has sqrt(2(1-sqrt(1-.0988278766...))) < .32 (s uses original exact
# positive Haar node; even the looser s<.099 is sufficient).
r=F('.32');s=F('.099')
assert s<r*r-r**4/4
E=2*(r+b)
assert b>F('.002')
rho=E*p('C')
T=E/(1-rho)
CF=p('CF')+3*p('wC'); CmF=p('CmF')+3*p('wCm') # additional rank16 true w Frobenius cushion
LC=2*E*CF+E*E*CF**2/(4*(1-rho))
DC=2*E*CmF+E*E*CF*CmF/(2*(1-rho))
DG=2*p('L')*T*p('R')
DGm=2*(p('Lm')*T*p('R')+p('L')*T*p('Rm')+p('L')*T*T*p('Cm')*p('R'))
A0=max(F(str(e['old']['max_g_gm_l'][0]))for e in inputs)+F('1e-10')+p('wg')
G0=max(F(str(e['old']['max_g_gm_l'][1]))for e in inputs)+F('1e-9')+p('wgm')
B0=max(F(str(e['old']['max_g_gm_l'][2]))for e in inputs)+F('1e-5')+p('well')
h=p('h');m=p('m');TV=LC/2
base0=max(abs(F(v))for v in rr(ref)['Rprime'])
L1=base0+h*(DGm+2*G0*TV+DG*(B0+DC)+A0*DC+6*A0*B0*TV)+2*p('wgauge')
eps=L1*m+p('M2')*m*m/2
# Frozen large annulus then arbitrary original busy rb and quiet q0,
# not same prescribed b-shift. This is a disjoint radial extension
# of actual constraints at original roots, not the prior k full Haar.
finish='e07_kl_mass_outer_quiet_even_collar.py'; hold=Path(finish).read_text()
E0={};exec(hold[:hold.index('# With every sign-conditioned')],E0)
u=F(center['same_positive_uncut_ratio_upper'])
u1=u+eps+E0['budget_busy']+E0['NNs']
out=u1*(1-E0['DDs']) if u1<0 else u1/(1-E0['DDs'])
Dlo=F(center['root_D_lower'])*F(center['geometric_k_l_w_lower'])*(1-5*m)*(1-E0['Lb'])*(1-E0['DDs'])
assert Dlo>0
raw_hi=out*Dlo if out<0 else None
if raw_hi is not None:print('physical per-unit exterior-Haar signed raw upper',float(raw_hi))
print('true delta op, log Pf drift/mass-derivative drift',*[float(v)for v in (E,LC,DC)])
print('true all-six shifted radial derivative and full-window change',float(L1),float(eps))
print('true all-target outside radial sector with original quiet/busy collar ratio upper',float(out))
outf=f'e07_kl_nonlinear_only_radial_mass_{a.numerator}_{a.denominator}_{b.numerator}_{b.denominator}.json'
deps.extend((finish,p('pref'),'e07_kl_mass_full_e_r_ports.py','e07_native_w_tilt_affine_exact.json'))
Path(outf).write_text(json.dumps(dict(k_chords=list(map(str,(a,b))),l_chord='.002',strict_negative=out<0,signed_raw_upper_per_exterior_Haar=str(raw_hi),Rprime_abs=str(L1),mass_pad=str(eps),
  busy_pad=str(E0['budget_busy']),quiet_pad=str(E0['NNs']),target_same_D_ratio_upper=str(out),deps={f:sha256(Path(f).read_bytes()).hexdigest() for f in deps}),indent=2))
