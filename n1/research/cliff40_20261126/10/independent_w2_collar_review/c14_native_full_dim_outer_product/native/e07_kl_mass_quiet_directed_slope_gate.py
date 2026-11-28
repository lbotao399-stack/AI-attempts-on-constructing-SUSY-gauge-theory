from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json,sys
read=lambda s:json.loads(Path(s).read_text())
q=lambda x:F(str(x))
sha=lambda p:sha256(Path(p).read_bytes()).hexdigest()
basefile='e07_kl_mass_full_e_r_p_gate.json'
base=read(basefile)
assert 'k1/l9 fixed' in base['scope']
mfile='e07_kl_mass_target_curvature_continuous_e.json';curv=read(mfile)
sfile='e07_full_kl_same_law_gate.json';center=read(sfile)
paired='--paired' in sys.argv
ids=[2,3] if paired else list(range(6))
parts=[f'e07_kl_mass_quiet_transport_1_{i}.json'for i in ids]
inputs=[read(f)for f in parts]
for i,d in zip(ids,inputs,strict=True):
 assert d['stride']==1 and d['count']==356400 and d['case']==i and 'k1/l9 reference' in d['scope']
# Native rigorous original physical w motion pads:
# all reference post-dressed connector/source norm budgets under original
# e,p,r,k1,l9 field define the actual q-movement resolvent.
A=1/F('.79');rad=F('1e-7')
Gamma=F('.104')*A; Gammam=F('.384')*A*A
Y=F('.095')*A;Ym=F('.071')*A+2*F('.384')*F('.095')*A*A
B=F('.000137')*A;Bm=F('.000032')*A+2*F('.384')*F('.000137')*A*A
dq=2*rad;Tq=dq/(1-Gamma*dq);Tqm=Tq*Tq*Gammam
wC=Gamma*Gamma*Tq; wCm=2*Gamma*Gammam*Tq+Gamma*Gamma*Tqm
wY=Y*Gamma*Tq
wYm=(Ym*Gamma+Y*Gammam)*Tq+Y*Gamma*Tqm
wB=B*Gamma*Tq; wBm=(Bm*Gamma+B*Gammam)*Tq+B*Gamma*Tqm
p=lambda key:max(q(d['caps'][key])for d in inputs)
# Rounding pads on replayed actual e/r/p matrices are uniform (<1e-8
# connector/source Frobenius, <1e-10 B/Bm) in addition to true q drift.
geo=F('1e-8'); src=F('1e-8');rhs=F('1e-10')
C=p('C_op_gu')+geo+wC; Cm=p('Cm_op_gu')+geo+wCm
CF=p('C_fro')+geo+wC; CmF=p('Cm_fro')+geo+wCm
L=p('Y_fro')+src+wY; Lm=p('Ym_fro')+src+wYm
R=p('B_fro')+rhs+wB; Rm=p('Bm_fro')+rhs+wBm
# Density traces are evaluated at exact original finite k/l positive angular
# nodes; offcenter true w perturbs the same partial native trace of Delta E.
Tr=p('trace_Delta_C')+F('1e-5')
Trm=p('trace_Delta_Cm')+F('1e-5')
assert 32*(wC+geo)<F('1e-5') and 32*(wCm+geo)<F('1e-5')
rho=2*C;assert rho<F('.05')
T=2/(1-rho)
# |log det^1/2 - .5 tr M| ≤ ∥M∥F²/[4(1−ρ)].
lograd=Tr/2+CF*CF/(1-rho)
# ∥Delta E∥op≤2. Rank≤16 and true C′ masses; separate first traces.
dell=Trm/2+2*CF*CmF/(1-rho)
dg=2*L*T*R
dgm=2*(Lm*T*R+L*T*Rm+L*T*T*Cm*R)
assert lograd<F('.5') and dg<F('4e-8') and dgm<F('1.5e-7') and dell<F('.25')
print('PAIRED t2/t3 subset only' if paired else 'actual all-six directed quiet obligations:',*[float(v)for v in (lograd,dg,dgm,dell)])
if paired:raise SystemExit(0)
A0=max(q(read(f'e07_kl_mass_full_e_r_p_{i}.json')['max_g_gm_l'][0])for i in range(6))+F('1e-10')
G0=max(q(read(f'e07_kl_mass_full_e_r_p_{i}.json')['max_g_gm_l'][1])for i in range(6))+F('1e-9')
B0=F('.36')
assert max(q(read(f'e07_kl_mass_full_e_r_p_{i}.json')['max_g_gm_l'][2])for i in range(6))+F('1e-5')<B0
h=F('.0064407164864')
TV=lograd/2 # exact TV <= tanh(lograd/2) <= lograd/2
bond=h*(dgm+2*G0*TV+dg*(B0+dell)+A0*dell+6*A0*B0*TV)
# Degree-correct exact linear gauge transport: use fixed center e tilt
# times (1+lambda(w,e)); fixed-w lambda affine in e and |lambda|<=48r.
# All 4 signed mass moments include one extra e coordinate, within degree9.
# Remaining continuous exponential correction is second order and positive;
# this term uses a deliberately broad all-continuum source bound.
l=48*rad
eW=l*l/(2*(1-l)**2) # exact |exp(lam)/(1+lam)-1| upper
wTV=eW/2            # pointwise ratio [1,1+eW], best bound <eW/4
Cont=F(2200); GG=F('21.6'); S=F('.001')
Gco=2*Cont*S*GG; Gmco=2*Cont*S*GG*GG
Eco=F(5) # from |ell_prime|<=|ell'_def|+.5 ||J^-1 E||F ||Gamma_m||F
assert F('.0001')+F(10)*A*F('.384')<Eco
# Original continuum w, both reference and full, are restored separately.
wgauge=2*h*(2*Gmco+6*Gco*Eco)*wTV
prev=max(abs(F(t))for t in base['Rprime'])
new=prev+bond+wgauge
th=F(curv['remaining_need_Rprime_abs']);assert new<th
m=F(curv['target_radius']);assert m==F(1,41472)
M2=F(curv['Rsecond_abs']);eps=new*m+M2*m*m/2
lo,hi=map(F,center['ratio']);ran=(lo-eps,hi+eps);assert ran[1]<0
print('full mass slope directed: fixed prior + quiet + original gauge =>',*[float(t)for t in (prev,bond,wgauge,new,th)])
print('true complete six-fiber individual +/- original target mass ratio',*[float(t)for t in ran])
out=dict(scope='original six frozen AP fibers complete e,p,r,k,l and true marked w cap; true positive uncut denominator each mass; not ambient exterior',
input_sha256={f:sha(f)for f in parts+[basefile,mfile,sfile,'e07_native_w_tilt_affine_exact.json']},producer_sha256=sha('e07_kl_mass_quiet_transport_ports.py'),quiet_obligations=list(map(str,(lograd,dg,dgm,dell))),slope_parts=list(map(str,(prev,bond,wgauge))),full_native_Rprime_Linf_abs=str(new),target_mass_radius=str(m),individual_same_law_ratio_range=list(map(str,ran)))
Path('e07_kl_mass_quiet_directed_slope_gate.json').write_text(json.dumps(out,indent=2))
