from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:sha256(Path(p).read_bytes()).hexdigest()
h=F('.0064407164864');m=F(1,41472);rad=F('1e-7')
ref='e07_kl_mass_full_e_r_p_4.json';prt='e07_kl_mass_quiet_transport_1_4.json'
cur='e07_kl_mass_target_curvature_continuous_e.json'
shell='e07_quiet_kl_t4_positive_shell.json'
transport='e07_kl_actual_outer_complement.py'
pref='e07_kl_mass_quiet_directed_slope_gate.py'
s=read(shell); old=read(ref); c=read(prt)
assert old['case']==c['case']==4 and old['count']==c['count']==356400 and c['stride']==1
assert F(s['k_inner'])==F('.005') and F(s['k_outer'])==F('.020') and F(s['l_outer'])==F('.002')
# Import source/w finite-column outward constants and read native t4 only;
# importantly do not read the extrema over the old 13x13 quiet nodes.
src=Path(pref).read_text()
src=src[src.index('A=1/'):src.index('# Density traces')]
inputs=[c];q=lambda x:F(str(x))
exec(src)
# Use Delta E op<=2, rank<=16 globally at all shell k,l. No
# reading old per-node ranges for trace. |E|_F<=8; use C_F,Cm_F.
rho=2*C; T=2/(1-rho)
assert rho<F('.05')
dell=4*CmF+2*CF*CmF/(1-rho)
dg=2*L*T*R
dgm=2*(Lm*T*R+L*T*Rm+L*T*T*Cm*R)
a,g,b=[q(x) for x in old['max_g_gm_l']]
a+=F('1e-10');g+=F('1e-9');b+=F('1e-5')
# Add true off-center w change to old reference, not just the
# k,l columns, via same restricted source Y,B and mass jet.
wg=2*Y*Tq*B
wgm=2*(Ym*Tq*B+Y*Tqm*B+Y*Tq*Bm)
well=4*Gammam*dq/(1-Gamma*dq)
a+=wg+dg;g+=wgm+dgm;b+=well+dell
# Use uniform nodal slope on exact auxiliary linear Wilson law:
# its true k/l nodes are unnecessary: retain actual continuous k,l.
# P,Q,P_m,Q_m degree<=9 in e; and <=5 in p/r, as previously certified.
L1=h*(g+2*a*b)
lam=48*rad
wTV=lam*lam/(4*(1-lam)**2)
Gco=2*F(2200)*F('.001')*F('21.6')
Gmco=Gco*F('21.6')
wgauge=h*(2*Gmco+6*Gco*F(5))*wTV
L1+=wgauge
M2=F(read(cur)['Rsecond_abs'])
# The continuum e/w curvature proof operates at exact p/r nodes
# and uses support-independent E norms, thus also at any k/l,
# without original full-Haar k,l nodes (= use shell/cap law).
eps=L1*m+M2*m*m/2
start=F(s['ratio_lower'])
moving=start-eps
assert moving>0
# Reuse independently derived uniform all-target outer transport
# coefficients with the new positive center ratio and raw annulus.
tr=Path(transport).read_text()
env={};exec(tr[:tr.index("ratio=F(shell['ratio_lower'])")],env)
L,dR,Ns,Ds,old,same,Q1,n=(env[k] for k in ('L','dR','Ns','Ds','old','same','Q1','n'))
new_ratio=(moving-dR-Ns)*(1-Ds)
assert new_ratio>F('2.6e-12')
# Both domains use the same positive defect-stripped homogeneous Pf(m).
# Genuine continuum |d log P/dm|<5 with Wilson/H m-independent; apply
# to denominators only. exp(-5m)>=1-5m; exp(+5m)<=1/(1-5m).
ret=(1-5*m)*(1-L)*(1-(eps+dR+Ns)/start)
Npos=ret*F(read('e07_quiet_kl_t4_positive_shell.json')['positive_shell_mass'][0])
assert Npos>F('3e-61')
# Parse only independent prior cross-chart upper certificate:
# oldratio is its true target bound; old D bound adjusted in mass.
oldratio=max(abs(F(v)) for v in old['native_same_D_target_ratio'])
Dhi=F(same['raw_denominator'][1])/(1-5*m)
Damp=1/(1-F('5e-14'))/(1-F(old['integrated_quiet_normalizer_and_N_drift'][0]))
Nneg=oldratio*Dhi*Damp
assert Nneg<F('1e-51') and Npos/Nneg>F('1e-10')
assert 1000*(1-Q1*Q1/4)>100
for x,v in [('reference_continuous_shell_Rprime0_abs',L1),('reference_shell_target_loss',eps),('same_law_outside_target_ratio_lower',new_ratio),('raw_positive_N_lower',Npos),('raw_old_abs_N_upper',Nneg)]:
 print(x,float(v))
power=2*n-10; print('Raw outside-positive / old-negative >10^'+str(power))
ds=[ref,prt,cur,shell,transport,pref,'e07_kl_mass_outer_quiet_even_collar.json','e07_full_kl_same_law_gate.json','e07_native_w_tilt_affine_exact.json']
Path('e07_kl_outer_radial_mass_target.json').write_text(json.dumps(dict(scope='actual t4 outside original six negative collars, full e,p,r and k=.005..020 shell, l=.002 cap, physical true marked w cap, all |m|<=1/41472; no entire complement sign',
 target=str(m), L1=str(L1), eps=str(eps), strict_lower_pos_ratio=str(new_ratio),
 raw_pos_lo=str(Npos),raw_neg_hi=str(Nneg),relative_decimal_gain=power,
 input_sha256={f:sha(f)for f in ds}),indent=2))
