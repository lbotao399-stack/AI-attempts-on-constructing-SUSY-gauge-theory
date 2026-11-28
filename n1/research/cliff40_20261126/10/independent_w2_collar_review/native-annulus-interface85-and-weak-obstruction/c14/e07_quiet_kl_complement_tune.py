from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json
R=json.loads(Path('e07_full_e_r_p_all_6_gate.json').read_text())
K=json.loads(Path('e07_quiet_kl_joint_collar.json').read_text())
S=json.loads(Path('e07_quiet_kl_t4_positive_shell.json').read_text())
rw=list(map(F,R['physical_sums']['w_Haar_cap_meas']))
mk=list(map(F,K['actual_tilted_cap_mass'])); sn=list(map(F,S['positive_shell_mass']))
kn=list(map(F,K['joint_physical_haar_integral']))
h48=F(json.loads(Path('e07_full_e_plus_r_1.json').read_text())['h48'])
K0=1-2*F('.071'); Hg=F('.0064407164864');r0=F('1e-7');pww=4*F('.071')/K0*2*r0/(1-F('.071')/K0*2*r0)
wf=1/(1-48*r0-pww)
# Common real uncut mass bounds for actual original full k and l Haar:
# any k,l pair update op<=2 because these are disjoint original endpoint pairs.
cs=F('.027'); cap_full=(1+2*cs)**8; floor_full=(1-2*cs)**8
mass_base_lo=F(0);mass_base_hi=F(0)
smax=[]
for i in range(6):
 C=json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())
 d=json.loads(Path(f'e07_quiet_kl_native_ports_{i}.json').read_text())
 z={k:F(str(v))for k,v in d['projection_caps'].items()}
 X={a+b:z[a+b]+z[a+'A']*2/K0*z['A'+b]for a,b in product('kl',repeat=2)}
 assert max(X[x+'k']+X[x+'l']for x in 'kl')<cs and max(X['k'+x]+X['l'+x]for x in 'kl')<cs
 dl,du=map(F,R['sheets'][i]['correlated_r_e_true_uncut_D']); scale=F(C['raw_common'])
 mass_base_lo+=scale*(1-F('2e-7'))*dl
 mass_base_hi+=scale/(1-F('2e-7'))*du
 smax.append((scale/(1-F('2e-7'))*(F(C['P'])+F('5e-8'))*wf,F(str(C['Ymax']))+F('1e-10')))
moutlo=mass_base_lo*rw[0]*(F('.002380396344231898')**2-mk[1])*floor_full
minhi=mass_base_hi*rw[1]*mk[1]*(1+cs*F('.006'))**8
m_ratio=moutlo/minhi
assert m_ratio>10**11
# Same conditioned complement (only release k,l; other outer held):
# necessary sufficient positive-average precision to offset signed cap deficit.
for a in [abs(kn[1]),abs(kn[0])]:
 print('complement normalized positive average threshold upper from true uncut mass lower',float(a/moutlo))
print('true same-law complement mass lower',float(moutlo),'old two-cap mass upper',float(minhi),'outside/inside ratio lower',float(m_ratio))
# Joint restricted m-neighborhood. Preserve physical common phi(0), not
# independent ratios at each m and/or k,l. H remains beta8 same actual H.
gA=F('2.73')+F('2.73')**2*2/K0
gAB=gA+gA*gA*F('.04')/(1-F('.04')*cs)
assert gAB<40
md=F('1e-13'); Ga=F(40); pfm=7776*Ga*md/(1-Ga*md); gcap=F('.0001')
def dQ(src):
 dg=src*Ga*Ga*F('.001')*md/(1-Ga*md)
 return (dg+gcap*pfm)/(1-pfm)
for i in range(6):
 C=json.loads(Path(f'e07_full_e_r_p_{i}.json').read_text())
 LL=F(str(C['maxL']))+F('2e-9'); gb=F(str(C['max_gbase']))+F('2e-12')
 p=json.loads(Path(f'e07_quiet_kl_native_ports_{i}.json').read_text())
 z={k:F(str(v))for k,v in p['projection_caps'].items()}; b={k:F(str(v))for k,v in p['right_B'].items()}
 A=max(max(F(str(x))for x in p['left_nodal'][v])+F('2e-9')+LL*2/K0*z['A'+v]for v in 'kl')
 B=max(b[v]+z[v+'A']*2/K0*b['A']for v in 'kl')
 dd=2*A*B*F('.04')/(1-cs*F('.04'))
 assert dd<F('4e-8') and gb+LL*2/K0*F('.00014')+dd<gcap
pf_kl=(1+cs*F('.006'))**8; pf_shell=(1+cs*F('.04'))**8
drift_cap=sum(a*dQ(y)for a,y in smax)*pf_kl*Hg*rw[1]*mk[1]
# positive shell actual original Haar-with-Wilson mass upper from difference
# interval in previous exact shell gate logs, pinned above actual value.
thetaShell=F(S['wilson_geometric_shell_cap_mass'][1])
drift_shell=smax[4][0]*dQ(smax[4][1])*pf_shell*Hg*rw[1]*thetaShell
neg_new=kn[1]+drift_cap; pos_new=sn[0]-drift_shell
assert neg_new<0<pos_new and pos_new>abs(kn[0])+drift_cap
print('actual simultaneous safe signed mass window',float(md),'negative old cap upper',float(neg_new),'positive shell lower',float(pos_new))
print('target tune scale 1/41472 is factor',float(F(1,41472)/md),'larger than this sufficient mass window; not certified there')
def out(x,n,upper=True):
 q=10**n;y=x*q
 v=-(-y.numerator//y.denominator)if upper else y.numerator//y.denominator
 return str(F(v,q))
Path('e07_quiet_kl_complement_tune.json').write_text(json.dumps(dict(scope='only k/l conditioned exterior complement with e,p,r,w held to certified integrals',relative_real_complement_mass_lower=out(m_ratio,2,False),cap_deficit_min_normalized_tolerance_upper=out(abs(kn[1])/moutlo,47),cap_deficit_max_normalized_tolerance_upper=out(abs(kn[0])/moutlo,47),positive_t4_exterior_shell_at_m0_mass_lower=out(sn[0],82,False),safe_local_m_radius=str(md),negative_cap_uniform_m_upper=out(neg_new,82),positive_shell_uniform_m_lower=out(pos_new,82,False),tune_scale_not_verified='1/41472'),indent=2))
