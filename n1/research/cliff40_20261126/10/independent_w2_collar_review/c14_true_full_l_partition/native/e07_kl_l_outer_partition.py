from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
P=lambda f:json.loads(Path(f).read_text())
source='e07_kl_outer_radial_mass_target.py'; ss=Path(source).read_text().split('start=F(s')[0]
envs=[];parents=[source]
for i in range(6):
 ns={}
 exec(ss.replace('_p_4.json',f'_p_{i}.json').replace('_1_4.json',f'_1_{i}.json').replace("==4 and old['count']",f"=={i} and old['count']"),ns)
 envs.append(ns);parents.extend([ns['ref'],ns['prt']])
maxv=lambda key:max(e[key] for e in envs)
h,m=maxv('h'),maxv('m')
# K is unrestricted, so use original rank16 control with E<=2.
# At fixed arbitrary K,L,W, four signed mass polynomials are exact on the
# original positive e,p,r rule; need only joint nodal caps from each source row.
L1=h*(maxv('g')+2*maxv('a')*maxv('b'))+maxv('wgauge')
eps=L1*m+maxv('M2')*m*m/2
cap='e07_full_k_c2_conditioned_complement_gate.json'
whole='e07_full_kl_same_law_gate.json'
out='e07_kl_mass_outer_quiet_even_collar.json'
d=P(cap); z=P(whole); r=P(out)
assert d['full_physical_k'] and F(d['physical_l_cap'])==F('.002') and F(d['physical_w_cap'])==F('1e-7')
Clo,Chi=map(F,d['same_native_repaired_full_k_raw']);assert Clo<Chi<0
# Upper is for full K at cap L, not old K-compl denominator lower.
Dcap0hi=F(d['actual_uncut_positive_D_on_complement'][1])
Dwhole0lo,Dwhole0hi=map(F,z['raw_denominator'])
# Both source proofs compute exact original common_prefactors from same
# e/r/p common-Pf receipt and the same full-k/W/H geometric products.
for i in range(6):
 f=f'e07_full_e_r_p_{i}.json';g=f'e07_quiet_kl_joint_moment_{i}.json'
 assert P(g)['count']==356400
 assert abs(F(P(f)['raw_common'])/F(P(g)['common_no_kl'])-1)<F('1e-35')
 parents.extend((f,g))
assert Dcap0hi<Dwhole0lo*F('1e-6')
# Exact positive raw normalization under mass and ordinary/quiet opening.
# True relative original AP cap and whole P positive on both.
prog='e07_kl_mass_outer_quiet_even_collar.py'
u={};t=Path(prog).read_text();exec(t[:t.index('# With every sign-conditioned')],u)
mr=1-5*m
dr=1-u['Lb']
qr=1-u['DDs']
assert 0<mr*dr*qr<1
scl=mr*dr*qr
Dcaphi=Dcap0hi/scl
Dwholelo,Dwholehi=Dwhole0lo*scl,Dwhole0hi/scl
# Caps' signed N at m0 interval represented by ratios via independent
# D upper because both endpoints are NEGATIVE (only need upper).
cap_upper=(Chi/Dcap0hi+eps+u['budget_busy']+u['NNs'])*qr
assert cap_upper<-F('1.33e-14')
# Uniform raw subtraction cost: at m0 N0, bound change in R by the
# exact same-law derivative and outer Wick/Pf transport. Since R0<0,
# E_m[R0]D_m may be bounded using D_m/D_0 without a ratio denominator lower.
Ncap_abs=-Clo/scl +(eps+u['budget_busy']+u['NNs'])*Dcaphi/qr
Rwhole_hi=F(r['native_same_D_target_ratio'][1]);assert Rwhole_hi<0
Nwhole_hi=Rwhole_hi*Dwholelo
Nout_hi=Nwhole_hi+Ncap_abs
assert Nout_hi<0
# S=entire original L minus .002 cap, fixed common exterior Haar geometry.
Doutlo=Dwholelo-Dcaphi; Dout_hi=Dwholehi
assert Doutlo>0
Rout_hi=Nout_hi/Dout_hi
assert Rout_hi<-F('2.63e-15')
print('actual full-K / cap-L full target conditional ratio upper, mass drift',float(cap_upper),float(eps))
print('capped raw abs and whole negative raw upper',float(Ncap_abs),float(Nwhole_hi))
print('removed cap positive D fraction ≤',float(Dcaphi/Dwholelo))
print('actual entire complementary L domain raw N upper',float(Nout_hi),'normalized upper',float(Rout_hi))
parents.extend([cap,whole,out,prog,maxv('cur'),maxv('pref'),'e07_full_k_c2_conditioned_complement_gate.py','e07_full_kl_same_law_gate.py'])
vals=dict(mass=m,Rcap_upper=cap_upper,cap_raw_abs=Ncap_abs,whole_raw_upper=Nwhole_hi,
  cap_Dhi=Dcaphi,whole_Dlo=Dwholelo,comp_Dlo=Doutlo,comp_Dhi=Dout_hi,
  comp_raw_upper=Nout_hi,comp_normalized_upper=Rout_hi,comp_D_fraction_lo=1-Dcaphi/Dwholelo)
Path('e07_kl_l_outer_partition.json').write_text(json.dumps(dict(scope='six true original AP exterior collars, full k,e,p,r, physical w cap with H and all physical l partition by .002 chord; outside remaining exterior not implied',
   directed={k:str(v)for k,v in vals.items()}, parents={f:sha256(Path(f).read_bytes()).hexdigest()for f in parents}),indent=2))
