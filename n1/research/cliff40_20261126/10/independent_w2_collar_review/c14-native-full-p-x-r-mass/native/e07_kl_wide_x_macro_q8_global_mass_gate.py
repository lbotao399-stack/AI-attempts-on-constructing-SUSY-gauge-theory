from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
P=Path('e07_kl_wide_x_macro_q8_reverse_global_join.json')
S=Path('e07_kl_wide_x_macro_q8_global_mass_constants.json')
R=Path('e07_kl_wide_x_complete_r_radial_rule.json')
def data(p):return json.loads(Path(p).read_text())
def d(v):s,m,e,_=v;return (-1)**s*F(m)*F(2)**e
def iv(v):return tuple(map(d,v))
def up(v):return d(v[1])
def flat(v):return d(v[1][0]) if len(v[1])==2 else d(v[1])
w=data(S)
# Verified actual free AP squared port and exact source geometry.
for k,u in dict(strong_free_G_P_sq='.118',p_free_G_P_sq='.1148',root_free_G_P_sq='.087',p_to_strong='.038',root_to_strong='.073',p_local='.296',C_x_sq='5.000001',C_r_sq='7.000001',B_p_unit_sq='1.000000000001').items():
 assert up(w[k])<F(u), (k,w[k])
# Hold finite and real |m|<=1e-8; sign uses a smaller certified radius.
U=F('1e-8');D=1-2*U;Jf=2/D
Ls,Lp,Lo=(F(z)/D for z in ('.344','.339','.295'))
cs=F('.31')+U*F('.118')/D
cp=F('.038')+U*F('.344')*Lp
co=F('.073')+U*F('.344')*Lo
dr=F('.004002') # true p/r/w disjoint endpoints, incl p chord-t interpolation
def limits(E):
 bs=E/(1-cs*E);assert 0<cs*E<1
 js=Jf+Ls**2*bs
 bw=dr/(1-js*dr);assert 0<js*dr<1
 JJ=js/(1-js*dr)
 # Trace rank half (Pf) and local free Gram, sequential strong/weak.
 lm=8*Ls**2*bs+12*js**2*bw
 return bs,js,bw,JJ,lm
# Full physical x/Q fields. This preserves the positive Pf branch and
# original full physical D for arbitrary real cloned p angle law axes.
_,_,_,Jfull,Lfull=limits(F(2));assert Jfull<F('2.67') and Lfull<F('5.5')
# Actual positive cubic radial roots used for both x and full quiet Q,
# for every m by exact quaternion degree <=5 of the marked cofactor.
x=data('e07_kl_wide_x_true_gauss3.json')
assert all(iv(z)[0]>F('.854') for z in x['nodes'])
assert 1-F('.854')**2<F('.53')**2
E=F('1.06');bs,js,bw,J,lm=limits(E)
assert J<F('2.22')
gsP=Lp+Ls*bs*cp;gsB=Lo+Ls*bs*co
jp=gsP/(1-js*dr);jo=gsB/(1-js*dr)
jp0=F('.296')+U*F('.1148')/D+bs*cp**2+bw*gsP**2
Pmax=(1+cs*E)**8*(1+js*dr)**12
# Physical p halfturn averaging on the true x,r,Q law. w fixed under
# color3 pi rotation. B(-pvec)=-B(pvec), C unchanged. At p interpolation
# E_t rank<=8 and norm<=2*s (s=|pvec|), so use mixed signed derivative.
lt=8*jp0; ltm=8*jp**2
C=F('1.192')
assert F('2.237')**2>F('5.000001') and F('2.646')**2>F('7.000001')
assert C>F('2.237')*F('.53')+F('2.646')*F('.002')
C*=F('1.000000000001') # B coefficient norm, conservative directed
g=C*jo;gm=J*g;gt=2*C*jp*jo;gtm=2*J*gt
# Coeff for |d_m d_t Pg| / s^2, no prior mass-even assumption.
mix=Pmax*((ltm+lt*lm)*g+lt*gm+lm*gt+gtm)
# Exact true p radial norm expectation: E[sin²θ cosθ]/cos_min.
ps=up(data(R)['p_a'])/(1-F('2e-6'))
Q=up(data('e07_kl_wide_x_macro_quiet_receiver.json')['wilson_cap_over_full'])
transport=mix*ps*(1+Q) # both full and quiet removed cap in common units
x0=data(P);n0=iv(x0['N']); d0=(d(x0['D'][0][0]),d(x0['D'][1][1]))
m=F('2e-13')
n=(n0[0]-m*transport,n0[1]+m*transport)
assert n[0]>0
normD=(d0[0]*(1-Lfull*m),d0[1]/(1-Lfull*m))
assert normD[0]>0
ratio=(9837*n[0]/normD[1],12001*n[1]/normD[0])
print('full/positive-node G and logmass',*[float(t)for t in (Jfull,Lfull,J,lm,jp,jo,jp0,Pmax)])
print('physical p-even mixed coeff and true normalized dNm limit',float(mix),float(transport))
print('same full m=±',float(m),'raw',list(map(float,n)),'D',list(map(float,normD)),'fixed w repaired',list(map(float,ratio)))
D=dict(scope='physical complete x and r angular/radial at same actual p axial radial, same literal quiet Q outside .001, w fixed, all real m in specified interval, no ambient',m_radius=str(m),generous_analytic_guard=str(U),derivative_raw_absolute=str(transport),norm_full=float(Jfull),log_pf_full_mass=float(Lfull),raw=list(map(str,n)),D=list(map(str,normD)),repaired=list(map(str,ratio)),sha={p.name:sha256(p.read_bytes()).hexdigest()for p in (P,S,R)})
Path('e07_kl_wide_x_macro_q8_global_mass_gate.json').write_text(json.dumps(D,indent=2)+'\n')
