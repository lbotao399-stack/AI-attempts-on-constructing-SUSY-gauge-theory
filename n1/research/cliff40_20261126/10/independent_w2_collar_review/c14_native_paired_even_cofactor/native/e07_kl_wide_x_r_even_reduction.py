from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from itertools import product,combinations
from hashlib import sha256
import json
s='e07_kl_two_source_link_holdout.py'; E={}
exec(Path(s).read_text().split("base='e07_kl_b_extended")[0],E)
G=E['G'];q,b,c,x=(E[k]for k in ('q','b','c','xx')); e=((5,0,0,1),0)
p=((0,1,0,0),2); r=((3,1,0,0),2)
pfs=G['pla']; tree=set(G['tree'])
faces=[set(v)for *_,v in pfs if r in v]; assert len(faces)==6
staple=Counter(z for f in faces for z in f-{r}-tree)
N=set(staple); n=len(N); assert n==14 and set(staple.values())=={1}
assert not (N&({p,r,q,b,c,e,x}|E['B0']))
assert not (N&set().union(*(set(v)for *_,v in pfs if x in v)))
transport={(t,*z) for t in (2,3)for z in product(range(6),repeat=3)}
assert not ({(z,0)for z in transport}&N)
frozen='e07_kl_wide_x_actual_signed_chart.json'
z=json.loads(Path(frozen).read_text())
rows=[a for v in z['rows'] if v['labels'][1][0][0]==3 for a in v['vals']]
assert len(rows)==72
assert all(F(str(v[4]))<F('1.69') and F(str(v[9]))<F('.000530') and abs(F(str(v[2])))<F('2e-8') and F('.94')<F(str(v[1]))<F('1.01') for v in rows)
read=lambda f:json.loads(Path(f).read_text())
gate='e07_kl_wide_x_actual_chart_gate.json'
openfile='e07_kl_wide_x_two_open_haar.json'
rho=F(read(openfile)['radius']);rhow=F(read(openfile)['w_radius'])
assert rho==F('1e-9')
m=F(1,41472)
if True:
 Cread=Counter()
 for t in (2,3):
  for z in product(range(6),repeat=3):
   for j,k in combinations(range(4),2):
    d=E['plane'](j,k)
    for tau in (t,t+1):
     for f in range(4):
      w=E['word']((tau,*z),d[f:]+d[:f])
      assert len(set(w))==4
      Cread.update(w)
ns=sum(Cread[v]for v in N);assert ns==576
dC=8*ns*rho
dD=2*n*rho
theta_vec=F('.001801')
# r paired by inversion on the actual matched two centers, all angle
# caps preserved. Its six fixed 3-edge staples have zero Haar-average
# vector whenever adjacent originally-I edges vary independently.
lam=8*theta_vec*n*rho
assert lam<F('2.1e-10')
# Full all-angle x near-flat/dressed envelope copied physically:
# D positivity, |Pf/Pfree|<8 and |C|F<50, B0<.002, G<18.
J=F(18); Cc=F(50); S=F('.002')
PFc=F(8)
# At original 36 true, small physical q/other-coordinate variation
# retains existing authenticated native node guard vs original roots.
Ju=F(13); Cs=F('1.71'); Gs=F('.00056'); Ps=F('1.02')
de=20*rho+2*rhow
assert 12/(1-12*de)<Ju
assert (F('.00054')+12*1000*rho)/(1-12*de)<Gs
assert F('1.7')+F('1e6')*(rho+rhow)<Cs
assert F('1.01')/((1-12*de*7776)*(1-F(136)*m))<Ps
# True signed marks at nodes before H, C gain + Green/source variations.
dg0=2*(F('1e6')*(rho+rhow)*Gs+F('1.7')*Ju*(de*F('.00054')+1000*rho))
g_node=F('2.2e-8')+F('1.1e-7')*m+F('.55')*m*m/2+dg0
assert g_node<F('6e-5')
# Ordered shift of 14 real neighbor links, q fixed. Each single-link
# physical rank8 pays its own Pf bound. Source B0 is unchanged on
# all 14. Other outer source dependence retained.
phase=lambda G:(n*8*G*rho)/(1-2*G*rho)
Lpn,Lpc=phase(Ju),phase(J)
dgn=2*(dC*Gs+Cs*Ju*dD*Gs)
dgc=2*(dC*J*S+Cc*J*J*dD*S)
qn=Ps*(dgn+g_node*Lpn/(1-Lpn))
qc=PFc*(dgc+2*Cc*J*S*Lpc/(1-Lpc))
# Conditional x Wilson: exact reference exp48(x0−1), real 6-staple
# difference e^Lambda with |Lambda|<=144*rho and NO neighbor read.
# Complete degree5 reference integral can use positive 36-node bound;
# restore true actual exp with all-x uniform padding.
xl=144*rho
tilt=xl/(1-xl)
deltaQ=qn+tilt*qc
Qcap=Ps*g_node+tilt*PFc*(2*Cc*J*S)
# A=outside unmarked real Wilson after removing sinh/cosh lambda.
# Its ordinary center displacement may include actual r reaction;
# bound via exact true six-face Wilson logs, then separately lambda,
# both pointwise in all other real coords. Measure H fixed here.
La=48*n*rho+lam
dL=(deltaQ+La*Qcap)/(1-La)
sinh_tail=lam**3/(6*(1-lam))
cosh_tail=lam**2/(2*(1-lam))
# Average geometrically across physical near-r coordinate neighbors:
# E lambda=0 exactly, so use dL, not gross odd amplitude.
# D_plus after that same average is ≥.8 times common A_center and
# positive full-x tilted free normalization, uniformly in outsiders.
Dmin=F('.8');assert F('.94')*(1-12*de*7776)*(1-136*m)*(1-La)*(1-xl)*(1-lam)>Dmin
odd=2*(lam*dL+sinh_tail*Qcap/(1-La))/Dmin
even_weight=2*cosh_tail*Qcap/((1-La)*Dmin)
assert odd<F('6e-18') and even_weight<F('1e-22')
print('actual r crossing neighbors',n,'total source leaves',ns,'lambda',float(lam),'dQ original',float(deltaQ))
print('true paired raw odd Wilson cov per common D_H and even-weight remainder',float(odd),float(even_weight))
files=[s,frozen,gate,openfile,'e07_kl_wide_x_pair_density_gate.json']
val=dict(r_wilson_odd_lambda_cap=lam,cofactor_odd_change_cap=deltaQ,
 odd_raw_H_normalized_abs=odd,even_cosh_H_normalized_tol=even_weight)
Path('e07_kl_wide_x_r_even_reduction.json').write_text(json.dumps(dict(scope='actual inversion pairing, common physically repaired H and raw x-integrated amplitude, full opened W-prime, even cofactor residual unsigned',
 r=r,staple_neighbors=sorted(N),leaf_count=ns,directed={k:str(v)for k,v in val.items()},
 pins={p:sha256(Path(p).read_bytes()).hexdigest()for p in files}),indent=2))
