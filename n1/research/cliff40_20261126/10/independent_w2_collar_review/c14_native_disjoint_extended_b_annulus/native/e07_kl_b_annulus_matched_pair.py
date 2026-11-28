from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import product
import json
hsrc='e07_kl_b_source_annulus.py'
S={};s=Path(hsrc).read_text()
exec(s[:s.index('# Odd antipodal')],S)
# Integral mean-square actual Haar angle, not upper endpoint radius.
x,y=S['lo'],S['hi']
half=1-y*y/4
avg=F(3,5)*(y**5-x**5)/(y**3-x**3)/half**3
rel=avg/S['theta']**2
assert 0<rel<1
bN,bD=(S[v]*rel for v in ('eN','eD'))
# Independently materialize both genuine shell rows in the same exact
# homogeneous-Pf mass-zero prefactor, including individual original D.
fixed='e07_true_shell_signed_cancellation.py'; ss=Path(fixed).read_text()
ss=ss[:ss.index('tr=hull(x*y for x,y in product((sum')]
ss=ss.replace('pair=[]; pd=[]','pair=[]; pd=[]; ld=[]; common=[]')
ss=ss.replace("corr=hull(x*y for x,y in product(raw,h))","""corr=hull(x*y for x,y in product(raw,h))
 common.append(corr)
 low=(P0-PD)/Ww*C0*(1-F('2e-7'))*((1-8*Ccap['l']['ct']*tL)*(1-8*Ccap['k']['ct']*tK))
 assert 0<low<den
 ld.append(low)""")
A={};exec(ss,A)
k,l,w=map(A.get,('m','m','wlo'))
geomlo=A['m']['k'][0]*A['m']['l'][0]*A['wlo']
geomhi=A['m']['k'][1]*A['m']['l'][1]*A['whi']
assert 0<geomlo<=geomhi
# New mass-bound intervals for each original t2, t4 and joint ratio,
# based on actual authenticated signed native source ports.
path='e07_kl_outer_radial_mass_target.py'; tt=Path(path).read_text()
base=tt[:tt.index('start=F(s')]
u=[]
for i in (2,4):
 e={}
 exec(base.replace('_p_4.json',f'_p_{i}.json').replace('_1_4.json',f'_1_{i}.json').replace("==4 and old['count']",f"=={i} and old['count']"),e)
 u.append(e)
h,m,m2=u[0]['h'],u[0]['m'],u[0]['M2']
eps=[e['eps'] for e in u]
E=lambda k:max(e[k]for e in u)
pair_eps=(h*(E('g')+2*E('a')*E('b'))+E('wgauge'))*m+m2*m*m/2
J=S['t']
dr=(1-5*m)*(1-S['L0'])*(1-J['Ds'])
assert 0<dr<1
# Identical untouched exterior caps/measure and same b annulus on both rows.
# ds pairs are complete shell physical masses (incl K,L,W), before b Haar.
ns=[(N[0]*geomhi,N[1]*geomlo) if N[1]<0 else (N[0]*geomlo,N[1]*geomhi) for N in A['common']]
assert ns[0][1]<0<ns[1][0]
ds=[(D0*geomlo,D1*geomhi)for D0,D1 in zip(A['ld'],A['pd'])]
same_geo={k:S[k] for k in ('b','q','lo','hi','uses')}
# Raw upper transported directly, not via separate normalized ratio sum.
def shift_upper(n,den,delta):return (n*dr if n<0 else n/dr)+delta*den/dr
Pads=[f+S['busy']+J['Ns']+bN for f in eps]
Nup=[shift_upper(n1,d1,e)for (n0,n1),(d0,d1),e in zip(ns,ds,Pads)]
Ndown2=ns[0][0]/dr-Pads[0]*ds[0][1]/dr
Ndown4=ns[1][0]*dr-Pads[1]*ds[1][1]/dr
Dhi=[d1/dr/(1-bD)for d0,d1 in ds]
assert Nup[0]<0 and Ndown4>0
negR=Nup[0]/Dhi[0]
pair=C=Path('e07_true_shell_signed_cancellation.json')
C=json.loads(C.read_text())
R0=F(C['ratio_upper'])
pair_remaining=-(R0+pair_eps+S['busy']+J['Ns'])
assert pair_remaining>0
pbox=[F(z)for z in C['shell_restricted_joint_integral']]
pair_upper=shift_upper(pbox[1],sum(d1 for _,d1 in ds),pair_eps+S['busy']+J['Ns']+bN)
pair_lower=pbox[0]/dr-(pair_eps+S['busy']+J['Ns']+bN)*sum(d1 for _,d1 in ds)/dr
assert pair_lower<0<pair_upper and bN>pair_remaining
# Equal original Haar b and other exteriors cancel only as factor; no
# normalized expectation treated as an unnormalized numerator.
geom_b_lo=(y**3*(1-y*y/4)-x**3)*2/(3*F(22,7))
print('native sign rows t2 raw N bracket/t4 raw N bracket',*map(float,(Ndown2,Nup[0],Ndown4,Nup[1])))
print('actual t2 companion strict original normalized ratio upper',float(negR))
print('paired raw before b/exterior Haar has unavoidable current interval',float(pair_lower),float(pair_upper))
print('existing paired b budget, certified b pad, shrink required factor',*map(float,(pair_remaining,bN,bN/pair_remaining)))
print('each b annulus Haar lower',float(geom_b_lo))
files=[hsrc,fixed,path,'e07_true_shell_signed_cancellation.json']+[e[key]for e in u for key in ('ref','prt','cur')]
vals=dict(t2_raw_lo=Ndown2,t2_raw_hi=Nup[0],t4_raw_lo=Ndown4,t4_raw_hi=Nup[1],t2_R_hi=negR,
 pair_raw_lo=pair_lower,pair_raw_hi=pair_upper,b_pad=bN,b_pair_budget=pair_remaining,b_haar_lo=geom_b_lo)
Path('e07_kl_b_annulus_matched_pair.json').write_text(json.dumps(dict(scope='actual matched disjoint original t2 and t4 positive-D all-target b annuli, separate signs and common net interval, does not close net',
 b=same_geo['b'],b_chord=list(map(str,(x,y))),B0_unmodified=True,
 directed={k:str(v)for k,v in vals.items()},pins={k:sha256(Path(k).read_bytes()).hexdigest()for k in files}),indent=2))
