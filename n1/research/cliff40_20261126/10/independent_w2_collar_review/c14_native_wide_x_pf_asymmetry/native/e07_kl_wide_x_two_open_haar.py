from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from collections import Counter
from itertools import combinations,product
import json
src='e07_kl_two_source_link_holdout.py'; E={}
exec(Path(src).read_text().split("base='e07_kl_b_extended")[0],E)
G=E['G']; x,q,b,c=E['xx'],E['q'],E['b'],E['c']; v=((5,0,0,1),0)
rest=set(G['all_edges'])-set(G['tree'])-{q,x}
assert len(rest)==3887 and {b,c,v}<=rest
word,plane=E['word'],E['plane']
Ctr=Counter(); S=Counter(); T=Counter()
for t in (2,3):
 for z in product(range(6),repeat=3):
  T[((t,*z),0)]+=1
  for i,j in combinations(range(4),2):
   d=plane(i,j)
   for k in (t,t+1):
    for n in range(4):Ctr.update(word((k,*z),d[n:]+d[:n]))
assert not (set(T)&rest)
for i,j in combinations(range(1,4),2):
 d=plane(i,j)
 for n in range(4): S.update(word((0,0,0,0),d[n:]+d[:n]))
assert q not in Ctr and q not in S
marked={q,b,c,v}
for move in (b,c,v):
 share=[a for *_,a in G['pla']if {q,move}<=set(a)]
 assert len(share)==1 and set(share[0])==marked
old='e07_kl_wide_x_actual_chart_gate.json'; d=json.loads(Path(old).read_text())
base=min(F(z['marked_ratio_abs_lower'])for z in d['certs'])/4900
# True w varying separately, while x fully Haar. Width selected inside
# u<=1e-6 mark where exact H positivity (not H smoothness) established.
rw=F('1e-12'); J=F(18); C=F(50); S0=F('.002')
g0=2*C*J*S0
lw=4*J*2*rw/(1-J*2*rw)+48*rw
gmove=2*C*S0*J**2*2*rw
dw=gmove+g0*lw
radius=F('1e-9')
assert F('5e-7')+rw/(1-rw**2/4)<F('1e-6')
assert F('.0018')+radius<F('.002') and 3*radius+F('5e-7')+rw<F('.002')
assert F('.00181')+1000*radius<S0
# Full cap using exact directed mean θ², all remaining outer coordinates
# genuine direct center angles; geometric w,q chart Haar exactly preserves.
theta=radius/(1-radius**2/4)
theta2=F(3,5)*radius**2/(1-radius**2/4)**3
DP=NP=F(0)
maxc,maxs=0,0
for z in sorted(rest):
 k=2 if z in (b,c,v) else 1
 r=8*k;d1,d2=2*k,4*k;W=80 if k==2 else 48
 a,s=8*Ctr[z],8*S[z]
 maxc=max(maxc,a); maxs=max(maxs,s)
 p=F(r,2)*J*d1+W
 pp=F(r,2)*(J*d2+(J*d1)**2)+W
 g1=2*(a*J*S0+C*J**2*d1*S0+C*J*s)
 g2=2*(a*J*S0+C*J*s+2*a*J**2*d1*S0+2*a*J*s+2*C*J**2*d1*s+C*(2*J**3*d1*d1+J**2*d2)*S0)
 ex=1/(1-p*theta)
 DP+=ex*(pp+p*p)*theta2/2
 NP+=ex*(g2+2*p*g1+(pp+p*p)*g0)*theta2/2
err=NP/(1-DP)
margin=(base-dw-err)*(1-DP)
assert margin>0
Q=4899*margin
assert Q>F('3e-5')
# Independent full SU2 Haar on x and each of real b/c/e/etc, w actual
# positive repair and same original uncut weight. True geometric gain.
assert radius**3/24>F('1e-29') and rw**3/24>F('1e-38')
geo=3887*29+38
Dab=geo+3889+50
print('w pointwise and actual 3887-variable even raw N/D drift',*[float(z)for z in (dw,err,DP)],'native C/B0 derivative max',maxc,maxs)
print('both actual broader outer Haar ratios absolute >',float(Q),'outer Haar lower >10^-',geo,'unscaled original D and N lower exponents',Dab,Dab+5)
pg='e07_kl_wide_x_pair_density_gate.json'
dlog=F(json.loads(Path(pg).read_text())['directed']['log_ratio_hi'])
pdhi=1/(1-dlog)/(1-lw)**2/(1-DP)**2
assert pdhi<1-F('1.3e-9')
print('strict original fully opened D_minus/D_plus upper gap',float(1-pdhi))
files=[pg,old,src,'e07_kl_wide_x_mark_moment_obstruction.json','e07_kl_ambient_ratio_threshold.json']
V=dict(w_shift=dw,outer_raw_N_drift=err,outer_D_relative=DP,true_marked_ratio_abs_floor=Q,open_true_D_minus_over_plus_upper=pdhi)
Path('e07_kl_wide_x_two_open_haar.json').write_text(json.dumps(dict(scope='actual both separate larger full-dimensional positive Haar W-prime patches, genuine full x, no exact symmetry or net sign',
 radius=str(radius),w_radius=str(rw),all_outer_geometric_D_lower_pow10=geo,true_unscaled_D_lower_pow10=Dab,
 directed={k:str(v)for k,v in V.items()},pins={k:sha256(Path(k).read_bytes()).hexdigest()for k in files}),indent=2))
