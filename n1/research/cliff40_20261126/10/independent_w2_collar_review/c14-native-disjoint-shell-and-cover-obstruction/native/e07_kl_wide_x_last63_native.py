from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from itertools import combinations
from collections import Counter
import json
g=Path('e07_kl_wide_x_bulk_source_classes.py'); E={}
exec(g.read_text().split('out=dict(classes')[0],E)
q=E['q'];x=E['x'];p=E['p'];r=E['r'];b,c,e=(E[s]for s in ('b','c','e'))
X=E['X']; H=E['H'];
a=Path('e07_kl_wide_x_bulk_clover_hessian.json')
prior=json.loads(a.read_text());assert prior['strict_margin']>1.55e-18
orig=(0,0,0,0); B=[]
for j,k in combinations(range(1,4),2):
 d=E['E']['plane'](j,k)
 B.append(Counter(v for i in range(4)for v in E['E']['word'](orig,d[i:]+d[:i])))
assert all(q not in v for v in B) and not H.get(q)
W=[set(v)for *_,v in E['E']['G']['pla']]
assert all(sum(w in s for s in W)==6 for w in (q,x,p,r,b,c,e))
W=[v for v in W if v!={q,b,c,e}]
assert len(W)==7775
assert len(X['frozen_p_r_centers'])==2 and sum(len(X[k]) for k in X if k not in ('quiet','bulk_clover'))==63
# Full x before and after opening: same m0 AP Parseval, relative x-free Pf factor.
J=F(3);Z=1-2*F('.297')
Jx=2+F('.115')*2/Z;assert Jx/(1-Jx*F('.0073'))<J
A=sum(4*J*t/(1-J*t)for t in (F('.003601'),F('.003601'),F('1.001e-6')))
Plog=A+7776*J*F('2e-8')/(1-J*F('2e-8'))
P=(1+2*F('.297'))**4/(1-Plog)
assert P<F(8)
# Automatic synthetic-free source norm evidence: C<50 and S<.002
# all full-angle x on known centers from actual_chart_gate (source counts).
# For current full bulk/quiet caps, dC<5.06e-7 and no B0 variation.
C=F('51'); S=F('.0021'); pmax=F(8)
def rt(n):return F(isqrt(n)+1 if n else 0)
def tags(v):
 if v in ({b,c,e}):return {v,q}
 return {v}
def terms(v):
 t=tags(v);K=len(t)
 D1=2*K;D2=4*K
 # If a clover from the q link were active, terms would instead count
 # its chain coefficients. The exact enumeration excludes that.
 ch=sum(h*h for h in H.get(v,{}).values())
 sh=sum(b.get(v,0)**2 for b in B)
 C1=C2=rt(ch);S1=S2=rt(sh)
 ell1=F(4*K)*J*D1+8*sum(len(t&s)for s in W)
 ell2=F(4*K)*(J*D2+(J*D1)**2)+8*sum(len(t&s)**2 for s in W)
 gg=2*C*J*S
 g1=2*(C1*J*S+C*J*J*D1*S+C*J*S1)
 g2=2*(C2*J*S+2*C1*J*J*D1*S+2*C1*J*S1+C*(2*J**3*D1**2+J*J*D2)*S+2*C*J*J*D1*S1+C*J*S2)
 return tuple(map(F,(ch,sh,D1,D2,ell1,ell2,g1,g2,pmax*(g2+2*ell1*g1+(ell2+ell1**2)*gg))))
# New chord radii: actual nonzero physical caps, not the previous universal 1e-9 widths.
# Each term's Pf relative to Pfree and Wilson relative to its true same-x reference.
rho=F('4e-13')
vals={}
for k in ('p_r_q_x_Wilson_neighbor','magnetic_B0','special_q_reparam','frozen_p_r_centers'):
 rows=[terms(v) for v in sorted(X[k])]
 z=sum(y[-1]for y in rows)
 vals[k]=dict(n=len(rows),max_C_hits=max(int(y[0])for y in rows),max_S_hits=max(int(y[1])for y in rows),max_ell1=max(int(y[4])for y in rows),Hessian=float(z),exact_Hessian=str(z))
ls=sum(F(v['exact_Hessian'])for v in vals.values())
lw=sum(8*sum(len(tags(v)&s)for s in W) for k in vals for v in X[k])
# Ratio outside Wilson relative to unchanged true x reference; affected
# quiet/bulk plaquettes in earlier integration are individually <=1.
t=2*lw*rho
assert t<F('1e-8')
pad=ls/(1-t)*F(3,10)*rho*rho/(1-rho*rho/4)
margin=F('1.55064e-18')-pad
print(vals)
print('total actual remaining Hessian',float(ls),'pad',float(pad),'margin',float(margin))
assert margin>F('5e-19')
assert F('1e-9')**3/24>F(10)**-29 and F('4e-10')**3/24>F(10)**-30
assert rho**3/24>F(10)**-39 and F('2e-17')**3/24>F(10)**-52
ng=835*29+2989*30+63*39+52; assert ng==116394
out=dict(scope='all physical 3887 outer cap axes open plus true rotating w/full x, |m|<=1e-9, literal matched r inverse support, not full lattice integral',radii=dict(quiet=1e-9,bulk=4e-10,remaining=float(rho)),classes=vals,Htotal=float(ls),pad=float(pad),half_sum_margin=float(margin),per_arm_geometric_Haar_lower_power10=ng,data_sha=sha256(a.read_bytes()).hexdigest())
Path('e07_kl_wide_x_last63_native.json').write_text(json.dumps(out,indent=2)+'\n')
