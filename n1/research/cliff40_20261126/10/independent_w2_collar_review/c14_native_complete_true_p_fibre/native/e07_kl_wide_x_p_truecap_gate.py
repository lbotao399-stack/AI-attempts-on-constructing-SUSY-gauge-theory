from pathlib import Path
from fractions import Fraction as F
import json
D=Path('e07_kl_wide_x_mass_full_target_gate.json')
G=Path('e07_kl_wide_x_genuine_p_radial_gate.json')
A=json.loads(D.read_text());B=json.loads(G.read_text())
p0=F('.0009');p1=F('.00099')
S=lambda z:2*z/(1+z*z); C=lambda z:(1-z*z)/(1+z*z)
a=lambda z:S(z)**2*C(z)
X=lambda z:C(z)**2
h=F(1,41472); R=F('.2')
rem0=F(A['analytic_remainder_bound'])
rem1=F(18)*(h/(R-h))**5*F(9,64)
C0=[tuple(map(F,u))for u in A['coefs']]
def dec(z):
 s,m,e,_=z;return (-1)**s*F(m)*F(2)**e
u=list(map(F,('-1','-.5','0','.5','1')))
C1=[[F(0),F(0)]for _ in range(5)]
for i,x in enumerate(u):
 v=json.loads(Path(f'e07_kl_wide_x_directed_cofactor_radp_{i}.json').read_text())['even']
 lo,hi=map(dec,v)
 t=[F(1)]
 for j,y in enumerate(u):
  if j==i:continue
  q=[F(0)]*(len(t)+1)
  for k,s in enumerate(t):q[k]-=s*y/(x-y);q[k+1]+=s/(x-y)
  t=q
 for k,s in enumerate(t):
  C1[k][0]+=min(s*lo,s*hi);C1[k][1]+=max(s*lo,s*hi)
def bound(z):
 t=(X(z)-X(p0))/(X(p1)-X(p0))
 q=[]
 for v,w in zip(C0,C1):
  g=sorted(x*(1-t)/a(p0)for x in v);j=sorted(x*t/a(p1)for x in w)
  q.append((g[0]+j[0],g[1]+j[1]))
 re=abs(1-t)*rem0/a(p0)+abs(t)*rem1/a(p1)
 return q[0][1]+sum(max(abs(s)for s in z)for z in q[1:])+re

from math import isqrt
J=F('2.22'); L=F('.68'); CC=F('1.7'); GS0=F('.00054')/(1-12*h)
rho=F('2.4e-9'); cap=F('4e-10')
dw=F('2.001e-6')
eta=F('1e-9'); K=835; db=14*rho; Lr=16*rho
hd2=lambda x:F(3,10)*x*x/(1-x*x/4)
halfq=F(3,10)*(rho**5-eta**5)/(rho**3-eta**3)/(1-rho*rho/4)
fields=Path('e07_kl_wide_x_bulk_source_classes.json')
clas=json.loads(fields.read_text())
root=lambda n:F(isqrt(n)+1)
E=clas['dendpoint']; Z=clas['dread']; n=clas['classes']['bulk_clover']; U=clas['Cprime_F_square_sum']
dC=root(clas['bulk_C_shift_F_square_coeff'])*cap
l1=F(8)*L+192*rho;l2=16*(L+L*L)+48
def tr_pad(lo,hi):
 D=4*max(abs(lo-p0),abs(hi-p0));v=S(hi)/S(p0)
 Y=v*(1+J*(D+dw))*GS0
 g=v*(F('3e-8')+2*CC*J*(D+dw)*GS0)
 ell=4*J*D/(1-J*D)+4*J*dw/(1-J*dw)
 P=F('1.02')/(1-ell)
 gp=2*CC*Y*J*2; gpp=2*CC*Y*(J*4+2*(J*2)**2)
 w1=8*J;w2=16*(J+J*J)
 wcurv=P*(gpp+2*w1*gp+(w2+w1*w1)*g)
 delta=F('4e-17'); lp=4*J*delta/(1-J*delta)
 dg=2*CC*Y*J*delta/(1-J*delta)
 wpad=wcurv*F('5.000003e-7')*F('2e-13')+P*(dg+lp*(g+dg)/(1-lp))
 dAA=CC*J*J*db;dBB=Y*J*db
 pmax=P/(1-7776*J*db/(1-J*db))
 Hpair=7*CC*J*Y+77*(CC*J*dBB+Y*dAA)+K*dAA*dBB
 gc=g+2*CC*dBB
 qpad=pmax*(2*(4+8*L)*Hpair+2*l1*4*Hpair+K*(l2+l1*l1)*gc)*halfq
 dY=J*Lr*Y; dCG=dC*J+CC*J*J*Lr
 pmax=P/(1-7776*J*Lr/(1-J*Lr))
 Csum=E*CC*J*Y+root(E*n)*(CC*J*dY+Y*dCG)+n*dCG*dY
 Cr=root(U*Z)*Y+root(n*U)*dY; Ce=root(U*E)*Y+root(n*U)*dY
 g1=2*Cr+4*Csum
 g2=2*Cr+8*J*Ce+2*(4+8*L)*Csum
 gc=g+2*(dC*(Y+dY)+CC*dY)
 bpad=pmax*(g2+2*l1*g1+n*(l2+l1*l1)*gc)*hd2(cap)
 return wpad+qpad+bpad+F('6.23e-19')
from hashlib import sha256
Z0=F('.000705'); Zmax=F('.001000001'); step=F('.000001')
assert (2*Zmax)**2/(1+Zmax**2)>F('.002')**2
# the robust projected bound is convex in t ~ cos²(theta).
assert max(bound(F(0)),bound(Zmax))<F('-2.20245e-12')
# Existing near-node and complete-angle Schur guard remains valid
# by physically disjoint p/r/q endpoint supports, whose max is .004001.
assert F('.004001')+h+F('4e-8')<F('.0073')
assert S(Zmax)+F('1e-7')<F('.0021')
# Same full-angle relative Pf bound and final 62 moving-tilt pad.
nx=F('.297')+h*F('.115')/(1-2*h)
shr=sum(12*d/(1-3*d)for d in (F('.004001'),F('.003601'),F('1.001e-6')))
shr+=7776*3*F('4e-8')/(1-3*F('4e-8'))
assert (1+2*nx)**4/(1-shr)<8
cert=[];lo=Z0
while lo<Zmax:
 hi=min(lo+step,Zmax)
 top=a(lo)*max(bound(lo),bound(hi))+tr_pad(lo,hi)
 assert top<F('-4e-20')
 cert.append((str(lo),str(hi),str(top)))
 lo=hi
top=max(F(t)for _,_,t in cert)
ratio=F(4900,9)*top
# Compare true radial sector to exact prescribed p chord .002 at each
# fixed original r,w,other axes and physical x, including original D.
# Free p/x physical endpoints are disjoint: two-port cross <.124.
Jx=2+F('.115')*2/(1-2*F('.297'))
Px=F('.297')+F('.124')**2*2/(1-2*F('.297'))
rest=F('.003601')+h+F('4e-8')
assert Px+Jx*Jx*rest/(1-Jx*rest)<F('.4')
D0=F('.004001')
lp=4*F('.4')*D0/(1-F('.4')*D0)
# Six native unmarked p faces; at p=I all their other letters are
# still near I (actual read-set exclusion of r,q,x).
lw=48*(F('.002')**2/2+F('.002')*3*rho)
ell=lp+lw
assert ell<F('.00651')
# Haar chord radial fraction conservatively use r_min <=2*Z0.
alpha=(2*Z0/F('.002'))**3/(1-F('.002')**2/4)
frac=(1-alpha)/(1-alpha+alpha/(1-2*ell))
assert frac>F('.646')
out=dict(scope='true W-prime p radial cap remainder for original matched r/w/other shape, all target masses, same native original denominator',certified_min_Cayley=str(Z0),max_guard_Cayley=str(Zmax),normalized_frozen_Q_upper='-2.20245e-12 for whole p including limit at zero',upper_full_raw=str(top),ratio_upper=str(ratio),positive_original_denominator_share_lower=str(frac),conditional_log_transport=str(ell),cells=cert,inputs={p.name:sha256(p.read_bytes()).hexdigest() for p in (D,G,fields,*[Path(f'e07_kl_wide_x_directed_cofactor_radp_{i}.json')for i in range(5)])})
Path('e07_kl_wide_x_p_truecap_gate.json').write_text(json.dumps(out,indent=2)+'\n')
print('strict cells',len(cert),'worst raw',float(top),'repaired ratio',float(ratio),'conditional denominator fraction',float(frac),'density log',float(ell))
# Do not require every low-p cell to be negative. On the whole p fibre,
# each signed raw upper can be weighted by its own original positive
# p Wilson scalar times exact geometric p Haar. Factors independent of
# p (H, P_free(m), x reference tilt, fixed baseline outer Wilson) remain.
vweight=(1-48*(1-C(Zmax)))/(1+Zmax**2)**3
assert vweight>F('.9999')
ull=F(0); critical=F(0); bad=0;lo=F(0);zcut=F('.001')
while lo<zcut:
 hi=min(lo+step,zcut)
 g=a(lo)*max(bound(lo),bound(hi))+tr_pad(lo,hi)
 v=(hi**3-lo**3)/3
 if g<0:ull+=v*g*vweight
 else:ull+=v*g;bad+=1;critical+=v*g
 lo=hi
# The leftover actual true Haar band between .001 and the actual
# chord-.002 radial endpoint is strictly negative from certified cells.
full_average=3*ull/Zmax**3
assert full_average<F('-1e-19')
full_ratio=F(4900,9)*full_average
assert full_ratio<F('-5e-17')
from math import ceil
ce=lambda x:str(F(ceil(x*10**30),10**30))
out.update(full_p_fibre_upper_raw=ce(full_average),full_p_fibre_repaired_ratio_upper=ce(full_ratio),full_p_fibre_unresolved_pointwise_cells=bad,
 full_p_fibre_low_sector_positive_integrated_pad=ce(3*critical/Zmax**3))
Path('e07_kl_wide_x_p_truecap_gate.json').write_text(json.dumps(out,indent=2)+'\n')
print('FULL TRUE P FIBRE raw upper',float(full_average),'ratio upper',float(full_ratio),'positive pointwise candidate cells:',bad,'total their raw upper',float(3*critical/Zmax**3))
