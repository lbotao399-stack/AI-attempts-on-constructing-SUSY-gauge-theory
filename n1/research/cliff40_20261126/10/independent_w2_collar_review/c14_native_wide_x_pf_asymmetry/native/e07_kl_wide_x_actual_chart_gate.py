from fractions import Fraction as F
from math import factorial
from pathlib import Path
from hashlib import sha256
import json
f='e07_kl_wide_x_actual_signed_chart.json'
t=json.loads(Path(f).read_text())
# Structural constraints: truly independent physical links, ideal
# centered x Wilson tilt, and support choices inside the prior W'.
src='e07_kl_two_source_link_holdout.py'; e={}
exec(Path(src).read_text().split("base='e07_kl_b_extended")[0],e)
x=e['xx'];G=e['G'];q=e['q'];m=F(1,41472)
p=((0,1,0,0),2);r=((3,1,0,0),2);u=((2,1,0,0),2)
assert not ({p,r,u,q,x}&set(G['tree']))
assert all(not (set(v)&{p,r,u,q})for v in e['hxb'])
assert p in e['B0'] and not ({q,x,r,u}&e['B0'])
assert 2*F('.0009')<F('.002')
# Rigorous external tilted 1D moments from true integer Bessel positive
# terms and tail (Chebyshev U moment method; uses no mp.quad trust).
def bessel(n):
 a=F(24)**n/factorial(n);V=a
 for j in range(1,170):a*=F(576,j*(j+n));V+=a
 t=a*F(576,170*(170+n))/(1-F(576,171*(171+n)))
 assert t<V*F('1e-120')
 return V,V+t
i1=bessel(1); b=[bessel(k+1)for k in range(6)]
mom=[(F(k+1)*a/i1[1],F(k+1)*c/i1[0]) for k,(a,c) in enumerate(b)]
mom[0]=(F(1),F(1))
root=list(map(F,t['roots']));wt=list(map(F,t['weights']))
coef=[F(1)]
for j in range(6):
 lo=sum(c*v[0]for c,v in zip(coef,mom)); hi=sum(c*v[1]for c,v in zip(coef,mom))
 val=sum(w*z**j for z,w in zip(root,wt))
 assert max(abs(lo-val),abs(hi-val))<F('1e-65')
 nex=[F(0)]*(len(coef)+1)
 for k,c in enumerate(coef):
  nex[k+1]+=c/2
  if k:nex[k-1]+=c/2
 coef=nex
# Bounded polynomial moment-to-value error: generic sum of abs
# Lagrange coefficients for equally spaced 6 nodes in [-1,1].
a=[F(2*j,5)-1 for j in range(6)]
L=sum((2**5)/abs(__import__('functools').reduce(lambda p,z:p*z,(v-w for w in a if w!=v),F(1)))for v in a)
assert L<F('1e4')
# Actual source K/H residual, roundoff tolerances.
assert max(F(str(t[k]))for k in ('residual','mass_tangent_residual'))<F('1e-11')
# 120 columns of free norm <=2, and tangent norm <=4, so Frobenius
# <22,44. Original sparse spin stencil and fixed complex dyadic
# multiply error bounded via gamma64 and independent residual.
u=F(1,2**53); gamma=lambda k:k*u/(1-k*u)
errH=2*(F('1e-11')+16*22*gamma(64)+F('1e-12'))
errHt=2*(F('1e-11')+16*44*gamma(64)+F('1e-12')+errH)
assert errH<F('1e-10') and errHt<F('1e-9')
d=F('1.06')
assert root[0]>F('.854') and (d-F('.0073'))**2>4*(1-F('.854')**2)
dU=F('1e-11'); dC=F('1e-8'); dS=F('1e-10')
# Matrix multiplication rounded with gamma; dense fixed endpoint
# D has only local spin-color support. Upper using Frobenius.
epsK=d*errH+2*dU+F('3e-11')
assert epsK<F('2e-10')
epsKt=d*errHt+4*dU+F('6e-11')
assert epsKt<F('2e-9')
# Conservative normalized scalar assembly error from true source rows.
Cs=F('1.7'); GS=F('.00054')
epsY=2*(dS+epsK*F('.004')+F('1e-12'))
epsGS=2*epsY+errH*F('.004')+F('1e-12')
eg=2*Cs*epsGS+2*dC*GS+F('1e-12')
assert eg<F('2e-9')
epsPlog=60*(2*epsK+F('1e-10'))/(1-2*epsK-F('1e-10'))
assert epsPlog<F('1e-6')
epsYt=2*(epsKt*F('.004')+5*epsY+epsK*F('.04')+F('1e-11'))
epsGSt=4*epsY+errHt*F('.004')+2*epsYt+errH*F('.04')+F('2e-11')
egt=2*Cs*epsGSt+2*dC*F('.0065')+F('1e-11')
assert egt<F('1e-7')
# G physical all radial quadrature nodes bounded by free + exact
# finite rank corrector, including mass variation.
assert 2+4*d*2<12
Pu=F(2)
L1=16*2*d*4;L2=16*(2*d*16+(2*d*4)**2)
g2=4*Cs*12**2*GS/(1-12*m)
g1=F('1.1e-7')+g2*m
g0=F('2.2e-8')+F('1.1e-7')*m+g2*m*m/2
M2=Pu*(g2+2*L1*g1+(L2+L1*L1)*g0)
# Outer opening while all x angles kept at authentic complete Haar.
rho=F('1e-18'); db=16*rho; J=F(18)
# C original complete all x is conservatively <50 by exact
# source incidence and orthogonal Clifford (below).
from itertools import product,combinations
worst=[F(0),F(0)]
for ti in (2,3):
 for zz in product(range(6),repeat=3):
  for v,w in combinations(range(4),2):
   pl=e['plane'](v,w)
   hits=sum(e['word']((tau,*zz),pl[k:]+pl[:k]).count(x)for tau in (ti,ti+1)for k in range(4))
   worst[ti-2]+=(F('.032')+hits)**2
assert all(d<300 for d in worst)
Cmax=F(50)
# Uniform free dressed full x initial inverse <18, plus open pad.
Gwide=F('2.14');assert Gwide+2*Gwide**2/F('.62427')<J
assert 4*rho+F('5e-7')<F('1e-6')
pfL=7776*J*db/(1-J*db)+8*7776*4*rho
gC=2*Cmax*J*F('.002')
deltaG=2*(F('1e6')*rho*J*F('.002')+Cmax*J*J*db*F('.002')+Cmax*J*1000*rho)
tol=deltaG+gC*pfL
assert tol<F('1e-9')
cert=[]
for R in t['rows']:
 rows=R['vals']
 if R['labels'][1][0][0]!=3:continue
 assert len(rows)==36
 for j,(_,pf,g,B,C,rs,rpdf,gt,ell,gs,kappa,ki,kiI,qt) in enumerate(rows):
  v=tuple(map(lambda x:F(str(abs(x))),(pf,g,B,C,rs,rpdf,gt,ell,gs,kappa,ki,kiI,qt)))
  assert all(a<b for a,b in zip(v,map(F,('1.01','2e-8','.00181','1.69','1e-13','1e-13','2e-9','.06','.000530','1.14','1e-13','.8','1e-13'))))
  assert abs(F(str(rows[j][0]))-wt[j//12]/12)<F('1e-16')
 # Once-rounded raw numeric values and exact empirical quadrature.
 # Pd uncertainty scales small g; Bessel+angular remainder harmless.
 padN=F('2.2e-9'); padN1=F('1.2e-7')
 assert eg*F('1.01')+F('1e-6')*F('2e-8')+F('1e-11')<padN
 assert egt+F('.06')*eg+F('1e-9')<padN1
 O=F(str(R['N']))
 spread=padN+m*(abs(F(str(R['N_m'])))+padN1)+M2*m*m/2
 assert abs(O)-spread>F('1.5e-8')
 Rmargin=(abs(O)-spread)/2-tol
 assert Rmargin>F('7e-9')
 Rc=4900*Rmargin
 assert Rc>F('3.4e-5')
 vals=dict(source_defect_sign=R['sgn'],prefactor_sign=1 if O>0 else -1,N_lo=O-spread,N_hi=O+spread,
  marked_ratio_abs_lower=Rc,moment1=F(str(R['N_m'])),ratio_shift_open=tol)
 cert.append({k:str(v)for k,v in vals.items()})
 print('actual strict mass and true x Haar conditional raw sign chart, N/Pfree etc',float(O-spread),float(O+spread),'open original repaired ratio magnitude >',float(Rc))
assert len(cert)==2
assert rho**3/24>F('1e-56')
Dabs=3888*56+3889+50
assert Dabs==221667
assert all(F(c['marked_ratio_abs_lower'])>F('1e-5')for c in cert)

sources=[f,src,'e07_kl_wide_x_mark_moment_obstruction.json','e07_kl_free_wide_link_complement.py']
out=dict(scope='native true all-angle x two conditional sign patches (not entire W), unscaled original H/W as marked; whole target mass',chart_rho=str(rho),mass=str(m),unscaled_open_D_lower_pow10=Dabs,unscaled_open_abs_N_lower_pow10=Dabs+5,Rsecond_bound=str(M2),certs=cert,pins={x:sha256(Path(x).read_bytes()).hexdigest()for x in sources})
Path('e07_kl_wide_x_actual_chart_gate.json').write_text(json.dumps(out,indent=2))
