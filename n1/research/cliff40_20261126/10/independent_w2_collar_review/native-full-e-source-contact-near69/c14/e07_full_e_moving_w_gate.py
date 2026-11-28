from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal as D,localcontext
from math import factorial,isqrt
from itertools import product
import json
# Use genuine all-mode H interval already checked uniformly on this 3D physical w cap.
wr=json.loads(Path('e07_marked_H_varying_haar.json').read_text()); hL,hU=map(F,wr['H']);r=F(wr['marked_chord'])
assert hL>F('.0025215439846') and hU<F('.0026349017273') and r==F('1e-7')
HF=(F('.0061636165631'),F('.0064407164864'))
Z1=F('.071');K=1-2*Z1
# Uniform true physical g transported when w changes at fixed arbitrary e.
G=F('.075')*F('.00014')*2*r/K**2
lp=4*(Z1/K)*2*r/(1-(Z1/K)*2*r);lw=48*r; ex=1/(1-lw)
assert lw<F('1e-5')
# Exact interpolation coefficient amp using radial y nodes 0,...,9.
def times(p,a):
 q=[F(0)]*(len(p)+1)
 for i,v in enumerate(p):q[i]-=a*v;q[i+1]+=v
 return q
amp=F(0)
for i in range(10):
 p=[F(1)]; d=F(1)
 for k in range(10):
  if k!=i:p=times(p,F(k)); d*=i-k
 amp+=sum(abs(v/d)for v in p)
assert amp<10000
# Whole density (and weighted source density) is <1e3 under the genuine projected rank<=80,
# using (1+2*Gamma)^40 and uniform true source.
assert (1+2*Z1)**40<1000
Dpad=F('2e-8'); Qpad=F('5e-13') # independent 120 source/residual numerical and angular reweight cap below
sums=[]; result=[]
for i in range(6):
 n=json.loads(Path(f'e07_full_e_native_{i}.json').read_text()); C=json.loads(Path(f'e07_whole_angle_{i}.json').read_text())
 # Independently reproduce 10 radial high precision Bessel moment constraints.
 rx,rw,mref=[list(map(F,n[s]))for s in ('radial_nodes','radial_weights','rho_scaled_moments')]
 assert len(rx)==len(rw)==5 and min(rw)>0 and min(rx)>0 and max(rx)<155
 with localcontext() as ctx:
  ctx.prec=85
  aa=list(map(lambda a:D(str(a)),n['coeff']));rho=sum(a*a for a in aa).sqrt()
  def S(k):
   z=(rho/2)**k/D(factorial(k));u=z
   for a in range(1,241): z*=rho*rho/(4*a*(a+k));u+=z
   assert z/u<D('1e-150') and rho*rho/(4*241*(241+k))<D('.03')
   return u
  bl=[S(j)for j in range(12)]
  p=[D(1)];mm=[]
  for j in range(10):
   mm.append(F(rho**j*sum(v*(k+1)*bl[k+1]/bl[1]for k,v in enumerate(p))))
   u=[D(0)]*(len(p)+1)
   for k,x in enumerate(p):
    u[k]+=x
    if k:u[k-1]-=x/2
    u[k+1]-=x/2
   p=u
  assert max(abs(a-b)for a,b in zip(mref,mm))<F('1e-60')
  assert max(abs(sum(w*y**j for w,y in zip(rw,rx))-mm[j])for j in range(10))*amp*1000<F('1e-45')
 # Matrix/right-arm error accounts for analytic R resolvent, source arithmetic,
 # exact roots represented in binary64 and shifted positive rule. Direct source
 # ||Y||<3.0 at all fixed marks (physical q/e not read).
 ym=F(str(C['Y_numerical_Frob_bound']))+F('1e-10'); assert ym<3
 Eg=ym*F('5.1e-11')+F('8e-13'); Aerr=F('1.044e-10'); bb=1/(K-Aerr)
 Xerr=bb*(2*F('5.3e-14')+F('6e-16')+Aerr*F('.0007'))
 errg=Eg*(F('.001')+F('.0007'))+(F('.075')+Eg)*Xerr+F('1e-14')
 Perror=2*(60*bb*Aerr/(1-bb*Aerr)+F('2e-11'))
 nodeerr=errg*(1+Perror)+F('1e-6')*Perror+F('1e-16')
 assert nodeerr<F('3.2e-13') and Perror<Dpad
 assert n['max_P']<1 and n['min_P']>.5 and n['max_q']<1e-6
 assert n['projected_connector']<.071 and n['source_L_Frob']<.075 and n['source_R_Frob']<.00014
 # Positive center cubature weight only, no cancelling negative weights.
 A,B=F(n['Q_center']),F(n['P_center'])
 gcap=abs(F(str(n['base_source_abs'])))+F('2e-12')+F('.075')*F('.00014')*2/K
 pmean=B+Dpad
 # Carry Wick/Pf differences under the old true positive Wilson measure.
 dQ=pmean*(G+gcap*lp)/(1-lp)
 # Wilson linear term is evaluated against *signed* degree9 common moments.
 # One constant marked W derivative <=8r and vector increment norm <=40r.
 from math import isqrt
 def Sqrtup(v):
  g=10**30; v=v*g*g; j=-(-v.numerator//v.denominator); s0=isqrt(j)
  return F(s0+(s0*s0<j),g)
 m=tuple(map(lambda x:F(str(x)),n['q_first_map']))
 mmag=Sqrtup(sum(v*v for v in m))+2*Qpad
 dW=r*(8*(abs(A)+Qpad)+40*mmag)+pmean*gcap*lw*lw*ex/2
 EN=Qpad+dQ*ex+dW
 Bd=[(B-Dpad)*(1-lw-lp),(B+Dpad)/(1-lw-lp)]
 R=[a*b/c for a in (A-EN,A+EN)for b in HF for c in Bd]
 signs=min(R),max(R)
 assert (signs[0]>0 if i in (1,3,4) else signs[1]<0)
 ww=F(n['physical_common_weight']); wm=(ww*(1-F('2e-7')),ww/(1-F('2e-7')))
 raws=[a*b for a in (A-EN,A+EN)for b in wm]
 sums.append((min(raws),max(raws)))
 result.append(dict(i=i,corrected_full_e_ratio_over_marked_cap=[str(s)for s in signs]))
 print('actual full e SU2 Haar and arbitrary w cap',i,'ratio',list(map(float,signs)),'Q moment norm',float(mmag),'signed original N drift',float(EN),'raw Q',float(A))
l,u=sum(a for a,b in sums),sum(b for a,b in sums)
bound=[a*b for a in (l,u)for b in HF]
assert max(bound)<0
Lhaar=r**3/24
print('all-six repaired smaller restricted joint integral full e SU2 and true w cap',float(max(bound)*Lhaar),'uniform six raw',float(min(bound)),float(max(bound)))
def out(s,p):
 f=10**p;y=s*f
 return str(F(-(-y.numerator//y.denominator),f))
Path('e07_full_e_moving_w_gate.json').write_text(json.dumps(dict(whole_e_Haar=True,marked_w_Haar_active_cap=str(r),six_raw_upper=out(max(bound),50),true_full_e_Haar_w_cap_sum_upper=out(max(bound)*Lhaar,60),sheets=result),indent=2))
