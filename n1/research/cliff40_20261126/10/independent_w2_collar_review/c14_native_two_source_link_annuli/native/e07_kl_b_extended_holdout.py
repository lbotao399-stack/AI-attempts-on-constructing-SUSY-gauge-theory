from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
h=F('.0064407164864'); I=F(22);J=F(24);Cs=F('26.06633');S=F('.001')
rb=F('1e-20');Rq=F('2e-10');n=827;cert=F('1.95e-9')
Csrc='e07_kl_b_annulus_sparse_native_curvature.py'
Dsrc='e07_kl_b_annulus_matched_pair.py'
x={}; s=Path(Dsrc).read_text()
exec(s[:s.index('# Equal original Haar b')],x)
root='e07_kl_b_annulus_sparse_native_curvature.json'
R=F(json.loads(Path(root).read_text())['directed']['C_F_upper'])
assert R<Cs and n==x['J']['n']
# Same source sparse C certificate holds through this whole larger
# b interval: ordinary source-read chord baseline <.01001 on all of it.
maxb=F('1e-7')
assert F('.01')+maxb+Rq<F('.01001')
assert I/(1-I*(20*rb+16*Rq+4*maxb))<J
# Do not reuse old inflated quiet C=2200 radius tail. Quiet source is
# exactly independent of each quiet link by actual path incidence.
thetaQ=Rq/(1-Rq*Rq/4)
G0=2*Cs*J*(S+100*rb)
U=2*Cs*(S+100*rb)*J*J*2
V=2*Cs*(S+100*rb)*(2*J**3*4+J**2*4)
Lq=8*J+48; Mq=4*(4*J+4*J*J)+48
Zq=1/(1-Lq*thetaQ)
dQ=Zq*(Mq+Lq*Lq)*thetaQ**2/2
nQ=h*Zq*(V+2*Lq*U+(Mq+Lq*Lq)*G0)*thetaQ**2/2
DQ=n*dQ; NQ=n*nQ/(1-DQ)
# Keep old busy/mass ratio bounds for comparability. The quiet source
# now pays only the bona fide sparse norm (including all exterior legs).
margin=-(x['R0']+x['pair_eps']+x['S']['busy']+NQ)
assert margin>0
rho=(1-5*x['m'])*(1-x['S']['L0'])*(1-DQ)
D0lo=sum(v[0]for v in x['ds']);D0hi=sum(v[1]for v in x['ds'])
# Actual symmetric mean in full SU2 chord annulus; directed elementary bounds.
def budget(a,b):
 assert 0<=a<b<=maxb
 t=b/(1-b*b/4)
 mom=F(3,5)*(b**5-a**5)/(b**3-a**3)/(1-b*b/4)**3
 Y1=2*(S+100*rb)*(16*J+Cs*J**2*4)
 Y2=2*(S+100*rb)*(16*J+2*16*J**2*4+Cs*(2*J**3*16+J**2*8))
 L1=8*J*4+80; L2=8*(J*8+(J*4)**2)+80
 Z=1/(1-L1*t)
 DN=Z*(L2+L1*L1)*mom/2
 NN=h*Z*(Y2+2*L1*Y1+(L2+L1*L1)*G0)*mom/2
 bound=(-margin+NN)*(1-DN) if NN<margin else (-margin+NN)/(1-DN)
 return NN,DN,bound
# Unique sufficient-bound crossing: E(r^2)_annulus increasing with
# its outer endpoint; all other radius factors monotone strictly.
def bisect(a):
 lo,hi=a,maxb
 for _ in range(80):
  m=(lo+hi)/2
  if budget(a,m)[2]<0:lo=m
  else:hi=m
 return lo,hi
edge=bisect(cert)
assert budget(cert,edge[0])[2]<0<=budget(cert,edge[1])[2]
print('new quiet pad',float(NQ),'pre-b strict reserve',float(margin),'holdout frontier',[float(z)for z in edge])
rr=F('20e-9')
B,BD,U=budget(cert,rr)
assert U<0
vlo=(rr**3*(1-rr*rr/4)-cert**3)/(cert**3/(1-cert**2/4)-F('8e-10')**3*(1-F('8e-10')**2/4))
assert vlo>1000
raw=U*D0lo*rho*(1-BD)
Dcap=(D0lo*rho*(1-BD), D0hi/rho/(1-BD))
print('actual larger holdout annulus .195e-8..2e-8 [b pad, same-D ratio upper, raw upper, Haar gain]',*map(float,(B,U,raw,vlo)))
vals=dict(holdout_inner=cert,holdout_outer=rr,quiet_pad=NQ,pre_b_positive_negative_reserve=margin,conditional_ratio_upper=U,
 raw_N_upper_per_b_and_outer_Haar=raw,D_raw_lower=Dcap[0],D_raw_upper=Dcap[1],b_Haar_gain_lower=vlo,cert_radius_low=edge[0],cert_radius_high=edge[1])
paths=[Csrc,Dsrc,root,'e07_kl_mass_outer_quiet_even_collar.py','e07_kl_mass_outer_collar.py']
Path('e07_kl_b_extended_holdout.json').write_text(json.dumps(dict(scope='genuine distinct farther t2+t4 native b annulus all target masses with same e,p,r,k,l and actual w,H and same outer holdouts; no global AP',
 directed={k:str(v)for k,v in vals.items()},pins={p:sha256(Path(p).read_bytes()).hexdigest()for p in paths}),indent=2))
