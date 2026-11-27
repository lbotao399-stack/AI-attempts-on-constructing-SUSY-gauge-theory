from pathlib import Path
from decimal import Decimal as D,localcontext
from fractions import Fraction as F
from math import factorial
import json
def d(s):return D(str(s))
def taninv(q):
 s=D(0); x=1/D(q); x2=x*x; z=x
 for k in range(80):s+=z/(2*k+1);z*=-x2
 return s
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def power(a,m):
 b=(D(1),D(0))
 for _ in range(m):b=mul(a,b)
 return b
def cerc(th,pi):
 if th>pi:th-=2*pi
 if th<-pi:th+=2*pi
 u=v=D(1);q=th*th
 for k in range(1,90):u+=(-q)**k/D(factorial(2*k)); v+=(-q)**k/D(factorial(2*k+1))
 return u,v*th
ans=[]; same_raw=[]
with localcontext() as ctx:
 ctx.prec=75
 pi=16*taninv(5)-4*taninv(239)
 K=180
 for i in range(6):
  row=json.loads(Path(f'e07_whole_angle_{i}.json').read_text())
  assert row['unified_projected_upper']<.071
  assert row['Y_numerical_Frob_bound']<12
  ym=d(row['Y_numerical_Frob_bound'])+D('1e-10')
  assert d(row['left_source_Frob'])<D('.075') and d(row['rhssource_Frobenius'])<D('.00014')
  # Native arithmetic error budget. 21 true column residual errors each
  # <1.1e-11 F; bound to <=5.1e-11 and cap geometric solve errors.
  E0=D('5.1e-11'); Eg=ym*E0+D('8e-13')
  Ez=D('5.2e-11'); ER=D('5.2e-14')+D('1e-15')
  Aerr=2*Ez+D('4e-13')
  b=1/(1-2*D('.071')-Aerr)
  # Per replay solve residual and rounded U theta/W quaternions.
  Xerr=b*(2*ER+D('6e-16')+Aerr*D('.0007'))
  errg=Eg*(D('.001')+D('.0007'))+(D('.075')+Eg)*Xerr+D('1e-14')
  logp=60*b*Aerr/(1-b*Aerr)+D('2e-11')
  errp=2*logp
  errQ=errg*(1+errp)+D('1e-6')*errp+D('1e-16')
  assert errQ<D('2e-12')
  aa,bb=map(d,row['coeff_ell'])
  s=(aa*aa+bb*bb)/4
  assert 0<s<D(1500)
  def series(n):
   z=1/D(factorial(n)); u=z
   for j in range(1,K+1): z*=s/(j*(j+n));u+=z
   assert z/u<D('1e-100') and s/((K+1)*(K+n+1))<D('.05')
   return u
  M=[]; s0=series(0)
  for k in range(5):
   c=series(2*k)/s0
   M.append(tuple(z*c for z in power((aa/2,bb/2),2*k)))
  ell=[]
  for j in range(9):
   w=D(1)
   for k in range(1,5):
    th=(-2*k*pi*j/9)%(2*pi)
    w+=2*mul(M[k],cerc(th,pi))[0]
   ell.append(w/9)
  assert abs(sum(ell)-1)<D('1e-65') and sum(map(abs,ell))<3
  pts=row['admitted_direct_points']
  avg=[sum(w*d(z[j])for w,z in zip(ell,pts))for j in (0,1)]
  assert abs(avg[0]-d(row['scalar_raw']))<D('3e-14')
  # L1 weights <=3 even without numeric sum. Binary64 Wilson coefficient
  # enclosure and positive angle reweight use conservative extra pad.
  pe=3*errp+D('1e-10'); qe=3*errQ+D('1e-15')
  assert avg[1]-pe>0
  iv=[(avg[0]-qe)/(avg[1]+u*pe)for u in (-1,1)]+[(avg[0]+qe)/(avg[1]+u*pe)for u in (-1,1)]
  t0,t1=min(iv),max(iv)
  # Positive weight from every original Wilson factor and true frozen Pf.
  # Scale uses the same homogeneous-sheet denominator across all six.
  wt=(d(row['phi_log'])+d(row['inactive_and_fixed_active_Wilson_log'])-80).exp()*s0
  assert abs(wt-d(row['theta_common_raw_weight']))<wt*D('1e-10')
  wpad=D('2e-7') # native local Pf ratio residual, aggregate literal Wilson, Bessel
  same_raw.append(((avg[0]-qe,avg[0]+qe),(wt*(1-wpad),wt/(1-wpad))))
  ans.append(dict(common_true_angle_weight=str(wt),case=i,N_center=str(avg[0]),N_radius=str(qe),D_center=str(avg[1]),D_radius=str(pe),ratio=[str(t0),str(t1)]))
  print(i,'complete original Wilson angle ratio at fixed genuine marks',float(t0),float(t1),'raw N radius',float(qe),'fixed Y norm',float(ym))
  assert t0>0 if i in (1,3,4) else t1<0
 ds0=sum(min(a*b for a in z for b in w)for z,w in same_raw)
 ds1=sum(max(a*b for a in z for b in w)for z,w in same_raw)
 rel=[z/max(same_raw[2][1])for z in (ds0,ds1)]
 assert ds1<0
 print('true six-sheet equal-combinatorial-weight sum common homogeneous Pf units',float(ds0),float(ds1),'t2 angle scale relative upper',float(rel[1]))
Path('e07_whole_angle_directed.json').write_text(json.dumps(dict(sheets=ans,whole_angle_six_raw_sum=[str(ds0),str(ds1)],t2_scale_relative_upper=str(rel[1])),indent=2))
