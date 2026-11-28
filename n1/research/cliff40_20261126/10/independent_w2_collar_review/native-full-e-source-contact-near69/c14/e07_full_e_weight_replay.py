from pathlib import Path
from fractions import Fraction as F
from itertools import product
from decimal import Decimal as D,localcontext
from functools import lru_cache
from math import factorial
import json
N=6; J=json.loads(Path('e07_outer_anisotropic_ports.json').read_text())
conv=lambda z:(tuple(z[0]),z[1])
a=list(map(conv,J['active'])); q,c,e,b=map(conv,J['true_marked_plaquette'])
I=(F(1),F(0),F(0),F(0))
def sh(x,k):return tuple((s+(j==k))%6 for j,s in enumerate(x))
def qt(i,t):
 return ((1-t*t)/(1+t*t),*(2*t/(1+t*t)if j==i else F(0)for j in range(1,4)))
def m(x,y):
 return (x[0]*y[0]-sum(x[j]*y[j]for j in (1,2,3)),*(x[0]*y[j]+y[0]*x[j]+x[1+j%3]*y[1+(j+1)%3]-x[1+(j+1)%3]*y[1+j%3]for j in (1,2,3)))
def cj(x):return (x[0],-x[1],-x[2],-x[3])
nd={x:qt(i%3+1,F(i+1,37))for i,x in enumerate(a)}
W=nd[q]; assert W==(F(644,725),0,0,F(333,725))
def data(x,k,case):
 if k in (0,3):return I
 if k==2:return qt(2,F(1,200))
 return qt(1,F(-1 if x[0]==case or x==(5,0,0,0)else 1,200))
ws=[];vs=[];both=[]
for x in product(range(6),repeat=4):
 for i in range(4):
  for j in range(i+1,4):
   w=((x,i),(sh(x,i),j),(sh(x,j),i),(x,j))
   if q in w and e in w:both.append(w)
   elif q in w or e in w:vs.append(w)
   else:ws.append(w)
assert len(ws)==7765 and len(vs)==10 and both==[(q,c,e,b)]
ws+=both
def val(w,z,i):
 f=I
 for k,d in enumerate(w):
  h=z if d==e else m(W,z) if d==q else nd[d] if d in nd else data(*d,i)
  f=m(f,h if k<2 else cj(h))
 return f[0]
@lru_cache(None)
def fc(w,n):
 v=tuple(q0 if k<2 else cj(q0)for k,q0 in enumerate(w))
 f=I
 for q0 in v:f=m(f,q0)
 return 8*(f[0]-1)*n
def Df(x):return D(x.numerator)/x.denominator
for i in range(6):
 L=F(0); cc=[]
 # Fix exact rational signs/words and group repeated pure-outside quaternions.
 for w in ws:
  if w==both[0]:
   assert val(w,I,i)==W[0]
   L+=8*(W[0]-1)
  else:
   v=tuple(nd[d]if d in nd else data(*d,i)for d in w)
   L+=fc(v,1)
 for j in range(4):cc.append(8*sum(val(w,tuple(F(k==j)for k in range(4)),i)for w in vs))
 z=json.loads(Path(f'e07_full_e_native_{i}.json').read_text()); o=json.loads(Path(f'e07_whole_angle_{i}.json').read_text())
 assert sum(abs(F(str(a))-b)for a,b in zip(z['coeff'],cc))<F('2e-12')
 assert abs(F(str(o['inactive_and_fixed_active_Wilson_log']))-L)<F('1e-9')
 with localcontext() as ctx:
  ctx.prec=85
  rad=Df(sum(c*c for c in cc)).sqrt()
  f=rad/2; v=f
  for j in range(1,241):f*=rad*rad/(4*j*(j+1));v+=f
  assert f/v<D('1e-150')
  ww=(Df(L-80)+D(str(o['phi_log']))).exp()*2*v/rad
  d=D(z['physical_common_weight'])
  assert abs(ww-d)<D('2e-9')*d
 print(i,'exact Wilson coefficients and constant verified; actual full SU2 e common weight',float(ww))
