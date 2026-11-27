from pathlib import Path
from fractions import Fraction as F
s=Path('radial540.py'); en={'__file__':str(s)};exec(compile(s.read_bytes(),str(s),'exec'),en)
Q,dn,up,cos_i,exp_int=(en[k] for k in ('Q','dn','up','cos_i','exp_int'))
from functools import lru_cache
@lru_cache(None)
def ex(x, upper):return F(exp_int((up if upper else dn)(x),upper),Q)
# M lower ratio on each outer band, from logcosh convexity comparison.
def tail(a,K):
 t=F(255,1000)
 assert (ex(a*t,True)+ex(-a*t,True))/2<ex(K,False)
 R=F(0)
 for aa,bb in [(102,120),(120,140),(140,160),(160,200),(200,280)]:
  v=F(bb,400)
  b=K*F(989,1000)/v
  Z=F(0);N=F(0)
  for j in range(102):
   ch=F(cos_i(j)[1],Q); l,h=F(j,400),F(j+1,400)
   Z+=ch*ch*ex(48*(ch-1)-a*l-b*l,True)
  for j in range(aa,bb):
   cl=F(cos_i(j+1)[0],Q); h=F(j+1,400)
   N+=cl*cl*ex(48*(cl-1)-a*h-K,False)
  R+=N/Z
 return R/(1+R)
ratio=F(1006,1000)**2*F(1005,1000)*F(1278,1265)*F(1001,1000)**2

from math import isqrt,log,cosh
from itertools import product
def sqrt(x):return F(1+isqrt((x*10**16).__floor__()),10**8)
Nphys=F(2592,1295)
def drift(fs,f4,f5,ff):
 d=F(1,5)
 return d+2*sum(fs)+2*f4+d*f5+(2-d)*ff+Nphys*(2*sum(sqrt(f) for f in fs)+sqrt(4*f4+d*d*f5+(4-d*d)*ff))**2
def tick(x):return F((x*1000).__ceil__(),1000)
R=[F('.148'),F('.013'),F('.012'),F('.012')]
L=[F('.156'),F('.0432'),F('.04'),F('.041')]
for n in range(1,7):
 rr=F('.000990')*n
 a=drift(R,F('.0156'),F('.0322'),rr);a=tick(a)
 cr=tail(a,tick(F(log(cosh(float(a)*.255))+.0001)))
 f=[]
 for j in range(6):
  ll=F('.015768')+F('.000207')*(n-1) if j<n else F('.000207')*n
  b=drift(L,F('.0373'),F('.0845'),ll);b=tick(b)
  f.append(tail(b,tick(F(log(cosh(float(b)*.255))+.0001))))
 p=1-(1-(1-cr)*__import__('math').prod(1-x for x in f))/ratio
 print(n,float(a),float(p),flush=True)
