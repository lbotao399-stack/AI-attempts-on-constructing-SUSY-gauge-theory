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
def sqrt(x):return F(1+isqrt((x*10**16).__floor__()),10**8)
N=F(2592,1295)
def drift(ff,fg,r):
 return F(1,5)+2*sum(ff)+2*r*fg+N*(2*sum(sqrt(f) for f in ff)+2*r*sqrt(fg))**2
fL=list(map(F,('.156','.0432','.04','.041','.0373')))
fR=list(map(F,('.148','.013','.012','.012','.0156')))
for r in map(F,('.02','.04','.06','.08','.10','.125','.15','.2','.25','.3')):
 a=drift(fL,F('.0845'),r);b=drift(fR,F('.0322'),r)
 def tick(x):return F((x*1000).__ceil__(),1000)
 a,b=tick(a),tick(b)
 ka,kb=tick(F(log(cosh(float(a)*.255))+0.0001)),tick(F(log(cosh(float(b)*.255))+0.0001))
 c,e=tail(a,ka),tail(b,kb)
 hi=1-(1-(1-c)**6*(1-e))/ratio
 print(r, a,b,ka,kb,float(hi),flush=True)
