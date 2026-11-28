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
cf=tail(F(25,2),F(5,2));cr=tail(F(32,5),F(1))
print(float(cf),float(cr),float(1-(1-(1-cf)**6*(1-cr))/ratio))
