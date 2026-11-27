from fractions import Fraction as F
from math import factorial
from functools import lru_cache
Q=10**18
STEP=400
LAST=1257
def dn(x):return (x*Q).__floor__()
def up(x):return (x*Q).__ceil__()
def muld(a,b):return a*b//Q
def mulu(a,b):return -((-a*b)//Q)
@lru_cache(None)
def cos_i(j):
 x=F(j,STEP)
 s=sum((-1)**n*x**(2*n)/factorial(2*n) for n in range(19))
 e=x**38/factorial(38)
 return dn(s-e),up(s)
@lru_cache(None)
def trig():
 def sinc(x):
  S=sum((-1)**n*x**(2*n+1)/factorial(2*n+1) for n in range(19))
  return S-x**39/factorial(39),S
 assert sinc(F(LAST-1,STEP))[0]>0 and sinc(F(LAST,STEP))[1]<0
 # Uses 3<pi<4 and uniqueness of sine zero there; the endpoint floor/ceiling above isolate it.
 ret=[]
 for j in range(LAST):
  lo,hi=cos_i(j+1)[0],cos_i(j)[1]
  if j+1==LAST:lo=-Q
  a=max(abs(lo),abs(hi))
  b=0 if lo<=0<=hi else min(abs(lo),abs(hi))
  slo=max(0,Q-mulu(a,a));shi=min(Q,Q-muld(b,b))
  vhi=min(4*Q,2*(Q-lo))
  ret.append((lo,hi,slo,shi,vhi))
 return ret
def exp_int(q,upper):
 if q<0:
  v=exp_int(-q,not upper)
  assert v>0
  return (Q*Q+v-1)//v if upper else Q*Q//v
 x=F(q,Q*1024)
 assert x<F(1,4)
 s=sum(x**j/factorial(j) for j in range(11))
 if upper:s+=x**11/factorial(11)/(1-x/12)
 v=up(s) if upper else dn(s)
 for _ in range(10):v=mulu(v,v) if upper else muld(v,v)
 return v
def check_exp0():
 assert exp_int(0,False)==Q and exp_int(0,True)==Q
 assert F(271828182845904,10**14)*Q<exp_int(Q,False)<exp_int(Q,True)<F(271828182845906,10**14)*Q
check_exp0()
@lru_cache(None)
def radial_raw(s,a):
 # s exact positive radial concentration lower; a exact radial perturbation upper.
 assert s>=0 and a>=0
 cells=trig()
 den=0; n=0; nu=[]
 for j,(cl,ch,sl,sh,vc) in enumerate(cells):
  el=F(s)*(F(cl,Q)-1)+F(a*j,STEP)
  eh=F(s)*(F(ch,Q)-1)+F(a*(j+1),STEP)
  if j+1<LAST:den+=muld(sl,exp_int(dn(el),False))
  u=mulu(sh,exp_int(up(eh),True))
  n+=mulu(u,vc);nu.append((vc,u))
 assert den>0
 return F(n,den),nu,den
def radial(s,a,t=None):
 # Round outward to reusable monotone influence knots.
 s=F((s*1000).__floor__(),1000);a=F((a*1000).__ceil__(),1000)
 mu,c,den=radial_raw(s,a)
 if t is None:return min(F(4),mu)
 return min(F(1),F(sum(w for z,w in c if F(z,Q)>=t*t),den))
