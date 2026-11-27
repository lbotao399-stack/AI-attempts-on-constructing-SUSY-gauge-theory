from fractions import Fraction as F
from math import isqrt,factorial
S=2**100
def up(a,b):return -(-a//b)
def bessel(x,upper):
 f=up if upper else lambda p,q:p//q
 t=s=S
 for k in range(1,96):
  t=f(t*x.numerator,x.denominator*k*(k+1));s+=t
 if upper:
  t=f(t*x.numerator,x.denominator*96*97)
  assert 2*x.numerator<x.denominator*97*98
  s+=2*t
 return s
def expx(x):
 a=sum(x**k/factorial(k) for k in range(24))
 return a,a+x**24/factorial(24)/(1-x/25)
def floor(v):return v.numerator//v.denominator
def ceil(v):return up(v.numerator,v.denominator)
n=131072
D0=D1=B0=B1=Bh=0
for j in range(n):
 a=F(2*j,n)-1;b=a+F(2,n)
 q=1-max(abs(a),abs(b))**2
 sl=isqrt(q.numerator*S*S//q.denominator)
 q=1-(min(abs(a),abs(b)) if not a<=0<=b else 0)**2
 su=isqrt(q.numerator*S*S//q.denominator)+1
 gl=bessel(416+160*a,False)**6; gu=bessel(416+160*b,True)**6
 D0+=gl*sl;D1+=gu*su
 B0+=gl*min(sl,S//4);B1+=gu*min(su,S//4)
 if a>=F(4,5):Bh+=gl*min(sl,S//4)
lb,ub,hb=F(B0,D1),F(B1,D0),F(Bh,D1)
print('root full',float(lb),float(ub),'high and bad',float(hb))
for ang in (46,48):
 el,eh=expx(F(2*ang,n))
 dl=floor(S/eh);du=ceil(S/el)
 g=h=S; b0=b1=d0=d1=0
 for j in reversed(range(n)):
  a=F(2*j,n)-1;b=a+F(2,n)
  q=1-max(abs(a),abs(b))**2
  sl=isqrt(q.numerator*S*S//q.denominator)
  q=1-(min(abs(a),abs(b)) if not a<=0<=b else 0)**2
  su=isqrt(q.numerator*S*S//q.denominator)+1
  d1+=h*su;b1+=h*min(su,S//4)
  g=g*dl//S;h=up(h*du,S)
  d0+=g*sl;b0+=g*min(sl,S//4)
 l,u=F(b0,d1),F(b1,d0)
 print('leaf at',ang,float(l),float(u))
 if ang==46:assert l>F(913,1000)
 if ang==48:assert u<F(923,1000)
assert hb>F(885,1000) and ub<F(891,1000)
pmin=F(885,1000)*(F(15,16)*F(913,1000))**6
pmax=F(891,1000)*(1-F(15,16)*(1-F(923,1000)))**6
print('actual W seven-star A bounds',float(pmin),float(pmax))
assert pmin>F(34,100) and pmax<F(58,100)
assert pmin>F(348,1000) and pmax<F(5684,10000)
u=F(63,1000); assert 4/F(639,10)<u and F(319,10)**2<32**2-4
assert 1-u+u*u/2-u**3/6>F(15,16)
print('PASS actual seven-variable Wilson star quotient bounds')
