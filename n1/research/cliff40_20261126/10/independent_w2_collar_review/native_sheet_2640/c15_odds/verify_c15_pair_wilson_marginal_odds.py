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
n=65536
el0,eh0=expx(F(80,n))
# express e^(40(y−1)) = (e^(−80/n))^(n−j) with geodesic-independent uniform y.
gl=floor(S/eh0);gu=ceil(S/el0)
lo=hi=S
D0=D1=N0=N1=0
for j in reversed(range(n)):
 a=F(2*j,n)-1;b=a+F(2,n)
 q=1-max(abs(a),abs(b))**2
 sqlo=isqrt((q.numerator*S*S)//q.denominator)
 q=1-(min(abs(a),abs(b)) if not a<=0<=b else 0)**2
 squp=isqrt((q.numerator*S*S)//q.denominator)+1
 h1=hi*bessel(416+160*b,True)
 lo=lo*gl//S;hi=up(hi*gu,S)
 h0=lo*bessel(416+160*a,False)
 D0+=h0*sqlo;D1+=h1*squp
 N0+=h0*max(0,sqlo-S//4);N1+=h1*max(0,squp-S//4)
l,u=F(N0,D1),F(N1,D0)
print('exact true coupled-W one-column complement',float(l),float(u))
assert F(828,10000)<l<u<F(834,10000)
pbad=(1-F(834,10000))**2
assert pbad-F(1,10**30)>F(84,100)
assert 1-F(828,10000)==F(9172,10000)
Q=F(7271853635686,605630340747)
N=F(3940570125338,605630340747)
sq=F(283,200)
assert sq*sq>2
assert (sq*Q/2)**2*F(3,40)/F(84,100)<(27-F(2446,100))**2
z=F(693147180559,10**12)
assert sum(z**(2*k)*F(2446,100)**k/factorial(2*k) for k in range(12))>F(154,10)
assert (2*sq*N)**2*F(3,40)/F(84,100)<(20-F(14491,1000))**2
assert F(14491,1000)*(1-F(1,10**30)/pbad)>F(1449,100)
assert 11171*(1-F(1449,5000))<7940
Alo=F(39,50)*F(154,10)*F(84,100)
Ahi=F(25,24)*7940*F(9172,10000)
Clo=F(39,50)*10*F(828,10000)
Chi=F(25,24)*10702*(1-pbad)
assert Alo/(Alo+Chi)>F(56,10000) and Clo/(Clo+Ahi)>F(85,1000000)
print('PASS actual weighted neighboring probability .0056 < p < 1−.000085')
