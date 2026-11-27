from fractions import Fraction as F
from math import isqrt,factorial
S=2**100
def up(a,b):return -(-a//b)
def bessel(x,upper,deriv=False):
 f=up if upper else lambda p,q:p//q
 t=s=(S//2 if deriv else S)
 for k in range(1,96):
  t=f(t*x.numerator,x.denominator*k*(k+(2 if deriv else 1)));s+=t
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
EG=EB=EX=EC=0
for j in reversed(range(n)):
 a=F(2*j,n)-1;b=a+F(2,n)
 q=1-max(abs(a),abs(b))**2
 sqlo=isqrt((q.numerator*S*S)//q.denominator)
 q=1-(min(abs(a),abs(b)) if not a<=0<=b else 0)**2
 squp=isqrt((q.numerator*S*S)//q.denominator)+1
 B1=bessel(416+160*b,True)
 h1=hi*B1
 hd=bessel(416+160*a,False,True)
 lo=lo*gl//S;hi=up(hi*gu,S)
 h0=lo*bessel(416+160*a,False)
 # upper numerators in the same dyadic units S^3 as D.
 d2=2*(1-a)
 dist=isqrt(d2.numerator*S*S//d2.denominator)+1
 g=max(0,squp-S//4)
 EG+=up(h1*g*dist,S)
 EB+=up(h1*min(squp,S//4)*dist,S)
 EX+=up(h1*max(0,squp**3-(S//4)**3),3*S*S)
 EC+=up(hi*g*(2*B1*F(1)-(40+8*a)*hd).numerator,(2*B1*F(1)-(40+8*a)*hd).denominator)
 D0+=h0*sqlo;D1+=h1*squp
 N0+=h0*max(0,sqlo-S//4);N1+=h1*max(0,squp-S//4)
l,u=F(N0,D1),F(N1,D0)
print('exact true coupled-W one-column complement',float(l),float(u))
assert F(828,10000)<l<u<F(834,10000)

print("upper d_good d_bad x²_good cross d²",*[float(F(y,D0)) for y in (EG,EB,EX,EC)])
EG,EB,EX,EC=(F(y,D0) for y in (EG,EB,EX,EC))
assert EG<F(3091,100000) and EB<F(203125,1000000)
assert EX<F(8057,1000000) and EC<F(5573,1000000)
glow,ghigh=F(828,10000),F(834,10000)
Cmin=F(1161,10000); Amin=F(84,100)
assert F(3,2)*glow-F(8057,1000000)>Cmin
assert (1-ghigh)**2-F(1,10**30)>Amin
dA=F(242,1000); dC=F(452,1000)
assert EB<dA*Amin
assert dC*Cmin>EG and (dC*Cmin-EG)**2 > EC*ghigh
sq=F(283,200); assert sq*sq>2
Q=F(7271853635686,605630340747)
N=F(3940570125338,605630340747)
zlo=F(693147180559,10**12)
for chord,mlow,Klow,Dlow,Khi in ((dA,F(24943,1000),F(1595,100),F(1554,100),7700),(dC,F(2316,100),F(1406,100),F(11676,1000),8563)):
 assert 27-sq*Q*chord/2>mlow
 assert sum(zlo**(2*k)*mlow**k/factorial(2*k) for k in range(12))>Klow
 assert (20-2*sq*N*chord)*(1-F(1,10**30)/(1-ghigh)**2)>Dlow
 assert 11171*(1-Dlow/50)<Khi
al=F(39,50)*F(1595,100)*Amin
au=F(25,24)*7700*(1-Cmin)
cl=F(39,50)*F(1406,100)*Cmin
cu=F(25,24)*8563*(1-(1-ghigh)**2)
assert al/(al+cu)>F(72,10000)
assert cl/(cl+au)>F(179,1000000)
print('PASS joint native Wilson cross moment, distinct event-conditioned Kbar bounds, .0072 < p < 1-.000179')
