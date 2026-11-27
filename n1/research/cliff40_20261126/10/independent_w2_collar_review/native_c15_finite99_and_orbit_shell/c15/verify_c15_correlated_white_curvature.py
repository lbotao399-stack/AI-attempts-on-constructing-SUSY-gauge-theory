from fractions import Fraction as F
from math import factorial,isqrt
S=2**80
L=2**330
# Fixed dyadic upper arithmetic except the one-time exact positive series.
def ceil(a,b):return -(-a//b)
def UP(a,Q):return ceil(a.numerator*Q,a.denominator)
def expp(u,n=60):
    base=sum(u**j/factorial(j) for j in range(n))
    term=u**n/factorial(n)
    return base,base+term/(1-u/(n+1))
zupper=F(693147180560,10**12)
lam=2*zupper; a=F(17,200); C=F(229,1000); c=F(327,500)
assert 4*a*lam*lam<c and expp(32*a*lam*lam+8*C)[1]<1164
# x bins; x-density sqrt(1-x²)*2/pi, using pi>3.14.
nx=512; nt=32; cut=100
weights=[]
for j in range(nx):
 x=F(2*j,nx)-1; y=x+F(2,nx)
 v=min(abs(x),abs(y))
 if x<=0<=y:v=0
 q=1-v*v
 m=isqrt(q.numerator*S*S//q.denominator)+1
 expupper=1/expp(c*(1+x),24)[0]
 w=F(100,157)*F(2,nx)*F(m,S)*expupper
 weights.append((UP(w,S),c*(1+y)))
exL,exH=expp(F(1,nt),30)
G=UP(1/exL,L)
mlo=L//1*exH.denominator//exH.numerator
g=L
def bessel(w):
 s=t=S
 for k in range(1,40):
  t=ceil(t*w.numerator,w.denominator*k*(k+1));s+=t
 t=ceil(t*w.numerator,w.denominator*40*41)
 assert w.numerator*2 < w.denominator*41*42
 return s+2*t
# Lower exponential polynomial fixed point at a scalar argument.
def explower(w):
 s=t=S
 for k in range(1,32):
  t=t*w.numerator//(w.denominator*k);s+=t
 return s
for i in range(31*256):
 lo=F(i,1024);hi=F(i+1,1024)
 assert bessel(hi) < explower(C+4*a*lo - F(6,10000)*(4*lo-F(1417,100))**2)
B=0
for i in range(cut*nt):
 hi=F(i+1,nt)
 h=sum(ceil(a*bessel(b*hi),S) for a,b in weights)
 # Gamma(2,1) density t e^-t, max guaranteed by hi*exp(-lo).
 mass=(i+nt)*L-(i+1+nt)*mlo
 assert mass>0
 B+=ceil(g*mass*h**4,nt*L*S**4)
 g=ceil(g*G,L)
# t>=100: Bessel≤exp, its maximum in ell≤2 yields exp(-8c+8 sqrt(2ct)).
# sqrt(2c*100)<11.44, slope of 8 sqrt(2ct) less than .46, so
# residual Gamma tail <= exp(-13.712) * (100/.54+1/.54²) < .00022.
assert 2*c*100 < F(1144,100)**2 and 8*F(1144,100)/(2*100)<F(46,100)
assert 100+8*c-8*F(1144,100)>F(137,10)
e=expp(F(137,10),50)[0]
assert (100/F(54,100)+1/F(54,100)**2)/e<F(22,10**5)
U=F(B,L)+F(22,10**5)
zlo=F(693147180559,10**12); rl=(2*zlo)**2; ru=(2*zupper)**2
center=F(1417,100);kap=F(6,10000)
assert ru<31 and a>2*kap*(31-center)
A=6*rl**2; B1=12*rl; C1=4*rl-center
varlow=A+C1**2-(A-B1*C1)**2/(A+B1**2)-992*(ru-rl)
assert 8*varlow>F(879,10)
ymax=2267
assert 8*max(center,31-center)**2<ymax
assert 1-1/expp(kap*ymax)[0]>F(32,100000)*ymax
assert U*1164<10326
assert 10326*(1-F(32,100000)*F(879,10))<10036
# Genuine Q4 opposite groups: each black neighborhood meets four disjoint opposite pairs.
for v in range(16):
 if v.bit_count()%2==0:continue
 w=[v^(1<<j) for j in range(4)]
 assert len({min(x,x^15) for x in w})==4
# Check uniform direct Bessel edge log derivative in squared coupling.
for j in range(493):
 x=F(j,1024);y=x+F(1,1024)
 d=sum(x**k/F(factorial(k)*factorial(k+2)) for k in range(8))
 assert d>4*F(115,1000)*F(bessel(y),S)
assert ru/4<F(493,1024)
g=F(115,1000)*zlo**2
rr=(1-1/expp(4*g)[0])/4
sec=(1-(1-2*rr)**8)/16
assert sec>F(3539,100000)
assert 10036*(1-sec*F(7429,1000))<7400
assert 10036*(1-sec*F(8272,1000))<7100
al=F(348,1000)*46;cl=F(4316,10000)*55
au=F(5684,10000)*F(142,100)*7400
cu=F(652,1000)*F(142,100)*7100
assert al/(al+cu)>F(242,100000) and cl/(cl+au)>F(395,100000)
print('PASS exact correlated white curvature, radial pair conditions, and true seven-star improved odds',float(U*1164))
