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
nx=256; nt=16; cut=192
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
G=UP(1/expp(F(1,nt),30)[0],L)
g=L
def bessel(w):
 s=t=S
 for k in range(1,64):
  t=ceil(t*w.numerator,w.denominator*k*(k+1));s+=t
 t=ceil(t*w.numerator,w.denominator*64*65)
 assert w.numerator*2 < w.denominator*65*66
 return s+2*t
# Lower exponential polynomial fixed point at a scalar argument.
def explower(w):
 s=t=S
 for k in range(1,32):
  t=t*w.numerator//(w.denominator*k);s+=t
 return s
for i in range(8*1024):
 lo=F(i,1024);hi=F(i+1,1024)
 assert bessel(hi) < explower(C+4*a*lo)
B=0
for i in range(cut*nt):
 hi=F(i+1,nt)
 h=sum(ceil(a*bessel(b*hi),S) for a,b in weights)
 # Gamma(2,1) density t e^-t, max guaranteed by hi*exp(-lo).
 B+=ceil(g*(i+1)*h**4,nt**2*S**4)
 g=ceil(g*G,L)
U=F(B,L)+F(388,2**32)
assert U*1164<11171
assert U*1164<11171
from pathlib import Path
import hashlib
from math import factorial
p=Path(__file__).resolve().parent/'verify_c15_native_pair_event_k2.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='e19976b1fe9b295bab9fe4a056d5bf8a4c1a40d5c06732beec3c4d0d51391f68'
en={}
exec(compile(p.read_text(),p.name,'exec'),en)
special=[(c,a0) for c in en['css'] for a0 in range(4) if a0==0 or (a0==1 and c[2:]==(0,0))]
assert len(special)==20
Fsp,Nsp=[sum(en['edge'](c,a0,i,n) for c,a0 in special for i in en['cut']) for n in (False,True)]
assert Fsp==F(212805522622,67292260083)
assert Nsp==F(3940570125338,605630340747)
sq2=F(283,200); assert sq2*sq2>2
assert 20-4*sq2*Fsp>F(21,10)
assert (2*sq2*Nsp)**2*F(3,40)/F(2624,10000)<(20-F(101,10))**2
assert F(101,10)*(1-F(1,10**30)/F(21,80))>10
zl=F(693147180559,10**12); l=40*a*zl**2
assert sum(l**k/factorial(k) for k in range(15))>5
assert 11171*F(4,5)<8937 and 11171*(1-F(21,500))<10702
Alo=F(39,50)*F(133,10)*F(2624,10000)
Ahi=F(25,24)*8937
Clo=F(39,50)*10*F(3,25)**3/9*160*F(32,87)**6
Chi=F(25,24)*10702*(1-F(21,80))
assert Alo/(Alo+Chi)>F(1,2**12) and Clo/(Clo+Ahi)>F(1,2**24)
print('PASS true event-conditioned marked/temporal attenuation, strict upper on both native event weights',float(U*1164))
