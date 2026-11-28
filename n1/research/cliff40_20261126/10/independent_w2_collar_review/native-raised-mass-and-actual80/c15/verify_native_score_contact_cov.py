from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256,sha1
from itertools import product
from math import factorial
p=Path(__file__).resolve().parent
for f,blob in [('Block.lean','b5b53828c5fb3fe94e1a69a4b0a24625371290ad'),('Patch.lean','1ba0ee683120d9355e9501b8139a31e8b8b752b8')]:
 b=(p/f).read_bytes()
 assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==blob
b=(p/'Block.lean').read_bytes()
assert b'V b * (Q b)\xe2\x81\xbb\xc2\xb9' in b and b'S.likelihood U t * S.noise' in b
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def co(x):return (x[0],-x[1],-x[2],-x[3])
def cj(x):return mul(mul(I,x),co(I))
def neg(x):return tuple(-t for t in x)
O=(1,0,0,0);I=(0,1,0,0);J=(0,0,1,0);K=(0,0,0,1)
assert [cj(x) for x in (O,I,J,K)]==[O,I,neg(J),neg(K)]
# Exact real quadratic polarization on ALL quaternion coordinate basis monomials.
for v,w in product((O,I,J,K),repeat=2):
 assert mul(cj(v),co(cj(w)))[0]==mul(v,co(w))[0]
 assert mul(mul(J,cj(v)),co(cj(w)))[0]==-mul(mul(J,v),co(w))[0]
assert mul(mul(J,I),co(K))[0]==-1
coarse=set(product((0,3),repeat=4));e=(0,1,0,0);eh=(0,1,1,0)
assert not ({e,eh}&coarse)
# Original pair's two charged indices j,k each pick up -1; actual spin unaffected.
assert cj(J)[2]*cj(K)[3]==1
# Covariance using original pointwise moving-Q operator bound and literal score.
s=p/'verify_native_q_contact_bound.py';e={'__file__':str(s)};exec(compile(s.read_bytes(),str(s),'exec'),e)
dc=e['dc']
def el(x,n=12):return sum(x**j/factorial(j) for j in range(n))
assert el(F(694,1000))>2
assert dc*F(694,1000)<F(281,1000)
# Sharper angle-agnostic native pair effective score for a co-moving source pair.
# F'_noise(s) = (z^2/4) sum_n (z^2 s/4)^n /(n!(n+2)!).
# 0<=s<=4 and z<.7; remainder continued with monotonically bounded ratio.
x=F(49,100)
T=[x**n/(factorial(n)*factorial(n+2)) for n in range(9)]
Fp=F(49,400)*(sum(T[:-1])+T[-1]/(1-x/F(9*11)))
eta=F(1,10**5)
R=F(1415,1000)
assert (R-2*eta)**2>2
Eff=2*R*Fp
assert Fp<F(73,1000) and Eff<F(207,1000) and Eff*dc<F(84,1000)
print('PASS exact parity of full native weights / ordered original Q mark / transverse score; true score can be -z')
print('PASS raw arbitrary unit angle bound and co-moving root-averaged bound',float(dc*F(694,1000)),float(Eff),float(Eff*dc))
