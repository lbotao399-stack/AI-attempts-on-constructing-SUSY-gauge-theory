from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import factorial
import hashlib
d=Path(__file__).resolve().parent
for f,sha in (
 ('verify_c15_paired_outer_winding.py','0a6a56202b78938dec03977140db62699b04fe8b318890dd23e049cf8cf5f4e8'),
 ('verify_c15_native_mark_trace_parity.py','11b46577794884ff98b7459a4cb79e9d282e47c01ce5bafa461418454f0a73ef'),
 ('verify_c15_seven_weighted_strict.py','1a18a6c5a78d10235bc3eebfbff6c953b4056d2f830e50b0228828972a224563')):
 assert hashlib.sha256((d/f).read_bytes()).hexdigest()==sha
Q=[(v,j) for v in range(16) for j in range(4)]
mark=[(v,1) for v in (0,1)]
kept={q for v,j in mark for q in ((v,j),(v^(1<<j),j))}
assert len(Q)==64 and len(kept)==4 and len(set(Q)-kept)==60
assert len({v for v,j in kept})==4
I=(1,0,0,0);T=(0,0,0,1)
bas=tuple(tuple(int(i==j) for i in range(4)) for j in range(4))
def mul(p,q):
 a,b,c,d=p;e,f,g,h=q
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def mat(l,r):return tuple(mul(mul(l,b),r) for b in bas)
for r,s in product(bas,repeat=2):
 X,Y=mat(T,r),mat(I,s)
 assert sum((a+b)**2 for u,v in zip(X,Y) for a,b in zip(u,v))==8
def es(x):
 a=sum(x**k/factorial(k) for k in range(28))
 return a,a+x**28/factorial(28)/(1-x/29)
def zsq(x):
 a=sum(x**k/F(factorial(k)*factorial(k+1)) for k in range(18))
 return a,a+x**18/F(factorial(18)*factorial(19))/(1-x/(19*20))
zl,zu=F(693147180559,10**12),F(693147180560,10**12)
low=zsq(zl*zl/2)[0]**2
up=((1+zsq(zu*zu)[1])/2)**2
assert F(1265,1000)<low<up<F(1278,1000)
assert es(4*zu*F(1,10**5))[1]<F(1001,1000)
w0=F(1,10)+F(102,1000)/F(776,1000)
w1=F(1,10)+F(279,10000)/F(776,1000)
for r,l,L in ((F(140,1000),F(187,1000),F(72,100)),(F(124,1000),F(151,1000),F(74,100))):
 r=F(1006,1000)*r+F(1,1000);l=F(1006,1000)*l+F(1,1000)
 q=F(138,1000)+w0*r+6*w1*l
 assert 1/es(q)[1]>L
Alo=F(345,1000)*F(72,100)*F(1265,1000)/F(1001,1000)
Clo=F(429,1000)*F(74,100)*F(1265,1000)/F(1001,1000)
Aup=F(572,1000)*F(142,100)*F(115,100)*F(1278,1000)*F(1001,1000)
Cup=F(656,1000)*F(142,100)*F(115,100)*F(1278,1000)*F(1001,1000)
assert Alo/(Alo+Cup)>F(186,1000)
assert Aup/(Aup+Clo)<F(749,1000)
print('PASS exact four native marked labels, 60 unrestricted Haar marginals, .186<p<.749')
