from fractions import Fraction as F
from math import factorial
S=2**78
def ceil(n,d):return -(-n//d)
a=F(239,2000);b=F(1337,10**6)
assert F(1,8)-a>F(1,384)-b>0
assert a>2*b*31
def zlo(x):
 t=s=S
 for j in range(1,20):
  t=t*x.numerator//(x.denominator*j*(j+1));s+=t
 return s
def exp_hi(x):
 t=s=S
 for j in range(1,33):
  t=ceil(t*x.numerator,x.denominator*j);s+=t
 t=ceil(t*x.numerator,x.denominator*33)
 assert 2*x<34
 return s+2*t
for k in range(1024,31*1024):
 x=F(k,1024); y=F(k+1,1024)
 assert zlo(x/4)>exp_hi(a*y-b*y*y)
zl=F(693147180559,10**12);zu=F(693147180560,10**12)
assert (8*zu)**2<31
coeff=4*a*zl**2-88*b*zu**4
print(float(coeff))
for m,L in ((F(24943,1000),156),(F(2316,100),108)):
 v=sum((coeff*m)**j/factorial(j) for j in range(30))
 print(float(v))
 assert v>L
al=F(39,50)*F(84,100)*156
cl=F(39,50)*F(1161,10000)*108
au=F(25,24)*F(8839,10000)*7700
cu=F(25,24)*(1-(1-F(834,10000))**2)*8563
p=al/(al+cu);c=cl/(cl+au)
print(float(p),float(c))
assert p>F(66,1000) and c>F(137,100000)
target=F(99,1)*cl/(F(25,24)*F(8839,10000))
need=au/(99*F(39,50)*F(1161,10000))
assert F(1051)<target<F(1052) and F(790)<need<F(791)
print('PASS finite directed log envelope, actual native odds .066 < p < .99863; .99 gate still open')
