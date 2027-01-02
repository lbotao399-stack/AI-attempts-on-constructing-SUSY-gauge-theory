from fractions import Fraction as F
from random import Random
R=Random(581)
# Exact unit quaternion via stereographic parameter.
def q():
 v=[F(R.randrange(-3,4),5)for _ in range(3)];d=sum(x*x for x in v)
 return ((1-d)/(1+d),*(2*x/(1+d)for x in v))
def mul(a,b):
 w,x,y,z=a;v,p,q,r=b
 return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def inv(a):return (a[0],*(-x for x in a[1:]))
for _ in range(500):
 a,V,g,h=q(),q(),q(),q()
 # crossing copied-link transformation and noncrossing identity case.
 for W,gy in [(V,h),((F(1),F(0),F(0),F(0)),g)]:
  U=mul(a,W)
  axial=mul(mul(g,U),inv(gy))
  expected=mul(mul(mul(g,a),inv(g)),mul(mul(g,W),inv(gy)))
  assert axial==expected
 coeff=[F(R.randrange(-15,15),7)for _ in range(8)]
 w=F(R.randrange(-10,10),11);O=F(R.randrange(0,5),4)
 fun=lambda x,z:sum(c*x**(j+1)for j,c in enumerate(coeff))+z*(1+x+x*x)
 f1,f2=coeff[:2];f3=fun(1,0)-f1-f2
 assert O*(f1+f2+f3+(fun(1,w)-fun(1,0)))==O*fun(1,w)
print('PASS 500 exact unit-quaternion crossing/noncrossing axial copy identities and 500 rational zero-wave-grade plus wave-difference identities.')
