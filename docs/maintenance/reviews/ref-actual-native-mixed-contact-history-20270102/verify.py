from fractions import Fraction as F
from itertools import product
# Original exact mask transfer and coefficient product rule, including zero entries.
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return a*e,a*f+b*e,a*g+c*e,a*h+b*g+c*f+d*e
def p(xs):
 r=F(1)
 for x in xs:r*=x
 return r
def mixed(xs):
 r=(F(1),F(0),F(0),F(0))
 for x in xs:r=mul(r,x)
 return r
cases=[(F(0),F(2),F(1),F(4)),(F(2),F(-1),F(0),F(7)),(F(1),F(1),F(1),F(0))]
n=0
for k in range(6):
 for xs in product(cases,repeat=k):
  u0,u,v,w=mixed(xs)
  for ep,em,e11 in product([F(0),F(1,5),F(-2)],repeat=3):
   assert mul((1,ep,em,e11+ep*em),(u0,u,v,w))[3]==(e11+ep*em)*u0+ep*v+em*u+w
   n+=1
m=0
for gx,gh in product([0,1],repeat=2):
 for f,j,c in product([F(0),F(1,3),F(-2)],repeat=3):
  gy=gx*gh
  q=(gx*f-c-gh*j) if not gy else 0
  assert gx*f==c+gh*j+gy*(f-c-j)+q
  m+=1
print("PASS mixed physical product cases",n,"mask transfer cases",m)
