from fractions import Fraction as F
from itertools import product
# Exact one-address vs distinct address algebra; even scalar diagnostic only.
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return a*e,a*f+b*e,a*g+c*e,a*h+b*g+c*f+d*e
def prodv(xs):
 r=F(1)
 for x in xs:r*=x
 return r
vs=[(F(0),F(2),F(1),F(4)),(F(2),F(-1),F(0),F(7)),(F(1),F(1),F(1),F(0))]
n=0
for k in range(8):
 for xs in product(vs,repeat=k):
  out=(F(1),F(0),F(0),F(0))
  for x in xs:out=mul(out,x)
  same=sum(x[3]*prodv(z[0] for i,z in enumerate(xs) if i!=j) for j,x in enumerate(xs))
  distinct=sum(x[1]*y[2]*prodv(z[0] for i,z in enumerate(xs) if i not in (j,l)) for j,x in enumerate(xs) for l,y in enumerate(xs) if j!=l)
  assert out[3]==same+distinct
  n+=1
print("PASS actual coefficient grammar diagnostics",n)
