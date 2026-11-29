from fractions import Fraction as F
from itertools import product
def trial(d,r,cos):
    cube=list(product(range(1,2*r),repeat=d))
    def f(x):
        return prod(min(z,2*r-z) if 0<z<2*r else 0 for z in x)
    mass=sum(f(x)**2 for x in cube)
    e=F(0)
    for j in range(d):
        lo=list(range(1,2*r)); lo.insert(0,0)
        ranges=[range(1,2*r)]*d; ranges[j]=lo
        for x in product(*ranges):
            y=list(x); y[j]+=1
            a,b=f(x),f(y)
            c=cos if a*b else F(-1)
            e+=F(a*a+b*b-2*a*b*c,2)
    return e/mass
def prod(a):
    b=1
    for x in a: b*=x
    return b
n=0
for d in range(1,5):
  for r in range(1,5):
    a=F(3*d,2*r*r+1)
    assert trial(d,r,F(1))==a
    for c in (F(1),F(3,5),F(12,13),F(0)):
      # Constant color section. Adjacent profiles are nonnegative.
      # Cruder squared bound follows from the exact cross term.
      e=trial(d,r,c)
      assert a<=e<=a+d*(1-c)
      n+=1
assert F(12,2*125**2+1)<F(1,2592)<F(12,2*124**2+1)
print(f"{n} exact rational lattice-energy checks; r=125 passes the fixed scale cutoff")
