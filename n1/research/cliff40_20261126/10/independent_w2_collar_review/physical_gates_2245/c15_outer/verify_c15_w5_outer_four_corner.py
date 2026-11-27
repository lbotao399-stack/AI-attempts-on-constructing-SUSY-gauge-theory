from fractions import Fraction as F
from itertools import product
x=F(1,18)
# Integral representation: atanh(x) < x/(1-x^2).
assert x/(1-x*x)<F(1,17)
r={(a,b):(-1)**(a+b) for a,b in product((0,1),repeat=2)}
assert r[1,1]+r[0,0]-r[1,0]-r[0,1]==4
# Two disjoint local factor perturbations on an exact correlated conditional law.
w={(0,0):F(3,8),(0,1):F(1,8),(1,0):F(1,8),(1,1):F(3,8)}
E=lambda f:sum(p*f(x,y) for (x,y),p in w.items())
a=lambda x,y:1+x
b=lambda x,y:1+y
ab=lambda x,y:a(x,y)*b(x,y)
assert E(ab)-E(a)*E(b)==F(1,8)
assert E(ab)/(E(a)*E(b))==F(19,18)
print("PASS exact common-plaquette mixed oscillation and disjoint-factor ratio")

