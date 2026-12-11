from fractions import Fraction as Q
from itertools import product
n=0
for p in product(range(-2,3),repeat=4):
 r2=sum(x*x for x in p)
 assert sum((r2+x*x) for x in p)==5*r2
 assert sum((r2+x*x)**2 for x in p)==6*r2*r2+sum(x**4 for x in p)
 n+=1
m=0
for a,t in product([Q(1,36),Q(1,125),Q(1,108)],[Q(50),Q(75),Q(132),Q(342)]):
 alpha2=1/(a*a*t**3)
 assert alpha2*t**3*a**2==1 and alpha2*t**2*a**2==1/t
 assert alpha2*t**4*a**4==a**2*t
 m+=1
print(f'whole-symbol quartic+quadratic fixtures={n}; true-scaled coefficients={m}')
