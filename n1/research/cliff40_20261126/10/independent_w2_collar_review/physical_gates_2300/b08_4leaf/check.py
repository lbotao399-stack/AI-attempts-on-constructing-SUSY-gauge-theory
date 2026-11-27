from fractions import Fraction as F
from itertools import product,combinations
from math import factorial
def leaf(i,j,a,b):
 x=[0,0,0];e=set()
 for k,s in ((i,a),(j,b),(i,-a),(j,-b)):
    if s<0:x[k]-=1
    e.add((tuple(v%6 for v in x),k))
    if s>0:x[k]+=1
 assert x==[0,0,0] and len(e)==4
 return frozenset(e)
assert len({leaf(i,j,a,b) for i,j in combinations(range(3),2) for a,b in product((-1,1),repeat=2)})==12
# At each overlap, Haar second moment is delta_ab/4. The native leaf coefficient is 1/2.
plane=4*F(1,2)**2*F(1,4)
assert plane==F(1,4)
C=2*3*3*plane
assert C==F(9,2)
def bessel(n):
 x=F(4);t=[x**(2*k+n)/(factorial(k)*factorial(k+n)) for k in range(42)]
 r=F(16,42*(42+n))
 return sum(t[:-1]),sum(t[:-1])+t[-1]/(1-r)
a,b=bessel(1),bessel(2)
lo,hi=F(1,4)*(b[0]/a[1])**4,F(1,4)*(b[1]/a[0])**4
v=(C*(lo-hi**5)/(1+2*hi**6),C*(hi-lo**5)/(1+2*lo**6))
assert F(506,1000)<v[0]<=v[1]<F(507,1000)
print('PASS original 12 leaf supports, Haar contractions, signed reduced AP block',*[float(x) for x in v])
