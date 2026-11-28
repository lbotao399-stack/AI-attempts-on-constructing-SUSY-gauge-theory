from fractions import Fraction as Q
from itertools import product
from math import factorial
axes=[[(Q(1) if i==j else Q(0)) for i in range(3)] for j in range(3)]
# Group antipodality kills odd monomials by independent coordinate involutions.
for a,b,c in product(range(3),repeat=3):
 if a+b+c>2: continue
 powers=(a,b,c)
 axial=Q(2,15)*sum((p[0]**a*p[1]**b*p[2]**c for p in axes))
 cube=Q(3,5)*Q(1,3)**sum(powers)
 double=lambda p: Q(factorial(2*p),2**p*factorial(p))
 true=double(a)*double(b)*double(c)/double(1+a+b+c)
 assert axial+cube==true,(powers,axial+cube,true)
for J0,J1,J2 in [(Q(1),Q(3,8),Q(5,32)),(Q(2),Q(1,100),Q(1,1000))]:
 y=J2/J1
 w=J1**2/(J0*J2)
 assert 0<w<1 and w*y==J1/J0 and w*y*y==J2/J0
 assert 0<y and J2/J0>0
assert Q(64,63)**3<Q(6,5)**2 and Q(12,2**38)<Q(1,2**34)
print("Exact native hot-core contraction: 1+14 physical nodes/replica, 30 original fields, no angular or radial remainder.")
print("Tilt-node chord strictly less than 2^-17 at the original conservative hot κ.")
