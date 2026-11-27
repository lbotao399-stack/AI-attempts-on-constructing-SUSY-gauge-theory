from fractions import Fraction as F
from math import factorial
from itertools import product

r,s,z,eps=F(3,5),F(4,5),F(1),F(1)
w=(F(0),F(0),F(4,5))
a=(F(0),F(0),F(1))
# Degree ≤3 normalized spherical moments; antipodal coordinate axes integrate these exactly.
axes=tuple(tuple(F(sign if j==i else 0) for j in range(3))
    for i,sign in product(range(3),(-1,1)))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mean(f): return sum(f(n) for n in axes)/len(axes)
def V(n):return tuple(s*x for x in n)
def k(n): return (1+eps*dot(w,V(n)))/2
def S(n): return -z*dot(a,V(n))
assert mean(k)==F(1,2)
assert mean(lambda n:k(n)*S(n))/mean(k)==-F(64,375)
assert mean(lambda n:k(n)*S(n)**2)/mean(k)==F(16,75)
assert mean(lambda n:dot(a,V(n)))==0
# Full Haar z*H_z=3*r_z, term-by-term unnormalized power series.
# r has Catalan moments /4^n; Z'=E[r*exp(zr)].
def M(n): return F(factorial(2*n),4**n*factorial(n)*factorial(n+1))
for n in range(12):
    assert (M(n)-M(n+1))/factorial(2*n)==3*M(n+1)/factorial(2*n+1)
print("class accepted mass 1/2; score and squared score:",-F(64,375),F(16,75))
print("full-Haar K-score and moving mask cancel term by term")
