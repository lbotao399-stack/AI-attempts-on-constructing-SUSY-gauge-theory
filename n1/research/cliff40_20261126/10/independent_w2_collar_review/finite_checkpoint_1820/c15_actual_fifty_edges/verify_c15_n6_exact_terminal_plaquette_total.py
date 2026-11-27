from fractions import Fraction as F
from math import factorial
N=20
def enclosure(j):
    def term(n):
        if 2*n<j:return F(0)
        return F(factorial(2*n),factorial(2*n-j)*4**n*factorial(n)*factorial(n+1))
    a=sum(term(n) for n in range(N))
    # For j<=2, factorial derivative multiplier grows by <=2 after n=20.
    assert j<=2 and 2*F(1,4*(N+1)*(N+2))<F(1,2)
    return a,a+2*term(N)
(z0,z1),(d0,d1),(dd0,dd1)=[enclosure(j) for j in range(3)]
m0,m1=d0/z1,d1/z0
v0,v1=dd0/z1-m1*m1,dd1/z0-m0*m0
assert v0>0
assert F(1229,100000)<4*m0**3*v0<4*m1**3*v1<F(1230,100000)
assert F(283,100000)<m0*m0*v0*v0<m1*m1*v1*v1<F(284,100000)
assert F(1,4)**4==F(1,256)
ids=((0,1),(4,2),(2,1),(0,2))
assert len(set(ids))==4 and 4*2**4==64
print("original terminal plaquette jets: d/dz in (0.01229,0.01230), each mixed pair in (.00283,.00284)")
