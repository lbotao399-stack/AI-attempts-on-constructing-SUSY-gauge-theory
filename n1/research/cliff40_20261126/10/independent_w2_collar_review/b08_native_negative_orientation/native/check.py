from fractions import Fraction as F
from math import factorial
N=36;Vs=N**3;V=N**4
C=302
assert F(100,99)*465*F(201,100)/F(314,100)<C
assert F(201,200)**2*(1-F(1,C*C))>1
a=F(199,100)*F(7,8)**2
r=lambda k:F(C*C*N*N,2**k)/a
b=F(22,7)*F(11,4)*r(29)/2
assert b**3<F(1,4)
k29=Vs//3
assert k29==15552
# For wider cap, optimize truncated-uniform Laplace a with positive rational exp upper.
def mgf(a):
 return sum((-a)**j/F(factorial(j)*(2*j+1)) for j in range(9))
def expup(z):
 terms=sum(z**j/F(factorial(j)) for j in range(13))
 return terms+z**13/F(factorial(13))/(1-z/14)
vals=[]
for j in range(1,65):
 q=F(j,64)
 u=expup(q*r(28))*mgf(q)
 vals.append((u,q))
u,q=min(vals)
assert u<F(988619,10**6) and u**61<F(1,2)
assert (F(99,100))**70<F(1,2)
assert Vs//61==764
print(dict(C=C,negative_range='[-2^-28,0]',relative_defect_probability='2^-764',laplace_a=str(q),
 upper_laplace_factor=float(u),narrow_negative_range='[-2^-29,0]',narrow_relative_defect_probability='2^-15552',
 broad_tv='3*2^-764'))
