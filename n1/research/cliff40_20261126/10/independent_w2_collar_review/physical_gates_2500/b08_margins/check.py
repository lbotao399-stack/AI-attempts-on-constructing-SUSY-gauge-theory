from fractions import Fraction as F
N=36; V=N**4; d=12*V; L=124416; rho=F(1,1200*V)
assert 8*L*(d+2)/rho**2 <10**32
assert L/rho<3*10**14
assert 4*(3*10**14)*10**32<2*10**47
m=F(1,12*V)
p=lambda a: a**20*(1-a**4)*(1+a**24)/(1+a**36)**2
assert p(1-m)>0>p(1+m) and p(1-m)!=-p(1+m)
from itertools import product
a,b,r,s=F(-1,3),F(2,5),F(1,11),F(1,13)
err=abs(a)*s+abs(b)*r+r*s
assert all(abs((a+i*r)*(b+j*s)-a*b)<=err for i,j in product((-1,1),repeat=2))
# Standard Wilson bipartite flip fixes diagonal at m'=-8-m only.
assert -(4+(-8-m))==4+m and -(4-m)!=4+m
print("PASS native m modulus, source-product intervals, non-odd endpoint and staggered mass center")
