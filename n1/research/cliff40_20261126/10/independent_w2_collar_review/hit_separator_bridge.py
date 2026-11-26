"""Exact separator decomposition, cut coupling and geometric invoice controls."""
from fractions import Fraction as F
from itertools import product

def avg(rows,k):
    den=sum(r[0] for r in rows)
    return sum(r[0]*k(r) for r in rows)/den

def cov(rows,f,g):
    return avg(rows,lambda r:f(r)*g(r))-avg(rows,f)*avg(rows,g)

# Conditionally independent binary sites with a shared two-valued separator.
rows=[]
for b,x,y in product([-1,1],repeat=3):
    rows.append((F(1,2)*F(1+x*b*F(1,3),2)*F(1+y*b*F(1,5),2),b,x,y))
f=lambda r:r[2]; s=lambda r:r[3]
assert cov(rows,f,s)==F(1,15)
for b in [-1,1]:
    r=[r for r in rows if r[1]==b]
    assert cov(r,f,s)==0
    assert avg(r,f)==F(b,3) and avg(r,s)==F(b,5)
# Separate sites independent in actual law. A two-site gate creates covariance.
uncut=[(F(1,4),0,x,y) for x,y in product([-1,1],repeat=2)]
good=[r for r in uncut if r[2]==r[3]]
assert cov(uncut,f,s)==0 and cov(good,f,s)==1
assert sum(r[0]*f(r)*s(r) for r in good)==F(1,2)
B=[r for r in uncut if r[2]==-1 and r[3]==1]
A=[r for r in uncut if r[2]!=r[3]]
bad=A
assert sum(r[0]*f(r)*s(r) for r in good+A+B)==-F(1,4) # omitted -intersection
assert sum(r[0]*f(r)*s(r) for r in good+A+B)-sum(r[0]*f(r)*s(r) for r in B)==0
print("separator mixture: local covariance 0, full covariance 1/15, product-width bound 1/15")
print("independent sites: full covariance 0, local gate plus same denominator 1/2, renormalized 1")
print("omit signed overlap: numerator product -1/4; restored to 0")
