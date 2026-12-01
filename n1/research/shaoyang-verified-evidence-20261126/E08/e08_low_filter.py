"""Exact filter and link-tail controls, not physical low-band measurements."""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from math import comb, factorial

def filt(s,n,k):
 return sum(F(comb(n,j))*s**j*(1-s)**(n-j) for j in range(k,n+1))

x=F(1,4)
y=F(3,8)
assert x<y and y*y<x
for n in range(1,50):assert (y*y)**n-x**n<0
n,k=64,20
p_x=filt(x,n,k); p_y=filt(y,n,k)
margin=p_y**2-p_x
assert margin>F(1,2)
# Outside there is at least one endpoint < x, thus the PSD compensation acts
# on the full positive joint measure, not on one presumed independent arm.
for s in [F(i,32) for i in range(33)]:
 for t in [F(i,32) for i in range(33)]:
  assert int(min(s,t)>=x) >= filt(s,n,k)*filt(t,n,k)-p_x
print('Unfiltered witness at y=3/8, both endpoints above x=1/4: powers fail, exact binomial lower margin =',float(margin))

def a(n,b):return (n+1)**2*F(b,2)**n/F(factorial(n+1))

def ratio(n,b):return F(b,2)*F(n+2,(n+1)**2)

for b,n0 in [(4,40),(16,100),(100,600)]:
 q=ratio(n0,b); assert 0<q<1
 ub=a(n0,b)/(1-q)
 assert all(a(j+1,b)/a(j,b)==ratio(j,b) and ratio(j+1,b)<ratio(j,b) for j in range(n0,n0+10))
 assert sum(a(j,b) for j in range(n0,n0+10))<ub
 with localcontext() as ctx:
  ctx.prec=12
  print('beta',b,'exact rational one-link absolute trace-tail upper from n',n0,'is',format(Decimal(ub.numerator)/Decimal(ub.denominator),'.7E'))
print('PASS; no Wilson transfer moments evaluated.')
