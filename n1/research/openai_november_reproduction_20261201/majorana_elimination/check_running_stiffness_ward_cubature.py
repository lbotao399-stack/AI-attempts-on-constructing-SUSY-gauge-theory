"""Rational tail, link-degree, Fourier-filter and one-sided sign checks."""
from fractions import Fraction as F
from itertools import product
from math import factorial

n,d=36,91
# The positive Taylor sum is a lower bound on exp(29/8).
assert sum(F(29,8)**j/factorial(j) for j in range(14))>n
alpha=F(29**92,36**8*factorial(92))/(1-F(29,93))
eta=12*n**4*alpha
assert eta< F(1,2**41) and eta/(1-eta)<F(1,2**40)
degree=6*d+10
assert (degree+1)**2*((degree//2+2)//2)==43_434_860
half=degree//2
orbit=2*half*half+2*half+1
assert orbit*((half+2)//2)==21_717_500
for i in range(-degree,degree+1):
    for j in range(-(degree-abs(i)),degree-abs(i)+1):
        assert ((i*half-j*(half+1))%orbit==0)==(i==0 and j==0)

# Every surviving Hopf monomial at degree 11 is x^a (1-x)^b;
# its exact Haar moment equals the three-node Gauss rule on [0,1].
from math import comb
for p,q,r,s in product(range(12),repeat=4):
    if p+q+r+s>11:
        continue
    assert ((p-q)%12==0 and (r-s)%12==0)==(p==q and r==s)
    if p!=q or r!=s:
        continue
    def gauss_moment(k):
        # Symmetric nodes (1±sqrt(3/5))/2 with weights 5/18.
        side=sum(F(comb(k,j),2**k)*F(3,5)**(j//2) for j in range(0,k+1,2))
        return F(4,9)*F(1,2)**k+F(5,9)*side
    value=sum((-1)**j*comb(r,j)*gauss_moment(p+j) for j in range(r+1))
    assert value==F(factorial(p)*factorial(r),factorial(p+r+1))

# Test both extreme choices of the residual multiplier on signed readings.
for x,y in product(range(-4,5),repeat=2):
    w=F(2,5)
    signed=w*x+(1-w)*y
    moment=w*x*x+(1-w)*y*y
    for a,b in product((0,F(1,3)),repeat=2):
        residual=w*x*a+(1-w)*y*b
        assert (6*residual-signed)**2<=moment
print('Exact first-cutoff tail, Hopf quadrature and centered sign enclosure passed.')
