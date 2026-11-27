from fractions import Fraction as F
from math import factorial
def I_bound(k,t,N=32):
    def term(n):return (t/2)**(2*n+k)/F(factorial(n)*factorial(n+k))
    s=sum(term(n) for n in range(N))
    q=(t/2)**2/F((N+1)*(N+k+1))
    assert q<1
    return s,s+term(N)/(1-q)
t=F(7)
a,b=I_bound(3,t);c,d=I_bound(1,t)
print(float(a/d),float(b/c))
assert F(54,100)<a/d<=b/c<F(55,100)
for n in range(10):
    # I1(t) - 4 I2(t)/t  = I3(t) coefficient at t^(2n+1).
    x=F(1,2**(2*n+1)*factorial(n)*factorial(n+1))
    y=F(4,2**(2*n+2)*factorial(n)*factorial(n+2))
    z=F(0) if n==0 else F(1,2**(2*n+1)*factorial(n-1)*factorial(n+2))
    assert x-y==z
print("native t<=7 implies d(t) < .55")
