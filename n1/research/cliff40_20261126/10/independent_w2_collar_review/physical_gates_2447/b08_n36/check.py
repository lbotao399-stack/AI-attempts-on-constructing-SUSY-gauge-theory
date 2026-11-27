from collections import Counter
from fractions import Fraction as F
n=36; V=n**4; Vs=n**3; A=4*V; M=3*(n-1)*Vs
h=Counter(k*k for k in range(-18,18)); c=Counter({0:1})
for j in range(4):
    v=Counter()
    for k,a in c.items():
        for l,b in h.items():v[k+l]+=a*b
    c=v
G=sum(F(a,k) for k,a in c.items() if k)/(8*n*n)
assert sum(c.values())==V and G<F(536,1000)
eta=F(1,12*V); gap=F(8,n*n)
assert 1-eta/gap>F(99,100)**2
assert F(536,12000)<F(24,100)**2
assert F(99,100)-F(24,100)==F(3,4)
assert F(1,6)/F(3,4)**2<F(55,100)**2
d=F(1,20*n*n); Q=F(9,16)
assert F(55,100)+2*d*2*n*n==F(3,4)
assert 4/d**2<10**10 and 3*Q/(4*A)<F(1,10**7)
assert 8*6*11*Q/16<20 and M==4898880 and M/2>V+10
assert 2*Vs<V
print("PASS exact original N36 Fourier floor and negative-action exponents", "G<",float(G),"V",V,"phase edges",M)
