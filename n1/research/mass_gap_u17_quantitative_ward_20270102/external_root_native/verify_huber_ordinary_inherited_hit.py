"""Exact positive matching/marking sanity replay, not a numerical bank supplier."""
from fractions import Fraction as F
from random import Random
from functools import lru_cache
r=Random(20270102)
for _ in range(140):
    n=r.randrange(1,9)
    # Each genuine pairing has one sender (lower slot) and one accept.
    # Row cap for sender is genuine sum of all possible upper partners.
    u=F(1,7); s=F(1,9)
    b=F(1,11)
    q=s+b/u+u
    O=[s*F(r.randrange(1,6),6) for i in range(n)]
    C={(i,j):b*F(r.randrange(0,5),5*n) for i in range(n) for j in range(i+1,n)}
    d=[r.randrange(5) for i in range(n)]
    f=[F(1,2**x) for x in d]
    @lru_cache(None)
    def sums(I):
        if not I:return F(1),F(0)
        i,*T=I
        z,w=sums(tuple(T)); Z=O[i]*z; W=O[i]*(w+f[i]*z)
        for j in T:
            z,w=sums(tuple(k for k in T if k!=j))
            Z+=C[i,j]*z
            W+=C[i,j]*(w+f[i]*z)
        return Z,W
    Z,W=sums(tuple(range(n)))
    assert Z<=q**n
    assert W<=q**n*sum(f)
    assert W<=n*q**n*max(f)
for a in range(1,6):
 for b in range(a+1,8):
    x=F(a,b)
    for n in range(1,45):
      assert n*x**n<=x/(1-x)**2
print("PASS 140 exact matching + actual sending/open marker cases; degree reserve")
