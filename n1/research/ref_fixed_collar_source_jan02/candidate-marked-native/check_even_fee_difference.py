from fractions import Fraction as F
from math import prod
import random
rng=random.Random(37)
for n in range(1,101):
    assert n*F(3,5)**n<=1
for n in range(1,20):
    for k in range(100):
        f=[F(rng.randint(-10,10),7) for _ in range(n)]
        g=[F(rng.randint(-10,10),7) for _ in range(n)]
        assert prod(f)-prod(g)==sum((f[j]-g[j])*prod(f[:j])*prod(g[j+1:]) for j in range(n))
        s=F(rng.randint(1,10),10)
        A=[F(rng.randint(0,100),10) for _ in range(n)]
        B=[F(rng.randint(0,100),10) for _ in range(n)]
        T=[F(5,3)*(x+y/s) for x,y in zip(A,B)]
        assert all(x<=F(3,5)*t and x+y<=F(3,5)*t and y<=s*F(3,5)*t for x,y,t in zip(A,B,T))
        assert n*s*F(3,5)**n*prod(T)<=s*prod(T)
print('100 exact degree factors; 1900 exact telescopes, source and root-product checks PASS')
