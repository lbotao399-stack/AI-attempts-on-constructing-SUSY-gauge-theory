"""Exact periodic difference sign and scalar normalization identity."""
from fractions import Fraction as F
import random
rng=random.Random(41);checks=0
for n in range(2,15):
    h=[F(rng.randrange(-7,8),5) for _ in range(n)]
    S=[F(rng.randrange(-8,9),7) for _ in range(n)]
    a=F(2,n+1)
    left=sum(h[x]*(S[x]-S[(x-1)%n]) for x in range(n))
    smeared=sum(a**4*((h[(x+1)%n]-h[x])/a)*S[x] for x in range(n))
    assert left==-a**(-3)*smeared;checks+=1
    for q,beta,ZB,ZF in [(F(2,3),F(11,5),F(7,9),F(3,2)),(F(-3,7),F(9,2),F(-2,5),F(5,9))]:
        w=-q*beta*ZB/ZF;z=q*beta/(4*a**3*ZF)
        assert w/z==-4*a**3*ZB;checks+=1
print(f'PASS {checks} exact rational periodic sign, Riemann volume factor and scalar Ward ratios.')
