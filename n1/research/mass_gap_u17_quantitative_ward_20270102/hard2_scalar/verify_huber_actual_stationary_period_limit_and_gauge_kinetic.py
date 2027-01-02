# Exact finite-support integer lift periodization/winding and kinetic factors.
from fractions import Fraction as F
from itertools import product
import random
rng=random.Random(20270102)
for _ in range(300):
    M=rng.randrange(3,15)
    a={i:F(rng.randrange(-3,4),rng.randrange(1,6)) for i in range(-10,11)}
    b={i:F(rng.randrange(-3,4),rng.randrange(1,6)) for i in range(-10,11)}
    trcover=sum(x*b.get(-i,0) for i,x in a.items())
    ap=[sum(x for i,x in a.items() if i%M==j) for j in range(M)]
    bp=[sum(x for i,x in b.items() if i%M==j) for j in range(M)]
    trtor=sum(ap[i]*bp[-i%M] for i in range(M))
    winding=sum(x*y for i,x in a.items() for j,y in b.items() if (i+j)%M==0 and i+j!=0)
    assert trtor==trcover+winding
    assert all(abs(i)+abs(j)>=M for i in a for j in b if (i+j)%M==0 and i+j!=0)
# Even diagonal two-leg action T=c(2-z-z^-1), precision 2T.
for _ in range(100):
    c=F(rng.randrange(-9,10),rng.randrange(1,10)); h=F(rng.randrange(1,9),rng.randrange(1,10))
    K={-1:-c,0:2*c,1:-c}
    alpha=-sum(x*x*y for x,y in K.items())/h
    assert alpha==2*c/h
    R={x:K[x]-alpha*h*F({-1:-1,0:2,1:-1}[x],2) for x in K}
    assert all(y==0 for y in R.values())
print('PASS 300 exact finite trace winding identities and 100 exact action/precision kinetic moment factors')
