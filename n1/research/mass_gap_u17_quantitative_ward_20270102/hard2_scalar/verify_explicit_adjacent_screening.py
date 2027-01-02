"""Exact physical mesh alias phase/orthogonality and center bookkeeping."""
from random import Random
from fractions import Fraction as F
from itertools import product
R=Random(20270102)
# 1153 prime, primitive 5 verified, 1152 divisible by 3^2 * 2^7.
p=1153; generator=5
# choose a primitive root directly, with factor test for 1152.
generator=next(g for g in range(2,p) if pow(g,(p-1)//2,p)!=1 and pow(g,(p-1)//3,p)!=1)
phase=0;cross=0
for n,L in ((4,3),(8,3),(16,3),(4,9),(8,9)):
    N=n*L; c=(L-1)//2
    z=pow(generator,(p-1)//N,p);zc=pow(z,L,p)
    assert pow(z,N,p)==1 and all(pow(z,i,p)!=1 for i in range(1,N))
    for _ in range(1000):
        x=[R.randrange(N) for i in range(4)];m=[R.randrange(-n//2,n//2+1) for i in range(4)]
        a=[R.randrange(L)-c for i in range(4)]; k=[m[i]+n*a[i] for i in range(4)]
        y=[x[i]//L for i in range(4)];d=[x[i]%L-c for i in range(4)]
        lhs=pow(z,sum(k[i]*(x[i]-c) for i in range(4))%N,p)
        rhs=pow(zc,sum(m[i]*y[i] for i in range(4))%n,p)*pow(z,sum(k[i]*d[i] for i in range(4))%N,p)%p
        assert lhs==rhs;phase+=1
        # Unnormalized finite physical translation invariant bilinear, test conjugate alias orthogonality by product of exact characters.
        b=[R.randrange(L)-c for i in range(4)];k2=[m[i]+n*b[i] for i in range(4)]
        val=1
        for i in range(4): val=val*sum(pow(z,(k[i]-k2[i])*v%N,p) for v in range(N))%p
        assert val==(pow(N,4,p) if a==b else 0);cross+=1
# Exact normalized physical principal volume factor and same source increment center arithmetic.
for n,L in product((3,4,5,7),(3,9,27)):
    assert F((L*n)**4,n**4)*F(1,L*L)==L**2
    assert F((L*n)**4,n**4)*F(1,L*L)*F(1,L*L)==1
assert F(9,11)-F(3,4)==F(3,44)
print(f'PASS {phase} actual centered alias phases; {cross} physical conjugate-character tests; principal/center exact arithmetic')
