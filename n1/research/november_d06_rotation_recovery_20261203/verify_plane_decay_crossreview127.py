"""Independent exact folded odd ring and dyadic shell product checks."""
from fractions import Fraction as F
from math import prod
from itertools import product
P=241;N=30
# primitive 30th-root of unity in a different finite field.
w=next(r for r in range(2,P) if pow(r,N,P)==1 and all(pow(r,N//k,P)!=1 for k in (2,3,5)))
iv=lambda r:pow(r%P,-1,P)
fold=0
for d,q,j in product((1,2,3,5),range(0,16),range(1,N)):
    a=pow(w,j,P);K=N-2*d+1
    if (1-q*a)%P==0:continue
    raw=sum(pow(q,n-d,P)*pow(a,n,P) for n in range(d,N-d+1))%P
    fmt=pow(a,d,P)*(1-pow(q,K,P)*pow(a,-(2*d-1),P))*iv(1-q*a)%P
    assert raw==fmt
    fold+=1
# Rational dyadic sums with enough power to establish constants explicitly.
dyad=prodguard=0
for M in range(4,17):
    N=2**M; ds=[F(1,2**i) for i in range(M+1)]
    for d,b in product([0,1,2,5,N//16,N//4,N//2],range(0,5)):
        for p in (6,8,10):
            v=sum(delta**b/(1+d*delta)**p for delta in ds)
            if b==0:assert v<=M+1
            else:assert v*(1+d)**b<=2**(b+2)
            dyad+=1
    for di in product((0,N//3,N//2),repeat=4):
        deltas=[ds[(j+M)%len(ds)] for j in range(4)]
        a=[x*y for x,y in zip(di,deltas)]
        assert (1+max(a))**24>=prod([ (1+x)**6 for x in a]);prodguard+=1
print(f'PASS {fold} independent exact folded native odd-ring sums; {dyad} positive dyadic moment bounds; {prodguard} four-axis largest-denominator guards.')
