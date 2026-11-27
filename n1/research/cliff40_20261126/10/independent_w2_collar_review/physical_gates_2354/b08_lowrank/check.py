from itertools import combinations
from math import comb
from fractions import Fraction as F
N=36
u=F(1,100000000)
E=sum(comb(N,k)*u**k for k in range(0,N+1,2))
O=sum(comb(34,k)*u**k for k in range(1,35,2))
bits=lambda w: (1,)+tuple((-1)**sum(x<j for x in w) for j in (11,12,13))
pairs=list(combinations(range(N),2))
assert len(pairs)==630
distinct={bits(w) for w in pairs}|{bits(())}
assert len(distinct)==7
assert sum((bits(w)[1]-bits(w)[3])**2 for w in pairs)==272
assert 8*comb(34,3)==47872
assert 8*u*O/E < 273*u*u
assert 4*(E-1)/E < 2521*u*u
assert 4*(E-1-630*u*u)/E < 235621*u**4
assert 8*u*(O-34*u)/E<=8*comb(34,3)*u**4*(1+u)**31/E
for n in (6,8):
    for mask in range(1<<n):
        W=tuple(i for i in range(n) if (mask>>i)&1)
        if len(W)%2: continue
        s=[1]
        for i in range(n-1): s.append(s[-1]*(-1 if i in W else 1))
        assert (s[-1]!=s[0])==(n-1 in W)
print('exact Fraction checks: 630 pairs, 7 signatures, leading 272 and 47872, rank/tails and wall reconstruction')
from itertools import product
P=lambda n,b: sum(comb(n,k)*u**k for k in range(b,n+1,2))
weights={}
for a,b,c,e in product(range(2),repeat=4):
    if (a+b+c+e)%2: continue
    weights[(1,(-1)**a,(-1)**(a+b),(-1)**(a+b+c))]=P(11,a)*P(1,b)*P(1,c)*P(23,e)/E
assert len(weights)==8 and sum(weights.values())==1
assert set(weights)-distinct=={(1,-1,1,-1)}
assert weights[(1,-1,1,-1)]==P(11,1)*u**2*P(23,1)/E
assert sum(w*(v[1]-v[3])**2 for v,w in weights.items())==8*u*O/E
print('exact full 8-bin Gram and missing 4-wall signature checked')
