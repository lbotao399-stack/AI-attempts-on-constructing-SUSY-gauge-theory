"""Exact marginal moment, fixed protector expansion, and selected mean ledger checks."""
from fractions import Fraction as Q
from random import Random
from itertools import product
from functools import lru_cache
rng=Random(202701021)
def moment(C,seq):
    @lru_cache(None)
    def rec(x):
        if not x:return Q(1)
        if len(x)%2:return Q(0)
        return sum(C[x[0]][x[i]]*rec(x[1:i]+x[i+1:]) for i in range(1,len(x)))
    return rec(tuple(seq))
for _ in range(100):
    a=rng.randrange(1,5); b=rng.randrange(1,4); n=a+b
    C0=[[Q(i==j)*(Q(rng.randrange(1,8),5)) for j in range(a)] for i in range(a)]
    M=[[Q(rng.randrange(-4,5),5) for j in range(a)] for i in range(b)]
    # New coordinates equal M times old plus independent normalized noise.
    C=[[Q(0) for j in range(n)] for i in range(n)]
    for i in range(a):
        for j in range(a):C[i][j]=C0[i][j]
    for i in range(a):
        for j in range(b):
            C[i][a+j]=C[a+j][i]=sum(C0[i][k]*M[j][k] for k in range(a))
    for i in range(b):
        for j in range(b):C[a+i][a+j]=Q(i==j)+sum(M[i][k]*C0[k][l]*M[j][l] for k in range(a) for l in range(a))
    for __ in range(12):
        word=[rng.randrange(a) for p in range(2*rng.randrange(1,5))]
        assert moment(C,word)==moment(C0,word)
        # Old diagonal covariance makes old coordinate factors independent.
        independent=Q(1)
        for i in set(word):independent*=moment(C0,[i]*word.count(i))
        assert moment(C,word)==independent
    for i in range(a):
        for j in range(b):assert moment(C,[i,a+j])==C[i][a+j]
print('PASS 1200 exact old Gaussian marginal Wick moments with correlated new coordinates')
def prodq(vals):
    v=Q(1)
    for x in vals:v*=x
    return v
for _ in range(160):
    n=rng.randrange(1,9)
    p=[Q(rng.randrange(11),10) for j in range(n)]
    S={j for j in range(n) if rng.randrange(2)}
    T=[j for j in range(n) if j not in S]
    out=prodq(p[j] for j in S)*sum(prodq((p[j]-1) if bit else 1 for j,bit in zip(T,bits)) for bits in product((0,1),repeat=len(T)))
    assert out==prodq(p)
    # Absolute sum of remaining optional terms never exceeds old full sum.
    assert prodq(1+abs(p[j]-1) for j in T)<=prodq(1+abs(x-1) for x in p)
print('PASS 160 exact pure-protector fixed-source regroupings')
for _ in range(100):
    a=Q(rng.randrange(100),7) # original nonnegative selected mean scalar energy
    debit=Q(rng.randrange(1,8),16)*a
    assert 0<=a-debit<=a
print('PASS 100 original dropped nonnegative scalar partial-debit ledger checks')
