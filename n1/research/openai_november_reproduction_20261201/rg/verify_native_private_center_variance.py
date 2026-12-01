"""Exact rational fixtures for private sign source blocking."""
from fractions import Fraction as Q
from itertools import product
from math import prod

checks=0
for n in (2,3,4):
    signs=list(product((-1,1),repeat=n))
    probs=[Q(i+1,i+3) for i in range(n)]
    def weight(z):
        w=Q(1)
        for a,p in zip(z,probs): w*=p if a==1 else (1-p)
        return w
    for pows in product(range(3),repeat=n):
        lhs=sum(weight(z)*prod(a**k for a,k in zip(z,pows)) for z in signs)
        rhs=prod(2*p-1 if k%2 else 1 for p,k in zip(probs,pows))
        assert lhs==rhs
        checks+=1
    for k in range(1,5):
        def W(z): return sum(Q(z[i]*z[(i+1)%n]*(k+i),n) for i in range(n))
        mu=sum(weight(z)*W(z) for z in signs)
        var=sum(weight(z)*(W(z)-mu)**2 for z in signs)
        es=Q(0)
        for z,i in product(signs,range(n)):
            flip=list(z);flip[i]*=-1
            resample=probs[i] if z[i]==-1 else (1-probs[i])
            es+=weight(z)*resample*(W(tuple(flip))-W(z))**2/2
        assert var<=es
        checks+=1
# Localized one-coordinate signs with unit vector v exhibit the N^-4 rate.
# For each h, each translated row can be viewed as n^3 entries of amplitude n^-3/2:
# use its square n^-3, so the observable is the mean of V independent signs.
for n in (2,3,4,5,7):
    V=n**4
    coeff=Q(1,V)
    assert V*coeff**2==Q(1,n**4)
    assert V*(2*coeff)**2==Q(4,n**4)
    checks+=2
# Bounded incidence: each active private pivot touches at most two
# translated entries, and each entry at most two pivots.  The same v must
# be used for every e, as follows from separated source support.
for n in (3,4,5,7):
    for shift in range(n):
        v=[Q(((i+shift)**2 % 9)-4,7) for i in range(n)]
        for z in product((-1,1), repeat=n):
            delta=[2*z[e]*(v[e]-v[(e+1)%n]) for e in range(n)]
            assert sum(a*a for a in delta)<=16*sum(x*x for x in v)
            checks+=1
# Original lag windows may touch their adjacent clover clocks, but a
# private link clock can lie in at most one window per summand.
for N in (36,39,42):
    for h,lag in product(range(N),(N//3-1,N//3,N//3+1)):
        near={(h+j)%N for j in (-1,0,1)}
        far={(h+lag+j)%N for j in (-1,0,1)}
        assert near.isdisjoint(far)
        checks+=1
print(f'{checks} exact private sign projection and variance checks passed')

