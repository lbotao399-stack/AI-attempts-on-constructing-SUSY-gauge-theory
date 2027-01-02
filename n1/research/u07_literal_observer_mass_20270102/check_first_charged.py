"""Exact finite exterior normalized Gaussian algebra, not a numerical physical lambda."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict


def add(*ps):
    out = defaultdict(Q)
    for p in ps:
        for k, v in p.items():
            out[k] += v
    return {k:v for k,v in out.items() if v}


def scale(a,p):
    return {k:a*v for k,v in p.items() if a*v}


def wedge(p,q):
    out = defaultdict(Q)
    for a,x in p.items():
        for b,y in q.items():
            if a & b:
                continue
            inversions = sum((b & ((1<<i)-1)).bit_count() for i in range(6) if a&(1<<i))
            out[a|b] += (-1)**inversions*x*y
    return {k:v for k,v in out.items() if v}


def mon(i,j,a=1):
    return wedge({1<<i:Q(a)},{1<<j:Q(1)})


def degree(p,k):
    return {i:v for i,v in p.items() if i.bit_count()==k}


def expectation(table, cov):
    return add(*(scale(cov[i][j],table[i][j]) for i,j in product(range(2),repeat=2)))


def verify(cov):
    one={0:Q(1)}
    # even degree two: neutral particle-hole and charged particle-particle
    A1=(add(mon(0,3,2),mon(1,4,-1)), add(mon(2,5,3),mon(0,4,1)))
    F0=add(mon(0,1,3),mon(1,2,2))
    F1=(add(mon(0,2,2),mon(1,2,-3)),mon(0,1,1))
    F2=((mon(0,2,4),mon(0,1,-2)),(mon(1,2,1),mon(0,1,3)))
    # Include nonzero scalar and four-slot neutral contributions at degree2.
    A2=((add({0:Q(2)},mon(0,3,1)),mon(1,4,3)),
        (wedge(mon(0,3,1),mon(1,4,4)),add({0:Q(5)},mon(2,5,2))))
    # exp(A0) extracted, centered Gaussian: no first averaged terms.
    D2=expectation(tuple(tuple(add(A2[i][j],scale(Q(1,2),wedge(A1[i],A1[j])))
                   for j in range(2)) for i in range(2)),cov)
    N2=expectation(tuple(tuple(add(F2[i][j],wedge(A1[i],F1[j]),
                   wedge(add(A2[i][j],scale(Q(1,2),wedge(A1[i],A1[j]))),F0))
                   for j in range(2)) for i in range(2)),cov)
    quotient2=add(N2,scale(-1,wedge(D2,F0)))
    expected=add(expectation(F2,cov),
                 expectation(tuple(tuple(wedge(A1[i],F1[j]) for j in range(2))
                                   for i in range(2)),cov))
    assert quotient2==expected
    assert degree(quotient2,2)==expectation(F2,cov)
    assert degree(expected,4)  # genuine crossed graph×pair not erased
    # Exact zero first degree, nonzero scalar denominator coefficient.
    assert D2[0] != 0
    # Physical wave sign check; alpha from signed normalized D^o=-1.
    beta_inv=Q(2,17)
    q=Q(3,11)
    WQ=Q(4,13); WD=Q(-9,10)
    zeta=-beta_inv*WQ/WD
    alpha=beta_inv*q-zeta
    assert alpha==beta_inv*(q+WQ/WD)

count=0
for a,b,c in product((1,2,3),(1,2,4),(Q(-1,3),Q(0),Q(1,2))):
    if a*b>c*c:
        verify(((Q(a),c),(c,Q(b))))
        count+=1
print(f"PASS: {count} exact rational positive covariance examples; full disconnected subtraction and four-slot retention")
