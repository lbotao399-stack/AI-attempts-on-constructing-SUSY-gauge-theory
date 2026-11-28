from fractions import Fraction as F
from math import prod
from itertools import product,combinations
from random import Random
r=Random(182)
for _ in range(401):
    A,E=[[F(r.randrange(-5,6),5) for i in range(4)] for k in range(2)]
    P=prod(A); Q=prod(a+e for a,e in zip(A,E)); dev=abs(Q-P)
    a=sorted(map(abs,A),reverse=True); e=list(map(abs,E))
    d=sum(sum(prod(e[j] for j in I) for I in combinations(range(4),k))*prod(a[:4-k]) for k in range(1,5))
    assert d>=dev
    if P:
        assert abs(P)*(prod(1+abs(e/a) for a,e in zip(A,E))-1)>=dev
    w,w0,t=F(r.randrange(12),3),F(r.randrange(12),5),F(r.randrange(-8,9),13)
    H=max(F(0),(w0-w)*P)+w*(max(F(0),-t)+d)
    assert w*(Q+t)>=w0*P-H
print("PASS 401 exact signed/zero Pf one-sided loss controls in fixed normalization")
