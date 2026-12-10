#!/usr/bin/env python3
"""Exact finite rational hole/cone comparison using 1-q proxy for low h.
x,y obey the native double-frequency identity y=4*x-x*x; no finite
fixture is represented as the true thermal Wilson field measure."""
from fractions import Fraction as Q
from itertools import product
from math import prod
Z=[Q(1), Q(3,2), Q(2), Q(5,2), Q(3)]
cP=Q(1,5)**len(Z)
cases=band=0
for W,q,N,d in product([Q(1,m) for m in (4,6,8,12,20,40)],
                       sorted(set(Q(j,k) for k in range(3,20) for j in range(1,k) if Q(j,k)>=Q(1,3))),
                       [12,32,80],[1,3]):
    x=W*W;y=4*x-x*x
    assert y>x and y<=Q(1,2)
    h=1-q;s=h*h/q
    assert 0<h<=Q(2,3) and s<=Q(4,3)
    P=lambda v:prod((z-v)/(s+z) for z in Z)
    px,py=P(x),P(y)
    assert px>=py>=cP
    diff=px/(s+x)-py/(s+y)
    assert diff>=py*(y-x)/((s+x)*(s+y))
    assert (s+x)<=4*(h+W)**2 and (s+y)<=4*(h+W)**2
    assert y-x>=2*W*W
    assert diff>=cP*W*W/(8*(h+W)**4)
    therm=1-q**N
    hole=q**(-d-1)*therm*(1-q*q)*diff
    cone=therm*h*W**4/(h+W)**4
    assert 0<=cone<=8/cP*W*W*hole
    cases+=1
    if W/2<=h<=2*W and N*W>=1:
        # Bernoulli inequality: q^N <= (1+Nh)^-1.
        assert q**N<=1/(1+N*h)<=Q(2,3)
        assert h*W**4/(h+W)**4<=24/cP*W*W*hole
        band+=1

# Without the genuinely finite thermal multiplier there is no uniform
# comparison over the entire cone at h <<1/N, even for a single pole.
N=20;W=Q(1,20);x=W*W;y=4*x-x*x
last=None
for k in (10**2,10**3,10**4,10**5):
    q=1-Q(1,k);h=1-q;s=h*h/q
    P=lambda v:prod((z-v)/(s+z) for z in Z)
    hole=q**(-2)*(1-q**N)*(1-q*q)*(P(x)/(s+x)-P(y)/(s+y))
    ratio=(h*W**4/(h+W)**4)/(W*W*hole)
    if last is not None: assert ratio>5*last
    last=ratio

# Unit physical transverse measure: all three soft axes use W^-3;
# the hole uses W², and the cone adds another W².
for W,M in product([Q(1,4),Q(1,9),Q(1,20)],[Q(1),Q(10),Q(7,3)]):
    assert W**2*(W**2*(W**3*M))/W**3==W**4*M
print(f"PASS: {cases} exact low-gap comparison fixtures; {band} physical-band unweighted comparisons; 4 deep-IR thermal-factor vetoes; 9 volume-price identities")
