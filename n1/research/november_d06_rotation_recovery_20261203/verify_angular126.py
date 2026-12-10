"""Exact rational cost guards, including rigorous positive Taylor tail bounds."""
from fractions import Fraction as Q
from math import factorial
from itertools import product
from random import Random

def exp_bounds(x,n=24):
    assert 0 <= x < n+2
    lo=sum(x**k/factorial(k) for k in range(n+1))
    nextterm=x**(n+1)/factorial(n+1)
    hi=lo+nextterm/(1-x/Q(n+2))
    return lo,hi

t=Q(3,25); d=Q(43,100); g=Q(1,2)*(1+t)*Q(101,100)**2
assert g==Q(571256,1000000)
assert Q(995,1000)*Q(99,100)-4*g*d==Q(248968,100000000)>Q(1,500)
cost=Q(1,2)*(1+1/t)*16*Q(104,100)**2+64
assert cost<Q(145)
assert exp_bounds(Q(188,1000))[1]<Q(1207,1000)
assert exp_bounds(Q(1))[1]<Q(271829,100000)
assert exp_bounds(Q(35,100))[1]<Q(142,100)
assert Q(301,100)*exp_bounds(Q(188,1000))[1]<Q(364,100)
assert 2*Q(364,100)*exp_bounds(Q(1))[1]/Q(199,10)<Q(995,1000)
assert Q(7,10)*exp_bounds(Q(35,100))[1]<1
Acoef=145*Q(199,10)**2;Qcoef=8*Q(199,10)
assert Acoef==Q(5742145,100) and Qcoef==Q(1592,10)
assert (Acoef+Qcoef)*Q(605,100_000_000)==Q(3483629325,10_000_000_000)<Q(349,1000)
rng=Random(126)
n=0
for a,b in product(range(-30,31),repeat=2):
    x=Q(a,13);y=Q(b,7)
    assert (x+y)**2<=(1+t)*x*x+(1+1/t)*y*y
    n+=1
# true separated two-spend arithmetic and cheap-self orientation (not a selection proof).
for _ in range(1000):
    a=[rng.randrange(30) for _ in range(14)]
    b=[rng.randrange(30) for _ in a]
    A=sum(x*x for x in a);B=sum(y*y for y in b);X=sum(x*y for x,y in zip(a,b))
    assert X*X<=A*B
    cheap=min(A,B)
    assert (Acoef*cheap+Qcoef*(cheap+X))**2 <= (Acoef+2*Qcoef)**2*A*B
# Improved complete-V threshold guard supplied separately by strand126 if reviewed.
assert (Acoef+2*Qcoef)*Q(965,10_000_000)/16 < Q(349,1000)
print(f'PASS exact margin, certified Taylor tails, {n} split guards, 1000 genuine bandwidth/Cauchy arithmetic guards')
