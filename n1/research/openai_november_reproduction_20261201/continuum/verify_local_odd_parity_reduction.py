#!/usr/bin/env python3
"""Exact exterior characters and original positive transfer overlap algebra."""
from collections import Counter
from itertools import combinations
from random import Random
import sympy as s

modes=list((a,b) for a in (-2,0,2) for b in (-1,1))
cnt=[Counter(),Counter()]
for n in range(7):
    for tup in combinations(modes,n):
        cnt[n%2][tuple(map(sum,zip(*tup))) if tup else (0,0)]+=1
tables=[[(0,0,4),(1,1,2),(2,0,2)],
        [(0,s.Rational(3,2),1),(1,s.Rational(1,2),3),(2,s.Rational(1,2),1)]]
for a,tabl in zip(cnt,tables):
    expect=Counter()
    for j,k,n in tabl:
        for x in range(-2*j,2*j+1,2):
            for y in range(-int(2*k),int(2*k)+1,2):
                expect[(x,y)]+=n
    assert a==expect
checks=2
r=Random(2142)
for _ in range(10):
    dims=(2,2,2,2,2)
    d=sum(dims)
    A=s.Matrix(d,d,[r.randrange(-2,3) for k in range(d*d)])
    T=A*A.T+s.eye(d)
    slices=[slice(i,i+2) for i in range(0,d,2)]
    even=(0,1,2)
    odd=(3,4)
    Z=s.trace(T**4)
    R=lambda t,ids: sum(((T**t)[slices[i],slices[i]] for i in ids),s.zeros(2))
    for u in (1,2,3):
        lhs=0
        for i in even:
            for j in odd:
                B=s.zeros(d)
                B[slices[i],slices[j]]=s.eye(2)
                lhs+=s.trace(T**(4-u)*B*T**u*B.T+T**(4-u)*B.T*T**u*B)
        rhs=s.trace(R(4-u,even)*R(u,odd)+R(4-u,odd)*R(u,even))
        assert lhs==rhs
        checks+=1
    Rp,Rm=R(2,even),R(2,odd)
    S=s.trace(Rp**2+Rm**2)
    D=s.trace((Rp-Rm)**2)
    assert S-D==2*s.trace(Rp*Rm)
    assert Z/5<=S<=3*Z
    checks+=2
print(f"PASS: {checks} exact local character and reduced parity-overlap checks")
