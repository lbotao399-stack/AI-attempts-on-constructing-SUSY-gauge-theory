#!/usr/bin/env python3
"""Exact finite ordered exterior algebra/connected-log budgets (not a measure proof)."""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import defaultdict

def add(a,b):
    c=defaultdict(F,a)
    for k,v in b.items():c[k]+=v
    return {k:v for k,v in c.items() if v}
def scale(a,s):return {k:v*s for k,v in a.items() if v*s}
def mul(a,b):
    c=defaultdict(F)
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            sign=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(6) if i&(1<<k))
            c[i|j]+=sign*x*y
    return {k:v for k,v in c.items() if v}
unit={0:F(1)}
def power(a,n):
    b=unit
    for _ in range(n):b=mul(b,a)
    return b
def norm(a):return sum(abs(v)*F(2)**k.bit_count() for k,v in a.items())
def logunit(a):
    assert a.get(0,0)==1
    d=add(a,{0:-1});out={}
    for j in range(1,7):out=add(out,scale(power(d,j),F((-1)**(j+1),j)))
    assert not power(d,7)
    return out

rnd=Random(108);count=0;ndiff=0
for _ in range(500):
    # arbitrary odd/even external generators: log telescope does not assume commutation.
    u={1<<rnd.randrange(6):F(rnd.randrange(-4,5),256),3<<rnd.randrange(4):F(rnd.randrange(-3,4),512)}
    v={1<<rnd.randrange(6):F(rnd.randrange(-4,5),256),3<<rnd.randrange(4):F(rnd.randrange(-3,4),512)}
    for n in range(1,6):
        lhs=add(power(u,n+1),scale(power(v,n+1),-1))
        rhs=add(mul(u,add(power(u,n),scale(power(v,n),-1))),mul(add(u,scale(v,-1)),power(v,n)))
        assert lhs==rhs;ndiff+=1
    assert norm(mul(u,v))<=norm(u)*norm(v)
    assert norm(u)<F(9,32)
    S=add(unit,u); eta=F(rnd.randrange(1,10),1024);t0=1-eta/2
    # perturbed true cut scalar vacuum plus ordered Grassmann coefficients
    T=add(scale(S,t0),scale(v,eta))
    if norm(add(T,scale(S,-1)))>F(5,4)*eta:continue
    assert norm(add(T,scale(unit,-1)))<F(1,2)
    err=add(logunit(S),scale(logunit(scale(T,1/t0)),-1))
    assert norm(err)<=F(9,2)*eta;count+=1
for m,e,eta in product([F(1),F(9,8)],[F(1),F(9,8),F(5,4)],[F(0),F(1,32),F(1,16)]):
    assert m*(e-1)+eta*e<=F(23,64)<F(1,2)
print(f'PASS {ndiff} exact noncommutative power difference checks, {count} normalized exterior source log cut cases, 18 real zero-free budgets')
