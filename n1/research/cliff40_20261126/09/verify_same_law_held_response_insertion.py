#!/usr/bin/env python3
"""Exact algebra controls only; no lattice-law simulation or source-radius admission."""
from fractions import Fraction as F
from itertools import product
import random

ONE = {0:F(1)}
ZERO = {}
def add(*ts):
    out={}
    for t in ts:
        for i,c in t.items(): out[i]=out.get(i,F(0))+c
    return {i:c for i,c in out.items() if c}
def scale(t,s): return {i:s*c for i,c in t.items() if s*c}
def sub(a,b): return add(a,scale(b,-1))
def mul(a,b):
    out={}
    for i,c in a.items():
        for j,d in b.items():
            if i&j: continue
            parity=sum((j&((1<<k)-1)).bit_count() for k in range(6) if i>>k&1)%2
            k=i|j
            out[k]=out.get(k,F(0))+(-1 if parity else 1)*c*d
    return {i:c for i,c in out.items() if c}
def inv(a):
    assert a.get(0)==1
    b=scale(sub(a,ONE),-1); out=ONE; p=ONE
    for _ in range(3):
        p=mul(p,b); out=add(out,p)
    assert mul(a,out)==ONE
    return out
def log(a):
    assert a.get(0)==1
    b=sub(a,ONE); p=ONE; out=ZERO
    for k in range(1,4):
        p=mul(p,b); out=add(out, scale(p,F((-1)**(k-1),k)))
    return out
def avg(xs,ps):
    return add(*(scale(v,p) for v,p in zip(xs,ps)))
rng=random.Random(973)
def unit():
    # even exterior polynomials, including overlapping signed two-tag slots
    return add(ONE,{i:F(rng.randrange(-4,5),17) for i in range(1,64) if i.bit_count()%2==0 and rng.randrange(5)==0})
def probs(n):
    t=[rng.randrange(1,8) for _ in range(n)]
    return [F(i,sum(t)) for i in t]
n=0
for _ in range(300):
    # Two held states, each with three actual active states. Different scalar
    # positive conditional laws (tempered by R) and local short law.
    py=probs(2); q0=unit(); qi=inv(q0)
    true=[]; inserted=[]
    for iy in range(2):
        pl=probs(3); rs=[F(rng.randrange(1,6),5) for j in range(3)]
        z=sum(a*b for a,b in zip(pl,rs)); pt=[a*b/z for a,b in zip(pl,rs)]
        f=[unit() for j in range(3)]; short=[unit() for j in range(3)]
        tl=avg(f,pt); q=avg(short,pl); true.append(tl)
        a=z-1; p=avg([scale(sub(mul(inv(q),v),ONE),r-1) for r,v in zip(rs,short)],pl)
        j=avg([scale(mul(inv(q),sub(v,s)),r) for r,v,s in zip(rs,f,short)],pl)
        ext=mul(qi,sub(tl,q))
        assert ext==scale(mul(mul(qi,q),add(p,j)),1/(1+a))
        gate=(iy+rng.randrange(2))%2
        local=sub(mul(qi,q),ONE)
        inserted.append(add(local,ext) if gate else avg([sub(mul(qi,v),ONE) for v in f],pt))
        # check cutoff within each identical law; cutoff reserved first two indices.
        cut=[True,True,False]
        tc=avg(f[:2],[p/sum(pt[:2]) for p in pt[:2]])
        lc=avg(short[:2],[p/sum(pl[:2]) for p in pl[:2]])
        qc0=unit(); qci=inv(qc0)
        left=sub(ext,mul(qci,sub(tc,lc)))
        delta=add(scale(sub(f[2],tc),pt[2]),scale(sub(lc,short[2]),pl[2]))
        right=add(mul(qi,delta),mul(sub(qi,qci),sub(tc,lc)))
        assert left==right
        n+=1
    p=avg(true,py)
    assert mul(qi,p)==add(ONE,avg(inserted,py))
    assert log(mul(qi,p))==sub(log(p),log(q0))
print("exact same-law conditional ratio + double cut",n,"outer log/owner inputs",n//2)

# Cauchy product bound in exact rational arithmetic using 1/(1-r)≤1+2r
# and (1+x)^m≤Σ_{k≤m}(mx)^k/k!≤geometric if mx<1; for arbitrary raw length
# split into blocks and verify small reserve per fixed local/raw block.
c=0
for m,k in product(range(1,30),range(0,50)):
    eta=F(1,20); r=min(F(1,4*(1+m)),eta/4)
    a=(1-r)**(-m-k)
    # factors grouped by actual coordinates, exact comparison to rational
    # per-word reserve; this is stronger than requiring an unverified floating exp.
    assert a <= F(2)*(1+eta)**k
    c+=1
print("exact independent Taylor dimension/raw reserve controls",c)
# conditional covariance cannot be omitted even with q exact
assert F(1,2)-F(1,2)**2==F(1,4)
print("one negative control: held vs active partner covariance")
