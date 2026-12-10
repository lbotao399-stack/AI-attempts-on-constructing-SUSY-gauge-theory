"""Replicas of closed F2^3 product factors. No random-floating checks."""
from itertools import combinations,product
from collections import defaultdict
from functools import reduce
from operator import xor
from math import prod
from fractions import Fraction as F
from random import Random
rr=Random(123)
def check(cols):
    n=len(cols); chrows={sum(((v&c).bit_count()%2)<<i for i,v in enumerate(cols)) for c in range(8)}
    z=[s for s in range(1<<n) if reduce(xor,(cols[i] for i in range(n) if s>>i&1),0)==0]
    P=[]
    for i,k in combinations(range(n),2):
        q=(1<<i)|(1<<k)
        v=sum((-1)**((q&s).bit_count()%2) for s in z)
        assert v==(len(z) if q in chrows else 0)
        if v:P.append((i,k))
    assert len(P)<=6
    return len(P)
fib=0
for n in range(1,6):
    for tup in product(range(8),repeat=n-1):
        cols=tup+(reduce(xor,tup,0),)
        fib+=1;check(cols)
for n in (6,7,8,9):
    for it in range(20):
        a=[rr.randrange(8) for _ in range(n-1)];check(a+[reduce(xor,a,0)]);fib+=1
assert check((1,2,4,7))==6
def fixture(rows,target,fx):
    B=len(rows); dcts=[dict(row) for row in rows]
    states=[]
    for z in product(*(list(t) for t in dcts)):
        if reduce(xor,z,0)==target: states.append((z,prod(dcts[i][zi] for i,zi in enumerate(z))))
    Z=sum(w for _,w in states);assert Z
    pairij=list(combinations(range(B),2)); groups=defaultdict(list)
    for d,wd in states:
        for e,we in states:
            key=tuple(tuple(sorted(t)) for t in zip(d,e))
            groups[key].append((tuple(fx(i,x)-fx(i,y) for i,(x,y) in enumerate(zip(d,e))),wd*we))
    C=dict.fromkeys(pairij,F())
    for key,gg in groups.items():
        assert len({w for _,w in gg})==1
        A=[x^y for x,y in key]
        rows={sum((((a&x).bit_count()%2)<<i) for i,a in enumerate(A)) for x in range(8)}
        for i,k in pairij:
            s=sum(w*d[i]*d[k] for d,w in gg)
            if (1<<i|1<<k) not in rows: assert s==0
            else:C[i,k]+=F(s,2*Z*Z)
    for (i,k),v in C.items():
        a=sum(w*fx(i,d[i]) for d,w in states);b=sum(w*fx(k,d[k]) for d,w in states)
        ab=sum(w*fx(i,d[i])*fx(k,d[k]) for d,w in states)
        assert v==F(ab,Z)-F(a*b,Z*Z)
    return C
f=lambda i,x:(x*x+3*i*x)%17-5
for n in (3,4,5,6):
    rows=[[(0,7+i),(1,2+i),(3,1+i%3)] for i in range(n)]
    for t in (0,1,3):fixture(rows,t,f)
# Distinct anchored segment sums. Compare independent segment covariance with full joint enumeration.
rows=[[(0,5+i),(1,1+i)] for i in range(6)]
ca=fixture(rows[:3],1,f);cb=fixture(rows[3:],0,lambda i,x:f(i+3,x))
a=[(z,prod(dict(rows[i])[x] for i,x in enumerate(z))) for z in product(range(2),repeat=6)
   if reduce(xor,z[:3],0)==1 and reduce(xor,z[3:],0)==0]; Z=sum(w for d,w in a)
for i,k in combinations(range(6),2):
    cov=F(sum(w*f(i,d[i])*f(k,d[k]) for d,w in a),Z)-F(sum(w*f(i,d[i]) for d,w in a)*sum(w*f(k,d[k]) for d,w in a),Z*Z)
    assert cov==(ca[i,k] if k<3 else cb[i-3,k-3] if i>=3 else 0)
K=lambda r,x:x-(1+r)*(2*x*x-1)+r*(8*x**4-8*x*x+1)
nr=0
for j in range(11,40):
    c=F(j,40);c2=2*c*c-1;c4=2*c2*c2-1
    if c2==c4:continue
    r=(c-c2)/(c2-c4)
    for l in range(-14,15):
        t=F(l,14);assert K(r,t)==(t-1)*(t-c)*(8*r*(t*t+t*c+c*c)+8*r*(t+c)-2-2*r)
        nr+=1
print(f'PASS: {fib} exact closed unordered-replica fibers, maximum six pivotal pairs attained; 12 rational posterior-switch covariance rosters, split-anchor covariance and {nr} double-root stencils.')
