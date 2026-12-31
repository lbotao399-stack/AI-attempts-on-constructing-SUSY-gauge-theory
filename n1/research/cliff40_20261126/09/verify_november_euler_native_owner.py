#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import combinations
from math import factorial
from random import Random
from collections import Counter
from functools import lru_cache

def trees(N):
    out=[((),1,F(1))]
    for s,d,c in out:
        for k in range(2,N//d+1):
            out.append(((k-2,)+s,k*d,F((-1)**k,k)*c**k))
    return out

def pmul(a,b,N):
    return [sum((a[j]*b[i-j] for j in range(i+1)),F(0)) for i in range(N+1)]

for N in range(1,21):
    T=trees(N)
    seen=Counter(d for s,d,c in T)
    assert all(n<=2**(d-1) for d,n in seen.items())
    p=[F(1)]+[F(0)]*N
    for s,d,c in T:
        q=[F(0)]*(N+1);q[0]=1;q[d]=c
        p=pmul(p,q,N)
    assert p==[F(1,factorial(i)) for i in range(N+1)]

def emul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j: continue
            s=sum((j & ((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
            ij=i|j
            c[ij]=c.get(ij,F(0))+(-1)**s*x*y
    return {i:x for i,x in c.items() if x}

def add(a,b):
    z=a.copy()
    for i,c in b.items(): z[i]=z.get(i,F(0))+c
    return {i:x for i,x in z.items() if x}

def sc(c,a):
    return {i:c*x for i,x in a.items() if c*x}

def enrm(a,r):
    return sum((abs(x)*prod_r(i,r) for i,x in a.items()),F(0))

def prod_r(i,r):
    z=F(1)
    for k,a in enumerate(r):
        if i>>k&1:z*=a
    return z

rng=Random(20261201)
cnt=0
for _ in range(150):
    # all true even monomials; different prescribed source weights
    f={sum(1<<k for k in ij):F(rng.randrange(-3,4),9)
       for q in (2,4,6) for ij in combinations(range(6),q)}
    if _%2: f={i:c for i,c in f.items() if i&3} # actual shared-positive ideal (two tags)
    rad=[F(rng.randrange(1,4),4) for i in range(6)]
    f=sc(F(1,16)/(1+enrm(f,rad)),f)
    w=enrm(f,rad)
    N=3 # even monomial degree>=2 in 6 exterior generators
    fp=[{0:F(1)}]
    for n in range(N): fp.append(emul(fp[-1],f))
    e={}
    for n in range(N+1):e=add(e,sc(F(1,factorial(n)),fp[n]))
    gs=[sc(c,fp[d]) for s,d,c in trees(N)]
    out={0:F(1)}; alts={0:F(1)}
    fee=F(0); feesum=F(0)
    for g in gs:out=emul(out,add({0:F(1)},g))
    assert out==e
    for size in range(1,len(gs)+1):
        for ix in combinations(range(len(gs)),size):
            t={0:F(1)}
            for i in ix:t=emul(t,gs[i])
            alts=add(alts,t);fee+=enrm(t,rad)
            if size>1 or ix[0]!=0:feesum+=enrm(t,rad)
    assert alts==e and fee<=3*w and feesum<=24*w*w
    for h in (0,1):
        z={0:F(1)}
        for g in gs:z=emul(z,add({0:F(1)},sc(h,g)))
        assert z==(e if h else {0:F(1)})
    if _%2:
        assert all(not fp[d] for d in range(3,N+1))
    cnt+=1

# exact numerical ledger/tail, weighted by a proof-only scalar, never altering source radii
for _ in range(1000):
    w=F(rng.randrange(1,40),400); N=rng.randrange(2,20); lam=1/(8*w)
    T=trees(N)
    mass=sum(abs(c)*(lam*w)**d for s,d,c in T)
    assert mass<=2*lam*w
    for m in (2,3,4):
        tail=sum(abs(c)*w**d for s,d,c in T if d>=m)
        assert tail<=2*w*lam**(1-m)
    for s,d,c in T:
        b=w
        for n in s:b*=F(1,4)*F(1,2)**n
        assert abs(c)*w**d<=b

# two different same-address child labels must coexist inside one alternative
a,b=F(1,16), F(1,512)
assert (1+a)*(1+b)!=(1+a+b)
# Lift a genuine native arbitrary parent conflict graph to owner alternatives:
# sum over compatible parent subsets, then expand each selected parent's internal catalogue.
for _ in range(128):
    n=4
    children=[[F(rng.randrange(-2,3),64) for _ in range(3)] for i in range(n)]
    H=[rng.randrange(2) for i in range(n)]
    E={(i,j) for i,j in combinations(range(n),2) if rng.randrange(2)}
    parent=[]
    for i,x in enumerate(children):
        p=F(1)
        for a in x:p*=1+H[i]*a
        parent.append(p-1)
    al=[]
    for i,x in enumerate(children):
        al.append([H[i]*x[j] if k==1 else H[i]*x[j]*x[l] if k==2 else H[i]*x[0]*x[1]*x[2]
            for k in range(1,4) for z in combinations(range(3),k)
            for j,l in [(z[0],z[-1])]])
        assert sum(al[-1])==parent[i]
    old=F(1);new=F(1)
    from itertools import product
    for k in range(1,n+1):
        for I in combinations(range(n),k):
            if any((i,j) in E for i,j in combinations(I,2)):continue
            p=F(1)
            for i in I:p*=parent[i]
            old+=p
            for A in product(*(al[i] for i in I)):
                p=F(1)
                for a in A:p*=a
                new+=p
    assert old==new
print('PASS: 20 Euler polynomial identities, 150 full even exterior/unequal radii/flag and parent alternatives, 1000 exact degree-ledger/tail tests, 128 native parent graph lifts, one conflict negative control')
