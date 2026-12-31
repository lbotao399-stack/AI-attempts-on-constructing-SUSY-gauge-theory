"""Exact canonical exterior/Haar graph fixture (one complete color triplet per site).
The physical mixed leg nonzero proof is analytic in the companion note.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from random import Random
rng=Random(143)

def add(a,b):
    c=dict(a)
    for k,v in b.items():c[k]=c.get(k,Q(0))+v
    return {k:v for k,v in c.items() if v}
def scale(a,c):return {k:v*c for k,v in a.items() if v*c}
def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            inv=sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
            c[i|j]=c.get(i|j,Q(0))+(-1)**inv*x*y
    return {k:v for k,v in c.items() if v}
one={0:Q(1)}
def exp(a,d):
    c=one;t=one
    for k in range(1,d+1):
        t=scale(mul(t,a),Q(1,k));c=add(c,t)
    assert not mul(t,a)
    return c
def log(a,d):
    b=add(a,{0:Q(-1)});t=one;c={}
    for k in range(1,d+1):
        t=mul(t,b);c=add(c,scale(t,Q((-1)**(k+1),k)))
    assert not mul(t,b)
    return c
def proj(a,sites):
    # SO(3) invariant exterior powers of ONE triplet: degrees 0,3 only.
    return {m:v for m,v in a.items() if all((m&s).bit_count() in (0,3) for s in sites)}
def comps(ids,supports):
    left=set(ids);out=[]
    while left:
        group={min(left)}
        while True:
            new={j for j in left if any(supports[i]&supports[j] for i in group)}
            if new<=group:break
            group|=new
        out.append(group);left-=group
    return out
def prod_all(xs):
    out=one
    for x in xs:out=mul(out,x)
    return out

# Color triplet at x, retained triplet. Exact nonzero projected sextic.
sites=[7];b=Q(7,5)
C={(1<<a)|(1<<(a+3)):b for a in range(3)}
P=proj(exp(C,3),sites)
assert proj(C,sites)=={} and proj(mul(C,C),sites)=={}
assert P=={0:Q(1),63:-b**3}
assert log(P,3)=={63:-b**3}
A={9:b};D={18:b,36:b}
assert proj(exp(A,3),sites)==one and proj(exp(D,3),sites)==one
assert proj(exp(add(A,D),3),sites)!=mul(proj(exp(A,3),sites),proj(exp(D,3),sites))
# All H-independent even invariant factor may be pulled through projection.
I={24:Q(2)}
assert proj(exp(add(C,I),3),sites)==mul(exp(I,3),P)

# Actual exterior full factorization fixture: two disjoint H-site triplets,
# same coarse read footprint for ALL labels (deliberate; NOT conflict).
sites=[7,56];cases=0;subsets=0
for trial in range(64):
    labels=[];S=[]
    for i in range(5):
        j=rng.randrange(6);k=rng.randrange(6,12)
        if rng.randrange(3)==0:
            k=rng.randrange(6)
            if k==j:k=(k+1)%6
        m=(1<<j)|(1<<k)
        labels.append({m:Q(rng.randrange(1,5),rng.randrange(1,6))})
        S.append({y for y,mask in enumerate(sites) if m&mask})
    direct=proj(prod_all([add(one,v) for v in labels]),sites)
    total={}
    for flags in product([0,1],repeat=5):
        ids=[i for i,f in enumerate(flags) if f]
        raw=proj(prod_all([labels[i] for i in ids]),sites)
        fact=prod_all([proj(prod_all([labels[i] for i in sorted(group)]),sites) for group in comps(ids,S)])
        assert raw==fact
        total=add(total,fact);subsets+=1
    assert total==direct;cases+=1
print(f"PASS: {cases} source-overlap gas identities; {subsets} exact component factorization checks; Haar sextic and independent-projection negative control")
