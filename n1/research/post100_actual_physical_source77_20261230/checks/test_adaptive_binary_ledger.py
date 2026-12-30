"""Exact finite binary Chern bookkeeping receiver; not an estimate of physical flux."""
import random
from collections import Counter
rng=random.Random(77277)

def dot(mask,q):return sum(v*q[k] for k,v in mask.items())
def restrict(mask,n):
    return {k:mask.get(2*k+1,0) for k in range(n)}
def add(a,b):
    return {k:a.get(k,0)+b.get(k,0) for k in set(a)|set(b)}
def sub(a,b):
    return add(a,{k:-v for k,v in b.items()})

# 1-dimensional labels represent the distinguished crossing-child map;
# the algebra is exactly the same for 4-dimensional cube indices.
for t in range(2000):
    sizes=[128,64,32,16,8,4]
    K=[{k:rng.randrange(2) for k in range(n)} for n in sizes]
    P=[{k:rng.randrange(2) for k in range(sizes[0])}]
    P += [restrict(K[j], sizes[j+1]) for j in range(len(sizes)-1)]
    D=[sub(k,p) for k,p in zip(K,P)]
    q=[{k:rng.randrange(-100,101) for k in range(n)} for n in sizes]
    lhs=sum(dot(d,v) for d,v in zip(D,q))
    I=P[0];F=D[0];rhs=0;births=sum(v!=0 for v in F.values());parked=0;alive_visits=0
    tags={k:(0,k) for k,v in F.items() if v};started=set(tags.values());stopped=set()
    B=rng.randrange(1,5)
    for j,n in enumerate(sizes):
        assert F==sub(K[j],I) and all(abs(v)<=1 for v in F.values())
        alive_visits+=len(tags)
        if j==len(sizes)-1:
            A=set(tags)
        else:
            A={k for k,tag in tags.items() if j-tag[0]>=B or rng.randrange(3)==0}
        G={k:(v if k in A else 0) for k,v in F.items()}
        R=sub(F,G)
        rhs+=dot(G,q[j]);parked+=len(A)
        for k in A:
            assert tags[k] not in stopped
            stopped.add(tags[k])
        newI={k:(K[j][k] if k in A else I[k]) for k in I}
        if j==len(sizes)-1:
            assert not any(R.values())
            break
        Cr=restrict(R,sizes[j+1])
        # A symbolic exact flux is the difference of the two density sums.
        rhs+=dot(R,q[j])-dot(Cr,q[j+1])
        incoming=restrict(R,sizes[j+1]);newtags={}
        for k in range(sizes[j+1]):
            d=D[j+1][k];r=incoming[k]
            assert not (d and r and d==r)
            if d and not r:
                tag=(j+1,k); assert tag not in started; started.add(tag)
                newtags[k]=tag;births+=1
            elif r and not d:
                newtags[k]=tags[2*k+1]
        tags=newtags
        I=restrict(newI,sizes[j+1]);F=add(Cr,D[j+1])
        assert len(tags)==sum(v!=0 for v in F.values())
    assert lhs==rhs and parked<=births and alive_visits<=(B+1)*births
print("PASS 2,000 exact random adaptive binary reference ledgers, collision/age/parking counts.")
print("No bound on the physical interpolation flux or correlated source norm is implied.")
