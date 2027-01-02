from functools import lru_cache
from itertools import product
from random import Random

@lru_cache(None)
def wick(w):
    if not w:return [((),(),1)]
    i,*rest=w
    out=[]
    for o,p,s in wick(tuple(rest)):
        out.append(((i,)+o,p,s))
        for k,j in enumerate(o):
            out.append((o[:k]+o[k+1:],((i,j),)+p,s*(-1)**k))
    return out

def realize(w,P):
    if not w:
        assert not P
        return (),(),1
    i,*tail=w
    send=[p for p in P if p[0]==i]
    assert not any(p[1]==i for p in P)
    if not send:
        o,p,s=realize(tuple(tail),P)
        return (i,)+o,p,s
    assert len(send)==1
    pair=send[0];j=pair[1]
    o,p,s=realize(tuple(tail),P-{pair})
    k=o.index(j)
    return o[:k]+o[k+1:],(pair,)+p,s*(-1)**k

def parity(seq):
    return (-1)**sum(x>y for k,x in enumerate(seq) for y in seq[k+1:])

def check(w,cs,local):
    P=frozenset(p for _,ps,_ in local for p in ps)
    o,p,s=realize(w,P)
    assert frozenset(p)==P
    assert [x for x in wick(w) if frozenset(x[1])==P]==[(o,p,s)]
    groups=tuple(i for c in range(max(cs,default=-1)+1) for i in w if cs[i]==c)
    opens=tuple(i for a,_,_ in local for i in a)
    assert parity(groups)*parity(opens)*prodsgn(local)==s
    return 1

def prodsgn(local):
    v=1
    for _,_,s in local:v*=s
    return v

count=0
for n in range(7):
    w=tuple(range(n))
    for cs in product(range(2),repeat=n):
        if n==0:
            count+=check(w,cs,())
            continue
        for local in product(*(wick(tuple(i for i in w if cs[i]==c)) for c in range(max(cs)+1))):
            count+=check(w,cs,local)
r=Random(29102)
for _ in range(200):
    n=r.randrange(1,10);w=tuple(range(n));cs=tuple(r.randrange(4) for _ in w)
    local=[r.choice(wick(tuple(i for i in w if cs[i]==c))) for c in range(max(cs)+1)]
    count+=check(w,cs,local)
print("PASS",count,"global literal Wick union/sign cases, including unique empty")
