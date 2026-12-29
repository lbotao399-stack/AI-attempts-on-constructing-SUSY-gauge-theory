"""Exact small finite diagnostics for original (118.3), not proof all lengths."""
from functools import lru_cache
from itertools import product
from collections import Counter
@lru_cache(None)
def B(w):
    if not w: return 1
    if any(a==b for a,b in zip(w,w[1:])): return 0
    return sum(B(w[:i]+w[i+1:]) for i in range(len(w)))
@lru_cache(None)
def C(w):
    if len(w)<2: return 0
    if any(a==b for a,b in zip(w,w[1:]+w[:1])): return 0
    if len(w)==2: return 2
    return sum(C(w[:i]+w[i+1:]) for i in range(len(w)))
@lru_cache(None)
def c(m,n):
    if not m: return 4+2*n
    if not n: return 4+2*m
    return c(m-1,n)+c(m,n-1)
checks=0
for k in range(7):
    for w in product(range(4),repeat=k):
        for m in range(k+1):
            x,y=w[:m],w[m:]
            assert sum(B(x+(b,)+y) for b in range(4))==c(m,k-m)*B(x)*B(y),(x,y)
            checks+=1
        if k:
            assert sum(C((b,)+w) for b in range(4))==6*B(w),w
            checks+=1
n=8; A=(0,4); D=(2,6)
ha,hb,hj=Counter(),Counter(),Counter(); Z=0
for w in product(range(4),repeat=n):
    z=C(w)
    if not z: continue
    a,d=tuple(w[i] for i in A),tuple(w[i] for i in D)
    Z+=z; ha[a]+=z; hb[d]+=z; hj[a,d]+=z
for a,d in product(ha,hb):
    assert Z*hj[a,d]==ha[a]*hb[d],(a,d)
print('exact finite identity checks',checks,'8-cycle arbitrary separated unions:',len(ha)*len(hb),'joint marginals, cyclic total',Z)
print('scope: finite diagnostic only; all lengths from endpoint-deletion induction')
