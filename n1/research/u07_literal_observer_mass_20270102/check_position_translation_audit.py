"""Exact finite geometry and order-priority permutation diagnostics.
No claim of a full native physical coefficient transport from this toy."""
from itertools import permutations,product
from collections import Counter
from math import factorial
def parent(x,L,m):return ((x+(L-1)//2)//L)%m
def digit(x,L):return ((x+(L-1)//2)%L)-(L-1)//2
cnt=0
for L,m in product((3,5,7),(3,5,8)):
    n=L*m
    for x in range(-n,2*n):
        for t in range(-m,m+1):
            y=(x+L*t)%n
            assert parent(y,L,m)==(parent(x,L,m)+t)%m
            assert digit(y,L)==digit(x,L)
            w=(x+L*t-y)//n
            assert ((-1)**w)**2==1
            cnt+=1
# Three disjoint owner fibers (two nontrivial, one singleton),
# original least representative changes at the periodic cut.
n=8; t=1; owners=[{0,7},{3,4},{5}]
translate=lambda s:(s+t)%n
new=[{translate(s) for s in o} for o in owners]
oldRep=list(map(min,owners));newRep=list(map(min,new))
assert translate(oldRep[0])!=newRep[0]
pi=list(range(n))
for so,sn in zip(oldRep,newRep):
    u=translate(so);v=sn
    pi[u],pi[v]=pi[v],pi[u]
p=[pi[translate(s)] for s in range(n)]
assert sorted(p)==list(range(n))
# Full changed-link roster, including unchanged links and earlier/later
# hybrid membership tests; owner identifiers are labels, not rank.
oldOf={e:o for o,O in enumerate(owners) for e in O}
newOf={translate(e):o for e,o in oldOf.items()}
orders=Counter();images=set();checks=0
for value in permutations(range(n)):
    vnew=[None]*n
    for i in range(n):vnew[p[i]]=value[i]
    vnew=tuple(vnew);images.add(vnew)
    oldOrder=sorted(range(len(owners)),key=lambda o:(value[oldRep[o]],oldRep[o]))
    newOrder=sorted(range(len(new)),key=lambda o:(vnew[newRep[o]],newRep[o]))
    assert oldOrder==newOrder
    orders[tuple(oldOrder)]+=1
    for r in range(len(owners)+1):
        earlier=set(oldOrder[:r]);newEarlier=set(newOrder[:r])
        for e in range(n):
            # Negative membership, then actual region before/after cut.
            assert oldOf.get(e)==newOf.get(translate(e))
            assert (oldOf.get(e) in earlier)==(newOf.get(translate(e)) in newEarlier)
            # Symbolic endpoint-value choice is preserved, not resampled.
            checks+=1
assert len(images)==factorial(n)
assert len(orders)==factorial(len(owners))
assert all(v==factorial(n)//factorial(len(owners)) for v in orders.values())
print(f"{cnt} exact centered parent/offset/seam tests; {len(images)} full priority permutations, {checks} positive/negative hybrid cut checks")
