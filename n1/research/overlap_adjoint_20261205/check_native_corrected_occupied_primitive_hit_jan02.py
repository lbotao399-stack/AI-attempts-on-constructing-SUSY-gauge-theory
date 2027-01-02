#!/usr/bin/env python3
"""Finite combinatorial diagnostics for distinct seed/role hit prices."""
from itertools import combinations,product
from fractions import Fraction as F
from collections import defaultdict
from random import Random
rng=Random(20270102)
tests=0
sites=list(product(range(3),repeat=2))
nbr={x:set(y for y in sites if sum(abs(a-b) for a,b in zip(x,y))==1) for x in sites}
D=max(len(v) for v in nbr.values())
def connected(S):
    todo=[min(S)];vis=set(todo)
    while todo:
        x=todo.pop()
        for y in nbr[x]&S:
            if y not in vis:vis.add(y);todo.append(y)
    return vis==S
for root in sites:
    for m in range(1,len(sites)+1):
        sets=[set(s) for s in combinations(sites,m) if root in s]
        C=[S for S in sets if connected(S)]
        assert len(C)<=D**(2*(m-1))
        walks=set()
        for S in C:
            seen={root};walk=[root]
            def dfs(x):
                for y in sorted(nbr[x]&S):
                    if y not in seen:
                        seen.add(y);walk.append(y);dfs(y);walk.append(x)
            dfs(root)
            assert len(walk)==2*(m-1)+1 and set(walk)==S
            assert tuple(walk) not in walks
            walks.add(tuple(walk))
        tests+=1
# One distinct representative per shared role attachment: exact positive price
# of all imposed events under independent rational diagnostic law. Repeated
# attachments retain individual factors but cannot earn another tail.
nt=0
for _ in range(75):
    p={i:F(rng.randrange(1,4),10) for i in range(4)}
    roles=[(rng.randrange(4),F(rng.randrange(1,6),7)) for j in range(5)]
    direct=F(0)
    for flags in product([False,True],repeat=4):
        w=F(1)
        for i,f in enumerate(flags):w*=p[i] if f else 1-p[i]
        for rep,u in roles:w*=u*int(flags[rep])
        direct+=w
    bound=F(1)
    for rep,u in roles:bound*=u
    for i in {rep for rep,u in roles}:bound*=p[i]
    assert direct==bound
    nt+=1
# Selected role event read twice: erroneous independent factor is strictly less.
assert F(1,5)**2 < F(1,5)
print(f"PASS: {tests} exact rooted connected seed degree/walk checks, {nt} exact shared-tail attachment checks, repeated-tail negative control")
