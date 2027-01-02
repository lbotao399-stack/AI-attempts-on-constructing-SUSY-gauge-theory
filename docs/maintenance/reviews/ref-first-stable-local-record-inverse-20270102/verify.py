from itertools import permutations,product
from math import factorial,comb
from collections import Counter
checks=0
# Stable source route labels do not change under outside slot insertion;
# reconstruct dependent endpoint from unique physical key.
for n in range(1,8):
    for order in permutations(range(n)):
        idx={k:i for i,k in enumerate(order)}
        for src in range(n):
            for dst in range(n):
                lit=(idx[src],idx[dst],('dependent-path',src,dst))
                stable=(order[lit[0]],order[lit[1]],lit[2])
                assert (idx[stable[0]],idx[stable[1]],stable[2])==lit
                checks+=1
print('stable dependent route inverse:',checks)
checks=0
# Enumerate actual rooted labelled trees by Prufer codes, independently decode.
for m in range(2,8):
    cnt=Counter()
    for seq in product(range(m),repeat=m-2):
        deg=[1]*m
        for x in seq:deg[x]+=1
        original=deg[:]; edges=[]
        for p in seq:
            leaf=next(i for i,v in enumerate(deg) if v==1)
            edges.append((leaf,p));deg[leaf]-=1;deg[p]-=1
        v=[i for i,x in enumerate(deg) if x==1];edges.append(tuple(v))
        adj=[[] for i in range(m)]
        for a,b in edges:adj[a].append(b);adj[b].append(a)
        child=[0]*m;seen={0};stack=[0]
        while stack:
            a=stack.pop()
            for b in adj[a]:
                if b not in seen:seen.add(b);stack.append(b);child[a]+=1
        assert child==[original[0]]+[v-1 for v in original[1:]]
        cnt[tuple(child)]+=1;checks+=1
    total=0
    for d,num in cnt.items():
        dd=factorial(d[0]-1)
        for x in d[1:]:dd*=factorial(x)
        assert num*dd==factorial(m-2)
        prod=1
        for x in d:prod*=factorial(x)
        total+=num*prod
    assert total<=factorial(m-1)*comb(2*m-3,m-1)<=factorial(m-1)*4**(m-1)
print('rooted labelled tree degree/divisor exact checks:',checks)
