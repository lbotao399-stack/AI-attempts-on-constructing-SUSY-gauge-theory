from itertools import product
from math import factorial

def components(keys,reads):
    roots={i:i for i in keys}
    def find(i):
        while roots[i]!=i:i=roots[i]
        return i
    for i in keys:
        for j in keys:
            if reads[i]&reads[j]:roots[find(i)]=find(j)
    return {i:find(i) for i in keys}
checks=0
for n in range(1,7):
    keys=list(range(n))
    # Each source block has its exact shared true site read even if the block has no slots.
    for site in product(range(3),repeat=n):
        base={i:{('a',i),('s',site[i])} for i in keys}
        groups=[{i for i in keys if site[i]==j} for j in range(3)]
        joined={i:set().union(*(base[j] for j in next(g for g in groups if i in g))) for i in keys}
        assert set.union(*base.values())==set.union(*joined.values())
        # Include a chosen route with two otherwise unrelated input origins.
        for a,b in product(keys,repeat=2):
            R=joined[a]|joined[b]|{('path',0)}
            allreads=joined|{n:R}
            comp=components(list(range(n+1)),allreads)
            assert comp[a]==comp[b]==comp[n]
            for g in groups:
                assert len({comp[i] for i in g})<=1
            # All same original exponent-key anchors are shared; original factorial once.
            for g in groups:
                d={r:sum(comp[i]==r for i in g) for r in set(comp.values())}
                prod=1
                for v in d.values():prod*=factorial(v)
                assert prod==factorial(len(g))
            checks+=1
print('whole source origin/route/first divisor finite checks:',checks)
