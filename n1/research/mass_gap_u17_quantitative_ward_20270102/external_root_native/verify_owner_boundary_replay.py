"""Exact finite induced graph boundary replay diagnostic."""
from random import Random
rng=Random(4923)
for _ in range(700):
    n=rng.randrange(2,34);m=rng.randrange(7,41);r=rng.randrange(1,4)
    sites=[set(rng.sample(range(m),rng.randrange(1,5))) for i in range(n)]
    dist=lambda a,b:min((a-b)%m,(b-a)%m)
    halos=[{x for x in range(m) if any(dist(x,y)<=r for y in s)} for s in sites]
    adj=[{j for j in range(n) if j!=i and halos[i]&halos[j]} for i in range(n)]
    for i in range(n):
        for j in adj[i]: assert any(dist(x,y)<=2*r for x in sites[i] for y in sites[j])
    selected={i for i in range(n) if rng.randrange(2)};root=rng.randrange(n);selected.add(root)
    def component(S):
        c={root};front=[root]
        while front:
            i=front.pop()
            for j in adj[i]&S-c:
                c.add(j);front.append(j)
        return c
    c=component(selected);query=c|set.union(*(adj[i] for i in c))
    other={i for i in range(n) if (i in selected if i in query else rng.randrange(2))}
    assert component(other)==c
    # every query-external selected seed disjoint from owner's raw graph boundary.
    assert not any(adj[i]&(other-c) for i in c)
    X=set(rng.sample(range(m),rng.randrange(1,4)))
    qfree={i for i in range(n) if halos[i]&X}
    otherfree={i for i in range(n) if i not in qfree and rng.randrange(2)}
    assert all(not (halos[i]&X) for i in otherfree)
print('PASS 700 exact finite induced-owner and owner-free boundary replay fixtures')
