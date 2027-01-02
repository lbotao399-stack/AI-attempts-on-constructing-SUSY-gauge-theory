import random,itertools
rng=random.Random(79)
for _ in range(10000):
    n=rng.randrange(0,10); m=rng.randrange(1,5)
    comp=[rng.randrange(m) for i in range(n)]
    A=[set() for i in range(n)]; I=[set() for i in range(n)]
    for x in range(rng.randrange(0,30) if n else 0): A[rng.randrange(n)].add(x)
    for x in range(rng.randrange(0,15) if n else 0): I[rng.randrange(n)].add(x)
    def chain(L):
        return [(a,set().union(*L[i+1:])) for i,a in enumerate(L)]
    for L in [A,I]:
        glob=chain(L); loc=[[(i,L[i]) for i in range(n) if comp[i]==g] for g in range(m)]
        reconstructed=[a for i,a in sorted(itertools.chain.from_iterable(loc))]
        assert chain(reconstructed)==glob
        for g in range(m):
            assert set().union(*(a for _,a in loc[g]))=={x for i,a in enumerate(L) if comp[i]==g for x in a}
            assert len(chain([a for _,a in loc[g]]))==comp.count(g)
    rs=[[rng.randrange(3) for i in range(rng.randrange(0,4))] for j in range(rng.randrange(0,6))]
    rev=rs[::-1]; own=[rng.randrange(m) for _ in rev]
    original=list(itertools.product(*rev))
    tagged=list(itertools.product(*(list(enumerate(r)) for r in rev)))
    assert [tuple(v for j,v in row) for row in tagged]==original
    for row in tagged:
        loc=[[(i,v) for i,v in enumerate(row) if own[i]==g] for g in range(m)]
        assert tuple(v for _,v in sorted(itertools.chain.from_iterable(loc)))==row
print('PASS: 10000 owner/mark/region ordinal cases with repeated raw values and empty roles')
