from random import Random
r=Random(200705)
for _ in range(500):
    n=r.randint(0,20)
    owners=[r.randrange(8) for i in range(n)]
    actual_regions=sorted(set(owners));r.shuffle(actual_regions)
    rank={o:j for j,o in enumerate(actual_regions)}
    regionof=lambda i: rank[owners[i]] if i<n else None
    assert {regionof(i) for i in range(n)}==set(range(len(actual_regions)))
    assert regionof(n) is None
    assert all(actual_regions[regionof(i)]==owners[i] for i in range(n))
    assert all((regionof(i)==regionof(j))==(owners[i]==owners[j])
               for i in range(n) for j in range(n))
    # Fixed merged-region telescoping from two actual endpoint arrays.
    F=[r.randrange(100) for i in range(n+2)]
    V=[r.randrange(100) for i in range(n)]+F[n:]
    H=F[:]
    for j in range(len(actual_regions)):
        for i in range(n):
            if regionof(i)==j:H[i]=V[i]
    assert H==V
print('PASS 500 finite nonempty owner roster / single ordered endpoint telescope cases')
