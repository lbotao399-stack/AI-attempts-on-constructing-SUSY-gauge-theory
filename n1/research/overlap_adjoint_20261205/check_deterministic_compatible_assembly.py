import random,itertools
R=random.Random(1627)
for _ in range(10000):
    n=R.randrange(1,9); keys=list(range(n)); comp={k:R.randrange(1,5) for k in keys}
    roles=[R.randrange(n) for i in range(R.randrange(0,10))]
    # All role occurrences have a fixed numbered source, even empty.
    fb=[set() for i in roles]; fm=[set() for i in roles]
    for i in range(R.randrange(20) if roles else 0):fb[R.randrange(len(roles))].add(i)
    for i in range(R.randrange(20) if roles else 0):fm[R.randrange(len(roles))].add(i)
    regOwners=[R.randrange(n) for j in range(R.randrange(0,6))]
    rows=[[R.randrange(2) for i in range(R.randrange(1,4))] for j in regOwners]
    ords=tuple(R.randrange(len(row)) for row in rows)
    ordRows=list(itertools.product(*(range(len(row)) for row in rows)))
    j=ordRows.index(ords)
    a=set().union(*fb)
    b=set(range(R.randrange(0,15)))
    slots=[('A',x) for x in sorted(a)]+[('C',x) for x in sorted(b)]
    owners={('A',x):roles[i] for i,B in enumerate(fb) for x in B}
    owners.update({('C',x):R.randrange(n) for x in b})
    lab={}
    for v in slots:
        friends=[w for w in slots if comp[owners[v]]==comp[owners[w]]]
        role=R.randrange(3)
        lab[v]=('send',R.choice(friends),R.randrange(3)) if role==0 else ('open',R.randrange(6),R.randrange(3)) if role==1 else ('accept',)
    # Fixed full input data, with literal distinct labels of equal numerical value.
    source={k:R.randrange(4) for k in keys}; rare={k:(R.randrange(2),R.randrange(3)) for k in keys}
    trace={k:(source[k],[(i,fb[i],fm[i]) for i in range(len(roles)) if roles[i]==k],
              [(i,ords[i]) for i in range(len(rows)) if regOwners[i]==k],
              [(v,lab[v]) for v in slots if owners[v]==k],rare[k]) for k in keys}
    local={g:{k:trace[k] for k in keys if comp[k]==g} for g in set(comp.values())}
    # No search for an original global completion: exact local keyed sources.
    t={k:v for family in local.values() for k,v in family.items()}
    f=sorted(itertools.chain.from_iterable(v[1] for v in t.values()))
    assert [v[1] for v in f]==fb and [v[2] for v in f]==fm
    r=sorted(itertools.chain.from_iterable(v[2] for v in t.values()))
    reconstructed=tuple(v for _,v in r)
    assert reconstructed==ords and ordRows.index(reconstructed)==j
    raw=list(itertools.chain.from_iterable(v[3] for v in t.values()))
    assert len(raw)==len(slots)==len(dict(raw))
    labels=dict(raw)
    assert labels==lab
    assert {x for s,x in labels if s=='A'}==a and {x for s,x in labels if s=='C'}==b
    for v,h in raw:
        if h[0]=='send':
            assert h[1] in labels and comp[owners[v]]==comp[owners[h[1]]]
    assert {k:v[0] for k,v in t.items()}==source and {k:v[4] for k,v in t.items()}==rare
print('PASS: 10000 compatible complete trace assemblies, genuine distinct regional ordinals and dependent input labels')
