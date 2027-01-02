import random,itertools
R=random.Random(37)
for _ in range(1000):
    n=R.randrange(1,6); physical=tuple(R.randrange(n) for i in range(R.randrange(1,6)))
    f={tuple(zip(physical,col)) for col in itertools.product(range(3),repeat=len(physical))}
    assert len(f)==3**len(physical)
    raw={R.choice(tuple(f)) for i in range(R.randrange(1,5))}
    keep={tuple(zip(tuple(a for a,c in v),col)) for v in raw for col in itertools.product(range(3),repeat=len(v))}
    assert keep==f
    chosen={v for v in keep if R.randrange(9)==0}
    assert chosen<=keep
    Z={j for v in chosen for j in v[:2]}
    Zc={(p,c) for p,_ in Z for c in range(3)}
    assert Z<=Zc and {p for p,_ in Zc}=={p for p,_ in Z}
print('PASS: 1000 geometric ordered color cuts, selected subsets and explicit coordinate closures')
