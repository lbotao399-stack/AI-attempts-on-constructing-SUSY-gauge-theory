from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(8261)
# Actual finite held path geometry precedes the flattened endpoints.
for _ in range(500):
    keep={((i,s),(j,t)):list(range(rng.randint(1,5))) for i,s,j,t in product(range(2),range(2),range(2),range(2))}
    block={(i,j,p):[[F(rng.randint(-5,5),7) for _ in range(3)] for _ in range(3)] for (i,j),ps in keep.items() for p in ps}
    reads={(i,j,p):((i[0],j[0]),p) for (i,j),ps in keep.items() for p in ps}
    def src(slot):return ((slot[0],slot[1]),slot[2])
    def entry(i,j,p):
        x,a=src(i);y,b=src(j)
        return block[x,y,p][a][b],reads[x,y,p]
    for (i,j),ps in keep.items():
        for p in ps:
            allentries=[entry((*i,a),(*j,b),p) for a,b in product(range(3),repeat=2)]
            assert len(allentries)==9
            assert all(r==reads[i,j,p] for v,r in allentries)
            assert [v for v,r in allentries]==[block[i,j,p][a][b] for a,b in product(range(3),repeat=2)]
for _ in range(500):
    roles=[rng.choice(('D','SL','E','K','B','optional','region')) for _ in range(rng.randrange(8))]
    physical=[range(rng.randrange(1,5)) if r not in ('D','SL') else [None] for r in roles]
    p=list(product(*physical))
    stripped=[tuple(a for a,r in zip(row,roles) if r not in ('D','SL')) for row in p]
    assert len(stripped)==len(set(stripped))==len(p)
    assert set(stripped)==set(product(*[A for A,r in zip(physical,roles) if r not in ('D','SL')]))
print('PASS 500 full held color-key read/value fibers and 500 deterministic post Unit source products without outside multiplicity')
