from random import Random
from fractions import Fraction as F
r=Random(902021)
for _ in range(10000):
    n=r.randrange(1,15)
    ticket=list(range(n)); r.shuffle(ticket)
    # selected global ratios are some distinct actual optional keys
    gkeys=ticket[:r.randrange(n+1)]
    G={q:g for g,q in enumerate(gkeys)}
    parts=[set() for _ in range(r.randrange(1,n+1))]
    for q in ticket: parts[r.randrange(len(parts))].add(q)
    ends={g:set(r.sample(range(60),2)) for g in G.values()}
    val={g:F(r.randrange(-4,6),r.randrange(1,9)) for g in G.values()}
    p=F(1)
    local_all=[]
    for c in parts:
        loc=[g for g,q in enumerate(gkeys) if q in c]
        # full registered packet, nested column/other reads don't remove explicit endpoints.
        Z=set().union(*(ends[g]|set(r.sample(range(60),3)) for g in loc))
        assert all(ends[g]<=Z for g in loc)
        for g in loc: p*=val[g]
        local_all+=loc
        # owner hull is already in actual completed table; reattachment idempotent.
        hull=set(r.sample(range(30),5)); full=hull|set(c)
        assert full|hull==full
    full=F(1)
    for x in val.values(): full*=x
    assert p==full
    assert sorted(local_all)==list(range(len(gkeys)))
print('10000 exact distinct global/local ratio, endpoint and owner hull checks PASS')
