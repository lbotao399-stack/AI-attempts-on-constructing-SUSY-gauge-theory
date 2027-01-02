from random import Random
r=Random(851)
for k in range(1200):
    # common actual owner keys, distinct physical tie, coincident real values allowed
    pi={i:(r.randrange(3),i) for i in range(30)}
    common=set(r.sample(range(12),r.randrange(1,13)))
    A=common|set(r.sample(range(12,21),r.randrange(10)))
    B=common|set(r.sample(range(21,30),r.randrange(10)))
    ra={v:j for j,v in enumerate(sorted(A,key=pi.get))}
    rb={v:j for j,v in enumerate(sorted(B,key=pi.get))}
    C=r.choice(sorted(common))
    for D in [None,*sorted(common)]:
        for after in [0,1]:
            x=(D is not None and ra[D]<ra[C]+after)
            y=(D is not None and rb[D]<rb[C]+after)
            z=(D is not None and (pi[D]<=pi[C] if after else pi[D]<pi[C]))
            assert x==y==z
    # full unfiltered distinct structural keys, two different retained ordinals
    full=[('delta',u,'branch',v) for u in range(4) for v in (0,1)]
    w=r.choice(full)
    u=[p for p in full if p==w or r.randrange(2)]
    v=[p for p in full if p==w or r.randrange(2)]
    assert full.index(u[u.index(w)])==full.index(v[v.index(w)])
print('PASS: 1200 actual rank-prefix and structural word-index examples (finite diagnostic)')
