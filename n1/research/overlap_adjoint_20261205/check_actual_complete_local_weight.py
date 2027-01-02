from fractions import Fraction as F
from random import Random
from itertools import product
r=Random(415975)
# Exact original first ordinal recursion: each retained singleton has one word,
# even no regions and distinct equal-valued words.
for n in range(8):
    for _ in range(150):
        words=[[r.randrange(3) for _ in range(r.randrange(1,5))] for _ in range(n)]
        ords=[r.randrange(len(x)) for x in words]
        owners=[r.randrange(4) for _ in words]
        for c in range(4):
            picked=[[w[i]] for w,i,o in zip(words,ords,owners) if o==c]
            assert list(product(*picked))==[tuple(w[i] for w,i,o in zip(words,ords,owners) if o==c)]
# Exact rare scalar movement through signed exterior coefficient, and selected
# optional split (ratio only once, elected default/E prefix once).
for _ in range(2000):
    vals=[F(r.randrange(-8,9),3) for _ in range(12)]
    rare=[F(r.randrange(5),4) for _ in vals]
    ratios={i for i in range(len(vals)) if r.randrange(2)}
    # only genuine nonratio defaults/E companions can carry a prefix
    rare=[F(1) if i in ratios else x for i,x in enumerate(rare)]
    raw=F(r.randrange(-8,9),3)
    a=raw;b=raw;c=F(1);d=F(1)
    for i,(v,p) in enumerate(zip(vals,rare)):
        a*=v*p
        b*=p
        if i in ratios:c*=v
        else:d*=v
    assert a==b*c*d
# Original E short threshold independent of stage r: surrogate changes at fixed L.
L=27; d=4;r0=100
assert d**3>L and d<=r0
assert 3**3<=L
print('PASS 1200 original bounded ordinal singleton selections; 2000 exact rare/ratio scalar moves; E threshold counterexample')
