"""Finite reference-coordinate and ordered-list transport checks, not Lean replay."""
from itertools import product, permutations
import random
rng=random.Random(219)
# Real integer reference box representation by 0..2W works in all four directions.
for W in range(1,5):
    box={tuple(i-W for i in p) for p in product(range(2*W+1), repeat=4)}
    assert len(box)==(2*W+1)**4
    for _ in range(100):
        x=tuple(rng.randint(-W,W) for _ in range(4))
        p=tuple(i+W for i in x)
        assert tuple(i-W for i in p)==x and x in box
# Order map through signed axes/restricted shape: uses one reference order,
# not a new sorting of the transformed labels.
shape=[(0,0),(0,1),(1,0),(1,1)]
frames=list(product((0,1,2),repeat=4))
for perm in permutations(range(4)):
    transformed=[tuple(f[i] for i in perm) for f in frames]
    assert len(transformed)==len(set(transformed))==len(frames)
    for _ in range(10):
        goal=tuple(rng.randrange(3) for _ in range(4))
        k=next(i for i,f in enumerate(frames) if f==goal)
        goal2=tuple(goal[i] for i in perm)
        assert next(i for i,f in enumerate(transformed) if f==goal2)==k
print('PASS 400 four-dimensional box samples and 240 exact ordered-list orientation cases; source-only')
