"""Exact lift/cyclic support-budget checks, not a physical history sample."""
import random
from itertools import product
from math import prod
from fractions import Fraction as F

rng=random.Random(20270102)
fixed=0
variable=0
for L,J,W in product((3,5,9),(6,7,10),(10,31,57)):
    for depth in range(1,21):
        R=L**depth
        scales=[L**(depth-j) for j in range(1,depth+1)]
        H=W*sum(scales)
        assert F(H)==F(W*(R-1),L-1)
        assert sum(2*(J-1)*(L-1)*s for s in scales)==2*(J-1)*(R-1)
        # All extreme one-stage signed directions, every prefix.
        for sign in (-1,1):
            loc=0
            for j,s in enumerate(scales):
                loc+=sign*W*s
                assert abs(loc)<=H
        fixed+=1

# Variable-ratio telescope and random signed lifted query paths:
# every local stencil choice may differ, but no additional factor
# counts the branches. All intermediate prefixes obey the same hull.
for depth in range(1,50):
    for trial in range(5):
        ls=[rng.choice((3,9,27)) for _ in range(depth)]
        R=prod(ls)
        scales=[prod(ls[s+1:]) for s in range(depth)]
        C=rng.randrange(1,8)
        ws=[C*(L-1) for L in ls]
        assert sum(w*s for w,s in zip(ws,scales))==C*(R-1)
        # One physical periodic side and root near a seam.
        n=R*2
        root=[n-1,0,n-2,1]
        dx=[0]*4
        for w,s in zip(ws,scales):
            choices=[rng.randrange(-w,w+1) for _ in range(4)]
            dx=[x+c*s for x,c in zip(dx,choices)]
            for a,x in enumerate(dx):
                offset=((root[a]+x)%n-root[a])%n
                cyclic=min(offset,n-offset)
                assert cyclic<=abs(x)<=C*(R-1)
        variable+=1

# Signed Manhattan walks in four dimensions: adjacent exchanges
# preserve length and exact backtracks shorten the walk. Every
# new plaquette corner in the swap belongs to the old length hull.
walk_checks=0
for trial in range(300):
    seq=[(rng.randrange(4),rng.choice((-1,1))) for _ in range(rng.randrange(2,60))]
    L0=len(seq)
    def vertices(seq):
        x=[0]*4
        out=[tuple(x)]
        for a,e in seq:
            x[a]+=e
            out.append(tuple(x))
        return out
    end=vertices(seq)[-1]
    while True:
        idx=next((j for j in range(len(seq)-1) if seq[j][0]>seq[j+1][0]),None)
        if idx is None:
            break
        seq[idx],seq[idx+1]=seq[idx+1],seq[idx]
        vv=vertices(seq)
        assert vv[-1]==end
        assert all(sum(map(abs,x))<=L0 for x in vv)
        walk_checks+=1
    j=0
    while j+1<len(seq):
        if seq[j][0]==seq[j+1][0] and seq[j][1]==-seq[j+1][1]:
            del seq[j:j+2]
            j=max(0,j-1)
            assert vertices(seq)[-1]==end
            assert len(seq)<=L0
            walk_checks+=1
        else:
            j+=1
print('PASS',fixed,'fixed-stage exact telescope checks;',
      variable,'variable signed-prefix/cyclic checks;',walk_checks,
      'adjacent-sort/cancellation lift checks')
