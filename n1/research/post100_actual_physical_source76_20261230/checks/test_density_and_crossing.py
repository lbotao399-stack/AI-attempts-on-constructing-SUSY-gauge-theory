"""Combinatorial checks, not a test of physical source estimates."""
import random
from itertools import product
from fractions import Fraction
rng=random.Random(12076)

# Dyadic partition: test selected boxes pass, cover exact flags once,
# and use no more than 16*eps^{-1} flags per kept nonminimum parent.
def check_partition(d,side,base,flags,eps):
    def split(lo,n,points):
        if not points:return []
        assert len(points)<=eps*n**d
        if n==base:return [(lo,n,points)]
        half=n//2
        children=[tuple(x+bit*half for x,bit in zip(lo,b)) for b in product(range(2),repeat=d)]
        groups={c:[] for c in children}
        for p in points:
            c=tuple(x+half*((y-x)//half) for x,y in zip(lo,p))
            groups[c].append(p)
        cp=[len(groups[c]) for c in children]
        if any(v>eps*half**d for v in cp):
            assert n**d < 2**d/eps*len(points)
            return [(lo,n,points)]
        return [b for c in children for b in split(c,half,groups[c])]
    boxes=split((0,)*d,side,list(flags))
    flat=[p for _,_,ps in boxes for p in ps]
    assert len(flat)==len(set(flat))==len(flags) and set(flat)==flags
    assert sum(n**d for _,n,_ in boxes)<=max(base**d,2**d/eps)*len(flags)

for trial in range(300):
    d=4;side=16;base=2;eps=Fraction(1,16)
    flags={tuple(rng.randrange(side) for _ in range(d)) for _ in range(rng.randrange(1,180))}
    # Add clustered flags to exercise keep-parent branch.
    c=tuple(rng.randrange(side-3) for _ in range(d))
    flags.update(tuple(x+y for x,y in zip(c,b)) for b in product(range(3),repeat=d))
    check_partition(d,side,base,flags,eps)

# In 4d literal L-copy, q has support at one unique crossing child per coarse cube.
# Arbitrary signed roster f not necessarily whole children.
for trial in range(400):
    q={p:rng.randrange(-12,13) for p in product(range(2),repeat=4)}
    L=3
    cross=lambda p:tuple(L*x+L-1 for x in p)
    qcopy={cross(p):v for p,v in q.items()}
    f={p:rng.randrange(-1,2) for p in product(range(2*L),repeat=4)}
    assert sum(f[p]*v for p,v in qcopy.items())==sum(f[cross(p)]*v for p,v in q.items())

# Directional vs exact rank matching on integer-four shifts, independently
# of the gauge realization/capacity and local action hypotheses.
eps=Fraction(1,4)
for trial in range(1000):
    raw=Fraction(rng.randrange(-400,401),20)
    baseline=raw+4*rng.randrange(-50,51)
    qplus=baseline
    qminus=baseline
    while qplus<-eps:qplus+=4
    while qplus>=4-eps:qplus-=4
    while qminus<=-4+eps:qminus+=4
    while qminus>eps:qminus-=4
    dp=raw-qplus;dm=raw-qminus
    assert dp%4==dm%4==0
    if dp>0:assert raw>=4-eps
    if dm<0:assert raw<=-4+eps
    if abs(raw)<4-eps:assert dp<=0<=dm

print("PASS 300 adaptive density partitions, 400 signed crossing projections, 1000 principal rank arithmetic trials")
print("No interacting probability, uniform source estimate, or score closure tested.")
