"""Independent exact checks for slice losses and clipped comparison."""
from fractions import Fraction as F
from itertools import product
from random import Random

import sympy as s

# All masks in an ordinary embedded box, extend to a periodic even
# lattice larger than their link count. Endpoints encode unit steps.
step = (1, 32, 32**2, 32**3)
axes = step + tuple(-x for x in step)
origin = 0


def edge(x, v):
    return (x, v) if v > 0 else (x+v, -v)


def fixed_groups(vertices, cut, directions):
    remaining = set(vertices)
    while remaining:
        stack = [remaining.pop()]
        group, anchored, internal = set(stack), False, 0
        while stack:
            x = stack.pop()
            for v in directions:
                if edge(x, v) in cut:
                    continue
                y = x+v
                if y not in vertices:
                    anchored = True
                    continue
                internal += 1
                if y in remaining:
                    group.add(y)
                    stack.append(y)
                    remaining.remove(y)
        if not anchored:
            assert internal % 2 == 0
            yield group, internal//2


def sweep(mask):
    incident = {x for x, v in mask} | {x+v for x, v in mask}
    count = {x: sum(edge(x,v) in mask for v in axes) for x in incident}
    full = list(fixed_groups(incident, mask, axes))
    trees = [g for g, m in full if len(g) <= 4 and m+1 == len(g)]
    charges = {x: F(0) for x in incident}
    losses = []
    for u in axes:
        incoming = {x+(v if u > 0 else 0) for x,v in mask if v == abs(u)}
        transverse = [v for v in axes if abs(v) != abs(u)]
        groups = list(fixed_groups(incoming, mask, transverse))
        losses.append(len(groups))
        for g, _ in groups:
            for x in g:
                charges[x] += F(1, len(g))
    assert sum(charges.values()) == sum(losses)
    for g in trees:
        assert sum(charges.pop(x) for x in g) <= len(g)+7
    for x, cost in charges.items():
        assert 3*cost <= count[x]
    assert 3*sum(losses) <= 24*len(trees)+2*len(mask)
    assert 12*(min(losses)-len(trees)) <= len(mask)
    return min(losses), len(trees), max(charges.values(), default=F(0))


def graphs():
    masks = []
    incident = [edge(0, v) for v in axes]
    for flags in product([0,1],repeat=8):
        masks.append({e for e,b in zip(incident,flags,strict=True) if b})
    square = {0,1,32,33}
    for sites in [{0,1},{0,1,2},{0,1,2,3}, square, square | {34},
                  square | {1024,2048}, set(range(12))]:
        masks.append({edge(x,v) for x in sites for v in axes if x+v not in sites})
    assert sweep(masks[255])[:2] == (1,1)
    assert sweep(masks[256])[:2] == (1,1)
    assert sweep(masks[259]) == (1,0,F(2))
    # Four-cycles leave a loss in every sweep orientation.
    # Four separated squares, using disjoint pairs of axes equally.
    shape = set()
    for u,v,z in [(1,32,0),(1024,32768,6),(1,1024,12),(32,32768,18)]:
        shape.update([z,z+u,z+v,z+u+v])
    masks.append({edge(x,v) for x in shape for v in axes if x+v not in shape})
    assert sweep(masks[-1])[:2] == (4,0)
    rng = Random(1655)
    sites = [sum(u*v for u,v in zip(t, step,strict=True)) for t in product(range(3),repeat=4)]
    family = sorted({edge(x,v) for x in sites for v in axes})
    for i in range(160):
        masks.append({e for e in family if rng.randrange(16) < i%16})
    for mask in masks:
        sweep(mask)
    assert F(4)+F(10,8)-F(144,25)==F(-51,100)
    # Every allowed local degree pattern with at least two fixed neighbors.
    for f,d,u,a in product(range(9),range(9),range(5),range(5)):
        if f+d == 8 and f>=2 and u<=f and u+2*a == d:
            assert F(u,f)+F(a,2)<=F(d,3)
    return len(masks)


def floors():
    # A rank-one update on a noncommuting positive compression,
    # replicated twice for quaternion multiplicity.
    q = s.Rational
    cases = 0
    for l,h,t,p,u,v in product([0,q(1,100),q(1,8)], [q(1,3),q(1,2)],
                              [q(1,50),q(1,5),q(1,2),1],
                              [q(1,64),q(1,16)], [1,2], [1,-1]):
        a = s.diag(l,h)
        row = s.Matrix([u,v])
        b = a+p*row*row.T
        assert a*b != b*a and all(x>0 for x in b.eigenvals())
        r=t*t
        clip=s.diag(max(l,r),max(h,r))
        floor=s.prod(max(r,x) for x in b.eigenvals())
        assert floor <= (clip+p*row*row.T).det()
        price=1+p*(u*u/(l or 1)+v*v/h)
        w=clip.det()/(r if l==0 else 1)
        assert floor <= w*price
        keep = [i for i,x in enumerate((l,h)) if x>r]
        high=b.extract(keep, keep).det()
        assert high*r**(2-len(keep)) <= floor
        cases += 1
    return cases


print("T1-T7 oriented masks, noncommuting clips",graphs(),floors())
