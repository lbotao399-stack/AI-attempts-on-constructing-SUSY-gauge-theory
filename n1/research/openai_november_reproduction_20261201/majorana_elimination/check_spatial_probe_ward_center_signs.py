"""Count the actual changed fundamental faces on the two sides of the source sheet."""
from collections import Counter
from fractions import Fraction

import numpy as np
from itertools import combinations, product


def check_sheet(period):
    coloring = [1 + (s % 2) for s in range(period)]
    if period % 2:
        coloring[-1] = 3

    def color(site, direction):
        return coloring[sum(site[:direction+1]) % period]

    def advance(site, direction):
        step = list(site)
        step[direction] = (step[direction]+1) % period
        return tuple(step)

    count = Counter()
    for site in product(range(period), repeat=3):
        for i in range(3):
            count[color(site,i)] += 2
        for i,j in combinations(range(3),2):
            face = color(site,i) ^ color(advance(site,i),j) ^ color(advance(site,j),i) ^ color(site,j)
            count[face] += 1
    assert count == {i:3*period**3 for i in (1,2,3)}
    for mask in (1,2,3):
        flipped = sum(v for c,v in count.items() if (mask & c).bit_count() % 2)
        assert flipped == 6*period**3


PLANES = ((0,1),(0,2),(1,2))


def magnetic_faces(links):
    return np.stack([links[i] ^ np.roll(links[j],-1,axis=i) ^
                     np.roll(links[i],-1,axis=j) ^ links[j] for i,j in PLANES])


def step(site, axis, distance, period):
    shifted = list(site)
    shifted[axis] = (shifted[axis]+distance) % period
    return tuple(shifted)


def incident(edge, period):
    axis, *site = edge
    site = tuple(site)
    for plane,(i,j) in enumerate(PLANES):
        if axis in (i,j):
            yield (plane,*site)
            yield (plane,*step(site, j if i==axis else i, -1,period))


def fix_count(mask, frozen, target):
    delta = target-int(mask.sum())
    if not delta:
        return
    available = np.flatnonzero(~frozen & (mask != (delta>0)))
    assert len(available) >= abs(delta)
    mask.flat[available[:abs(delta)]] = delta>0


def construct(period, target, bound):
    shape = (3,period,period,period)
    low = np.zeros(shape, dtype=bool)
    high = np.zeros_like(low)
    coloring = np.array([1 + s%2 for s in range(period)])
    if period%2:
        coloring[-1] = 3
    coordinates = np.indices(shape[1:])
    for axis in range(3):
        # Whole transverse sheets first, then the last partially occupied sheet.
        order = (axis*period+coordinates[axis])*period**2
        rest = [j for j in range(3) if j!=axis]
        low[axis] = order+period*coordinates[rest[0]]+coordinates[rest[1]] < target
        high[axis] = coloring[np.sum(coordinates[:axis+1],axis=0)%period] != 1
    frozen = np.zeros_like(low)
    fix_count(high,frozen,target)
    switches = []
    for z in (2,8,14,20):
        first, middle, last = [(0,0,y,z) for y in (0,4,5)]
        for edge in (first,middle):
            for plane,*base in incident(edge,period):
                i,j = PLANES[plane]
                site = tuple(base)
                for item in ((i,*site),(i,*step(site,j,1,period)),
                             (j,*site),(j,*step(site,i,1,period))):
                    frozen[item] = True
        assert frozen[last]
        switches.append((first,middle,last))
    assert int(frozen.sum()) <= 128
    for mask in (low,high):
        mask[frozen] = False
        for _,middle,last in switches:
            mask[middle] = mask[last] = True
        fix_count(mask,frozen,target)
    wanted = bound-2*target
    faces = magnetic_faces(low)
    current = int(faces.sum())
    assert current < wanted < int(magnetic_faces(high).sum())

    def toggle(edge):
        nonlocal current
        low[edge] ^= True
        for face in incident(edge,period):
            current += -1 if faces[face] else 1
            faces[face] ^= True

    leaving = np.argwhere(low & ~high)
    entering = np.argwhere(high & ~low)
    for old,new in zip(leaving,entering,strict=True):
        old,new = tuple(old),tuple(new)
        toggle(old)
        toggle(new)
        if current >= wanted:
            if current > wanted:
                toggle(new)
                toggle(old)
            break
    deficit = wanted-current
    assert 0 <= deficit <= 8 and deficit%2==0
    for first,middle,_ in switches[:deficit//2]:
        toggle(middle)
        toggle(first)
    assert int(low.sum())==target
    recomputed = magnetic_faces(low)
    assert np.array_equal(recomputed,faces)
    assert int(recomputed.sum())==wanted and 2*target+wanted==bound
    return target,wanted


def check_minimal_masks(period):
    count = 3*period**3
    bound = 2*(3*count//4)+2
    lower = bound//3
    upper = (bound+2)//3
    pairs = [construct(period,k,bound) for k in sorted({lower,upper})]
    assert bound%2==0 and bound-2 <= Fraction(3*count,2) < bound
    print(period, "minimum maximal flips", bound, "edge and magnetic counts", pairs)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    for n in (3,4,5,36,45,48):
        check_sheet(n)
    for n in (36,45,48):
        check_minimal_masks(n)
    print("Six sheet geometries and all 18 nonidentity lift counts passed.")
