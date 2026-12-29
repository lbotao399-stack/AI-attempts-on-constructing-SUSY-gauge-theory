"""Finite occupancy audit for sampling.md. No spectral assumption is inferred."""
from itertools import product, combinations
from fractions import Fraction as Q


def check(p, detail):
    if not p:
        raise ArithmeticError(detail)


def outputs(tag, a, b):
    # Empty, first member, second member, or both.
    if tag == 0:
        return [(a, b)]
    if tag == 3:
        return [(a+1, b+1)]
    return [(a+1, b), (a, b+1)]


def visits(how_many, extra):
    # All choices of members and all assignments of the single labels to sides.
    # Lines 0 and 1 have a common paid ball, 2 and 3 another, etc.
    lines = 2*how_many+extra
    cases = 0
    for members in product(range(4), repeat=lines):
        sides = [((), ())]
        for j, tag in enumerate(members):
            next_sides = []
            for aa, bb in sides:
                for a, b in outputs(tag, 0, 0):
                    next_sides.append((aa+((j,) if a else ()), bb+((j,) if b else ())))
            sides = next_sides
        for pair in sides:
            for side in pair:
                if len(side) < 2:
                    continue
                check(len(set(side)) == len(side), side)
                hits = {line//2 for line in side if line < 2*how_many}
                if len(hits) < len(side)//2:
                    return cases, pair
                cases += 1
    return cases, None


def prices():
    # Compare independent constraints on each positive side. Include zero
    # and singleton blocks. A shared witness charged twice would be invalid.
    counts = 0
    for blocks in range(1, 6):
        for k in product(range(7), repeat=blocks):
            J = sum(x//2 for x in k)
            if not J:
                continue
            m = max(1, sum(k))
            loss = 2*(m+1)*Q(1, 256*(m+1))
            margin = Q(129, 64)*J-2*J-loss
            check(margin >= Q(1, 128), k)
            counts += 1
    check(Q(129, 64)-4 < 0, "overlapping marks must not be charged twice")
    return counts


def geometry():
    count = 0
    # One-dimensional sections, with bounded face diameter two as in the proof.
    for R in range(3, 27):
        for r in range(1, R):
            for x, y in product((-r, 0, r), repeat=2):
                for distance in (8*R+1, 9*R, 12*R):
                    check(abs(x)+R <= 2*R, (x, R))
                    check(abs(y)+R <= 2*R, (y, R))
                    check(abs(distance+y-x) > 4*R+2, (x, y, distance))
                    count += 1
    return count


def deletion():
    count = 0
    for occupied in range(1, 12):
        for n in range(occupied+1):
            for kept in combinations(range(occupied), n):
                # Last line can be the sole exception.
                tags = {v//2 for v in kept if v != occupied-1}
                check(len(tags) >= len(kept)//2, (occupied, kept))
                count += 1
    return count


if __name__ == "__main__":
    total = 0
    for clusters in range(4):
        for extra in (0, 1):
            count, bad = visits(clusters, extra)
            check(bad is None, bad)
            total += count
    _, bad = visits(1, 2)
    check(bad is not None, "two exceptional directions should defeat the count")
    print(f"PASS {total} repeated-side assignments, {prices()} block costs,"
          f" {geometry()} spatial checks, {deletion()} restrictions, two-exception control")
