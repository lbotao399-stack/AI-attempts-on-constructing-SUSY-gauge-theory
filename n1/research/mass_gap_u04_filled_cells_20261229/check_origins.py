"""Exact controls for shifted walls, endpoint ties and periodic copy choices."""
from fractions import Fraction as Q
from itertools import product
from math import floor
from random import Random


def closed_range(z, side, radius):
    # Direct intersections of the shell interval with closed cells.
    lo = -floor(-(z - radius) / side) - 1
    hi = floor((z + radius) / side)
    return tuple(range(lo, hi + 1))


def offset(j, z, side, R, n):
    return j - floor(z / side) + R * (1 + n) + 1


def interval_checks():
    count = ties = tight = 0
    for side, q, R, n in product((Q(1, 2), Q(7, 3), Q(9, 16)),
                                 range(-32, 33), range(5), range(5)):
        z = q * side / 8
        radius = side * R * (1 + n)
        near = closed_range(z, side, radius)
        passes = range(floor(z / side) - R*(1+n) - 3,
                       floor(z / side) + R*(1+n) + 4)
        brute = tuple(j for j in passes if j * side <= z + radius and
                      z - radius <= (j + 1) * side)
        assert brute == near
        code = {offset(j, z, side, R, n) for j in brute}
        bound = (2*R+2)*(1+n)
        assert len(code) == len(brute) and min(code) >= 0 and max(code) < bound
        count += 2
        if q % 8 == 0:
            assert len(code) == 2 * R * (1+n) + 2
            ties += 1
        if len(code) == bound:
            tight += 1
    assert tight and ties
    return count + ties, tight


def period_checks():
    gen = Random(1766)
    cases = wrong = crosses = 0
    for H in (1, 2, 3, 9, 27):
        for m in (1, 2, 11):
            a0 = Q(1, 32*3**m)
            side = 2*m*a0
            margin = a0/8
            for R, n in product(range(4), range(4)):
                radius = side * R * (1+n)
                for _ in range(8):
                    z = tuple(gen.randrange(-16*H, 16*H+1)*side/8 for _ in range(4))
                    seen = {}
                    for _ in range(16):
                        js = tuple(gen.choice(closed_range(t, side, radius)) for t in z)
                        base = tuple((j+H) % (2*H) - H for j in js)
                        copies = tuple((j-c)//(2*H) for j, c in zip(js, base))
                        assert all(-H <= c < H and c + 2*H*u == j
                                   for j, c, u in zip(js, base, copies))
                        codes = tuple(offset(j, t, side, R, n) for j, t in zip(js, z))
                        assert seen.setdefault(codes, base) == base
                        assert all(0 <= t < (2*R+2)*(1+n) for t in codes)
                        cases += 3
                        wrong += sum(abs(c + u - j) > 0
                                     for j, c, u in zip(js, base, copies))
                    # A valid source can straddle a shifted wall even with a margin.
                    u = gen.randrange(-H, H)
                    start = u * side
                    wall = start + a0/2
                    assert start + margin <= wall - a0/4 < wall < wall + a0/4 <= start + side - margin
                    crosses += 1
    assert wrong and crosses
    return cases + crosses, crosses


def main():
    x, tight = interval_checks()
    y, crosses = period_checks()
    print("PASS", x+y, "shift and periodic controls,", tight, "tight intervals,",
          crosses, "wall crossings")


if __name__ == "__main__":
    main()
