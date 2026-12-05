"""Check the literal oriented crossing plaquette words on a reflected four-torus."""

from collections import Counter
from itertools import combinations, product


def advance(site, axis, period):
    shifted = list(site)
    shifted[axis] = (shifted[axis] + 1) % period
    return tuple(shifted)


def edge(site, axis, side):
    block = tuple(x // side for x in site)
    internal = tuple(x % side for x in site)
    if internal[axis] == side - 1:
        return None
    corner = [side - 1 - x if i % 2 else x for i, x in zip(block, internal)]
    sign = -1 if block[axis] % 2 else 1
    if sign == -1:
        corner[axis] -= 1
    return tuple(corner), axis, sign


def check(side, boxes):
    period = side * boxes
    counts = Counter()
    for site in product(range(period), repeat=4):
        for i, j in combinations(range(4), 2):
            seams = int(site[i] % side == side-1) + int(site[j] % side == side-1)
            if seams == 0:
                continue
            word = [(edge(site, i, side), 1),
                    (edge(advance(site, i, period), j, side), 1),
                    (edge(advance(site, j, period), i, side), -1),
                    (edge(site, j, side), -1)]
            tangent = [(entry[:2], sign * entry[2]) for entry, sign in word
                       if entry is not None]
            if seams == 1:
                (first, first_sign), (second, second_sign) = tangent
                assert first == second and first_sign == -second_sign
                base, axis = first
                assert any(x in (0, side-1) for k, x in enumerate(base) if k != axis)
            else:
                assert not tangent
            counts[seams] += 1
    assert counts[1] == 12 * (side - 1) * boxes**4 * side**2
    assert counts[2] == 6 * boxes**4 * side**2
    return sum(counts.values())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(sum(check(side, boxes) for side, boxes in [(2, 2), (3, 2), (3, 4)]),
          "oriented seam plaquettes verified, including periodic closures.")
