"""Exact finite checks for the overlapping boxes and odd-cluster counting."""

from collections import Counter
from fractions import Fraction
from itertools import product


def count_periodic_boxes(period, side):
    sites, edges = Counter(), Counter()
    for origin in product(range(period), repeat=4):
        for offset in product(range(side), repeat=4):
            site = tuple((i + j) % period for i, j in zip(origin, offset))
            sites[site] += 1
            for axis in range(4):
                if offset[axis] + 1 < side:
                    edges[site, axis] += 1
    assert len(sites) == period**4 and set(sites.values()) == {side**4}
    assert len(edges) == 4 * period**4 and set(edges.values()) == {(side - 1) * side**3}
    internal_edges = 4 * (side - 1) * side**3
    chords = internal_edges - (side**4 - 1)
    exponent = side**3 * (3 * side - 4)
    assert chords == exponent + 1
    assert 64 * Fraction(9, 16)**chords < 1
    return side, chords, exponent


def matchings(vertices):
    if not vertices:
        yield ()
        return
    for partner in range(1, len(vertices)):
        remaining = vertices[1:partner] + vertices[partner + 1:]
        for rest in matchings(remaining):
            yield ((vertices[0], vertices[partner]),) + rest


if __name__ == "__main__":
    for side in (2, 3):
        print("side, remaining chords, small-energy exponent:", count_periodic_boxes(5, side))
    clusters = (0, 0, 0, 1, 1, 1, 2, 2)
    result = Counter(sum(clusters[i] != clusters[j] for i, j in pairs)
                     for pairs in matchings(tuple(range(8))))
    assert sum(result.values()) == 105 and 0 not in result
    assert Fraction(3, 2) + Fraction(5, 4) == Fraction(11, 4)
    print("crossing counts across clusters of sizes 3, 3, 2:", sorted(result.items()))
