"""Exact cell reflection, four-cube incidence, and existing flat Bloch certificates."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product

from sharp_flat_crossover import certify


def fold(i, side):
    return min(i, 2 * side - 1 - i)


def check_cell_reflection():
    edges = Counter()
    for i in range(18):
        pair = tuple(sorted((fold(i, 9), fold((i + 1) % 18, 9))))
        edges[pair] += 1
        assert fold(i, 9) // 3 == fold(i // 3, 3)
    assert edges == Counter({**{(i, i + 1): 2 for i in range(8)}, (0, 0): 1, (8, 8): 1})

    sites = list(product((-1, 0, 1), repeat=4))
    paths = {}
    for site in sites:
        support = [axis for axis in range(4) if site[axis]]
        paths[site] = set()
        for order in permutations(support):
            start = (0,) * 4
            edges = []
            for axis in order:
                stop = list(start)
                stop[axis] += site[axis]
                stop = tuple(stop)
                edges.append((start, stop))
                start = stop
            paths[site].add(tuple(edges))
    assert sum(map(len, paths.values())) == 633

    for signs in product((-1, 1), repeat=4):
        def reflect(site):
            return tuple(a*b for a, b in zip(site, signs))
        for site, walks in paths.items():
            transformed = {tuple((reflect(a), reflect(b)) for a, b in walk) for walk in walks}
            assert transformed == paths[reflect(site)]
    # Each reflection is a bijection of the directed edges, preserving every
    # symmetric-difference degree in the nonconstant October cell Gram.


def check_cubes():
    def shift(v, axis, amount):
        w = list(v)
        w[axis] += amount
        return tuple(w)

    base = (0,) * 4
    middle = (base, (0, 1))
    seen = set()
    for normal, side in product((2, 3), (-1, 1)):
        corner = base if side == 1 else shift(base, normal, -1)
        axes = (0, 1, normal)
        cube = {(root, tuple(i for i in axes if i != axis))
                for axis in axes for root in (corner, shift(corner, axis, 1))}
        others = cube - {middle}
        assert len(others) == 5 and others.isdisjoint(seen)
        seen.update(others)
        weights = [len(set(plane) & {0, 1}) for _, plane in others]
        assert sorted(weights) == [1, 1, 1, 1, 2]
        assert sum(F(1, w) for w in weights) == F(9, 2)
    assert 2 + 4*F(2, 9) == F(26, 9)


if __name__ == '__main__':
    check_cell_reflection()
    check_cubes()
    report = certify()
    record, = [r for r in report['lower_bounds'] if r['target'] == '33/2048']
    assert record['z_at_least'] == '91/25'
    margins = [record['outer_margin'], record['rank_one_margin'], *record['radial_schur_margins']]
    assert all(F(value) > F(1, 10000) for value in margins)
    t = F(1, 64) + F(1, 12288)
    c = F(49, 2)
    assert (c*t + 3*c/(c-1)) / (1 - c/2592) < 4
    assert F(33, 2048) - 5*F(1, 12288) == t
    assert 9**4*3 == 19683 and 3**4*3 == 243
    print('Passed 16 reflections of 633 paths, 4 disjoint side shells, and 4 rational Bloch margins.')
