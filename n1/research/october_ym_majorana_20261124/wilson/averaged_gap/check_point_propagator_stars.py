"""Exact source-star characters, Wilson-price count and spin trace coverage."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod

import sympy as sp

from check_six_clover_sheet import clover_leaves


def star(vertex, side):
    bonds = []
    for axis in range(4):
        previous = list(vertex)
        previous[axis] = (previous[axis] - 1) % side
        bonds.extend(((vertex, axis), (tuple(previous), axis)))
    return {bond: 1 << index for index, bond in enumerate(bonds)}


def character(path, bonds):
    mask = 0
    for site, axis, _ in path:
        mask ^= bonds.get((site, axis), 0)
    return mask


def sign(bits, mask):
    return (-1)**((bits & mask).bit_count())


def check_stars():
    side = 12
    planes = tuple(combinations(range(4), 2))
    root = (4, 11, 0, 11)
    bonds = star(root, side)
    leaves = [path for plane in planes for path in clover_leaves(root, plane, side)]
    incidence = Counter((site, axis) for path in leaves for site, axis, _ in path)
    for path in leaves:
        outer = [(site, axis) for site, axis, _ in path if (site, axis) not in bonds]
        assert len(outer) == 2 and all(incidence[bond] == 1 for bond in outer)
    origin_masks = [character(path, bonds) for path in leaves]
    assert len(set(origin_masks)) == 24
    assert all(mask.bit_count() == 2 for mask in origin_masks)
    assert all(sum(sign(bits, first ^ second) for bits in range(256))
               == 256 * int(first == second)
               for first, second in product(origin_masks, repeat=2))
    assert max(sum(sign(bits, mask) == -1 for mask in origin_masks)
               for bits in range(256)) == 16
    faces = defaultdict(set)
    occurrences = Counter()
    for time in (3, 4, 5):
        for site in product(range(side), repeat=3):
            for plane in planes:
                for path in clover_leaves((time, *site), plane, side):
                    mask = character(path, bonds)
                    if mask:
                        faces[mask].add(frozenset((p, axis) for p, axis, _ in path))
                        occurrences[mask] += 1
    assert set(faces) == set(origin_masks)
    assert all(len(group) == 1 for group in faces.values())
    assert set(occurrences.values()) == {4}
    return len(origin_masks)**2, sum(occurrences.values())


def check_blades():
    sigma = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1))
    gamma = [sp.diag(1, 1, -1, -1)]
    gamma.extend(sp.BlockMatrix([[sp.zeros(2), sp.I*p], [-sp.I*p, sp.zeros(2)]])
                 .as_explicit() for p in sigma)
    words = {axes: prod((gamma[j] for j in axes), start=sp.eye(4))
             for n in range(5) for axes in combinations(range(4), n)}
    assert all((a.H*b).trace() == 4 * int(i == j)
               for i, a in words.items() for j, b in words.items())
    counts = Counter()
    for q, p in product(combinations(range(4), 2), repeat=2):
        for middle in (sp.eye(4), gamma[0]):
            value = words[q] * middle * words[p]
            matches = [idx for idx, word in words.items() if value == word or value == -word]
            assert len(matches) == 1
            counts[matches[0]] += 1
    assert len(counts) == 16
    assert Counter(counts.values()) == {4: 12, 6: 4}
    return sum(counts.values()), len(counts)


if __name__ == '__main__':
    pairs, leaves = check_stars()
    products, words = check_blades()
    print(f'{pairs} Walsh pairs, {leaves} translated sink leaves, '
          f'{products} Clifford products covering {words} orthogonal spin matrices')
