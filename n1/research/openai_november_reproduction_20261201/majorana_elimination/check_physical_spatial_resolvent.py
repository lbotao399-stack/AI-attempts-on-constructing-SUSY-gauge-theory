"""Exact finite checks of the physical spatial resolvent's sampling geometry."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path

quaternion = run_path(str(Path(__file__).with_name('check_spatial_clover_edges.py')))
multiply, inverse = quaternion['multiply'], quaternion['inverse']


def check_patches(side):
    # Both loops lie in one horizontal layer. Distinct layers have disjoint
    # links, so the exact two-dimensional incidence check covers every slice.
    classes = {(i, j): set() for i, j in product(range(3), repeat=2)}
    incidence = Counter()
    for x, y in product(range(side), repeat=2):
        edges = []
        for sign in (1, -1):
            corner_x, corner_y = (x + min(0, sign)) % side, (y + min(0, sign)) % side
            edges.extend(((corner_x, corner_y, 0),
                          (corner_x, (corner_y+1) % side, 0),
                          (corner_x, corner_y, 1),
                          ((corner_x+1) % side, corner_y, 1)))
        assert len(set(edges)) == 8
        group = classes[x % 3, y % 3]
        assert group.isdisjoint(edges)
        group.update(edges)
        incidence.update(edges)
    assert set(incidence.values()) == {4}
    return side**2


def check_projected_convolution():
    # Quaternion subgroup with normalized counting measure. At beta=log(2)
    # the Wilson kernel is exactly 1, 1/4, or 1/2 according to its real part.
    group = [tuple(s if i == j else 0 for i in range(4))
             for j, s in product(range(4), (-1, 1))]
    kernel = {g: {1: Q(1), -1: Q(1, 4), 0: Q(1, 2)}[g[0]] for g in group}
    z = sum(kernel.values())/len(group)
    doubled = sum(v*v for v in kernel.values())/len(group)
    convolved = {g: sum(kernel[h]*kernel[multiply(inverse(h), g)]
                        for h in group)/len(group) for g in group}
    assert max(convolved.values()) == doubled
    assert sum(convolved.values())/len(group) == z*z

    def factor(link, left, right):
        rotated = multiply(left, multiply(link, inverse(right)))
        return convolved[multiply(inverse(link), rotated)]

    for links in (group[1:4], group[2:5], group[3:6]):
        full, tree = Q(0), Q(0)
        for h in product(group, repeat=3):
            terms = [factor(links[i], h[i], h[(i+1) % 3]) for i in range(3)]
            full += prod(terms)
            tree += terms[0]*terms[1]
        assert tree/len(group)**3 == z**4
        assert 0 < full/len(group)**3 <= doubled*z**4
    return 3*len(group)**3


if __name__ == '__main__':
    patches = sum(check_patches(side) for side in (3, 6, 36, 39, 48))
    gauges = check_projected_convolution()
    print(f'{patches} two-loop patches: nine disjoint classes, link multiplicity four')
    print(f'{gauges} quaternion gauge assignments: projected convolution tree bound passed')
