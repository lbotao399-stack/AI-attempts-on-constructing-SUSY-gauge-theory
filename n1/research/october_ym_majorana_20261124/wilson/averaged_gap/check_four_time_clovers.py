"""Check the physical four-time clover incidences and based quaternion identities."""

from fractions import Fraction
from itertools import combinations, product

from check_six_clover_sheet import clover_leaves, target_bond


def multiply(left, right):
    w, x, y, z = left
    t, i, j, k = right
    return (w*t-x*i-y*j-z*k, w*i+x*t+y*k-z*j,
            w*j-x*k+y*t+z*i, w*k+x*j-y*i+z*t)


def inverse(quaternion):
    w, x, y, z = quaternion
    return w, -x, -y, -z


def link(site, axis):
    code = sum((index + 1) * (coord + 3)**2 for index, coord in enumerate(site))
    code += 19 * axis
    vector = [0, 0, 0]
    vector[code % 3] = Fraction(4 if code % 2 else -4, 5)
    return (Fraction(3, 5), *vector)


def holonomy(path):
    value = (1, 0, 0, 0)
    for site, axis, sign in path:
        step = link(site, axis)
        value = multiply(value, step if sign == 1 else inverse(step))
    return value


def check():
    planes = tuple(combinations(range(4), 2))
    incidences = conjugacies = noncommuting = 0
    for side in (12, 15, 18):
        cut = side // 3
        times = (0, cut - 1, cut, cut + 1)
        slabs = (0, cut - 2, cut - 1, cut, cut + 1)
        for residue in (0, 2):
            roots = tuple(product(range(residue, side, 3), repeat=3))
            owners = {}
            for root in roots:
                for time in times:
                    for plane in planes:
                        for number, path in enumerate(clover_leaves((time, *root), plane, side)):
                            for site, axis, sign in path:
                                owners.setdefault((site, axis), []).append(
                                    (root, time, plane, number, sign))
                for time in range(max(times)):
                    owners.setdefault(((time, *root), 0), []).append((root, 'transport'))
            for root in roots:
                for time in times:
                    for plane in combinations((1, 2, 3), 2):
                        target = target_bond((time, *root), plane, side)
                        assert owners[target] == [(root, time, plane, 0, 1)]
                        incidences += 1
                for slab in slabs:
                    for spatial in (1, 2, 3):
                        plane = (0, spatial)
                        target_site = [slab, *root]
                        target_site[spatial] = (target_site[spatial] + 1) % side
                        expected = []
                        if slab in times:
                            expected.append((root, slab, plane, 0, -1))
                        if slab + 1 in times:
                            expected.append((root, slab + 1, plane, 1, -1))
                        assert owners[tuple(target_site), 0] == expected
                        incidences += 1
                        if root != roots[-1]:
                            continue
                        lower = list(clover_leaves((slab, *root), plane, side))
                        upper = list(clover_leaves((slab+1, *root), plane, side))
                        center = link((slab, *root), 0)
                        for old, new in ((0, 1), (3, 2)):
                            first, second = holonomy(lower[old]), holonomy(upper[new])
                            assert multiply(first, center) == multiply(center, second)
                            conjugacies += 1
                            noncommuting += first != second
    triples = 0
    for left, middle, right in product(range(-4, 5), repeat=3):
        slab_max = max(abs(left), abs(left+middle), abs(middle+right), abs(right))
        assert max(abs(left), abs(middle), abs(right)) <= 2 * slab_max
        triples += 1
    assert noncommuting > 0
    print(f'{incidences} tagged bonds, {conjugacies} exact conjugacies '
          f'({noncommuting} noncommuting), {triples} coefficient triples')


if __name__ == '__main__':
    check()
