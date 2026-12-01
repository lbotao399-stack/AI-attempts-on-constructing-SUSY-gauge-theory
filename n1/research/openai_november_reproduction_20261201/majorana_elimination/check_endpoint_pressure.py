"""Finite replays for the endpoint pressure, free symbol and clipped cofactors."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


# Unit quaternions in the binary tetrahedral group, stored as twice their coordinates.
ONE = (2, 0, 0, 0)
GROUP = [tuple(sign * 2 if i == k else 0 for i in range(4))
         for k in range(4) for sign in (-1, 1)] + list(product((-1, 1), repeat=4))


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    twice = (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
             a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
    assert all(value % 2 == 0 for value in twice)
    return tuple(value // 2 for value in twice)


def inverse(q):
    return (q[0], -q[1], -q[2], -q[3])


def step(site, axis):
    return tuple((x + (i == axis)) % 5 for i, x in enumerate(site))


def edge(site, axis):
    label = axis + 5
    for x in site:
        label = (label * 37 + (x+axis+1)**2) % 1009
    link = GROUP[label % len(GROUP)]
    if axis == 0 and site[0] == 4:
        return tuple(-v for v in link)
    return link


def walk(source, path):
    value = ONE
    for axis in path:
        value = multiply(value, edge(source, axis))
        source = step(source, axis)
    return source, value


def check_frames():
    n_edges = n_swaps = noncentral = 0
    for root, lengths in (((4, 0, 1, 3), (3, 2, 3, 2)),
                          ((2, 4, 3, 1), (2, 3, 2, 3))):
        for offset in product(*(range(n) for n in lengths)):
            tree = [i for i, x in enumerate(offset) for _ in range(x)]
            for axis in range(4):
                if offset[axis]+1 == lengths[axis]:
                    continue
                path = tree + [axis]
                target, initial = walk(root, path)
                difference = ONE
                swaps = sum(offset[axis+1:])
                for j in range(len(tree), len(tree)-swaps, -1):
                    source, prefix = walk(root, path[:j-1])
                    x, y = path[j-1:j+1]
                    assert x > y
                    _, xy = walk(source, (x, y))
                    _, yx = walk(source, (y, x))
                    face = multiply(xy, inverse(yx))
                    noncentral += any(face[1:])
                    transport = multiply(multiply(prefix, face), inverse(prefix))
                    difference = multiply(difference, transport)
                    path[j-1:j+1] = y, x
                end, ordered = walk(root, path)
                assert path == sorted(path) and target == end
                assert multiply(initial, inverse(ordered)) == difference
                n_edges += 1
                n_swaps += swaps
    assert noncentral > 0 and n_swaps > noncentral
    print(f'Ordered trees with seam crossings: {n_edges} edges, {n_swaps} swaps, '
          f'{noncentral} noncentral plaquettes')


def check_free_symbol():
    q = Fraction
    coordinates = [(q(1), q(0)), (q(3, 5), q(4, 5)), (q(0), q(-1)),
                   (q(-5, 13), q(12, 13)), (q(-1), q(0))]
    count = 0
    for cos_sin in product(coordinates, repeat=4):
        y = [1-c for c, _ in cos_sin]
        pairs = sum(a*b for a, b in combinations(y, 2))
        for m in (-q(1, 2592), q(0), q(1, 2592)):
            squared = (m+sum(y))**2 + sum(s*s for _, s in cos_sin)
            assert squared == m*m + 2*(1+m)*sum(y) + 2*pairs
            assert squared >= m*m
            count += 1
    print(f'Free Wilson symbol and mass floor: {count} exact checks')


def check_clipping():
    r = Fraction(1, 4)
    u = r/3
    values = [0, u/2, u, r, 2*r, 1]
    count = 0
    for spectrum in product(values, repeat=4):
        clipped = prod(max(r, s) for s in spectrum)
        low = sum(s <= u for s in spectrum)
        assert prod(spectrum) <= clipped * (u/r)**low
        for k in range(5):
            largest_cofactor = prod(sorted(spectrum)[k:])
            assert r**k * largest_cofactor <= clipped
            count += 1
    print(f'Clipped products, saturation and low-pair tails: {count} cofactor checks')


if __name__ == '__main__':
    check_frames()
    check_free_symbol()
    check_clipping()
