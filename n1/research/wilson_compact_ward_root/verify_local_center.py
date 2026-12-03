"""Exact clover geometry and binary Wilson orbit checks on the physical torus."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod

N = 36
origin = (0, 0, 0, 0)
axes = range(4)
planes = tuple(combinations(axes, 2))


def shift(site, axis, distance=1):
    return tuple((value + distance) % N if i == axis else value
                 for i, value in enumerate(site))


def boundary(face):
    site, i, j = face
    return ((site, i), (shift(site, i), j), (shift(site, j), i), (site, j))


def incident(edge):
    site, i = edge
    for j in axes:
        if i != j:
            for base in (site, shift(site, j, -1)):
                yield (base, min(i, j), max(i, j))


def clover_edges(site, i, j):
    words = (((i, 1), (j, 1), (i, -1), (j, -1)),
             ((j, 1), (i, -1), (j, -1), (i, 1)),
             ((i, -1), (j, -1), (i, 1), (j, 1)),
             ((j, -1), (i, 1), (j, 1), (i, -1)))
    result = Counter()
    for word in words:
        x = site
        for axis, direction in word:
            y = shift(x, axis, direction)
            result[(x if direction == 1 else y, axis)] += direction
            x = y
        assert x == site
    return result


def check_clovers():
    # Translate the sink edge to a fixed spatial origin. No other spatial
    # points can occur among plaquette corners with a nonidentity edge.
    sites = [tuple(x % N for x in spatial)
             for spatial in product(range(-1, 2), repeat=3)]
    times = (N//3-1, N//3+1)
    rows = {(time, xyz, i, j): clover_edges((time, *xyz), i, j)
            for time in times for xyz in sites for i, j in planes}
    for axis, time in product(axes, range(N)):
        edge = ((time, 0, 0, 0), axis)
        electric = any(row[edge] for (*_, i, j), row in rows.items() if i == 0)
        magnetic = any(row[edge] for (*_, i, j), row in rows.items() if i != 0)
        assert not (electric and magnetic)
        if axis:
            assert magnetic == (time in times)
            assert electric == any((time-h) % N in (1, N-1) for h in times)
        else:
            assert electric == any((h-time) % N in (0, 1) for h in times)
    x = (times[1], 0, 0, 0)
    magnetic_edge = (shift(x, 2), 1)
    electric_edge = (shift(x, 0), 1)
    assert clover_edges(x, 1, 2)[magnetic_edge] == -1
    assert clover_edges(x, 0, 1)[electric_edge] == 1
    assert set(incident(magnetic_edge)).isdisjoint(incident(electric_edge))
    assert clover_edges(origin, 1, 2)[(shift(origin, 2), 1)] == -1
    for edge in ((origin, i) for i in axes):
        # Changing the parallel opposite edge flips precisely one of the
        # six plaquettes in the staple of the chosen edge.
        x, i = edge
        flips = {(shift(x, j), i) for j in axes if j != i}
        signs = [(-1)**len(flips.intersection(boundary(face))) for face in incident(edge)]
        assert sorted(signs) == [-1]*3 + [1]*3
    return len(rows), len(times)


def check_local_parity():
    checks = 0
    # Each input is exp(-2 beta times the indicated reference coupling).
    for odds in product((Fraction(1, 3), Fraction(1), Fraction(2)), repeat=5):
        even = odd = 0
        for flips in product((0, 1), repeat=4):
            parity = sum(flips) % 2
            weight = odds[0]**parity * prod(x**n for x, n in zip(odds[1:], flips))
            if parity:
                odd += weight
            else:
                even += weight
        a, *fields = [(1-x)/(1+x) for x in odds]
        b = prod(fields)
        assert (even-odd)/(even+odd) == (a+b)/(1+a*b)
        assert odd <= even * odds[0] * sum(odds[1:])
        checks += 1
    return checks


def small_cycles(limit=8):
    # Enumerate connected closed dual face sets through one selected face.
    # Up to this limit a proper closed subset could only have a complement
    # that is itself closed and has at least six faces. Thus reaching closure
    # before the limit requires no extension.
    seed = (origin, 0, 1)
    found = set()

    @lru_cache(maxsize=None)
    def extend(patch):
        odd = set()
        for face in patch:
            odd.symmetric_difference_update(boundary(face))
        if not odd:
            found.add(patch)
            return
        if len(odd) > 4*(limit-len(patch)):
            return
        for face in incident(min(odd)):
            if face not in patch:
                extend(patch | {face})

    extend(frozenset({seed}))
    expected = set()
    for axis in (2, 3):
        for base in (origin, shift(origin, axis, -1)):
            cube = set()
            for normal in (0, 1, axis):
                i, j = sorted({0, 1, axis}-{normal})
                cube.update(((base, i, j), (shift(base, normal), i, j)))
            expected.add(frozenset(cube))
    assert found == expected
    return Counter(map(len, found))


if __name__ == '__main__':
    rows, times = check_clovers()
    print(f'{rows} clover site/plane rows, {times} shifted slices, all {4*N} sink edge classes passed')
    print(f'{check_local_parity()} exact tilted parity identities passed')
    print('Rooted closed dual surfaces through size 8:', dict(small_cycles()))
    w = Fraction(1, N**6)
    tail = 80**9 * w**10 / (1-80*w)
    single = 4*w**6 + tail
    error = 8*tail + 2032*w**6*single
    assert error < w**6 / 10**19
    print('Two-leaf orbit error at c=3/4 is smaller than N^(-36)/10^19 at N=36.')
