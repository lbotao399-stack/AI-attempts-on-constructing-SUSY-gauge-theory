"""Exact finite checks for the spatial paths and joint link projections."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product


AXES = tuple(range(3))
IDENTITY = AXES
ROTATIONS = tuple(permutations(AXES))


def compose(left, right):
    return tuple(left[i] for i in right)


def inverse(rotation):
    return tuple(rotation.index(i) for i in AXES)


def step(vertex, move):
    axis = abs(move) - 1
    return tuple(value + (int(move > 0) * 2 - 1) * (i == axis)
                 for i, value in enumerate(vertex))


def connector(start, end):
    moves = []
    for i in AXES:
        diff = end[i] - start[i]
        moves.extend([(i + 1) * (1 if diff >= 0 else -1)] * abs(diff))
    return moves


def checkpoint(site, j, period):
    radius = max(site)
    if radius == 0:
        return site
    group = j * radius // period
    return tuple(group * value // radius for value in site)


def link(tail, axis):
    # S_3 embeds in SO(3) via pi -> sgn(pi) P_pi, hence in the adjoint image.
    x, y, z = tail
    return ROTATIONS[(x + 2*y + 3*z + x*z + (axis+1)*(1+x+y)) % 6]


def walk(start, moves):
    rotation = IDENTITY
    vertex = start
    for move in moves:
        target = step(vertex, move)
        bond = link(vertex if move > 0 else target, abs(move)-1)
        rotation = compose(rotation, bond if move > 0 else inverse(bond))
        vertex = target
    return vertex, rotation


def reverse(moves):
    return [-move for move in reversed(moves)]


def audit_cell(start, loop, shape):
    end, original = walk(start, loop)
    assert end == start and len(loop) <= 36
    # Keep the conjugations at the original cell base in their actual order.
    factors = IDENTITY
    interchanges = 0
    for idx in range(1, len(loop)):
        pos = idx
        while pos and abs(loop[pos-1]) > abs(loop[pos]):
            tail, prefix = walk(start, loop[:pos-1])
            first, second = loop[pos-1:pos+1]
            corners = (tail, step(tail, first), step(tail, second),
                       step(step(tail, first), second))
            assert all(0 <= corner[i] < shape[i] for corner in corners for i in AXES)
            boundary = [first, second, -first, -second]
            end, plaquette = walk(tail, boundary)
            assert end == tail
            based = compose(compose(prefix, plaquette), inverse(prefix))
            factors = compose(factors, based)
            loop[pos-1:pos+1] = [second, first]
            interchanges += 1
            pos -= 1
    assert walk(start, loop) == (start, IDENTITY)
    assert factors == original
    return original, interchanges


def audit_strips(shape):
    edges = cells = swaps = 0
    observed = set()
    for site in product(*(range(n) for n in shape)):
        for axis in AXES:
            neighbor = step(site, axis+1)
            if neighbor[axis] >= shape[axis]:
                continue
            period = max(1, *site, *neighbor)
            left = right = (0, 0, 0)
            left_frame = right_frame = reconstructed = IDENTITY
            for j in range(1, period+1):
                next_left = checkpoint(site, j, period)
                next_right = checkpoint(neighbor, j, period)
                lstep, rstep = connector(left, next_left), connector(right, next_right)
                assert len(lstep) <= 3 and len(rstep) <= 3
                bridge = connector(next_left, next_right)
                assert len(bridge) <= 15
                loop = lstep + bridge + reverse(rstep) + reverse(connector(left, right))
                cell, nswaps = audit_cell(left, loop, shape)
                based = compose(compose(left_frame, cell), inverse(left_frame))
                reconstructed = compose(based, reconstructed)
                left_frame = compose(left_frame, walk(left, lstep)[1])
                right_frame = compose(right_frame, walk(right, rstep)[1])
                left, right = next_left, next_right
                cells += 1
                swaps += nswaps
            framed = compose(compose(left_frame, link(site, axis)), inverse(right_frame))
            assert reconstructed == framed
            observed.add(framed)
            edges += 1
    assert any(compose(a, b) != compose(b, a) for a in observed for b in observed)
    return edges, cells, swaps


def audit_congestion(shape):
    counts = Counter()
    sites = list(product(*(range(n) for n in shape)))
    for site in sites:
        radius = max(site)
        current = (0, 0, 0)
        for k in range(radius):
            target = checkpoint(site, k+1, radius)
            for move in connector(current, target):
                h = max(current)
                assert all(abs(current[i]*radius - h*site[i]) <= 2*radius for i in AXES)
                counts[current, move] += 1
                current = step(current, move)
        assert current == site
    assert sum(counts.values()) == sum(map(sum, sites))
    for (tail, _), count in counts.items():
        h = max(tail)
        if h:
            # The integer square is a bound for each fixed dominant axis and radius.
            upper = 3*sum((1+4*r//h)**2 for r in range(h, max(shape)))
            assert count <= upper
    return len(sites), sum(counts.values())


def audit_projections():
    labels = list(product(range(1, 4), repeat=2))
    zero, one = Fraction(0), Fraction(1)
    unitary = [[one if i == j else zero for j in labels] for i in labels]
    # A joint, non-product rotation with exact coefficient support in each link.
    rotation = (Fraction(3, 5), Fraction(4, 5))
    for lo, hi in [((1, 1), (2, 2)), ((2, 1), (3, 2)), ((1, 3), (2, 3))]:
        i, j = labels.index(lo), labels.index(hi)
        a, b = rotation
        unitary[i][i], unitary[j][j], unitary[i][j], unitary[j][i] = a, a, -b, b
    dot = lambda a, b: sum(x*y for x, y in zip(a, b))
    for i in range(len(labels)):
        for j in range(len(labels)):
            assert dot(unitary[i], unitary[j]) == (i == j)
    caps = 0
    for r, s in product(range(1, 5), repeat=2):
        for j, (d, f) in enumerate(labels):
            if d <= r-1 and f <= s-1:
                assert all(unitary[i][j] == 0 for i, (a, b) in enumerate(labels)
                           if a > r or b > s)
        caps += 1
    # Exact positive pivots for the example U* K U - shifted K.
    def weight(d, f):
        return Fraction(1, 2**d * 3**f)

    matrix = [[sum(unitary[k][i]*weight(d, f)*unitary[k][j]
                   for k, (d, f) in enumerate(labels))
               - (weight(labels[i][0]+1, labels[i][1]+1) if i == j else 0)
               for j in range(len(labels))] for i in range(len(labels))]
    pivots = 0
    while matrix:
        pivot = matrix[0][0]
        assert pivot > 0
        matrix = [[matrix[i][j] - matrix[i][0]*matrix[0][j]/pivot
                   for j in range(1, len(matrix))] for i in range(1, len(matrix))]
        pivots += 1
    return caps, pivots


if __name__ == '__main__':
    sites, traversals = map(sum, zip(*(audit_congestion(shape) for shape in
                                      [(4, 7, 5), (13, 8, 12), (17, 17, 17)])))
    edges, cells, swaps = map(sum, zip(*(audit_strips(shape) for shape in
                                         [(5, 4, 3), (3, 4, 6)])))
    caps, pivots = audit_projections()
    print(f'{sites} paths, {traversals} routed edges, {edges} internal links, '
          f'{cells} connector cells, {swaps} based plaquette interchanges, '
          f'{caps} rectangular projections, {pivots} positive rational pivots')
