"""Exercise the source orientation, forest inverse, core reduction and signed bounds."""
from collections import deque
from fractions import Fraction
from math import comb

from sympy import Matrix, Rational, diag, eye, kronecker_product, zeros

from check_saturated_face_minor import pfaffian, rotation


def site_block(i):
    return slice(12 * i, 12 * (i + 1))


def wilson_blocks(diagonals, edges):
    gamma = (kronecker_product(Matrix.diag(1, -1), eye(2)),
             kronecker_product(Matrix([[0, 1], [1, 0]]), eye(2)))
    links = [rotation(axis, Rational(3, 5), Rational(4, 5)) for axis in range(3)]
    hopping = zeros(12 * len(diagonals))
    neighbors = [[] for _ in diagonals]
    for index, (x, y, axis, direction, seam) in enumerate(edges):
        link = links[index % 3]
        for i, j, sign, transport in [(x, y, direction, link), (y, x, -direction, link.T)]:
            block = seam * kronecker_product((eye(4) - sign * gamma[axis]) / 2, transport)
            hopping[site_block(i), site_block(j)] = block
            neighbors[i].append((j, block))
    charge = kronecker_product(eye(len(diagonals)), Matrix([[0, 1], [-1, 0]]), eye(2), eye(3))
    return diag(*(d * eye(12) for d in diagonals)) - hopping, charge, neighbors


def check_tree():
    d = [Rational(i, 3) for i in [7, 8, -5, 4, 11, 9]]
    # Four edges form a branched tree. The sixth site is isolated.
    edges = [(0, 1, 0, 1, 1), (0, 2, 0, -1, 1), (0, 3, 1, 1, -1), (3, 4, 1, 1, 1)]
    wilson, charge, neighbors = wilson_blocks(d, edges)
    inverse = zeros(wilson.rows)
    for start in range(len(d)):
        queue = deque([(start, None, eye(12) / d[start])])
        while queue:
            x, previous, transport = queue.popleft()
            inverse[site_block(start), site_block(x)] = transport
            for y, block in neighbors[x]:
                if y != previous:
                    queue.append((y, x, transport * block / d[y]))
    assert wilson * inverse == inverse * wilson == eye(wilson.rows)
    skew = charge * wilson
    vacuum = pfaffian(skew)
    onsite = pfaffian(charge)
    for value in d:
        onsite *= value**6
    assert vacuum == onsite
    covariance = inverse * charge.T
    for i, j in [(0, 6), (0, 12), (0, 18), (1, 39), (4, 52), (2, 65)]:
        complement = [index for index in range(skew.rows) if index not in (i, j)]
        assert covariance[i, j] * vacuum == (-1)**(i+j) * pfaffian(skew.extract(complement, complement))
    return len(d)**2


def check_core():
    cycle = [(0, 1, 0, 1, 1), (1, 2, 1, 1, 1), (2, 3, 0, -1, 1), (3, 0, 1, -1, -1)]
    tail = [(0, 4, 0, -1, 1), (4, 5, 0, -1, -1)]
    for masses in ([2, 3, -1, 4, 5, -2], [2, 3, -1, 4, 0, -2], [0, 3, -1, 4, 5, 2]):
        core, c_core, _ = wilson_blocks(masses[:4], cycle)
        full, c_full, _ = wilson_blocks(masses, cycle + tail)
        ratio = Fraction(pfaffian(c_full * full), pfaffian(c_full))
        assert ratio == Fraction(pfaffian(c_core * core), pfaffian(c_core)) * (masses[4]*masses[5])**6


def check_partial_integration():
    cycle = [(0, 1, 0, 1, 1), (1, 2, 1, 1, 1), (2, 3, 0, -1, 1), (3, 0, 1, -1, -1)]
    wilson, charge, _ = wilson_blocks([2, 3, 0, 4], cycle)
    skew = charge * wilson
    # Two whole sites are integrated. Each external odd source has support
    # on both the integrated and retained coordinates.
    sources = zeros(4, 48)
    for i in range(4):
        for j in range(48):
            sources[i, j] = ((5*i + 7*j + i*j) % 11) - 5
    original = skew.row_join(sources.T).col_join((-sources).row_join(zeros(4)))
    bulk, cross = skew[:24, :24], skew[:24, 24:]
    vacuum = pfaffian(bulk)
    inv = bulk.inv()
    inside, outside = sources[:, :24], sources[:, 24:]
    induced = skew[24:, 24:] + cross.T * inv * cross
    row = outside - inside * inv * cross
    contact = inside * inv * inside.T
    coarse = induced.row_join(row.T).col_join((-row).row_join(contact))
    assert coarse == -coarse.T
    for retained in [[], [0, 16], [0, 24], [4, 26], [24, 25], [24, 25, 26, 27],
                     [2, 10, 25, 27], [0, 2, 15, 18, 24, 26]]:
        indices = list(range(24)) + [24+i for i in retained]
        assert pfaffian(original.extract(indices, indices)) == vacuum * pfaffian(coarse.extract(retained, retained))


def check_costs():
    z = Fraction(4) - Fraction(1, 2592)
    assert z - 3/(4*z) - 3/(2*z**2*(z-3)) > Fraction(371, 100)
    assert Fraction(68, 25)**3 > (4 + Fraction(1, 2592))**2 + 4
    assert 2**5 * Fraction(93, 25)**27 < Fraction(93, 100)**5 * Fraction(371, 100)**30
    # Sum (2r+1)^4 / 2^(r+1) in the Newton basis. Each binomial moment is one.
    differences = [(2*r + 1)**4 for r in range(5)]
    first = []
    while differences:
        first.append(differences[0])
        differences = [y-x for x, y in zip(differences, differences[1:])]
    assert sum(first) == 1697
    assert 8 * Fraction(3, 2) * 1697 == 20364
    assert 64 * Fraction(3, 2)**2 * 1697 == 244368
    for r in range(12):
        assert sum(v*comb(r, k) for k, v in enumerate(first) if k <= r) == (2*r+1)**4


if __name__ == '__main__':
    blocks = check_tree()
    check_core()
    check_partial_integration()
    check_costs()
    print(f'{blocks} inverse blocks, six ordered minors, three core reductions, eight partial-integration coefficients and the rational bounds passed.')
