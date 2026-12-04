"""Exact original block count, bipartite congruence and Fourier correction."""

from itertools import product

import sympy as sp

from check_sparse_wilson_majorana_endpoint import bordered, pfaffian


def check():
    b = sp.Rational(1, 2592)
    half_laplacian = sp.Matrix([[1, -1, 0], [-1, 2, -1], [0, -1, 1]]) / 2
    assert half_laplacian.eigenvals() == {0: 1, sp.Rational(1, 2): 1, sp.Rational(3, 2): 1}
    sites = tuple(product(range(3), repeat=4))
    for offset in (0, 1):
        assert sum((sum(x) + offset) % 2 for x in sites) == 40 + offset
    assert (sp.Rational(1, 2) - 163 * b) == sp.Rational(1133, 2592) > b / 162
    assert 40 * (48 // 3)**4 == 2621440
    odd_mass = (4 - b)**2 / (4 + b) - 4
    assert odd_mass == -sp.Rational(31103, 26876448) < -b
    assert (4 + odd_mass) * (4 + b) == (4 - b)**2
    assert 0 < 4 - sp.sqrt(16 - b**2) < sp.Rational(1, 5)

    # Two opposite-parity charge planes with a nonzero Wilson-type hop.
    pair = sp.Matrix([[0, 1], [-1, 0]])
    charge = sp.diag(pair, pair)
    hopping = sp.zeros(4)
    hopping[:2, 2:] = sp.diag(1, -1)
    hopping[2:, :2] = -hopping[:2, 2:]
    precision = charge * ((4 - b) * sp.eye(4) + hopping)
    assert precision.T == -precision
    scale = sp.sqrt((4 + b) / (4 - b))
    change = sp.diag(scale, scale, 1 / scale, 1 / scale)
    donor = charge * (sp.diag(4 + b, 4 + b, 4 + odd_mass, 4 + odd_mass) + hopping)
    assert change.T * precision * change == donor
    assert pfaffian(precision) == pfaffian(donor)
    rows = sp.Matrix([[1, 0, sp.I, 1], [0, 1, 1, -2]])
    corrected = pfaffian(bordered(precision, (rows * change.inv()).T, sp.zeros(2)))
    assert sp.simplify(corrected - pfaffian(bordered(donor, rows.T, sp.zeros(2)))) == 0

    zeroth = sp.Rational(107495424, 107495425)
    staggered = sp.Rational(1, 107495425)
    for x, y in product(range(2), repeat=2):
        factor = scale**(2 - 2 * (x + y))
        mean = (factor + 1 / factor) / 2
        assert sp.simplify(mean * (zeroth - (-1)**(x + y) * staggered)) == 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
    print('Block gap, 40/41 threshold, marked congruence and both Fourier weights passed.')
