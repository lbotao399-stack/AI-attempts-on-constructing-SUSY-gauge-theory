"""Finite controls for fugacity support, the center flip and the two fit objectives."""
from fractions import Fraction as F
from itertools import combinations, product

import sympy as sp


def check_coefficients():
    # Two physical site fugacities, each repeated on two model modes.
    s, t = sp.symbols('s t')
    base = sp.Matrix([[4, 1, 0, 0], [1, 3, 1, 0], [0, 1, 4, 1], [0, 0, 1, 3]])
    middle = base+sp.diag(s, s, t, t)
    for degree in range(5):
        sets = list(combinations(range(4), degree))
        exterior = sp.Matrix([[middle.extract(left, right).det() for right in sets] for left in sets])
        for a, b in product(range(3), repeat=2):
            coeff = exterior.applyfunc(lambda v: sp.Poly(v, s, t).coeff_monomial((a, b)))
            assert coeff.is_positive_semidefinite
            if degree == 4:
                assert coeff[0, 0] > 0


def check_column_flip():
    # The flip lives at one spatial edge based at the origin, on every time.
    n = 4
    def advance(site, axis):
        return tuple((p+(i == axis)) % n for i, p in enumerate(site))
    def sign(site, axis):
        return -1 if axis == 1 and site[1:] == (0, 0, 0) else 1
    for site in product(range(n), repeat=4):
        for a, b in combinations(range(4), 2):
            face = sign(site, a)*sign(advance(site, a), b)*sign(advance(site, b), a)*sign(site, b)
            if a == 0:
                assert face == 1
            if site[1:] == (0, 0, 0) and a == 1:
                assert face == -1


def check_fit_constants():
    d = F(2, 2592)
    assert 6*(1/(5+2*d+10*d*d/8)-d*10/(16*(1-d))) > F(119, 100)
    assert 3*(1+d)*(1+10*d/8)/(1-d) < 6
    assert (F(119, 100)*(1-d)-F(1, 2))/10 > F(1, 16)
    assert 3*F(1, 4)**2 < F(1, 2)**2
    assert F(9, 2)/F(5, 4)**2 > F(1, 16)
    assert F(1, 32)*8**2 == 2


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check_coefficients()
    check_column_flip()
    check_fit_constants()
    print('45 exterior coefficient matrices, 1,536 torus faces, and the fit constants passed.')
