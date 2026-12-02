"""Exact checks of the occupation bound, temporal contacts and cyclic spectrum."""
from itertools import product
from math import prod

import sympy as sp


def count_constants():
    # pi < 22/7 and the geometric majorant of the exponential from degree 3.
    assert sp.Rational(22, 7*32) < (sp.Rational(7, 20)-sp.Rational(1, 36))**2
    assert 1+sp.Rational(1, 2)+sp.Rational(1, 8)+sp.Rational(1, 48)/(1-sp.Rational(1, 8)) < sp.Rational(5, 3)
    assert 6*sp.Rational(5, 3)*sp.Rational(7, 20)**3 < sp.Rational(1, 2)
    assert sp.Rational(216, 8192) < sp.Rational(1, 32)
    assert 1/(1-sp.Rational(3, 16))-1 < sp.Rational(1, 3)
    cap = sp.Rational(1, 2592)
    assert 8*(1+cap)+1 < 10
    assert ((1-cap)*sp.Rational(119, 100)-sp.Rational(1, 2))/10 > sp.Rational(1, 16)


def check_occupations():
    levels = (0, sp.Rational(1, 16), sp.Rational(1, 8), 1, 4, 6)
    for x in (sp.Rational(2591, 2592), sp.S.One, sp.Rational(2593, 2592)):
        for holes in product((False, True), repeat=len(levels)):
            hole_levels = [w for w, hole in zip(levels, holes) if hole]
            slope = sum(x/(x+w) for w in hole_levels)
            curvature = sum(x*w/(x+w)**2 for w in hole_levels)
            assert curvature >= (slope - 2)/(8*x+1)


def check_circulants():
    # Multiplication by the tridiagonal circulant corresponds to multiplication
    # of its symbol by 1 - 2*r*cos(theta) + r**2 at every frequency.
    r = sp.Symbol('r')
    for n in range(2, 14):
        terms = [r**d+r**(n-d) for d in range(n)]
        for d in range(n):
            convolution = (1+r*r)*terms[d]-r*(terms[(d-1) % n]+terms[(d+1) % n])
            expected = (1-r**n)*(1-r*r) if d == 0 else 0
            assert sp.expand(convolution-expected) == 0


def check_temporal_hessian():
    x = sp.Symbol('x', positive=True)
    # A rectangular congruence and different complementary products give a
    # noncommuting transfer family. The single low one-particle level is zero.
    lift = sp.Matrix([[1, 0], [1, 2], [-1, 3], [2, 1]])
    levels = (0, sp.Rational(1, 4), 2, 6)
    holes = ((0, 1, 3), (2,), (1, 2), (0, 2, 3))
    weights = [prod(x+levels[j] for j in sector) for sector in holes]
    transfer = lift.T*sp.diag(*weights)*lift
    point = sp.S.One
    t = transfer.subs(x, point)
    first = (x*transfer.diff(x)).subs(x, point)
    second = (x*(x*transfer.diff(x)).diff(x)).subs(x, point)
    assert t*first != first*t

    for n in range(3, 9):
        powers = [t**k for k in range(n+1)]
        partition = powers[n].trace()
        mean = (powers[n-1]*first).trace()/partition
        lower = (mean-1)/(8*point+1)
        assert lower > 0
        entries = [(powers[n-1]*second).trace()/partition-mean**2]
        for d in range(1, n):
            entries.append((powers[n-d-1]*first*powers[d-1]*first).trace()/partition-mean**2)
        hessian = sp.Matrix(n, n, lambda i, j: entries[(i-j) % n])
        assert hessian.is_symmetric()
        _, pivots = (hessian-lower*sp.eye(n)).LDLdecomposition()
        assert all(a > 0 for a in pivots.diagonal())

        # Differentiate the ordered product itself along an inhomogeneous mass.
        profile = sp.Matrix([(-1)**k*(k+1) for k in range(n)])
        value, slope, curvature = sp.eye(2), sp.zeros(2), sp.zeros(2)
        for f in profile:
            curvature, slope, value = (curvature*t+2*f*slope*first+f*f*value*second,
                                       slope*t+f*value*first, value*t)
        physical = curvature.trace()/partition-(slope.trace()/partition)**2
        assert physical == (profile.T*hessian*profile)[0]


def check_local_insertions():
    from itertools import combinations
    pairs = list(combinations(range(3), 2))

    def exterior_square(matrix):
        return sp.Matrix([[matrix.extract(rows, cols).det() for cols in pairs] for rows in pairs])

    one = sp.eye(3)
    root = sp.Matrix([[2, sp.I, 0], [-sp.I, 2, 0], [0, 0, 1]])
    base = root**2
    inverse = root.inv()
    f = sp.diag(-2, 3, 1)
    d, q = inverse*f*inverse, inverse*f**2*inverse
    assert d*q != q*d
    u = sp.Symbol('u')
    normalized = (one+u*d+u*u*q/2).T
    middle = exterior_square(normalized)
    first = middle.diff(u).subs(u, 0)
    residual = middle.diff(u, 2).subs(u, 0)-first**2
    expected = exterior_square(one+u*(q-d**2).T).diff(u).subs(u, 0)
    assert residual == expected
    assert q-d**2 == inverse*f*(one-base.inv())*f*inverse
    assert residual.is_positive_semidefinite

    n = 5
    transfer = sp.diag(2, 5, 3)
    partition = (transfer**n).trace()
    marks = []
    for k in range(n):
        mark = sp.Matrix([[k, 1+sp.I*k, sp.I], [1-sp.I*k, 2, k-2], [-sp.I, k-2, 0]])
        marks.append(mark-(transfer**n*mark).trace()/partition*one)
    gram = sp.zeros(n)
    for i, j in product(range(n), repeat=2):
        lag = (j-i) % n
        gram[i, j] = sp.re((transfer**(n-lag)*marks[i]*transfer**lag*marks[j]).trace())/partition
    assert gram.is_symmetric() and gram.is_positive_definite


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    count_constants()
    check_occupations()
    check_circulants()
    check_temporal_hessian()
    check_local_insertions()
    print('192 occupations, 12 cyclic symbols, 6 temporal Hessians, a local exterior-square contact and a complex five-slice Gram matrix passed.')
