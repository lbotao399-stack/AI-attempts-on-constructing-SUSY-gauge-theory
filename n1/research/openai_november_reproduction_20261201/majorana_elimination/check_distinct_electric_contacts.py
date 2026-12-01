"""Rational Fourier checks and a two-sided infinite-lattice contact enclosure."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def check_torus(side):
    # At sides 2 and 4 the fourth roots of unity have integral real/imaginary parts.
    roots = [1, 1j, -1, -1j][::4 // side]
    bonds = list(product((1, 2, 3), (1, -1)))
    entries = {(e, f): Q(0) for e in bonds for f in bonds}
    b = Q(0)
    for momentum in product(range(side), repeat=4):
        phase = [roots[k] for k in momentum]
        y = [1-int(z.real) for z in phase]
        if not sum(y):
            continue
        b += Q(y[1]*y[2], sum(y))
        for (i, sign), (j, other) in entries:
            left = 1 if sign == 1 else -phase[i].conjugate()
            right = 1 if other == 1 else -phase[j].conjugate()
            symbol = (phase[i]-1)*(phase[j]-1).conjugate() + (i == j)*2*y[0]
            numerator = (left * right.conjugate() * symbol).real
            assert numerator == int(numerator)
            entries[(i, sign), (j, other)] += Q(int(numerator), 2*sum(y))
    volume = side**4
    b /= volume
    diagonal = (1-Q(1, volume))/2
    opposite = (1+Q(1, volume))/2-2*b
    for e in bonds:
        for f in bonds:
            expected = diagonal if e == f else opposite if e[0] == f[0] else b/2
            assert entries[e, f]/volume == expected
        assert sum(entries[e, f] for f in bonds) == volume
    assert sum(entries[e, f]/volume for e, f in combinations(bonds, 2)) == 3*(1-diagonal)
    print(f'Side {side}: b={b}, diagonal={diagonal}, opposite={opposite}')


def independent_sum(first, second, degree):
    return [sum(comb(n, k)*first[k]*second[n-k] for k in range(n+1))
            for n in range(degree+1)]


def enclose_opposite(order):
    # X = 2 cos(k) has moments equal to central Laurent coefficients.
    degree = 2*order+2
    moments = [comb(k, k//2) if k % 2 == 0 else 0 for k in range(degree+3)]
    two = independent_sum(moments, moments, degree)
    four = independent_sum(two, two, degree)
    square = independent_sum(moments[2:], moments, degree)
    mixed = independent_sum(moments[1:], moments[1:], degree)
    weighted_two = [2*(a-b) for a, b in zip(square, mixed)]
    weighted_four = independent_sum(weighted_two, two, degree)
    lower = sum(Q(weighted_four[2*n], 64 * 8**(2*n)) for n in range(order))
    tail = Q(four[2*order], 8**(2*order)) - Q(four[2*order+2], 8**(2*order+2))
    upper = lower + tail
    assert Q(1, 32) < lower < upper < Q(1, 4)
    return lower, upper


def outward_grid(bounds, scale):
    lo, hi = bounds
    left = lo.numerator * scale // lo.denominator
    right = -(-hi.numerator * scale // hi.denominator)
    return left, right


if __name__ == '__main__':
    for side in (2, 4):
        check_torus(side)
    lo, hi = enclose_opposite(96)
    scale = 10**6
    opposite = outward_grid((3*lo, 3*hi), scale)
    perpendicular = outward_grid((3*(Q(1, 2)-hi)/4, 3*(Q(1, 2)-lo)/4), scale)
    two_leaf = outward_grid((3-6*hi, 3-6*lo), scale)
    assert opposite == (206624, 206626)
    assert perpendicular == (323343, 323344)
    assert two_leaf == (2586748, 2586752)
    print(f'Intensive outward contacts times {scale}: opposite {opposite}, '
          f'perpendicular {perpendicular}, two oriented leaves squared {two_leaf}')
