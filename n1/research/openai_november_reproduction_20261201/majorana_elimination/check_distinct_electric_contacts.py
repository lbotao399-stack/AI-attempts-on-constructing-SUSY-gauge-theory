"""Rational Fourier checks and a two-sided infinite-lattice contact enclosure."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
import runpy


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


def check_middle_links():
    fixture = runpy.run_path(str(Path(__file__).with_name('check_endpoint_pressure.py')))
    group, mul, inv = (fixture[name] for name in ('GROUP', 'multiply', 'inverse'))

    def faces(upper, lower):
        # Both loops are in (0,i) orientation at the common spatial vertex.
        return (mul(upper[0], inv(lower[0])), mul(inv(lower[1]), upper[1]))

    checked = 0
    for index in range(len(group)):
        previous, middle, following = [
            (group[(index+k) % 24], group[(3*index+2*k) % 24]) for k in (2, 7, 9)]
        past, future = faces(middle, previous), faces(following, middle)
        for g in group:
            shifted = (mul(g, middle[0]), mul(middle[1], g))
            changed = faces(shifted, previous) + faces(following, shifted)
            # Each stored coordinate is twice the unit quaternion coordinate.
            for old, new, direction in zip(past+future, changed, (-1, -1, 1, 1)):
                expected = g[0]*old[0] + direction*sum(
                    a*b for a, b in zip(g[1:], old[1:]))
                assert 2*new[0] == expected
                checked += 1
    print(f'Middle-link Haar rotation: {checked} oriented face identities')


def enclose_clock_difference(order):
    # For x=cos(k), P=sum(x)/4, integrate
    # 3(1-x0)(1+x1)(2-x0-x1) (1+P) P^(2n).
    degree = 2*order+2
    moments = [comb(k, k//2) if k % 2 == 0 else 0 for k in range(degree+3)]
    # Use X=2x and collect the integer polynomial (2-X0)(2+X1)(4-X0-X1).
    left = [2*moments[k]-moments[k+1] for k in range(degree+2)]
    right = [2*moments[k]+moments[k+1] for k in range(degree+2)]
    face_pair = independent_sum(left, right, degree+1)
    weighted = [4*face_pair[k]-face_pair[k+1] for k in range(degree+1)]
    rest = independent_sum(moments, moments, degree)
    total = independent_sum(weighted, rest, degree)
    plain = independent_sum(rest, rest, degree)
    def moment(k):
        return Q(3*total[k], 8 * 8**k)
    lower = sum(moment(2*n) + moment(2*n+1) for n in range(order))
    tail = 96*(Q(plain[2*order], 8**(2*order))
               - Q(plain[2*order+2], 8**(2*order+2)))
    return lower, lower+tail


def outward_grid(bounds, scale):
    lo, hi = bounds
    left = lo.numerator * scale // lo.denominator
    right = -(-hi.numerator * scale // hi.denominator)
    return left, right


if __name__ == '__main__':
    check_middle_links()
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

    lo, hi = enclose_opposite(256)
    delta_lo, delta_hi = enclose_clock_difference(256)
    full = outward_grid((4*(3-6*hi)-delta_hi, 4*(3-6*lo)-delta_lo), scale)
    cross = outward_grid(((2*(3-6*hi)-delta_hi)/2,
                          (2*(3-6*lo)-delta_lo)/2), scale)
    assert full == (4107931, 4107935)
    assert cross == (-532786, -532784)
    print(f'Four oriented leaves squared times {scale}: {full}; '
          f'past/future half dot product {cross}')
