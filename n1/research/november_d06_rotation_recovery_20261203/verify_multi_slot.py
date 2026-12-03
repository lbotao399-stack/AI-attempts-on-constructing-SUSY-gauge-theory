"""Rational midpoint, collar partition and Taylor tests on overlapping strata."""

from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, factorial


def rotate(x):
    return ((3*x[0] - 4*x[1])/5, (4*x[0] + 3*x[1])/5, x[2], x[3])


def point(*v):
    return tuple(Q(c) for c in v)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def midpoint_anchor(points, i, j):
    midpoint = tuple((a+b)/2 for a, b in zip(points[i], points[j]))
    return tuple(midpoint if k in (i, j) else p for k, p in enumerate(points))


def plateau_weights(points):
    """Cases are chosen wholly in the flat parts of the specified smooth cutoff."""
    squares = {}
    for i, j in combinations(range(len(points)), 2):
        delta = tuple(a-b for a, b in zip(points[i], points[j]))
        squares[i, j] = dot(delta, delta)/2
    if any(d == 0 for d in squares.values()):
        return None
    inverse_delta_sq = sum(1/d for d in squares.values())
    count = len(squares)
    numerators = {}
    for pair, d in squares.items():
        ratio_sq = d*inverse_delta_sq
        assert ratio_sq <= count or ratio_sq >= 4*count
        numerators[pair] = int(ratio_sq <= count)
    return {k: Q(v, sum(numerators.values())) for k, v in numerators.items()}


def residual(points, labels, axis, order):
    weights = plateau_weights(points)
    if weights is None:
        return Q(0)
    exponent = order+1
    def linear(sites):
        return sum(weight*dot(site, axis) for site, weight in zip(sites, labels))
    assert sum(labels) == 0
    value = linear(points)
    removed = Q(0)
    expected = Q(0)
    for (i, j), weight in weights.items():
        anchor = midpoint_anchor(points, i, j)
        base = linear(anchor)
        increment = value-base
        removed += weight*sum(comb(exponent, h)*base**(exponent-h)*increment**h
                              for h in range(order+1))
        expected += weight*increment**exponent
    assert value**exponent - removed == expected
    return expected


def test_derivative_interpolation(degree=8):
    # Coefficients in powers of (x-midpoint) in each cardinal polynomial.
    midpoint = Q(1, 2)
    weights = []
    for i in range(degree+1):
        coeffs = [Q(1)]
        for j in range(degree+1):
            if i != j:
                poly = [Q(0)]*(len(coeffs)+1)
                for k, c in enumerate(coeffs):
                    poly[k] += c*(midpoint-j)/(i-j)
                    poly[k+1] += c/(i-j)
                coeffs = poly
        weights.append(coeffs)
    for h in range(5):
        for k in range(degree+1):
            reading = factorial(h)*sum(ws[h]*i**k for i, ws in enumerate(weights))
            truth = factorial(h)*comb(k, h)*midpoint**(k-h) if k >= h else Q(0)
            assert reading == truth


if __name__ == "__main__":
    pts = (point(0, 0, 0, 0), point(1, 1, 0, 0), point(1, 0, 1, 0))
    axis, labels, M = point(1, 2, 3, 4), (1, 2, -3), 4
    assert set(plateau_weights(pts).values()) == {Q(1, 3)}
    value = residual(pts, labels, axis, M)
    assert value != 0
    for perm in permutations(range(3)):
        rotated = tuple(rotate(pts[k]) for k in perm)
        assert residual(rotated, tuple(labels[k] for k in perm), rotate(axis), M) == value
    for scale in (Q(1, 3), Q(1, 7), Q(1, 11)):
        scaled = tuple(tuple(scale*t for t in p) for p in pts)
        assert residual(scaled, labels, axis, M) == scale**(M+1)*value
    four = tuple(point(k, 0, 0, 0) for k in (0, 1, 20, 21))
    weights = plateau_weights(four)
    assert weights[0, 1] == weights[2, 3] == Q(1, 2)
    assert sum(weights.values()) == 1
    assert residual((four[0], four[0], four[2], four[2]), (1, -1, 2, -2), axis, M) == 0
    test_derivative_interpolation()
    print("equidistant triple, all six permutations, rational rotation: exact")
    print("Taylor order 4: nonzero fifth-order homogeneity at three scales")
    print("two close pairs and a simultaneous double collision: exact")
    print("half-grid interpolation: all derivatives 0 through 4, monomials 0 through 8")
