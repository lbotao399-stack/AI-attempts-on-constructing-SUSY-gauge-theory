"""Exact finite checks for the spatial cutoff and its two transfer placements."""

from fractions import Fraction
from itertools import combinations, product
from math import prod

from sympy import Matrix, Rational, diag, eye, trace


def spatial_boundary():
    # The 3^3 torus has distinct positive/negative neighbors on every axis.
    sites = list(product(range(3), repeat=3))
    for size in (1, 2, 3):
        for sample in combinations(sites, size):
            occupied = set(sample)
            projections = [{s[:i]+s[i+1:] for s in sample} for i in range(3)]
            assert prod(map(len, projections)) >= size**2
            boundary = 0
            for site in sample:
                for axis in range(3):
                    for shift in (-1, 1):
                        other = list(site)
                        other[axis] = (other[axis]+shift) % 3
                        boundary += tuple(other) not in occupied
            assert 3*boundary >= 6*sum(map(len, projections))-6*size


def cutoff():
    # The admitted period 216 gives d=1/36.
    side, d = 216, Fraction(1, 36)
    assert side**2*d**3 == 1
    k = 4104  # (6/d) * 19
    ratio = (1-3*d/6)/(1-2*d/6)
    assert 3*side**3*ratio**k < Fraction(1, 2)
    # One eigenvalue below 2d outweighs the cutoff normalization.
    assert ((1-d/6)/(1-2*d/6))**k > 1
    # Cubic Dirichlet upper bound for L >= 10/sqrt(u), after division by u.
    assert 3*Fraction(22, 7)**2/100 + 3*Fraction(2, 16)**2 < 1


def transfer():
    # T is the square of a positive noncommuting spatial matrix.
    root = Matrix([[2, 1], [1, 2]])
    original = root**2
    for weight in (diag(0, 1), diag(Rational(3, 5), Rational(4, 5))):
        g = weight**2
        midpoint = root*g*root
        slice_transfer = weight*original*weight
        defect = original-midpoint
        assert weight*original != original*weight
        assert defect.is_positive_semidefinite
        assert (defect-root*(eye(2)-weight)**2*root).is_positive_semidefinite
        for n in (3, 4, 6):
            assert slice_transfer**n == weight*root*midpoint**(n-1)*root*weight
            assert trace(midpoint**n) == trace(slice_transfer**n)
            assert trace(defect**n) == trace(((eye(2)-g)*original)**n)
            assert trace(original**n) >= trace(midpoint**n)
            assert original**n-midpoint**n == sum(
                (original**j*defect*midpoint**(n-1-j) for j in range(n)),
                Matrix.zeros(2),
            )


if __name__ == '__main__':
    spatial_boundary()
    cutoff()
    transfer()
    print('Spatial boundary, rational cutoff, and noncommuting transfer identities passed.')
