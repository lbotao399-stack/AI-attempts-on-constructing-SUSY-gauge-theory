"""Directed rational certificates for the original nonflat Neumann cell at negative mass."""

from fractions import Fraction as F
from itertools import permutations

from certify_bloch_gap import bessel_bounds


SIZES = (1, 8, 24, 32, 16)
WEIGHTS = (7, 51, 29, 11, 2)


def covariance_floor(noise):
    q = 1 - noise**2
    # Two other permutations share one bond; three have disjoint edge sets.
    three = max(q, 1 - 2 * noise**4 - 3 * noise**6)
    return (F(1), q, q / 2, q * (1 - noise**4) / 6, q * three / 24)


def scalar_certificate(noise, shift, mass=F(-1, 2592), gram_retention=F(1)):
    """Subtract shift from the intermediate Gram before completing its square."""
    diagonal = covariance_floor(noise)
    incoming = [(weight + (noise * WEIGHTS[k - 1] if k else 0)) / diagonal[k]
                for k, weight in enumerate(WEIGHTS)]
    gram = []
    for k, weight in enumerate(WEIGHTS):
        row = incoming[k]
        if k < 4:
            row += noise * F(2 * (4 - k), k + 1) * incoming[k + 1]
        gram.append(gram_retention * weight / (81 * row))
    potential = [(entry - shift) / (3 + entry - shift) for entry in gram]
    mean = sum(n * v for n, v in zip(SIZES, potential)) / 81
    variance = sum(n * (v - mean)**2 for n, v in zip(SIZES, potential)) / 81
    # min-max on the scalar half-Laplacian with the full nonconstant potential.
    # Keep its minimum even when a shifted shell potential is negative.
    kinetic = 1 - F(49, 2) * max(F(0), *potential)
    second = kinetic * F(3, 50) + min(potential)
    assert kinetic > 0 and second > mean and min(gram) - shift > -3
    return mass + mean - variance / (second - mean)


def unpaired_counts():
    paths = []
    for order in permutations(range(3)):
        visited = set()
        edges = set()
        for axis in order:
            edges.add((frozenset(visited), axis))
            visited.add(axis)
        paths.append(edges)
    for left in paths:
        assert sorted(len(left ^ right) for right in paths) == [0, 4, 4, 6, 6, 6]


def upward_noise(stiffness):
    # Bound I3/I1 by two separately enclosed positive power series.
    fraction = bessel_bounds(3, stiffness)[1] / bessel_bounds(1, stiffness)[0]
    return F(-(-fraction.numerator * 10**6 // fraction.denominator), 10**6)


if __name__ == "__main__":
    unpaired_counts()
    for z, shift in ((F(91,25), F(1,3200)), (F(37,10), F(1,3650)),
                     (F(4), F(1,6000)), (F(89,20), F(1,80000))):
        noise = upward_noise(z)
        floor = scalar_certificate(noise, shift)
        print("z <=", z, "b <=", noise, "Schur floor", shift,
              "remaining fine margin >=", F(floor.numerator * 10**9 // floor.denominator, 10**9))
        assert floor > 0
