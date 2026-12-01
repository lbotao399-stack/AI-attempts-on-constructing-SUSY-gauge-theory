"""Exact finite checks for the Wilson gauge marginal and parity comparison."""
from fractions import Fraction

from sympy import Matrix, eye, zeros


def signed_cycle(size, seam):
    shift = zeros(size)
    for x in range(size):
        shift[(x + 1) % size, x] = seam if x + 1 == size else 1
    return shift


def test_seam_and_inverse():
    # A gapped Hermitian nearest-neighbor operator with nonconstant diagonal.
    size = 7
    diagonal = Matrix.diag(*(4 + x % 2 for x in range(size)))
    identity = eye(size)
    power_sums = []
    for seam in (-1, 1):
        shift = signed_cycle(size, seam)
        h = diagonal + shift + shift.T
        x = identity - h**2 / 64
        sums = []
        inverse_series = zeros(size)
        term = identity
        for j in range(1, 5):
            inverse_series += term
            term *= x
            sums.append(term.trace())
            assert h * (h * inverse_series / 64) == identity - term
        power_sums.append(sums)
    # Closed paths up to length six have no winding. Length eight detects it.
    assert power_sums[0][:3] == power_sums[1][:3]
    assert power_sums[0][3] != power_sums[1][3]


def test_signed_partition_bound():
    good = Fraction(5, 8)
    eta = Fraction(1, 7)
    for ratio in (Fraction(1), Fraction(9, 8)):
        approximation = good * ratio
        for bad in (Fraction(0), good * eta / (1 - eta)):
            for sign in (-1, 1):
                oriented = good + sign * bad
                assert (1 - 2 * eta) * approximation / ((1 - eta) * ratio) <= oriented
                assert oriented <= approximation / (1 - eta)


def test_parity_correlator():
    # At half-period the two-sector Hölder estimate uses ordinary Cauchy–Schwarz.
    even, odd = (1, 3), (2, 1)
    t = Matrix.diag(*even, *odd)
    b = Matrix([[0, 0, 0, 1], [0, 0, 1, 0],
                [0, 1, 0, 0], [1, 0, 0, 0]])
    parity = Matrix.diag(1, 1, -1, -1)
    assert b.T * b == eye(4) and parity * b == -b * parity
    z = (t**6).trace()
    periodic = (parity * t**6).trace()
    p = (1 - periodic / z) / 2
    assert p == sum(x**6 for x in odd) / z
    correlation = (t**3 * b.T * t**3 * b).trace() / z
    assert correlation > 0 and correlation**2 < 4 * p * (1 - p)


if __name__ == "__main__":
    test_seam_and_inverse()
    test_signed_partition_bound()
    test_parity_correlator()
    print("Exact closed-path seam order, geometric inverse, signed normalizations and parity trace passed.")
