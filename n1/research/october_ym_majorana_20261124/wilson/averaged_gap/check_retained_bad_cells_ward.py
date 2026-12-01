"""Exact finite-field checks of both unclamped Berezin reductions at fine zeros."""

from fractions import Fraction
from itertools import product

import numpy as np


def pfaffian(matrix, prime):
    matrix = matrix.copy() % prime
    value = 1
    while len(matrix):
        pivots = np.flatnonzero(matrix[0])
        if not len(pivots):
            return 0
        j = pivots[0]
        if j != 1:
            matrix[[1, j]] = matrix[[j, 1]]
            matrix[:, [1, j]] = matrix[:, [j, 1]]
            value = -value
        pivot = int(matrix[0, 1])
        value = value * pivot % prime
        u, v = matrix[0, 2:], matrix[1, 2:]
        matrix = (matrix[2:, 2:] - pow(pivot, -1, prime) *
                  (np.outer(u, v) - np.outer(v, u))) % prime
    return value


def charge(sites):
    return np.kron(np.eye(sites, dtype=int), [[0, 1], [-1, 0]])


def complementary(matrix, prime):
    metric = charge(len(matrix) // 2)
    skew = metric @ matrix % prime
    assert not np.any((skew + skew.T) % prime)
    # The ordered two-slot charge has Pfaffian one on each site.
    vacuum = pfaffian(skew, prime)
    coeff = np.zeros_like(skew)
    for i in range(len(matrix)):
        for j in range(i + 1, len(matrix)):
            slots = np.delete(np.arange(len(matrix)), [i, j])
            signed = (-1)**(i + j) * pfaffian(skew[np.ix_(slots, slots)], prime)
            coeff[i, j], coeff[j, i] = signed, -signed
    coeff = coeff @ metric % prime
    assert np.array_equal(matrix @ coeff % prime, vacuum * np.eye(len(matrix), dtype=int))
    return vacuum, coeff


def check(prime, root_three):
    assert root_three**2 % prime == 3
    # Dense skew congruence preserves the chosen fine rank and couples all three sites.
    basis = np.tril(np.array([[2, 1, 0, 0, 0, 0], [1, 3, 0, 0, 0, 0],
                              [3, 2, 4, 0, 0, 0], [2, -1, 3, 2, 0, 0],
                              [-2, 1, 4, 2, 1, 0], [3, 2, 1, -3, 2, 1]]))
    q1 = np.kron([[1, 2, 0], [0, 1, -1]], np.eye(2, dtype=int))
    q2 = np.kron([[2, -1]], np.eye(2, dtype=int))
    total = 0
    singular = 0
    for mass in range(5):
        skew = basis.T @ charge(3) @ np.diag([mass, mass, 1, 1, 2, 2]) @ basis
        fine = -charge(3) @ skew % prime
        vacuum, cofactor = complementary(fine, prime)
        assert (vacuum == 0) == (mass == 0)
        lifted = fine + q1.T @ q1
        full = np.block([[lifted, -root_three*q1.T, np.zeros((6, 2), dtype=int)],
                         [-root_three*q1, 3*np.eye(4, dtype=int)+q2.T @ q2, -root_three*q2.T],
                         [np.zeros((2, 6), dtype=int), -root_three*q2, 3*np.eye(2, dtype=int)]])
        for keep in product([False, True], repeat=2):
            eliminated = list(range(6))
            for site, retained in enumerate(keep):
                if not retained:
                    eliminated.extend((6 + 2*site, 7 + 2*site))
            retained = sorted(set(range(len(full))) - set(eliminated))
            local = full[np.ix_(eliminated, eliminated)] % prime
            local_pf, local_coeff = complementary(local, prime)
            if not local_pf:  # A modular zero has no inverse at this prime.
                continue
            inverse = local_coeff * pow(local_pf, -1, prime) % prime
            coupling = full[np.ix_(eliminated, retained)] % prime
            residual = (full[np.ix_(retained, retained)] - coupling.T @ inverse @ coupling) % prime
            residual_pf, residual_coeff = complementary(residual, prime)
            # One charge pair per fixture site, two first sites and one terminal site.
            normalization = pow(3**3, -1, prime)
            assert normalization * local_pf * residual_pf % prime == vacuum
            direct = vacuum * inverse[:6, :6]
            via_retained = ((inverse[:6] @ coupling) % prime @ residual_coeff % prime @
                            (coupling.T @ inverse[:, :6] % prime)) % prime
            assert np.array_equal((direct + normalization*local_pf*via_retained) % prime, cofactor)
            if not vacuum:
                assert not residual_pf and np.any(via_retained)
                singular += 1
            total += 1
    assert total >= 16 and singular >= 3
    return total, singular


if __name__ == "__main__":
    first_floor = Fraction(2, 49) - Fraction(1, 2592)
    q = Fraction(27, 26)
    assert first_floor - (q-1) - ((q-1/q)/2)**2 == Fraction(105085, 193179168)
    faster_first = Fraction(51, 49)
    c = Fraction(2, 47)
    sinh = (faster_first - 1/faster_first)/2
    cosh = (faster_first + 1/faster_first)/2
    assert (c - Fraction(1, 2592) - (faster_first - 1) - Fraction(2, 3)*sinh**2
            - c/(1-c)*(cosh-1)**2 == Fraction(4438159, 15654135840))

    def gram_loss(q):
        return (q**2 + q**-2 - 2) + (q**6 + q**-6 - 2) / 4

    faster = Fraction(45, 44)
    assert Fraction(121997, 4104000) - (faster - 1) - gram_loss(faster) > Fraction(1, 2500)
    assert Fraction(1, 17568) - Fraction(1, 40000) - gram_loss(Fraction(1001, 1000)) > Fraction(1, 60000)
    assert 1 + 2 * Fraction(1, 2592) + Fraction(1, 40000) < Fraction(1001, 1000)
    counts = [check(prime, root) for prime, root in [(97, 10), (193, 14)]]
    print(f"{sum(n for n, _ in counts)} oriented Schur/cofactor checks, "
          f"including {sum(s for _, s in counts)} nonzero two-row coefficients at bare zeros")
