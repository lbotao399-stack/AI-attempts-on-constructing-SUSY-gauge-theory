"""Exact elementary checks of the two-flux Wilson construction and an N=2 sign."""

from collections import Counter
from itertools import combinations, product

from sympy import I, Matrix, SparseMatrix, diag, eye, kronecker_product
from sympy.polys.matrices import DomainMatrix


def shifted(site, axis, period):
    target = list(site)
    target[axis] = (target[axis] + 1) % period
    return tuple(target)


def exponent(site, axis, period):
    """Fundamental link angle in units of pi/N^2."""
    if axis % 2:
        return site[axis - 1]
    if site[axis] == period - 1:
        return -period * site[axis + 1]
    return 0


def check_plaquettes(period):
    volume = period**4
    for axis, other in combinations(range(4), 2):
        counts = Counter()
        for site in product(range(period), repeat=4):
            angle = (exponent(site, axis, period)
                     + exponent(shifted(site, axis, period), other, period)
                     - exponent(shifted(site, other, period), axis, period)
                     - exponent(site, other, period))
            counts[angle % (2 * period**2)] += 1
        if (axis, other) in [(0, 1), (2, 3)]:
            assert counts == {1: volume - period**2, 1 + period**2: period**2}
            assert all(k % period**2 == 1 for k in counts)
        else:
            assert counts == {0: volume}


def gamma_matrices():
    sx, sy, sz = Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), diag(1, -1)
    gamma = [kronecker_product(sx, s) for s in (sx, sy, sz)]
    gamma.append(kronecker_product(sy, eye(2)))
    antiunitary_matrix = gamma[1] * gamma[3]
    assert antiunitary_matrix * antiunitary_matrix.conjugate() == -eye(4)
    for g in gamma:
        assert antiunitary_matrix * g.conjugate() == g * antiunitary_matrix
    return gamma


def inertia(period, mass_times_four, gamma, charge_sector):
    assert period == 2
    sites = list(product(range(period), repeat=4))
    index = {s: i for i, s in enumerate(sites)}
    volume = len(sites)
    chirality = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    # Four times the original Hermitian Wilson matrix at the prescribed mass.
    hermitian = kronecker_product((16 + mass_times_four) * chirality, eye(volume))
    for axis in range(4):
        entries = {}
        for site in sites:
            charge = I ** ((charge_sector * exponent(site, axis, period)) % 4)
            if axis == 0 and site[axis] == period - 1:
                charge = -charge
            entries[index[site], index[shifted(site, axis, period)]] = charge
        shift = SparseMatrix(volume, volume, entries)
        hermitian += kronecker_product(-2 * chirality, shift + shift.H)
        hermitian += kronecker_product(2 * chirality * gamma[axis], shift - shift.H)
    assert hermitian == hermitian.H
    polynomial = DomainMatrix.from_Matrix(hermitian).charpoly()
    # The Hermitian characteristic polynomial has only real roots. Since
    # none is zero, Descartes' positive sign-variation count is exact.
    coeffs = [int(c) for c in polynomial]
    assert coeffs[-1]
    positive_signs = [1 if c > 0 else -1 for c in coeffs if c]
    positive = sum(x != y for x, y in zip(positive_signs, positive_signs[1:]))
    return positive, len(coeffs) - 1 - positive


if __name__ == "__main__":
    for period in (2, 3, 4, 5, 7):
        check_plaquettes(period)
    print("Exact fundamental center sheets, adjoint fluxes and mixed plaquettes verified at N=2,3,4,5,7.")
    gamma = gamma_matrices()
    print("Exact spin conjugation commutators and square -I verified.")
    for mass_times_four, expected in ((4, (32, 32)), (-5, (33, 31))):
        actual = inertia(2, mass_times_four, gamma, 1)
        assert actual == expected, actual
        assert inertia(2, mass_times_four, gamma, -1) == expected
        assert inertia(2, mass_times_four, gamma, 0) == (32, 32)
        print(f"N=2 thermal charged-block inertia at 4m={mass_times_four}: +{actual[0]}, -{actual[1]}")
