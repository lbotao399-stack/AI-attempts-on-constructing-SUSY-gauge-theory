"""Exact Wilson row norms and exterior-saturated checkerboard coefficients."""
from itertools import combinations, product

from sympy import I, Matrix, Rational, eye, kronecker_product

from check_saturated_face_minor import pfaffian, rotation


def spin_rows():
    pauli = [Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), Matrix.diag(1, -1)]
    gamma = [kronecker_product(pauli[0], eye(2)),
             *(kronecker_product(pauli[2], sigma) for sigma in pauli)]
    # A unitary antisymmetric charge matrix in this Clifford basis.
    charge = gamma[2]
    assert charge.T == -charge and charge.H * charge == eye(4)
    for blade in gamma:
        assert charge * blade * charge.inv() == -blade.T
    diagonal = Rational(11, 3)
    onsite = diagonal * kronecker_product(charge, eye(3))
    gram = onsite * onsite.H
    for axis, blade in enumerate(gamma):
        link = rotation(axis % 3, Rational(3, 5), Rational(4, 5))
        for sign, transport in [(-1, link), (1, link.T)]:
            block = kronecker_product(charge * (eye(4) + sign * blade) / 2, transport)
            gram += block * block.H
    assert gram == (diagonal**2 + 4) * eye(12)
    # Divide by the common entry phase on both sides of the Pfaffian ratio.
    charge_site = kronecker_product(charge, eye(3))
    phase = next(z for z in charge_site if z)
    real_charge = charge_site / phase
    assert pfaffian(diagonal * real_charge) / pfaffian(real_charge) == diagonal**6


def exterior_coefficients():
    spin = Matrix.diag(1, -1, 1, -1)
    charge = kronecker_product(eye(2), Matrix([[0, 1], [-1, 0]]))
    link = rotation(1, Rational(3, 5), Rational(4, 5))
    onsite = Rational(11, 3) * kronecker_product(charge, eye(3))
    hopping = -kronecker_product(charge * (eye(4) - spin) / 2, link)
    two_sites = Matrix.vstack(Matrix.hstack(onsite, hopping), Matrix.hstack(-hopping.T, onsite))
    coordinates = [0, 2, 3, 5, 8, 12, 14, 17]
    block = two_sites.extract(coordinates, coordinates)
    assert block == -block.T
    coefficients = [
        sum(pfaffian(block.extract(indices, indices))**2 for indices in combinations(range(8), k))
        for k in range(0, 9, 2)
    ]
    gram = block.T * block
    # Both sides have degree at most eight, so nine rational evaluations suffice.
    for value in range(9):
        assert (eye(8) + value * gram).det() == sum(
            coeff * value**q for q, coeff in enumerate(coefficients))**2


def checkerboards():
    cases = 0
    for radius in range(1, 4):
        for side in [2 * radius + 2, 2 * radius + 3]:
            for anchor in [(0, 0, 0, 0), (1, side - 1, 0, 2)]:
                retained = {
                    tuple((x + a) % side for x, a in zip(offset, anchor, strict=True))
                    for offset in product(range(-radius, radius + 1), repeat=4)
                    if sum(offset) % 2 == 0
                }
                assert 2 * len(retained) == (2 * radius + 1)**4 + 1
                for site in retained:
                    for axis in range(4):
                        neighbor = list(site)
                        neighbor[axis] = (neighbor[axis] + 1) % side
                        assert tuple(neighbor) not in retained
                cases += 1
    return cases


if __name__ == '__main__':
    spin_rows()
    exterior_coefficients()
    low = 4 - Rational(1, 2592)
    high = 4 + Rational(1, 2592)
    assert Rational(6, 5)**18 * 5**3 * (high**2 + 4) < Rational(19, 25)**2 * (low**2 - 9)**6
    geometric = low - 3 / (4 * low) - 3 / (2 * low * (low - 3))
    assert geometric == Rational(239289875999, 69623445024)
    assert Rational(4, 3)**36 * 3**9 * (high**2 + 4)**3 < Rational(91, 100)**4 * geometric**24
    print(f"Wilson row norms, the site Pfaffian, the eight-coordinate exterior identity, both rational tail bounds and {checkerboards()} periodic cubes passed.")
