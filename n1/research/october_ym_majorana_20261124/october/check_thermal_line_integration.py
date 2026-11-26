"""Check the thermal partial integral in the original Wilson orientation."""
from itertools import product

from sympy import Matrix, Rational, eye, kronecker_product

from check_saturated_face_minor import pfaffian, restricted_hopping, rotation


def spatial_selection(n):
    even_side = 2 * (n // 2)
    sites = {p for p in product(range(even_side), repeat=3) if sum(p) % 2 == 0}
    assert 2 * len(sites) == even_side**3
    for p in sites:
        for axis in range(3):
            neighbor = list(p)
            neighbor[axis] = (neighbor[axis] + 1) % n
            assert tuple(neighbor) not in sites


def thermal_line(n):
    rotations = [rotation(0, Rational(3, 5), Rational(4, 5)),
                 rotation(1, Rational(5, 13), Rational(12, 13)),
                 rotation(2, Rational(-7, 25), Rational(24, 25))]
    links = [rotations[i % 3] for i in range(n)]
    signed = [1] * (n-1) + [-1]
    hopping = restricted_hopping(links, signed, [(0, 1)] * n)
    ident = eye(12*n)
    assert hopping.T * hopping == ident
    spin_charge = kronecker_product(Matrix([[0, 1], [-1, 0]]), eye(2))
    charge = kronecker_product(eye(n), spin_charge, eye(3))
    z = Rational(10367, 2592)
    wilson = z * ident - hopping
    wrap = hopping**n
    # At every starting time the forward and backward paths include a single seam.
    for i in range(n):
        W = eye(3)
        for j in range(n):
            W = W * links[(i+j) % n]
        plus = kronecker_product(Matrix.diag(0, 0, 1, 1), W)
        minus = kronecker_product(Matrix.diag(1, 1, 0, 0), W.T)
        assert wrap[12*i:12*(i+1), 12*i:12*(i+1)] == -plus-minus
    determinant = (z**n * eye(3) + W).det()**2
    assert pfaffian(charge * wilson) == determinant * pfaffian(charge)
    powers = sum((hopping**j * z**(-j-1) for j in range(n)), 0*ident)
    assert wilson * powers == ident-z**(-n)*wrap


if __name__ == '__main__':
    for side in range(4, 17):
        spatial_selection(side)
    for side in (4, 5):
        thermal_line(side)
    print('13 spatial selections, both thermal Pfaffians, nine winding blocks and two resolvent identities passed.')
