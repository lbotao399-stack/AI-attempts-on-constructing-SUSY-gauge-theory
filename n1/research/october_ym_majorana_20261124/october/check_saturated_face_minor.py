"""Exact four-corner Wilson–Majorana minors in the project's D=1 orientation."""

from fractions import Fraction as F
from itertools import product

from sympy import Matrix, Rational, eye, kronecker_product, zeros


def pfaffian(matrix):
    """Skew Gaussian elimination in the original index order over the rationals."""
    assert matrix == -matrix.T
    entries = [[F(x) for x in row] for row in matrix.tolist()]
    value = F(1)
    n = len(entries)
    for i in range(0, n, 2):
        j = next((j for j in range(i + 1, n) if entries[i][j]), None)
        if j is None:
            return F(0)
        if j != i + 1:
            entries[i + 1], entries[j] = entries[j], entries[i + 1]
            for row in entries:
                row[i + 1], row[j] = row[j], row[i + 1]
            value = -value
        pivot = entries[i][i + 1]
        value *= pivot
        for r in range(i + 2, n):
            for s in range(r + 1, n):
                entries[r][s] += (entries[i][s] * entries[i + 1][r]
                                  - entries[i][r] * entries[i + 1][s]) / pivot
                entries[s][r] = -entries[r][s]
    return value


def rotation(axis, cosine, sine):
    assert cosine**2 + sine**2 == 1
    matrix = eye(3)
    a, b = (axis + 1) % 3, (axis + 2) % 3
    matrix[a, a] = matrix[b, b] = cosine
    matrix[a, b], matrix[b, a] = -sine, sine
    return matrix


def restricted_hopping(links, signs, directions):
    gamma = [kronecker_product(Matrix.diag(1, -1), eye(2)),
             kronecker_product(Matrix([[0, 1], [1, 0]]), eye(2))]
    hopping = zeros(12 * len(directions))
    for site, (axis, orientation) in enumerate(directions):
        other = (site + 1) % len(directions)
        here, there = slice(12 * site, 12 * (site + 1)), slice(12 * other, 12 * (other + 1))
        forward = (eye(4) - orientation * gamma[axis]) / 2
        backward = (eye(4) + orientation * gamma[axis]) / 2
        hopping[here, there] = signs[site] * kronecker_product(forward, links[site])
        hopping[there, here] = signs[site] * kronecker_product(backward, links[site].T)
    return hopping


def main():
    spin_charge = kronecker_product(Matrix([[0, 1], [-1, 0]]), eye(2))
    charge = kronecker_product(eye(4), spin_charge, eye(3))
    charge_pf = pfaffian(charge)
    flat = [eye(3)] * 4
    square = ((0, 1), (1, 1), (0, -1), (1, -1))
    half_turn = [rotation(1, -1, 0), *flat[:3]]
    rational_links = [rotation(0, Rational(3, 5), Rational(4, 5)),
                      rotation(1, Rational(5, 13), Rational(12, 13)),
                      rotation(2, Rational(-7, 25), Rational(24, 25)),
                      rotation(0, Rational(-3, 5), Rational(4, 5))]
    tested = 0
    for links, signs in product((flat, half_turn, rational_links),
                                ((1, 1, 1, 1), (-1, 1, -1, 1))):
        hopping = restricted_hopping(links, signs, square)
        holonomy = links[0] * links[1] * links[2] * links[3]
        assert holonomy.T * holonomy == eye(3) and holonomy.det() == 1
        for diagonal in (0, 1, -1, Rational(1, 2), 2, Rational(10367, 2592)):
            direct = pfaffian(charge * (diagonal * eye(48) - hopping)) / charge_pf
            q = diagonal**4
            A = q + Rational(1, 4)
            y = (3 - holonomy.trace()) / 4
            expected = (q * eye(3) + holonomy / 4).det() ** 2
            assert direct == expected == A**2 * (A**2 - q*y)**2
            assert A**2 * (q - Rational(1, 4))**4 <= direct <= A**6
            tested += 1
    print(f"{tested} exact 48-by-48 Pfaffians agree with the plaquette determinant, character and bounds.")

    traces = 0
    configurations = [(square, (1, 1, 1, 1), Rational(1, 4)),
                      (tuple(edge for edge in square for _ in range(2)), (1,)*8, Rational(1, 4)),
                      (((0, 1),)*4, (1, 1, 1, 1), -1),
                      (((0, 1),)*4, (1, 1, 1, -1), 1)]
    for directions, signs, coefficient in configurations:
        length = len(directions)
        links = (rational_links * 2)[:length]
        holonomy = eye(3)
        for link in links:
            holonomy *= link
        hopping = restricted_hopping(links, signs, directions)
        full_charge = kronecker_product(eye(length), spin_charge, eye(3))
        orientation = pfaffian(full_charge)
        for site_masses in ([1]*length, list(range(1, length+1)), list(range(length))):
            diagonal = kronecker_product(Matrix.diag(*site_masses), eye(12))
            value = pfaffian(full_charge * (diagonal - hopping)) / orientation
            q = 1
            for site_mass in site_masses:
                q *= site_mass
            expected = (q * eye(3) + coefficient * holonomy).det() ** 2
            assert value == expected
            if all(x == 1 for x in site_masses) and coefficient == -1:
                assert value == 0
            if all(x == 1 for x in site_masses) and coefficient == 1:
                assert value == 4 * (1 + holonomy.trace())**2
            traces += 1
    print(f"{traces} exact contour Pfaffians agree for independent diagonal masses, rectangular and winding loops.")


if __name__ == '__main__':
    main()
