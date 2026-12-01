"""Exact temporal-face Fourier normalizations and distinct-stiffness transforms."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def times(left, right):
    a, b = left
    c, d = right
    return a*c-b*d, a*d+b*c


def conjugate(value):
    return value[0], -value[1]


def add(left, right):
    return left[0]+right[0], left[1]+right[1]


def determinant(matrix):
    orders = permutations(range(len(matrix)))
    return sum((-1)**sum(i > j for i, j in combinations(order, 2))
               * prod(row[j] for row, j in zip(matrix, order)) for order in orders)


def calculate():
    # All momentum phases on the side-four torus are Gaussian integers.
    roots = ((1, 0), (0, 1), (-1, 0), (0, -1))
    marks = ((1, (0, 0, 0, 0)), (2, (0, 1, 0, 0)), (3, (0, 0, 1, 0)))
    covariance = [[Fraction(0) for _ in marks] for _ in marks]
    imaginary = [[Fraction(0) for _ in marks] for _ in marks]
    for momentum in product(range(4), repeat=4):
        differences = [(roots[k][0]-1, roots[k][1]) for k in momentum]
        energy = sum(a*a+b*b for a, b in differences)
        if energy == 0:
            continue
        for i, (axis, x) in enumerate(marks):
            for j, (other, y) in enumerate(marks):
                numerator = times(differences[axis], conjugate(differences[other]))
                if other == axis:
                    numerator = add(numerator, times(differences[0], conjugate(differences[0])))
                shift = sum(k*(a-b) for k, a, b in zip(momentum, x, y))
                real, imag = times(roots[shift % 4], numerator)
                covariance[i][j] += Fraction(real, 4**4*energy)
                imaginary[i][j] += Fraction(imag, 4**4*energy)
    assert all(v == 0 for row in imaginary for v in row)
    assert all(covariance[i][i] == Fraction(255, 512) for i in range(3))
    assert all(covariance[i][j] == covariance[j][i] != 0 for i, j in combinations(range(3), 2))
    for denominators in permutations((101, 119, 127)):
        h = [Fraction(1, denominator) for denominator in denominators]
        s = [value/(2*(1-value)) for value in h]
        original = [[int(i == j)-covariance[i][j]*h[j] for j in range(3)] for i in range(3)]
        electric = [[int(i == j)+2*(int(i == j)-covariance[i][j])*s[j]
                     for j in range(3)] for i in range(3)]
        assert determinant(original) == determinant(electric)*prod(1-value for value in h)


if __name__ == "__main__":
    calculate()
    print("Checked 255 nonzero Fourier momenta and six distinct-stiffness determinants.")
