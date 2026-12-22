"""Exact checks for the quadratic terminal chiral-mixing identity."""

from fractions import Fraction as F
from itertools import product

from sympy import Matrix, Poly, Rational, Symbol, eye, expand, kronecker_product


checks = 0


def verify(condition):
    global checks
    if not condition:
        raise AssertionError
    checks += 1


variables = [Symbol(f"x{i}") for i in range(4)]


def coefficient(polynomial, indices):
    powers = [0] * 4
    for index in indices:
        powers[index] = 1
    return Poly(polynomial, *variables).coeff_monomial(tuple(powers))


def invertible_fixtures():
    # Two positive- and two negative-chirality rank-two pairs.  Duplication
    # realizes the Majorana pair; the Pfaffian ratio is the reduced determinant.
    gamma_reduced = Matrix.diag(1, 1, -1, -1)
    gamma = kronecker_product(gamma_reduced, eye(2))
    for entries in product((F(-2, 3), F(-1, 5), F(0), F(3, 7)), repeat=4):
        mixing = Matrix(2, 2, entries)
        zero = Matrix.zeros(2)
        h_reduced = zero.row_join(mixing).col_join((-mixing.T).row_join(zero))
        h = kronecker_product(h_reduced, eye(2))
        identity = eye(8)
        d_inverse = identity + h
        d = d_inverse.inv()
        verify(h.T == -h)
        verify(gamma * h * gamma == -h)
        verify(d + d.T == 2 * d.T * d)

        diagonal = Matrix.diag(*variables)
        reduced_polynomial = expand((eye(4) + (eye(4) + h_reduced) * diagonal).det())
        full_diagonal = kronecker_product(diagonal, eye(2))
        full_ratio = expand((identity + d_inverse * full_diagonal).det())
        verify(expand(full_ratio - reduced_polynomial**2) == 0)
        verify(coefficient(reduced_polynomial, ()) == 1)

        projections = []
        for index in range(4):
            reduced_projection = Matrix.zeros(4)
            reduced_projection[index, index] = 1
            projections.append(kronecker_product(reduced_projection, eye(2)))
            verify(coefficient(reduced_polynomial, (index,)) == 1)

        for first in range(4):
            for second in range(first + 1, 4):
                actual = coefficient(reduced_polynomial, (first, second))
                trace_formula = 1 - (
                    d_inverse
                    * projections[first]
                    * d_inverse
                    * projections[second]
                ).trace() / 2
                verify(actual == trace_formula)
                block = projections[second] * h * projections[first]
                norm_squared = (block.T * block).trace()
                same_chirality = (first < 2) == (second < 2)
                expected = 1 if same_chirality else 1 + norm_squared / 2
                verify(actual == expected)
                verify(actual >= 1)


def singular_fixtures():
    # Exact zero pairs may be saturated at quadratic degree, including with
    # equal chirality.  No inverse is used in this test.
    for zero_indices in ((0, 1), (0, 2), (2, 3), (1, 3)):
        entries = [0 if index in zero_indices else 1 for index in range(4)]
        d_reduced = Matrix.diag(*entries)
        polynomial = expand((d_reduced + Matrix.diag(*variables)).det())
        verify(coefficient(polynomial, ()) == 0)
        for index in range(4):
            verify(coefficient(polynomial, (index,)) == 0)
        verify(coefficient(polynomial, zero_indices) == 1)
        for first in range(4):
            for second in range(first + 1, 4):
                verify(coefficient(polynomial, (first, second)) >= 0)


def integrated_decomposition():
    # A finite positive gauge quadrature combines invertible and null fields.
    fields = []
    weights = [Rational(2, 7), Rational(3, 11), Rational(5, 13)]
    for value in (Rational(1, 3), Rational(2, 5)):
        mixing = Matrix([[value, 0], [Rational(1, 7), -value]])
        zero = Matrix.zeros(2)
        h = zero.row_join(mixing).col_join((-mixing.T).row_join(zero))
        fields.append(expand((eye(4) + (eye(4) + h) * Matrix.diag(*variables)).det()))
    fields.append(expand((Matrix.diag(0, 0, 1, 1) + Matrix.diag(*variables)).det()))

    integrated = sum(weight * field for weight, field in zip(weights, fields, strict=True))
    z0 = coefficient(integrated, ())
    n = 4
    a2 = sum(
        coefficient(integrated, (first, second))
        for first in range(n)
        for second in range(first + 1, n)
    )
    xi2 = a2 - Rational(n * (n - 1), 2) * z0
    verify(z0 > 0)
    verify(xi2 >= 0)

    for b in range(3, 102, 2):
        c_b = Rational(b - 1, 2 * b)
        t_b = 1 / (b * c_b)
        for z in (Rational(1, 5), Rational(1), Rational(7, 3)):
            substituted = expand(integrated.subs({x: z * t_b for x in variables}))
            higher = sum(
                coefficient(integrated, tuple(indices)) * (z * t_b) ** len(indices)
                for mask in range(1 << n)
                if (indices := [i for i in range(n) if mask & (1 << i)])
                and len(indices) >= 3
            )
            reconstructed = (
                z0
                + n * z0 * z * t_b
                + (Rational(n * (n - 1), 2) * z0 + xi2) * z**2 * t_b**2
                + higher
            )
            verify(substituted == reconstructed)

        partition = expand(integrated.subs({x: t_b for x in variables}))
        probability_two = a2 * t_b**2 / partition
        expected_two_marks = 2 * (
            Rational(n * (n - 1), 2) * z0 + xi2
        ) * t_b**2 / partition
        verify(2 * probability_two == expected_two_marks)


invertible_fixtures()
singular_fixtures()
integrated_decomposition()
print(f"PASS {checks} checks")
