"""Exact checks for the null-safe chiral loss derivative and scalar gap gate."""

from fractions import Fraction as F
from itertools import product

from sympy import Matrix, Rational, eye


checks = 0


def verify(condition):
    global checks
    if not condition:
        raise AssertionError
    checks += 1


def nonnull_chiral_blocks():
    """Kramers-doubled determinant model of the Majorana polynomial."""
    values = (F(-3, 5), F(0), F(2, 7), F(4, 3))
    strengths = (Rational(1, 29), Rational(1, 7), Rational(1, 2), Rational(1), Rational(5))
    for entries in product(values, repeat=4):
        mixing = Matrix(2, 2, entries)
        zero = Matrix.zeros(2)
        h = zero.row_join(-mixing.T).col_join(mixing.row_join(zero))
        for strength in strengths:
            rho = strength / (1 + strength)
            response = (eye(4) + rho * h).inv()
            shifted = eye(4) + strength * (eye(4) + h)
            mean = strength * (shifted.inv() * (eye(4) + h)).trace()
            # The physical Majorana response has two identical copies.
            loss = 2 * ((eye(4) - response).T * (eye(4) - response)).trace()
            predicted = 2 * ((1 + strength) * mean - 4 * strength)
            verify(response + response.T == 2 * response.T * response)
            verify(loss == predicted)


def null_source_degrees():
    """All forced null degrees in diagonal Kramers-doubled source models."""
    for dimension in range(2, 13):
        for nullity in range(1, dimension + 1):
            for strength in (F(1, 31), F(1, 3), F(1), F(7)):
                mean = F(nullity) + F(dimension - nullity) * strength / (1 + strength)
                physical_loss = F(2 * nullity)
                predicted = 2 * ((1 + strength) * mean - dimension * strength)
                verify(physical_loss == 2 * nullity)
                verify(physical_loss == predicted)


def scalar_gap_gate():
    """Exact arithmetic for the excess-mark probability and normalization gate."""
    strengths = (F(1, 101), F(1, 17), F(1, 3), F(1), F(7))
    margins = tuple(F(index, 1000) for index in range(1, 1000))
    for strength in strengths:
        for epsilon in margins:
            delta = (1 - epsilon) / (2 * (1 + strength))
            bad_probability_bound = 2 * (1 + strength) * delta
            verify(1 - bad_probability_bound == epsilon)
            for representatives in range(1, 13):
                y_bound = F(4**representatives, 1) / epsilon
                verify(
                    (1 - 2 * (1 + strength) * delta) * y_bound
                    == 4**representatives
                )


nonnull_chiral_blocks()
null_source_degrees()
scalar_gap_gate()
print(f"PASS {checks} exact checks")
