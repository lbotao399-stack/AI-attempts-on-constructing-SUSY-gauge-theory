"""Exact checks for the null-safe response semigroup and log-convex gate."""

from fractions import Fraction as F
from itertools import product

from sympy import Matrix, Rational, eye


checks = 0


def verify(condition):
    global checks
    if not condition:
        raise AssertionError
    checks += 1


def response_semigroup():
    values = (F(-3, 5), F(0), F(2, 7), F(4, 3))
    strengths = (Rational(1, 101), Rational(1, 17), Rational(1, 5))
    ratios = (Rational(6, 5), Rational(3, 2), Rational(2), Rational(3))
    for entries in product(values, repeat=4):
        mixing = Matrix(2, 2, entries)
        zero = Matrix.zeros(2)
        h = zero.row_join(-mixing.T).col_join(mixing.row_join(zero))
        for rho in strengths:
            response = (eye(4) + rho * h).inv()
            for ratio in ratios:
                if ratio * rho >= 1:
                    continue
                later = (eye(4) + ratio * rho * h).inv()
                transported = response * (
                    ratio * eye(4) + (1 - ratio) * response
                ).inv()
                verify(later == transported)
                verify(response + response.T == 2 * response.T * response)
                verify(later + later.T == 2 * later.T * later)
                loss = ((eye(4) - response).T * (eye(4) - response)).trace()
                later_loss = ((eye(4) - later).T * (eye(4) - later)).trace()
                verify(later_loss >= loss)


def vertical_null_blocks():
    ratios = (F(6, 5), F(3, 2), F(2), F(5), F(11))
    for dimension in range(2, 25):
        for nullity in range(1, dimension + 1):
            response = Matrix.diag(
                *([F(0)] * nullity + [F(1)] * (dimension - nullity))
            )
            for ratio in ratios:
                later = response * (
                    ratio * eye(dimension) + (1 - ratio) * response
                ).inv()
                verify(later == response)
                loss = ((eye(dimension) - later).T * (eye(dimension) - later)).trace()
                verify(loss == nullity)


def integrated_log_convexity():
    """D_log^2 log Y is an exact nonnegative weighted degree variance."""
    coefficient_values = (F(0), F(1, 11), F(2, 5), F(7, 3))
    strengths = (F(1, 101), F(1, 17), F(1, 5), F(1, 2))
    for coefficients in product(coefficient_values, repeat=7):
        if coefficients[0] == 0:
            continue
        for rho in strengths:
            value = sum(
                coefficient * rho**degree
                for degree, coefficient in enumerate(coefficients)
            )
            first = sum(
                degree * coefficient * rho**degree
                for degree, coefficient in enumerate(coefficients)
            )
            second = sum(
                degree**2 * coefficient * rho**degree
                for degree, coefficient in enumerate(coefficients)
            )
            verify(value * second - first**2 >= 0)


def ratio_to_gap_gate():
    for numerator in range(1, 1000):
        epsilon = F(numerator, 1000)
        secant_slope = (1 - epsilon) / 2
        probability = 1 - 2 * secant_slope
        verify(probability == epsilon)
        for representatives in range(1, 13):
            bound = F(4**representatives, 1) / probability
            verify(probability * bound == 4**representatives)


response_semigroup()
vertical_null_blocks()
integrated_log_convexity()
ratio_to_gap_gate()
print(f"PASS {checks} exact checks")
