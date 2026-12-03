"""Exact two-lift projection and its zero response for signed adjoint sources."""

from fractions import Fraction
from itertools import product


def check_star():
    # q_r=c_r/2 and x=exp(beta/2); testing formal rational x avoids rounding.
    certified = 0
    for base in (Fraction(1), Fraction(2), Fraction(3, 7), Fraction(7, 3)):
        for coefficients in product(range(-2, 3), repeat=6):
            charge = Fraction(coefficients[0], 2)
            field_sum = sum(coefficients)
            positive_weight = base**field_sum
            negative_weight = base**(-field_sum)
            weight_sum = positive_weight + negative_weight
            tanh = (positive_weight - negative_weight) / weight_sum
            projected = charge * tanh
            positive_residual = charge - projected
            negative_residual = -charge - projected
            assert positive_weight * positive_residual + negative_weight * negative_residual == 0
            assert abs(positive_residual) <= 2 and abs(negative_residual) <= 2
            if charge > 0:
                assert positive_residual > 0
            assert positive_weight * charge - negative_weight * charge == weight_sum * projected
            certified += 1
    return certified


if __name__ == '__main__':
    print(f'{check_star()} exact six-face star projections and null responses')
