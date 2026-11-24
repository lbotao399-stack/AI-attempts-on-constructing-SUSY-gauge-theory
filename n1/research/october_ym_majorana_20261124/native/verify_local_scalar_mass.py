"""Exact finite Majorana source derivative, including a zero-mode-saturated slope."""

from fractions import Fraction
from math import prod


def add(left, right):
    return [sum(p[i] for p in (left, right) if i < len(p))
            for i in range(max(len(left), len(right)))]


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i+j] += x*y
    return result


def majorana_factor(mass, first, second):
    # One quaternionic quartet for each of two chiral singular values. The
    # rank-one scalar source smears the two frequencies with weights 3/5,4/5.
    # Its positive-mass oriented Pfaffian equals the complex two-by-two
    # determinant times its conjugate, polynomially continued to all real m.
    real = [mass**2 - first*second, mass]
    imag = [mass*(first + second), Fraction(9*second + 16*first, 25)]
    return add(multiply(real, real), multiply(imag, imag))


def polynomial(mass, background):
    result = [1]
    for first, second in background:
        result = multiply(result, majorana_factor(mass, first, second))
    return result


def coefficient_of_slope(background):
    # Original denominator is the product of all squared singular values.
    # Inserting the two-source row removes exactly one of its six factors.
    squared = [s**2 for pair in background for s in pair]
    weights = [Fraction(9, 25), Fraction(16, 25)] * len(background)
    return 2*sum(weight*prod(squared[:j] + squared[j+1:])
                 for j, weight in enumerate(weights))


def main():
    backgrounds = [((1, 3), (2, 4), (2, 1)), ((0, 3), (1, 2), (2, 5))]
    gauge_weights = [2, 3]
    vacuum = sum(weight*polynomial(0, bg)[0]
                 for weight, bg in zip(gauge_weights, backgrounds))
    assert vacuum > 0 and polynomial(0, backgrounds[1])[0] == 0
    slope = sum(weight*coefficient_of_slope(bg)
                for weight, bg in zip(gauge_weights, backgrounds))/vacuum
    assert coefficient_of_slope(backgrounds[1]) > 0
    assert all(polynomial(0, bg)[1] == 0 for bg in backgrounds)
    for mass in (Fraction(-1), Fraction(-1, 7), Fraction(1, 11), Fraction(1)):
        denominator = numerator = 0
        for weight, bg in zip(gauge_weights, backgrounds):
            body, derivative = polynomial(mass, bg)[:2]
            assert body > 0
            square_inverse_trace = 2*sum(
                Fraction(9, 25)/(first**2 + mass**2)
                + Fraction(16, 25)/(second**2 + mass**2) for first, second in bg)
            assert derivative == mass*body*square_inverse_trace
            for first, second in bg:
                mean_square = Fraction(9*first**2+16*second**2, 25)
                assert (Fraction(9, 25)/(first**2+mass**2)
                        + Fraction(16, 25)/(second**2+mass**2)
                        >= 1/(mean_square+mass**2))
            denominator += weight*body
            numerator += weight*derivative
        assert 6/(25+mass**2) <= numerator/(mass*denominator) <= 6/mass**2
    print(f'Passed exact Majorana source, signed interval and Cauchy bound; slope {slope}.')


if __name__ == '__main__':
    main()
