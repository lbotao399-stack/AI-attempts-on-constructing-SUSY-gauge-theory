"""Exact coefficients in the low-frequency signed Ward products."""
from fractions import Fraction
from itertools import product
from math import factorial


def moment(power, left, right):
    return Fraction(right**(power + 1) - left**(power + 1), power + 1)


def triangle(first, second):
    return Fraction(factorial(first)*factorial(second), factorial(first + second + 2))


def oriented_box(plus, minus):
    def integral(i, j):
        return moment(i, *plus)*moment(j, *minus)

    numerator = (integral(4, 6) - integral(6, 4))/40
    determinant = integral(4, 3) + integral(3, 4)
    return numerator/determinant


def plane(electric, magnetic, mixed, spin_weight):
    return (electric + magnetic + 2*mixed, electric - magnetic,
            spin_weight*(electric + magnetic), spin_weight*(electric - magnetic))


def ordered(plus, minus):
    u, v, j, h = plus
    U, V, J, H = minus
    return (u-h)*(V+J) - (v-j)*(U+H)


def check():
    triangle_ratio = (triangle(7, 4) + triangle(4, 7))/(80*(triangle(4, 3) + triangle(3, 4)))
    assert triangle_ratio == Fraction(7, 11440)
    assert oriented_box((3, 4), (1, 2)) == Fraction(-8523, 29995)
    assert oriented_box((1, 2), (3, 4)) == Fraction(8523, 29995)
    weights = [plane(a, b, c, s) for a, b, c, s in product(
        (0, 1, 3), (0, 1, 3), (0, 2), (0, Fraction(1, 5), 1)) if a >= b]
    for left, right in product(weights, repeat=2):
        u, v, j, h = left
        U, V, J, H = right
        symmetric = u*J + U*j - v*H - V*h
        assert symmetric >= 0 and 2*symmetric == ordered(left, right) + ordered(right, left)
    print('symmetric polynomial pairs:', len(weights)**2)
    print('sum-energy threshold:', triangle_ratio)
    print('ordered rectangles:', oriented_box((3, 4), (1, 2)), oriented_box((1, 2), (3, 4)))


if __name__ == '__main__':
    check()
