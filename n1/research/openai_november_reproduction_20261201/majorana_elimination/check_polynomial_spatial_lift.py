"""Check the finite Fejer polynomial, noncommuting derivative and border identities."""
from fractions import Fraction
from itertools import product
from math import isqrt

import sympy as sp


def fejer_coefficients(k):
    # Fourier coefficients of |sum_{j=0}^{k-1} exp(i j theta)/k|^4.
    triangle = {j: Fraction(k - abs(j), k*k) for j in range(1-k, k)}
    square = {}
    for i, left in triangle.items():
        for j, right in triangle.items():
            square[i+j] = square.get(i+j, 0) + left*right
    return [square[0]] + [2*square[j] for j in range(1, 2*k-1)]


def check_filter():
    count = 0
    for denominator in (4, 6, 7, 13, 37, 41, 2592):
        a = Fraction(1, denominator)
        k = isqrt(denominator)
        b = fejer_coefficients(k)
        assert len(b) == 2*k-1 and all(x > 0 for x in b) and sum(b) == 1
        for x in (0, a/4, a, a*2, Fraction(1, 2), 1, 3, 6):
            cosine = 1-Fraction(x)/3
            chebyshev = [1, cosine]
            while len(chebyshev) < len(b):
                chebyshev.append(2*cosine*chebyshev[-1]-chebyshev[-2])
            shift = 32*a*sum(y*z for y, z in zip(b, chebyshev))
            assert 0 <= shift <= 32*a and 2*x + shift >= 2*a
            assert not x or shift*x*x <= 32*a*36/k**4
            count += 1
    return count


def check_derivative():
    z = sp.symbols('z')
    matrix = sp.diag(sp.Rational(1, 3), sp.Rational(-2, 5))
    direction = sp.Matrix([[0, 1], [1, 0]])
    # Differentiate in the eigenbasis by exact scalar divided differences.
    classical = sp.eye(2)
    previous, current = sp.zeros(2), classical
    second = [current]
    for _ in range(1, 12):
        previous, current = current, 2*matrix*current - previous
        second.append(current)
    first = [sp.eye(2), matrix]
    while len(first) < 12:
        first.append(2*matrix*first[-1] - first[-2])
    for degree in range(1, 13):
        derived = second[degree-1]*direction
        for r in range(1, degree):
            derived += 2*second[degree-1-r]*direction*first[r]
        f = sp.chebyshevt(degree, z)
        gap = matrix[0,0]-matrix[1,1]
        assert derived == direction*(f.subs(z,matrix[0,0])-f.subs(z,matrix[1,1]))/gap


def check_border():
    # Noncommuting positive shift with a two-dimensional shared channel.
    scalar = sp.Rational
    shift_root = sp.diag(scalar(1, 2), scalar(1, 3))
    target = sp.Matrix([[0, -1], [0, 1]])
    auxiliary = target+shift_root**2
    t = scalar(1, 100)
    for i, j in product(range(2), repeat=2):
        left, right = sp.eye(2)[:,i], sp.eye(2)[:,j]
        source_in = shift_root.row_join(sp.sqrt(t)*left)
        source_out = shift_root.row_join(sp.sqrt(t)*right)
        compression = sp.diag(1,1,0)-source_out.T*auxiliary.inv()*source_in
        border = target.row_join(sp.sqrt(t)*left).col_join(
            (sp.sqrt(t)*right.T).row_join(sp.zeros(1)))
        assert auxiliary.det()*compression.det() == border.det()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    count = check_filter()
    check_derivative()
    check_border()
    print(f'{count} spectral tests, 12 noncommuting derivatives and 4 singular-target borders passed.')
