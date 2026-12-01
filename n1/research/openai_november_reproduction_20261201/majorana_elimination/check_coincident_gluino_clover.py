"""Exact ordered heat, CAR, spin and free-Wilson checks for the local contact."""

from fractions import Fraction as Q
from itertools import combinations, product

import sympy as sp


def check_coherent_order():
    eye = sp.eye(2)
    ann = sp.Matrix([[0, 1], [0, 0]])
    pauli_x = ann + ann.T
    c = sp.kronecker_product(eye, ann)
    d = c.T
    # Two gauge sectors with different coherent weights. The kernel is diagonal
    # in electric spin; the spatial density need not commute with either pin.
    half = sp.kronecker_product(sp.diag(2, 5), eye)
    a = sp.Matrix([[6, 1, 1, 0], [1, 7, 0, 1],
                   [1, 0, 8, 2], [0, 1, 2, 9]])
    transfer = half*a*half
    generator = sp.kronecker_product(sp.diag(1, -1), eye)
    y = generator
    for left, right in ((c, d), (c, sp.eye(4)), (sp.eye(4), d)):
        marked = left*transfer*right
        b_right = a.inv()*left*a*right
        b_left = left*a*right*a.inv()
        assert marked*y == transfer*half.inv()*b_right*half*y
        assert y*marked == y*half*b_left*half.inv()*transfer
    assert c*a*d != a*c*d
    assert c*transfer*d != (c*transfer)*transfer.inv()*(d*transfer)
    # The double commutator is the second Haar derivative on multiplication.
    j = generator

    def comm(x, y):
        return x*y-y*x

    d2a = -comm(j, comm(j, a))
    assert j*transfer*j == (j*j*transfer + transfer*j*j + half*d2a*half)/2
    # A second commuting generator can be transferred past the marked density
    # with one derivative. The remainder may mix color and gauge sectors.
    other = sp.kronecker_product(eye, pauli_x)
    rem = a*c*d
    step = half*rem*half
    assert step*j*other == j*step*other - half*comm(j, rem)*half*other


def check_clifford():
    i = sp.I
    s = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -i], [i, 0]]),
         sp.diag(1, -1))
    gamma = [sp.kronecker_product(s[0], sp.eye(2))]
    gamma += [sp.kronecker_product(s[1], x) for x in s]
    charge = gamma[0]*gamma[2]
    assert charge.T == -charge
    assert all(charge.inv()*g.T*charge == -g for g in gamma)
    planes = list(combinations(range(4), 2))
    for electric in (True, False):
        result = sp.zeros(4)
        for mu, nu in planes:
            if (mu == 0) != electric:
                continue
            g = gamma[mu]*gamma[nu]
            assert charge.inv()*g.T*charge == -g
            result += g*charge.inv()*g.T*charge
        assert result == 3*sp.eye(4)


def check_free_symbol():
    angles = (Q(0), Q(1, 5), Q(1), Q(9, 5), Q(2))
    count = 0
    for y in product(angles, repeat=4):
        w = sum(y)
        sine_square = sum(2*z-z*z for z in y)
        assert w*w+sine_square <= 2*w+3*w*w/4
        for m in (-Q(1, 2592), Q(0), Q(1, 2592)):
            total = (m+w)**2+sine_square
            assert total >= m*m+2*(1+m)*w
            assert abs(sine_square-(m+w)**2) <= total
            count += 1
    lower = 3*Q(4107931, 4*10**6)*(Q(1, 5)-Q(1, 2592))
    assert lower > Q(61, 100)
    print(f'{count} Wilson inequalities; local diagonal lower bound {lower} > 61/100')


if __name__ == '__main__':
    check_coherent_order()
    check_clifford()
    check_free_symbol()
    print('Both coherent time orders, Haar generator transfer, and six Clifford planes passed')
