"""Exact Clifford, differentiation and finite-difference checks for the cubic pressure."""
from itertools import product
from math import factorial

import sympy as sp

I = sp.I
eye = sp.eye(4)
pauli = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -I], [I, 0]]), sp.diag(1, -1))
gamma = [sp.kronecker_product(pauli[0], g) for g in pauli]
gamma.append(sp.kronecker_product(pauli[1], sp.eye(2)))


def check_vertex(tangents):
    # Rational tangent of k_mu/4 fixes exact half-angle vertices.
    t = list(map(sp.Rational, tangents))
    ch = [(1-x*x)/(1+x*x) for x in t]
    sh = [2*x/(1+x*x) for x in t]
    co = [a*a-b*b for a, b in zip(ch, sh)]
    si = [2*a*b for a, b in zip(ch, sh)]
    w = sum(1-x for x in co)
    denominator = w*w+sum(x*x for x in si)
    conjugate = sum((g*s for g, s in zip(gamma, si)), sp.zeros(4))
    average = sp.zeros(4)
    for sign in (-1, 1):
        inverse = (w*eye-I*sign*conjugate)/denominator
        for g, cos, sin in zip(gamma, ch, sh):
            vertex = cos*g-I*sign*sin*eye
            average += vertex*inverse*vertex/2
    assert average.applyfunc(sp.expand) == (4*w/denominator-1)*eye
    assert ((4*eye+2*average)/(2*w) - (1/w+4/denominator)*eye).applyfunc(sp.expand) == sp.zeros(4)


def check_leg_multiplicities():
    # Noncommuting propagators yield the two assignments of (3,2) powers.
    x = sp.symbols('x', real=True)
    a = sp.Matrix([[2, 1], [0, -1]])
    b = sp.Matrix([[1, -2], [1, 3]])
    vertex = sp.Matrix([[1, 2], [0, 3]])
    sa = (a+x*sp.eye(2)).inv()
    sb = (b+x*sp.eye(2)).inv()
    bubble = (sa*vertex*sb*vertex).trace()
    for mass in (sp.Rational(-1, 5), sp.Rational(1, 7)):
        left, right = sa.subs(x, mass), sb.subs(x, mass)
        expected = -6*sum((left**(1+j)*vertex*right**(4-j)*vertex).trace() for j in range(4))
        assert sp.diff(bubble, x, 3).subs(x, mass) == expected


def check_shell_and_differences():
    mass, radius = sp.symbols('m r', positive=True)
    # Dirac eigenvalues on a continuum momentum sphere, both spin multiplicities.
    radial = 2*((mass+I*radius)**-4+(mass-I*radius)**-4)
    assert sp.limit(radius**4*radial, radius, sp.oo) == 4
    assert -6*6*4*2*sp.pi**2/(2*sp.pi)**4 == -18/sp.pi**2
    assert sp.Rational(3, 2)*4*(-factorial(3)) == -36
    weights = (-1, 3, -3, 1)
    assert [sum(w*j**k for j, w in enumerate(weights)) for k in range(4)] == [0, 0, 0, 6]
    assert -sp.Rational(1, 4)+sp.Rational(15, 80) == -sp.Rational(1, 16)
    assert 3*sp.Rational(1, 360) == sp.Rational(1, 120)


if __name__ == '__main__':
    for tangents in product((sp.Rational(1, 5), sp.Rational(-1, 3)), repeat=4):
        check_vertex(tangents)
    check_vertex([0, 0, 0, 1])
    check_leg_multiplicities()
    check_shell_and_differences()
    print('Passed 17 exact Wilson momentum pairs, both differentiated bubble fixtures, '
          'the radial spin and Majorana factors, the pressure differences and cutoff exponents.')
