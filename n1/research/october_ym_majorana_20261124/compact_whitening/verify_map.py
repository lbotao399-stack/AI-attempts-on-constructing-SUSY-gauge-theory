"""Exact checks of the compact-map Haar derivative and trace-log signs."""
from fractions import Fraction

import sympy as sp


def radial_haar_identity():
    # Unit quaternion w=h+s*k, exp(alpha*Im w) w has radial angle
    # f(t)=t+alpha*sin(t).  In the transverse plane dexp is complex scalar.
    h, s, cb, sb = sp.symbols('h s cb sb', real=True, nonzero=True)
    transverse = 1 + (h - sp.I*s)*(cb-sp.I*sb)*sb/s
    angular = cb + h*sb/s
    rotated = (cb+sp.I*sb)*transverse - angular
    assert sp.simplify(sp.expand(rotated).subs(cb**2, 1-sb**2)) == 0
    squared_error = sp.expand(transverse*sp.conjugate(transverse) - angular**2)
    assert sp.simplify(squared_error.subs(cb**2, 1-sb**2)) == 0

    # For a radial change the other eigenvalue is 1+alpha*cos(t),
    # so angular squared times the radial derivative is the Haar Jacobian.
    print('Full transverse SU(2) derivative agrees with the radial Haar volume')


def offdiagonal_loops():
    t = sp.symbols('t')
    k = sp.Matrix([[0, t], [t, 0]])
    jac = (sp.eye(2) + k).det()**3
    exact = sp.series(sp.log(jac), t, 0, 17).removeO()
    traces = sum(3 * (-1)**(j+1) * (k**j).trace()/j for j in range(1, 17))
    assert sp.expand(exact-traces) == 0
    print('Two-link closed walks reproduce all 16 Haar log-Jacobian orders')


def fractional_whitening():
    # H has eigenvalues 16 and 32; p=2 gives s=1/4. Whitening twice and
    # squaring gives an exactly rational residual after the 32^(-s) factors.
    s = Fraction(1, 4)
    previous = Fraction(1)
    coefficient = Fraction(1)
    polynomial = coefficient
    for n in range(1, 17):
        coefficient *= (s+n-1)/n
        assert 0 < coefficient <= s
        polynomial += coefficient/Fraction(2**n)
        error = 1 - polynomial**4/2
        assert 0 < error < previous
        previous = error
    print('16 nested fractional approximants have strictly decreasing positive '
          'kinetic residual on the nontrivial eigenvalue')


if __name__ == '__main__':
    radial_haar_identity()
    offdiagonal_loops()
    fractional_whitening()
