"""Exact scalar checks for the finite-range positive gauge action."""
from fractions import Fraction as F
from math import ceil, comb

import sympy as sp


def chebyshev(order, value):
    previous, current = F(1), value
    for _ in range(1, order):
        previous, current = current, 2*value*current-previous
    return current if order else previous


def check_cutoff():
    for t in (F(1,2), F(1,4), F(1,8), F(1,16)):
        order = ceil(9/(2*t))
        a = t*t
        def argument(x):
            return (81+4*a-2*x)/(81-4*a)
        norm = chebyshev(order, argument(0))
        assert norm > 2 and (chebyshev(order, argument(a))/norm)**2 > F(9,16)
        assert chebyshev(order, argument(4*a)) == 1
        assert chebyshev(order, argument(81)) == (-1)**order
        # Exterior Chebyshev value and logarithm expansion parameter.
        rho = (9-t)/(9+t)
        for j in (0,1,2,7,13):
            assert chebyshev(j,(81+a)/(81-a)) == (rho**j+rho**(-j))/2
        for x in (0,a,4*a,81):
            u = (81+a-2*x)/(81-a)
            assert ((9+t)/2)**2*(1-2*rho*u+rho**2) == x
    y = sp.symbols('y')
    for k in (1,3,6):
        n = 2*k+1
        majority = sum(comb(n,j)*y**j*(1-y)**(n-j) for j in range(k+1,n+1))
        assert sp.expand(majority.diff(y)-n*comb(2*k,k)*(y*(1-y))**k)==0
        assert majority.subs(y,sp.S.Half)==sp.S.Half
        assert majority.subs(y,sp.Rational(1,4))**2 <= sp.Rational(3,4)**n
        assert (1-majority.subs(y,sp.Rational(9,16)))**2 <= sp.Rational(63,64)**n


def check_local_trace():
    # A cyclic hopping matrix with antiperiodic seam and an oriented link change.
    def wilson(seam):
        d = 2*sp.eye(9)
        for i in range(9):
            d[i,(i+1)%9] = seam if i==8 else 1
        return d
    d, other = wilson(-1), wilson(1)
    x, changed = d.T*d, other.T*other
    assert (x-changed).rank() <= 2*(d-other).rank()
    # A closed path sees the sign of the seam only after it winds once.
    assert all((x**j).diagonal() == (changed**j).diagonal() for j in range(9))
    assert (x**9).trace() != (changed**9).trace()
    for matrix in (x,changed):
        assert (matrix**3+2*matrix-sp.eye(9)).trace() == sum((matrix**3)[i,i]+2*matrix[i,i]-1 for i in range(9))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check_cutoff()
    check_local_trace()
    print('Four cutoff scales, three majority derivatives, cyclic traces and rank checks passed.')
