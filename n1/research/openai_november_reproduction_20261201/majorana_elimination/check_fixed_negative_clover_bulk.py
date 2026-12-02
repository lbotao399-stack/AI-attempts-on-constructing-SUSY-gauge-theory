"""Exact checks of the high residual, retained clovers, and mass secants."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

import sympy as sp


def chebyshev(j, x):
    previous, current = Q(1), x
    for _ in range(j):
        previous, current = current, 2*x*current-previous
    return previous


def check_residuals():
    count = 0
    for threshold in (Q(1, 3), Q(1), Q(4)):
        for order in (1, 2, 5, 11):
            def residual(square):
                transform = (81 + threshold**2 - 2*square)/(81-threshold**2)
                origin = (81 + threshold**2)/(81-threshold**2)
                return chebyshev(order, transform)/chebyshev(order, origin)
            assert residual(0) == 1
            for levels in ((Q(0), Q(1, 2), Q(7)), (Q(0), Q(0), Q(9)),
                           (Q(1, 6), Q(2), Q(5)), (threshold, Q(6), Q(9))):
                vacuum = prod(levels)
                for i, value in enumerate(levels):
                    others = prod(levels[:i]+levels[i+1:])
                    if value <= threshold:
                        assert 0 <= residual(value**2) <= 1
                    else:
                        assert others == vacuum/value
                        sharp = 1/chebyshev(order, (81+threshold**2)/(81-threshold**2))
                        assert abs(others*residual(value**2)) <= vacuum*sharp/threshold
                    count += 1
    return count


def check_staples():
    # The Fourier coefficient propagator for A+2-2cos k has root h=exp(-ω).
    for h in (Q(1, 4), Q(1, 2), Q(2, 3)):
        a = h + 1/h - 2
        parts = [a/6, a/3, a/2]
        def kernel(t):
            return h**abs(t)/(1/h-h)
        def laplace(t):
            return (2+a)*kernel(t) - kernel(t-1) - kernel(t+1)
        for t in range(9):
            assert laplace(t) == (t == 0)
        for t in range(2, 9):
            clover = kernel(t)/2 + (kernel(t-1)+kernel(t+1))/4
            assert clover == (1+(h+1/h)/2)*kernel(t)/2
            for i, qi in enumerate(parts):
                assert sum(sign*(laplace(t+j) - (a-qi)*kernel(t+j))
                           for j, sign in ((-1, Q(1,4)), (0, Q(1,2)), (1, Q(1,4)))) < 0
                for qj in parts[i+1:]:
                    assert (1-qi/4)*(1-qj/4)*(qi+qj)*kernel(t) > 0


def check_clover_adjoint():
    one = sp.eye(2)
    x = sp.Matrix([[0, 1], [1, 0]])
    y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    z = sp.diag(1, -1)
    gamma = [sp.kronecker_product(x, p) for p in (x, y, z)]
    gamma.append(sp.kronecker_product(y, one))
    # In this basis the symmetric gamma matrices anticommute with C.
    charge = gamma[0]*gamma[2]
    assert charge.T == -charge
    for matrix in gamma:
        assert charge.inv()*matrix.T*charge == -matrix
    for i, j in combinations(range(4), 2):
        row = gamma[i]*gamma[j]
        assert charge.inv()*row.T*charge == row.H
        assert row*row.H == sp.eye(4)


def check_rates():
    a, radius = Q(1, 100), Q(1, 32)
    for exponent in (-Q(1, 6)+a, -Q(1, 5)+a):
        assert exponent + 3*radius < 0
    assert a*(12+2) + radius*(3-12) < 0
    assert -Q(1, 12)+Q(1, 16) == -Q(1, 48)
    assert -Q(1, 3)+Q(2, 12)+Q(2, 16) == -Q(1, 24)
    assert -Q(1, 5)+Q(2, 16) < 0
    d = Q(1, 2592)
    # π²<16 makes this a rational lower for the limiting signed response.
    assert 6*(Q(1,16) - (1/d+Q(1,16))*16*d**2/32) > Q(1,4)
    for n in range(36, 400, 3):
        assert 2*((n//3-1)//2) >= Q(n, 4)
    # Check the normalized conditional tail's elementary multi-leaf reduction.
    for values in product((0, 2, 3, 7), repeat=4):
        if sum(values) > 8:
            assert sum(values) <= 4*sum(v for v in values if v > 2)


if __name__ == "__main__":
    count = check_residuals()
    check_staples()
    check_clover_adjoint()
    check_rates()
    print(f"{count} exact Chebyshev pair readings; zero saturation, six native spin "
          "adjoints, electric/magnetic Fourier signs, cutoff exponents and signed scalar floor passed")
