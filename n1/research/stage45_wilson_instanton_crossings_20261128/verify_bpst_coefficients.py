"""Exact Pauli, BPST curvature, Weyl, and Wilson-shift coefficient checks."""

from fractions import Fraction
from math import factorial

import sympy as sp


x = sp.symbols("x1 x2 x3 x4", real=True)
rho = sp.symbols("rho", positive=True)
r2 = sum(z*z for z in x)
denominator = r2 + rho*rho
f = rho*rho / denominator**2
pauli = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -sp.I], [sp.I, 0]]),
    sp.diag(1, -1),
)
identity = sp.eye(2)
X = x[3]*identity + sp.I*sum((x[i]*pauli[i] for i in range(3)), sp.zeros(2))
epsilon = sp.LeviCivita


def eta(a, mu, nu):
    if mu == 3:
        return -int(a == nu)
    if nu == 3:
        return int(a == mu)
    return epsilon(a, mu, nu)


A = [[2*sum(eta(a, mu, nu)*x[nu] for nu in range(4))/denominator
      for a in range(3)] for mu in range(4)]


def assert_zero(expr):
    assert sp.cancel(expr) == 0


def covariant(fields, direction):
    return [field.diff(x[direction]) + sum(
        (epsilon(a, b, c)*A[direction][b]*fields[c]
         for b in range(3) for c in range(3) if epsilon(a, b, c)), sp.zeros(2))
        for a, field in enumerate(fields)]


def check_curvature():
    for mu in range(4):
        for nu in range(mu + 1, 4):
            for a in range(3):
                F = (sp.diff(A[nu][a], x[mu]) - sp.diff(A[mu][a], x[nu])
                     + sum(epsilon(a, b, c)*A[mu][b]*A[nu][c]
                           for b in range(3) for c in range(3)))
                assert_zero(F + 4*f*eta(a, mu, nu))
    assert sum(eta(a, mu, nu)**2 for mu in range(4)
               for nu in range(mu + 1, 4) for a in range(3)) == 6


def check_singular_gauge():
    for mu in range(4):
        regular = -sp.I/2 * sum((A[mu][a]*pauli[a] for a in range(3)), sp.zeros(2))
        right_maurer_cartan = (X.diff(x[mu])*X.H - x[mu]*identity)/r2
        for value in regular + r2/denominator*right_maurer_cartan:
            assert_zero(value)


def check_modes():
    for value in X.H*X-r2*identity:
        assert_zero(value)
    for fields in ([f*sigma for sigma in pauli], [f*sigma*X for sigma in pauli]):
        derivatives = [covariant(fields, mu) for mu in range(4)]
        second = [covariant(derivatives[mu], mu) for mu in range(4)]
        for a, field in enumerate(fields):
            weyl = derivatives[3][a] - sp.I*sum(
                (pauli[mu]*derivatives[mu][a] for mu in range(3)), sp.zeros(2))
            laplacian = sum((second[mu][a] for mu in range(4)), sp.zeros(2))
            for value in weyl:
                assert_zero(value)
            for value in laplacian + 16*f*field:
                assert_zero(value)


def beta(a, b):
    return Fraction(factorial(a-1)*factorial(b-1), factorial(a+b-1))


def check_radial_integrals():
    shifts = [8*beta(2+j, 4-j)/beta(2+j, 2-j) for j in (0, 1)]
    assert shifts == [Fraction(12, 5), Fraction(4, 5)]
    action_over_pi_squared = Fraction(96, 8)*beta(2, 2)
    assert action_over_pi_squared == 2
    print("Exact BPST checks passed: Dλ=0, −D²λ=16fλ, Wilson shifts 12/5 and 4/5 in ρ^-2; action 2π².")


if __name__ == "__main__":
    check_curvature()
    check_singular_gauge()
    check_modes()
    check_radial_integrals()
