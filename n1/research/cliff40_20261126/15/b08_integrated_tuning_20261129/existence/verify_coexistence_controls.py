#!/usr/bin/env python3
"""Exact algebraic scope controls; no Wilson integral is evaluated."""

import json

import sympy as sp


def equal(actual, expected):
    assert sp.cancel(actual - expected) == 0, (actual, expected)


def generic_monic_gcd(numerator, determinant, mass, parameter):
    domain = sp.QQ.frac_field(parameter)
    return sp.Poly(numerator, mass, domain=domain).gcd(
        sp.Poly(determinant, mass, domain=domain)
    ).monic().as_expr()


def main():
    m, beta = sp.symbols("m beta", real=True)
    N = sp.symbols("N", integer=True, positive=True)
    epsilon = sp.Rational(1, 2592)
    groups = []

    # Persistent common factor; a shared root has an allowed residual limit.
    P = (m**2 + (beta - 6) * epsilon**2) * m * (m + 3 * epsilon)
    delta = (m**2 + (beta - 6) * epsilon**2) * (m + 2 * epsilon)
    divisor = generic_monic_gcd(P, delta, m, beta)
    equal(divisor, m**2 + (beta - 6) * epsilon**2)
    equal(P.subs(m, -epsilon), -2 * (beta - 5) * epsilon**4)
    equal(P.subs(m, epsilon), 4 * (beta - 5) * epsilon**4)
    equal(sp.resultant(sp.cancel(P / divisor), sp.cancel(delta / divisor), m),
          -2 * epsilon**2)
    seed = sp.Poly(delta.subs(beta, 7), m)
    assert seed.count_roots(-epsilon, epsilon) == 0
    assert seed.eval(-epsilon) > 0
    assert all(sp.diff(P.subs(beta, 6), m, j).subs(m, 0) == 0 for j in range(3))
    assert sp.diff(P.subs(beta, 6), m, 3).subs(m, 0) != 0
    assert all(sp.diff(delta.subs(beta, 6), m, j).subs(m, 0) == 0 for j in range(2))
    assert sp.diff(delta.subs(beta, 6), m, 2).subs(m, 0) != 0
    quotient = sp.cancel(P.subs(beta, 6) / delta.subs(beta, 6))
    equal(quotient, m * (m + 3 * epsilon) / (m + 2 * epsilon))
    equal(sp.limit(quotient, m, 0), 0)
    equal(sp.Rational(3, 2) * m - quotient, m**2 / (2 * (m + 2 * epsilon)))
    equal(delta.subs({beta: 6, m: epsilon / N**2}),
          epsilon**3 * (1 + 2 * N**2) / N**6)
    equal(quotient.subs(m, epsilon / N**2),
          epsilon * (1 + 3 * N**2) / (N**2 * (1 + 2 * N**2)))
    assert 0 < sp.Rational(3, 2) * epsilon < 1
    assert sp.degree(P, m) == 4 and sp.degree(delta, m) == 3
    equal(4 + 2 * (6 * N**4 - N / 3 - 2), 12 * N**4 - 2 * N / 3)
    equal(3 + 2 * (6 * N**4 - N / 3 - 2), 12 * N**4 - 2 * N / 3 - 1)
    groups.append("persistent common factor and regular residual witnesses")

    # Isolated resultant zero where all regular cap residuals stay nonzero.
    P = m * (m + 2 * epsilon)
    delta = m + beta - 6
    equal(generic_monic_gcd(P, delta, m, beta), 1)
    equal(P.subs(m, -epsilon), -epsilon**2)
    equal(P.subs(m, epsilon), 3 * epsilon**2)
    equal(sp.resultant(P, delta, m), (6 - beta) * (6 - beta + 2 * epsilon))
    equal(sp.cancel(P / delta.subs(beta, 6)), m + 2 * epsilon)
    assert 1 - epsilon > 0
    assert sp.Poly(delta.subs(beta, 7), m).count_roots(-epsilon, epsilon) == 0
    equal(2 + 2 * (6 * N**4 - N / 3 - 1), 12 * N**4 - 2 * N / 3)
    equal(1 + 2 * (6 * N**4 - N / 3 - 1), 12 * N**4 - 2 * N / 3 - 1)
    groups.append("isolated exceptional coupling with no small regular residual")

    # The seed and target signs hold, but strict signs fail on the connection.
    delta = (m - epsilon * (beta - 5) / 2) * (m + 2 * epsilon) * (m - 3 * epsilon)
    P = delta * (m - epsilon * (9 - beta) / 2)
    equal(generic_monic_gcd(P, delta, m, beta), delta)
    equal(P.subs(m, -epsilon), epsilon**4 * (beta - 3) * (beta - 11))
    equal(P.subs(m, epsilon), sp.Rational(3, 2) * epsilon**4 * (beta - 7)**2)
    for coupling in (5, 9):
        assert P.subs({m: -epsilon, beta: coupling}) < 0
        assert P.subs({m: epsilon, beta: coupling}) > 0
    equal(P.subs({m: epsilon, beta: 7}), 0)
    seed = sp.Poly(delta.subs(beta, 9), m)
    assert seed.count_roots(-epsilon, epsilon) == 0
    assert seed.eval(-epsilon) > 0
    equal(sp.cancel(P.subs(beta, 5) / delta.subs(beta, 5)), m - 2 * epsilon)
    equal(delta.subs(m, -epsilon) * delta.subs(m, epsilon),
          6 * epsilon**6 * (beta - 3) * (beta - 7))
    assert sp.degree(P, m) == 4 and sp.degree(delta, m) == 3
    groups.append("interrupted connected signs despite valid seed and target signs")

    print(json.dumps({
        "passed": True,
        "exact_control_groups": len(groups),
        "groups": groups,
        "epsilon": str(epsilon),
        "sympy": sp.__version__,
        "physical_endpoint_integrals_evaluated": 0,
        "claimed_score_increment": "0",
    }, indent=2))


if __name__ == "__main__":
    main()
