#!/usr/bin/env python3
"""Exact certificates for the fifth-degree Majorana determinant remainder.

These finite matrices test identities and constants only.  They are not a
replacement of the four-dimensional spinor or a simulated gauge theory.
No floating point arithmetic is used.
"""

from itertools import permutations
import sympy as sp


def pfaffian(matrix):
    if matrix.rows == 0:
        return sp.Integer(1)
    assert (matrix + matrix.T).applyfunc(sp.expand).is_zero_matrix
    return sp.expand(sum(
        (-1) ** (j + 1) * matrix[0, j]
        * pfaffian(matrix.extract(
            [k for k in range(matrix.rows) if k not in (0, j)],
            [k for k in range(matrix.cols) if k not in (0, j)]))
        for j in range(1, matrix.rows)))


def commuting_nilpotent_product(left, right):
    result = {}
    for i, a in left.items():
        for j, b in right.items():
            if not i & j:
                result[i | j] = result.get(i | j, 0) + a * b
    return {i: sp.cancel(a) for i, a in result.items() if a != 0}


def determinant_polynomial(matrix, perturbations):
    size = matrix.rows
    entries = [[{0: matrix[i, j], **{
        1 << k: perturbation[i, j]
        for k, perturbation in enumerate(perturbations)
        if perturbation[i, j] != 0}}
        for j in range(size)] for i in range(size)]
    result = {}
    for order in permutations(range(size)):
        inversions = sum(order[i] > order[j]
                         for i in range(size) for j in range(i + 1, size))
        term = {0: (-1) ** inversions}
        for i, j in enumerate(order):
            term = commuting_nilpotent_product(term, entries[i][j])
        for monomial, coefficient in term.items():
            result[monomial] = result.get(monomial, 0) + coefficient
    return {i: sp.cancel(a) for i, a in result.items() if a != 0}


def log_top_coefficient(polynomial, order):
    constant = polynomial[0]
    variable = {i: sp.cancel(a / constant)
                for i, a in polynomial.items() if i}
    power, coefficient = {0: sp.Integer(1)}, sp.Integer(0)
    for degree in range(1, order + 1):
        power = commuting_nilpotent_product(power, variable)
        coefficient += sp.Rational((-1) ** (degree + 1), degree) * power.get(
            (1 << order) - 1, 0)
    return sp.cancel(coefficient)


def main():
    pi = sp.pi
    heat_constant = sum(
        sp.binomial(4, j) * (4 * pi) ** (-sp.Rational(j, 2))
        * sp.gamma(sp.Rational(5 - j, 2)) / sp.gamma(sp.Rational(5, 2))
        for j in range(5))
    assert sp.simplify(heat_constant - (1 + 11 / (3 * pi) + 3 / (4 * pi**2))) == 0
    print("Exact heat Mellin constant:", sp.simplify(heat_constant))

    conjugation_bound = sp.Rational(1, 40) + sp.Rational(26, 67)
    assert conjugation_bound == sp.Rational(1107, 2680) < sp.Rational(1, 2)
    assert 1 / (1 - sp.Rational(1, 3)) == sp.Rational(3, 2)
    print("Conjugation bound:", conjugation_bound, "< 1/2")
    print("Three-adic scale sum multiplier: 3/2")

    J = sp.Matrix([[0, 1], [-1, 0]])
    base = sp.diag(2 * J, 3 * J)
    perturbations = []
    for i in range(4):
        for j in range(i + 1, 4):
            perturbation = sp.zeros(4)
            perturbation[i, j] = 1
            perturbation[j, i] = -1
            perturbations.append(perturbation)
    # General combinations ensure the fifth- and sixth-order tests are nonzero.
    perturbations = [
        sum(((k + 1) ** (j % 3) * perturbations[j]
             for j in range(6)), sp.zeros(4))
        for k in range(6)]
    inverse = base.inv()
    for order in (5, 6):
        selected = perturbations[:order]
        determinant = determinant_polynomial(base, selected)
        from_polynomial = log_top_coefficient(determinant, order) / 2
        from_cycles = sum(
            sp.trace(sp.prod([inverse * selected[i] for i in (0,) + cycle]))
            for cycle in permutations(range(1, order)))
        from_cycles *= sp.Rational((-1) ** (order - 1), 2)
        assert sp.cancel(from_polynomial - from_cycles) == 0
        assert from_cycles != 0
        print(f"Order {order} cyclic Majorana response:", from_cycles)

    # A varying averaging map contributes to the actual operator difference.
    t = sp.symbols("t")
    B0 = sp.Matrix([[1, 0, 1, 1], [0, 1, 1, -1]])
    B1 = sp.Matrix([[0, 1, -1, 2], [1, 0, 2, 1]])
    B2 = sp.Matrix([[1, -1, 0, 1], [0, 2, 1, 0]]) / 3
    fine = sp.diag(J, 2 * J)
    variation = perturbations[0]
    noise = 2 * J
    B = B0 + t * B1 + t**2 * B2
    H = fine + t * variation + B.T * noise * B
    H0 = H.subs(t, 0)
    T = H0.inv() * (H - H0)
    T_frozen = H0.inv() * (t * variation)

    def truncate(matrix):
        return matrix.applyfunc(lambda value: sp.Poly(sp.expand(value), t).slice(0, 7).as_expr())

    powers, power = {}, sp.eye(4)
    for degree in range(1, 7):
        power = truncate(power * T)
        powers[degree] = power
    pfaffian_ratio = pfaffian(H) / pfaffian(H0)
    log_series = sp.series(sp.log(pfaffian_ratio), t, 0, 7).removeO()
    low_jet = sum(sp.Rational((-1) ** (degree + 1), 2 * degree)
                  * sp.trace(powers[degree]) for degree in range(1, 5))
    remainder = sp.expand(log_series - low_jet)
    high_trace = sp.trace(powers[5]) / 10 - sp.trace(powers[6]) / 12
    for degree in range(7):
        assert sp.expand(remainder - high_trace).coeff(t, degree) == 0
    correct_fifth = sp.expand(remainder).coeff(t, 5)
    frozen_fifth = sp.expand(sp.trace(T_frozen**5) / 10).coeff(t, 5)
    assert correct_fifth != frozen_fifth
    print("Actual varying-average fifth coefficient:", correct_fifth)
    print("Incorrect frozen-average fifth coefficient:", frozen_fifth)
    print("Degree-six source/path identity: exact")
    print("PASS: all exact algebraic certificates")


if __name__ == "__main__":
    main()
