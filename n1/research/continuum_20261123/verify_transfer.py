#!/usr/bin/env python3
"""Exact algebraic certificates for the continuum-input audit.

All calculations use symbolic or rational arithmetic.  The independent-link
packing and conditional Wilson estimate are proved in admissibility_support.md.
This replay does not claim a continuum limit or numerical evidence for one.
"""

import sympy as sp


def pfaffian(matrix):
    """Laplace recursion with a fixed, explicit Berezin orientation."""
    assert matrix.rows == matrix.cols
    assert matrix.rows % 2 == 0
    assert matrix + matrix.T == sp.zeros(matrix.rows)
    if matrix.rows == 0:
        return sp.Integer(1)
    value = sp.Integer(0)
    for column in range(1, matrix.cols):
        remaining = [i for i in range(matrix.rows) if i not in (0, column)]
        value += (-1) ** (column + 1) * matrix[0, column] * pfaffian(
            matrix.extract(remaining, remaining)
        )
    return sp.factor(value)


def check_admissibility_cost():
    epsilon = sp.symbols("epsilon", real=True)
    cosine_r = 1 - epsilon**2 / 8
    cost = 6 * (1 - sp.chebyshevt(4, cosine_r))
    factored = (
        12 * epsilon**2 * (1 - epsilon**2 / 8) ** 2
        * (1 - epsilon**2 / 16)
    )
    assert sp.expand(cost - factored) == 0
    assert sp.expand(cost) == (
        12 * epsilon**2 - sp.Rational(15, 4) * epsilon**4
        + sp.Rational(3, 8) * epsilon**6
        - sp.Rational(3, 256) * epsilon**8
    )
    endpoint = sp.Rational(1, 30)
    assert factored.subs(epsilon, endpoint) < sp.Rational(1, 75)
    assert 12 * endpoint**2 == sp.Rational(1, 75)
    assert 4 - sp.Rational(1, 75) == sp.Rational(299, 75)
    x = sp.symbols("x", real=True)
    assert sp.simplify(
        sp.diff(sp.log(1 + x) - x / 2, x) - (1 - x) / (2 * (1 + x))
    ) == 0
    print("PASS exact SU(2) admissibility cost:", sp.factor(cost))
    print("PASS logarithmic exponent:", sp.Rational(299, 75))


def check_support_correction():
    # Reference probabilities 1/4, 1/2, 1/4; weights 0, 1, 2.
    probability = [sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(1, 4)]
    weight = [sp.Integer(0), sp.Integer(1), sp.Integer(2)]
    support = sum(q for q, w in zip(probability, weight) if w > 0)
    first = sum(q * w for q, w in zip(probability, weight))
    second = sum(q * w**2 for q, w in zip(probability, weight)) / first**2
    assert support == sp.Rational(3, 4)
    assert first == 1
    assert second == sp.Rational(3, 2)

    t = sp.symbols("t", real=True)
    F = sp.log((2 + 2**t) / 4)
    tilted_nonzero_probability = 2**t / (2 + 2**t)
    mean = tilted_nonzero_probability * sp.log(2)
    variance = tilted_nonzero_probability * sp.log(2)**2 - mean**2
    assert sp.simplify(sp.diff(F, t) - mean) == 0
    assert sp.simplify(sp.diff(F, t, 2) - variance) == 0

    lower_primitive = t * sp.diff(F, t) - F
    upper_primitive = (2 - t) * sp.diff(F, t) + F
    assert sp.simplify(sp.diff(lower_primitive, t) - t * variance) == 0
    assert sp.simplify(sp.diff(upper_primitive, t) - (2 - t) * variance) == 0
    triangle_integral = (
        lower_primitive.subs(t, 1) - lower_primitive.subs(t, 0)
        + upper_primitive.subs(t, 2) - upper_primitive.subs(t, 1)
    )
    assert sp.simplify(sp.exp(triangle_integral)) == sp.Rational(9, 8)
    reconstructed_second = sp.simplify(sp.exp(triangle_integral) / support)
    assert reconstructed_second == second
    assert sp.exp(triangle_integral) != second
    print("PASS support correction: support =", support)
    print("PASS integrated-variance exponential =", sp.Rational(9, 8))
    print("PASS normalized second moment =", reconstructed_second)


def check_zero_mode_minor():
    mass = sp.symbols("mass", positive=True)
    pair = sp.Matrix([[0, 1], [-1, 0]])
    matrix = sp.diag(mass * pair, mass * pair, pair)
    vacuum = pfaffian(matrix)
    four_insertion = pfaffian(matrix.extract([4, 5], [4, 5]))
    assert vacuum == mass**2
    assert four_insertion == 1
    assert sp.det(matrix) == vacuum**2
    zero_mass = matrix.subs(mass, 0)
    assert zero_mass.rank() == 2
    assert len(zero_mass.nullspace()) == 4
    assert pfaffian(zero_mass) == 0
    assert pfaffian(zero_mass.extract([4, 5], [4, 5])) == 1

    # On a one-point reference probability space, the normalized vacuum
    # density is identically one for every positive mass. All its Lp norms
    # are one, but the normalized four-insertion coefficient is mass^-2.
    normalized_density = sp.cancel(vacuum / vacuum)
    normalized_four = sp.cancel(four_insertion / vacuum)
    assert normalized_density == 1
    assert normalized_four == mass**-2
    n = sp.symbols("n", positive=True, integer=True)
    assert normalized_four.subs(mass, 1 / n) == n**2
    print("PASS zero-mode Pfaffian =", vacuum)
    print("PASS four-insertion minor =", four_insertion)
    print("PASS normalized density =", normalized_density)
    print("PASS normalized four-insertion at mass=1/n =", n**2)


if __name__ == "__main__":
    check_admissibility_cost()
    check_support_correction()
    check_zero_mode_minor()
    print("All exact certificates passed.")
