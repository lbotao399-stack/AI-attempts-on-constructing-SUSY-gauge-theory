"""Exact one-Majorana signs and full small reflection Gram certificate.

No Dirac determinant or square-root inference is used. The all-volume
gauge-and-Majorana proof is in wilson_majorana_reflection.md.
"""

from itertools import combinations
import json

import sympy as sp
from sympy.physics.matrices import msigma


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for key, value in polynomial.items():
            result[key] = sp.expand(result.get(key, 0) + value)
            if result[key] == 0:
                del result[key]
    return result


def scale(polynomial, scalar):
    return {key: sp.expand(value * scalar) for key, value in polynomial.items()
            if value * scalar != 0}


def multiply(first, second):
    result = {}
    for left, a in first.items():
        for right, b in second.items():
            if set(left).intersection(right):
                continue
            sign = (-1) ** sum(i > j for i in left for j in right)
            key = tuple(sorted(left + right))
            result[key] = sp.expand(result.get(key, 0) + sign * a * b)
            if result[key] == 0:
                del result[key]
    return result


def exponential(quadratic):
    result = term = {(): sp.Integer(1)}
    for order in range(1, 5):
        term = scale(multiply(term, quadratic), sp.Rational(1, order))
        result = add(result, term)
    assert multiply(term, quadratic) == {}
    return result


def run():
    spatial = [sp.kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)]
    temporal = sp.kronecker_product(msigma(1), sp.eye(2))
    charge = spatial[1] * temporal
    reflection = -charge * temporal
    identity = sp.eye(4)
    assert charge.T == -charge
    assert charge.conjugate().T * charge == identity
    assert charge.det() == 1
    for gamma in [temporal] + spatial:
        assert gamma.conjugate().T == gamma
        assert gamma * gamma == identity
        assert charge * gamma == -gamma.T * charge
        reflected = reflection.T * (charge * (identity - gamma)).conjugate().T * reflection
        assert reflected == charge * (identity - temporal * gamma * temporal)
    assert reflection.T == reflection
    assert reflection.conjugate() * reflection == identity
    assert reflection.det() == 1
    assert reflection.T * (identity - temporal) == charge * (identity - temporal)

    def theta(polynomial):
        result = {}
        for key, value in polynomial.items():
            term = {(): sp.conjugate(value)}
            for generator in reversed(key):
                spin = generator % 4
                target_offset = 4 if generator < 4 else 0
                transformed = {(target_offset + j,): reflection[spin, j]
                               for j in range(4) if reflection[spin, j] != 0}
                term = multiply(term, transformed)
            result = add(result, term)
        return result

    plus_top = {(4, 5, 6, 7): sp.Integer(1)}
    full_top = tuple(range(8))
    assert multiply(theta(plus_top), plus_top) == {full_top: sp.Integer(1)}
    for generator in range(8):
        assert theta(theta({(generator,): sp.Integer(1)})) == {(generator,): sp.Integer(1)}

    kappa = sp.Rational(1, 8)
    plus_action_exponent = {(i + 4, j + 4): -charge[i, j]
                            for i in range(4) for j in range(i + 1, 4)
                            if charge[i, j] != 0}
    cross_matrix = kappa * charge * (identity - temporal)
    cross = {(i, j + 4): cross_matrix[i, j]
             for i in range(4) for j in range(4) if cross_matrix[i, j] != 0}
    # sqrt(kappa/2)=1/4 exactly.
    crossing_columns = [
        {(j + 4,): (identity - temporal)[i, j] / 4
         for j in range(4) if (identity - temporal)[i, j] != 0}
        for i in range(4)
    ]
    assert add(*(multiply(theta(f), f) for f in crossing_columns)) == cross

    cross_factorization = {(): sp.Integer(1)}
    for f in crossing_columns:
        square = multiply(theta(f), f)
        assert multiply(square, square) == {}
        cross_factorization = multiply(cross_factorization, add({(): 1}, square))
    assert cross_factorization == exponential(cross)

    half_weight = exponential(plus_action_exponent)
    full_weight = exponential(add(plus_action_exponent,
                                  theta(plus_action_exponent), cross))
    assert full_weight == multiply(multiply(theta(half_weight), half_weight),
                                   cross_factorization)
    assert full_weight[full_top] == 1

    basis = [{tuple(i + 4 for i in subset): sp.Integer(1)}
             for degree in range(5) for subset in combinations(range(4), degree)]
    gram = sp.Matrix(16, 16, lambda i, j:
        multiply(full_weight, multiply(theta(basis[i]), basis[j])).get(full_top, 0))
    assert gram == gram.conjugate().T

    # Every crossing-factor subset gives a rank-one positive Gram term.
    square_rows = []
    for degree in range(5):
        for subset in combinations(range(4), degree):
            polynomial = half_weight
            for i in subset:
                polynomial = multiply(crossing_columns[i], polynomial)
            square_rows.append([
                multiply(monomial, polynomial).get((4, 5, 6, 7), 0)
                for monomial in basis
            ])
    square_matrix = sp.Matrix(square_rows)
    assert gram == square_matrix.conjugate().T * square_matrix

    t = sp.symbols("t", real=True)
    j = sp.symbols("j", integer=True)
    assert sp.trigsimp(sp.sin((j - 1) * t) + sp.sin((j + 1) * t)
                      - 2 * sp.cos(t) * sp.sin(j * t)) == 0

    print(json.dumps({
        "scope": "Exact algebra; all-volume theorem is proved in the note.",
        "reflection_square": 1,
        "reflection_determinant": 1,
        "bare_top_orientation": 1,
        "one_Majorana_crossing_identity": True,
        "kappa_in_Gram_certificate": "1/8",
        "positive_half_monomials": len(basis),
        "reflection_Gram_rank": gram.rank(),
        "Gram_equals_sum_of_positive_rank_one_squares": True,
        "two_site_partition_function": 1,
        "open_chain_eigenvector_identity": True,
    }, indent=2))


if __name__ == "__main__":
    run()
