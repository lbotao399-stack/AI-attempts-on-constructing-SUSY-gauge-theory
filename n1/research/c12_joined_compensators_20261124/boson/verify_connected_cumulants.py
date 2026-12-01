#!/usr/bin/env python3
"""Exact finite controls for connected_cumulants.md; no continuum claim."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod
import json


# Polynomial monomials are the powers of s_01, s_02, s_12.
EDGES = ((0, 1), (0, 2), (1, 2))
ZERO_POWER = (0, 0, 0)
ONE = {ZERO_POWER: Q(1)}
COVARIANCE = ((Q(1), Q(1, 4096), Q(1, 8192)),
              (Q(1, 4096), Q(1), Q(1, 16384)),
              (Q(1, 8192), Q(1, 16384), Q(1)))


def p_add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for powers, coefficient in polynomial.items():
            result[powers] = result.get(powers, Q(0)) + coefficient
    return {powers: coefficient for powers, coefficient in result.items()
            if coefficient}


def p_scale(polynomial, value):
    return {powers: coefficient * value
            for powers, coefficient in polynomial.items() if coefficient * value}


def p_mul(first, second):
    result = {}
    for pa, ca in first.items():
        for pb, cb in second.items():
            powers = tuple(a + b for a, b in zip(pa, pb))
            result[powers] = result.get(powers, Q(0)) + ca * cb
    return {powers: coefficient for powers, coefficient in result.items()
            if coefficient}


def p_derivative(polynomial, edge):
    result = {}
    for powers, coefficient in polynomial.items():
        if powers[edge]:
            new_powers = list(powers)
            new_powers[edge] -= 1
            result[tuple(new_powers)] = coefficient * powers[edge]
    return result


def at_one(polynomial):
    return sum(polynomial.values(), Q(0))


@lru_cache(None)
def wick(variables):
    """Independent Wick pairing recursion, retaining every weakening power."""
    if not variables:
        return ONE
    result = {}
    (first_collar, first_coordinate) = variables[0]
    for position in range(1, len(variables)):
        collar, coordinate = variables[position]
        if first_coordinate != coordinate:
            continue
        covariance = COVARIANCE[first_collar][collar]
        powers = [0, 0, 0]
        if first_collar != collar:
            edge = tuple(sorted((first_collar, collar)))
            powers[EDGES.index(edge)] = 1
        remaining = variables[1:position] + variables[position + 1:]
        result = p_add(result, p_mul({tuple(powers): covariance}, wick(remaining)))
    return result


def squares(*variables):
    return tuple(item for variable in variables for item in (variable, variable))


def moment_by_coordinate_categories(count, collars):
    """Exact sum over all count coordinates, using equality-class multiplicities."""
    assert len(collars) <= 3
    result = p_scale(ONE, 1 + len(collars) * count)
    for ia in range(len(collars)):
        for ib in range(ia + 1, len(collars)):
            i, j = collars[ia], collars[ib]
            result = p_add(
                result,
                p_scale(wick(squares((i, 0), (j, 0))), count),
                p_scale(wick(squares((i, 0), (j, 1))), count * (count - 1)),
            )
    if len(collars) == 3:
        i, j, k = collars
        # Exactly one, two, or three distinct coordinate labels.
        result = p_add(
            result,
            p_scale(wick(squares((i, 0), (j, 0), (k, 0))), count),
            p_scale(p_add(wick(squares((i, 0), (j, 0), (k, 1))),
                          wick(squares((i, 0), (j, 1), (k, 0))),
                          wick(squares((i, 1), (j, 0), (k, 0)))),
                    count * (count - 1)),
            p_scale(wick(squares((i, 0), (j, 1), (k, 2))),
                    count * (count - 1) * (count - 2)),
        )
    return result


def moment_by_direct_enumeration(count):
    """Expand all terms of product_i(1 + sum_a x_ia^2), without category counts."""
    result = {}
    for coordinates in product(range(-1, count), repeat=3):
        variables = []
        for collar, coordinate in enumerate(coordinates):
            if coordinate >= 0:
                variables.extend(((collar, coordinate), (collar, coordinate)))
        result = p_add(result, wick(tuple(variables)))
    return result


def tree_integral(polynomial, edges):
    """Differentiate tree edges and integrate the exact two-triangle weakening."""
    assert len(edges) == 2
    differentiated = polynomial
    for edge in edges:
        differentiated = p_derivative(differentiated, edge)
    missing = next(edge for edge in range(3) if edge not in edges)
    result = Q(0)
    for powers, coefficient in differentiated.items():
        a, b, c = powers[edges[0]], powers[edges[1]], powers[missing]
        # Integral t^a u^b min(t,u)^c over t<=u and u<=t.
        first_triangle = Q(1, (a + c + 1) * (a + b + c + 2))
        second_triangle = Q(1, (b + c + 1) * (a + b + c + 2))
        result += coefficient * (first_triangle + second_triangle)
    return result


def det(matrix):
    rows = [list(row) for row in matrix]
    result = Q(1)
    for col in range(len(rows)):
        pivot = next((i for i in range(col, len(rows)) if rows[i][col]), None)
        if pivot is None:
            return Q(0)
        if pivot != col:
            rows[pivot], rows[col] = rows[col], rows[pivot]
            result = -result
        value = rows[col][col]
        result *= value
        for j in range(col, len(rows)):
            rows[col][j] /= value
        for i in range(col + 1, len(rows)):
            value = rows[i][col]
            for j in range(col, len(rows)):
                rows[i][j] -= value * rows[col][j]
    return result


def pruefer_tree(n, sequence):
    degrees = [1] * n
    for vertex in sequence:
        degrees[vertex] += 1
    current = degrees[:]
    edges = []
    for vertex in sequence:
        leaf = next(i for i in range(n) if current[i] == 1)
        edges.append(tuple(sorted((leaf, vertex))))
        current[leaf] -= 1
        current[vertex] -= 1
    remaining = [i for i in range(n) if current[i] == 1]
    edges.append(tuple(remaining))
    return tuple(sorted(edges)), degrees


def verify_incidence_factorizations(n, edges, degrees):
    oriented = [[0] * len(edges) for _ in range(n)]
    signless = [[0] * len(edges) for _ in range(n)]
    adjacency = [[0] * n for _ in range(n)]
    for edge_index, (i, j) in enumerate(edges):
        oriented[i][edge_index] = 1
        oriented[j][edge_index] = -1
        signless[i][edge_index] = signless[j][edge_index] = 1
        adjacency[i][j] = adjacency[j][i] = 1
    for i in range(n):
        for j in range(n):
            diagonal = degrees[i] if i == j else 0
            assert sum(a * b for a, b in zip(oriented[i], oriented[j])) == (
                diagonal - adjacency[i][j])
            assert sum(a * b for a, b in zip(signless[i], signless[j])) == (
                diagonal + adjacency[i][j])


def frac(value):
    return f"{value.numerator}/{value.denominator}"


def main():
    # This rational matrix is an algebraic control, not a physical H_0.
    # Its tensor product with I_732 has all 2196 real collar coordinates.
    alpha = Q(1, 2)
    q = Q(1, 1024)
    assert max(sum(abs(COVARIANCE[i][j]) for j in range(3) if j != i)
               for i in range(3)) <= q <= alpha / 256
    for size in range(1, 4):
        assert det([row[:size] for row in COVARIANCE[:size]]) > 0
    perturbation_bound = alpha / 256
    full_bound = q + perturbation_bound
    remaining_damping = alpha - 32 * full_bound / (1 - full_bound)
    assert full_bound <= alpha / 128 < 1
    assert remaining_damping >= 95 * alpha / 127 >= 2 * alpha / 3

    independently_enumerated = []
    for count in (1, 2, 3, 4):
        assert moment_by_direct_enumeration(count) == (
            moment_by_coordinate_categories(count, (0, 1, 2)))
        independently_enumerated.append(count)

    count = 732
    full_moment = moment_by_coordinate_categories(count, (0, 1, 2))
    singleton_moment = p_scale(ONE, count + 1)
    cumulant = full_moment
    for pair in EDGES:
        cumulant = p_add(cumulant, p_scale(
            p_mul(moment_by_coordinate_categories(count, pair), singleton_moment), -1))
    cumulant = p_add(cumulant, p_scale(ONE, 2 * (count + 1) ** 3))
    triangle_coefficient = 8 * count * prod(COVARIANCE[i][j] for i, j in EDGES)
    assert cumulant == {(1, 1, 1): triangle_coefficient}
    tree_values = [tree_integral(full_moment, edges)
                   for edges in ((0, 1), (0, 2), (1, 2))]
    assert all(value == triangle_coefficient / 3 for value in tree_values)
    assert sum(tree_values, Q(0)) == at_one(cumulant) > 0

    tree_counts = {}
    factorial_sums = {}
    for n in range(2, 7):
        seen = set()
        factorial_sum = 0
        for sequence in product(range(n), repeat=n - 2):
            edges, degrees = pruefer_tree(n, sequence)
            assert edges not in seen
            seen.add(edges)
            verify_incidence_factorizations(n, edges, degrees)
            factorial_product = prod(factorial(degree) for degree in degrees)
            assert prod(degree ** degree for degree in degrees) <= factorial_product ** 2
            factorial_sum += factorial_product
        assert len(seen) == n ** (n - 2)
        assert factorial_sum == factorial(n - 2) * comb(3 * n - 3, n - 2)
        assert factorial_sum <= factorial(n - 2) * 8 ** (n - 1)
        tree_counts[str(n)] = len(seen)
        factorial_sums[str(n)] = factorial_sum

    print(json.dumps({
        "status": "passed",
        "scope": "exact finite Wick, connected tree, and degree-count controls",
        "rational_control_alpha": frac(alpha),
        "off_diagonal_norm_upper_bound": frac(q),
        "complex_perturbation_norm_upper_bound": frac(perturbation_bound),
        "remaining_damping": frac(remaining_damping),
        "one_coordinate_covariance_determinant": frac(det(COVARIANCE)),
        "wick_coordinates_independently_enumerated": independently_enumerated,
        "complete_cell_coordinates": count,
        "three_cell_dimension": 3 * count,
        "complete_cell_third_cumulant": frac(at_one(cumulant)),
        "three_exact_tree_integrals": [frac(value) for value in tree_values],
        "labeled_trees_checked_by_order": tree_counts,
        "degree_factorial_sums": factorial_sums,
        "source_scope": "all-degree source theorem is analytic; no finite-source completeness claim",
    }, indent=2))


if __name__ == "__main__":
    main()
