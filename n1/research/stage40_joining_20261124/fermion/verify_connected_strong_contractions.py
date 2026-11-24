#!/usr/bin/env python3
"""Exact finite checks for the complete connected strong-factor identity.

Human operator: Li Botao.
AI author: ChatGPT, GPT-6 Astra Pro, operator_extraction research agent.
Input: 3a1ef24ce9aa14136449c3935b159c9be1332f9c.

Only Python's standard library is used. All arithmetic is rational.
The 36-coordinate source identity is verified as a tensor identity of
six complete six-coordinate internal blocks, not by enumerating 2**36
source subsets. No spatial/collar factorization is used.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
import json


ZERO_POWER = (0, 0, 0)
EDGES = ((0, 1), (0, 2), (1, 2))
TREES = ((0, 1), (0, 2), (1, 2))


def polynomial_constant(value):
    value = Fraction(value)
    return {ZERO_POWER: value} if value else {}


def polynomial_add(left, right):
    result = dict(left)
    for power, coefficient in right.items():
        result[power] = result.get(power, 0) + coefficient
        if not result[power]:
            del result[power]
    return result


def polynomial_scale(polynomial, scalar):
    scalar = Fraction(scalar)
    return {power: coefficient * scalar for power, coefficient in polynomial.items()
            if coefficient * scalar}


def polynomial_multiply(left, right):
    result = {}
    for power_left, coefficient_left in left.items():
        for power_right, coefficient_right in right.items():
            power = tuple(a + b for a, b in zip(power_left, power_right))
            result[power] = result.get(power, 0) + coefficient_left * coefficient_right
    return {power: coefficient for power, coefficient in result.items() if coefficient}


def polynomial_power(polynomial, exponent):
    result = polynomial_constant(1)
    for _ in range(exponent):
        result = polynomial_multiply(result, polynomial)
    return result


def polynomial_derivative(polynomial, edge):
    result = {}
    for power, coefficient in polynomial.items():
        if power[edge]:
            output = list(power)
            output[edge] -= 1
            result[tuple(output)] = coefficient * power[edge]
    return result


def polynomial_value(polynomial, values):
    return sum(coefficient * prod(Fraction(x) ** exponent
                                 for x, exponent in zip(values, power))
               for power, coefficient in polynomial.items())


def exterior_constant(value):
    polynomial = polynomial_constant(value)
    return {0: polynomial} if polynomial else {}


def exterior_generator(index):
    return {1 << index: polynomial_constant(1)}


def exterior_add(left, right):
    result = dict(left)
    for mask, coefficient in right.items():
        result[mask] = polynomial_add(result.get(mask, {}), coefficient)
        if not result[mask]:
            del result[mask]
    return result


def exterior_scale(polynomial, scalar):
    return {mask: output for mask, coefficient in polynomial.items()
            if (output := polynomial_scale(coefficient, scalar))}


def exterior_multiply(left, right):
    result = {}
    for mask_left, coefficient_left in left.items():
        for mask_right, coefficient_right in right.items():
            if mask_left & mask_right:
                continue
            inversions = sum((mask_right & ((1 << index) - 1)).bit_count()
                             for index in range(mask_left.bit_length())
                             if mask_left & (1 << index))
            coefficient = polynomial_scale(
                polynomial_multiply(coefficient_left, coefficient_right),
                -1 if inversions % 2 else 1)
            mask = mask_left | mask_right
            result[mask] = polynomial_add(result.get(mask, {}), coefficient)
            if not result[mask]:
                del result[mask]
    return result


def exterior_left_derivative(polynomial, index):
    result = {}
    for mask, coefficient in polynomial.items():
        if mask & (1 << index):
            sign = -1 if (mask & ((1 << index) - 1)).bit_count() % 2 else 1
            result[mask ^ (1 << index)] = polynomial_scale(coefficient, sign)
    return result


def exterior_exponential(polynomial, maximum_power):
    assert not polynomial.get(0), "This exact routine expects a nilpotent polynomial."
    result = exterior_constant(1)
    term = exterior_constant(1)
    for degree in range(1, maximum_power + 1):
        term = exterior_scale(exterior_multiply(term, polynomial), Fraction(1, degree))
        result = exterior_add(result, term)
    assert not exterior_multiply(term, polynomial), "The full exponential must terminate."
    return result


def determinant(matrix):
    size = len(matrix)
    result = Fraction(0)
    for permutation in permutations(range(size)):
        inversions = sum(permutation[i] > permutation[j]
                         for i in range(size) for j in range(i + 1, size))
        result += (-1 if inversions % 2 else 1) * prod(
            matrix[i][permutation[i]] for i in range(size))
    return result


def inverse(matrix):
    size = len(matrix)
    rows = [[Fraction(matrix[i][j]) for j in range(size)]
            + [Fraction(i == j) for j in range(size)] for i in range(size)]
    for pivot in range(size):
        chosen = next(row for row in range(pivot, size) if rows[row][pivot])
        rows[pivot], rows[chosen] = rows[chosen], rows[pivot]
        scale = rows[pivot][pivot]
        rows[pivot] = [entry / scale for entry in rows[pivot]]
        for row in range(size):
            if row != pivot:
                scale = rows[row][pivot]
                rows[row] = [entry - scale * pivot_entry
                             for entry, pivot_entry in zip(rows[row], rows[pivot])]
    return [row[size:] for row in rows]


REFERENCE = [[4, 1, 1], [1, 3, 1], [1, 1, 2]]
INVERSE = inverse(REFERENCE)
REFERENCE_DETERMINANT = determinant(REFERENCE)
assert REFERENCE_DETERMINANT == 17
assert all(determinant([row[:size] for row in REFERENCE[:size]]) > 0
           for size in range(1, 4))


def charge_entry(left, right):
    return 1 if (left, right) == (0, 1) else -1 if (left, right) == (1, 0) else 0


def covariance_entry(left, right, interpolated=True):
    site_left, internal_left = divmod(left, 2)
    site_right, internal_right = divmod(right, 2)
    coefficient = -INVERSE[site_left][site_right] * charge_entry(internal_left, internal_right)
    if not coefficient:
        return {}
    power = [0, 0, 0]
    if interpolated and site_left != site_right:
        power[EDGES.index(tuple(sorted((site_left, site_right))))] = 1
    return {tuple(power): coefficient}


@lru_cache(None)
def wick(mask):
    indices = [index for index in range(6) if mask & (1 << index)]
    if not indices:
        return polynomial_constant(1)
    if len(indices) % 2:
        return {}
    first = indices[0]
    result = {}
    for position, second in enumerate(indices[1:], start=1):
        residual = mask ^ (1 << first) ^ (1 << second)
        coefficient = polynomial_multiply(covariance_entry(first, second), wick(residual))
        result = polynomial_add(result, polynomial_scale(coefficient, 1 if position % 2 else -1))
    return result


def gaussian_expectation(polynomial):
    result = {}
    for mask, coefficient in polynomial.items():
        fine_mask = mask & 63
        source_mask = mask >> 6
        output = polynomial_multiply(coefficient, wick(fine_mask))
        result[source_mask] = polynomial_add(result.get(source_mask, {}), output)
        if not result[source_mask]:
            del result[source_mask]
    return result


def complete_shifted_factors(compensators):
    result = exterior_constant(1)
    for site, strength in enumerate(compensators):
        shifted_first = exterior_add(exterior_generator(2 * site), exterior_generator(6 + 2 * site))
        shifted_second = exterior_add(exterior_generator(2 * site + 1), exterior_generator(7 + 2 * site))
        factor = exterior_add(exterior_constant(1), exterior_scale(
            exterior_multiply(shifted_first, shifted_second), strength))
        result = exterior_multiply(result, factor)
    return result


def edge_derivative(polynomial, edge):
    site_left, site_right = EDGES[edge]
    result = {}
    for left in range(2 * site_left, 2 * site_left + 2):
        for right in range(2 * site_right, 2 * site_right + 2):
            coefficient = covariance_entry(left, right, interpolated=False).get(ZERO_POWER, 0)
            differentiated = exterior_left_derivative(
                exterior_left_derivative(polynomial, right), left)
            result = exterior_add(result, exterior_scale(differentiated, -coefficient))
    return result


def substitute_sources(polynomial, substitutions):
    result = {}
    for mask, coefficient in polynomial.items():
        term = {0: coefficient}
        for index, substitution in enumerate(substitutions):
            if mask & (1 << index):
                term = exterior_multiply(term, substitution)
        result = exterior_add(result, term)
    return result


def direct_unnormalized_source_integral(compensators):
    physical = [[Fraction(REFERENCE[i][j] - (compensators[i] if i == j else 0))
                 for j in range(3)] for i in range(3)]
    exponent = {}
    for left, right in combinations(range(6), 2):
        i, alpha = divmod(left, 2)
        j, beta = divmod(right, 2)
        coefficient = -physical[i][j] * charge_entry(alpha, beta)
        exponent = exterior_add(exponent, exterior_scale(exterior_multiply(
            exterior_generator(left), exterior_generator(right)), coefficient))
    for index in range(6):
        # The original odd source is on the left: eta_i lambda_i.
        exponent = exterior_add(exponent, exterior_multiply(
            exterior_generator(6 + index), exterior_generator(index)))
    complete = exterior_exponential(exponent, 6)
    result = {mask >> 6: polynomial_scale(coefficient, -1)
              for mask, coefficient in complete.items() if mask & 63 == 63}
    return result, determinant(physical)


def reconstructed_unnormalized_source_integral(moment):
    # zeta = -G C^{-1} eta = G C eta in this canonical real charge form.
    substitutions = []
    source_exponent = {}
    for left in range(6):
        i, alpha = divmod(left, 2)
        substitution = {}
        for right in range(6):
            j, beta = divmod(right, 2)
            coefficient = INVERSE[i][j] * charge_entry(alpha, beta)
            substitution = exterior_add(substitution, exterior_scale(
                exterior_generator(right), coefficient))
            if left < right:
                source_exponent = exterior_add(source_exponent, exterior_scale(
                    exterior_multiply(exterior_generator(left), exterior_generator(right)), coefficient))
        substitutions.append(substitution)
    at_full_covariance = {mask: polynomial_constant(polynomial_value(coefficient, (1, 1, 1)))
                          for mask, coefficient in moment.items()
                          if polynomial_value(coefficient, (1, 1, 1))}
    shifted = substitute_sources(at_full_covariance, substitutions)
    complete_source_prefactor = exterior_exponential(source_exponent, 3)
    return exterior_scale(exterior_multiply(complete_source_prefactor, shifted), REFERENCE_DETERMINANT)


def forest_monomial_integral(power, tree):
    first, second = tree
    missing = next(edge for edge in range(3) if edge not in tree)
    p, q, r = power[first], power[second], power[missing]
    if not p or not q:
        return Fraction(0)
    # Integrate both triangles u<=v and v<=u, exactly.
    return Fraction(p * q, p + q + r) * (Fraction(1, p + r) + Fraction(1, q + r))


def connected_three_value(polynomial):
    return (polynomial_value(polynomial, (1, 1, 1))
            - sum(polynomial_value(polynomial, values)
                  for values in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
            + 2 * polynomial_value(polynomial, (0, 0, 0)))


def rational_string(value):
    value = Fraction(value)
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def run_case(name, compensators):
    complete = complete_shifted_factors(compensators)
    moment = gaussian_expectation(complete)
    checked = 0
    for edges in [(edge,) for edge in range(3)] + list(TREES):
        differentiated_integrand = complete
        differentiated_moment = moment
        for edge in edges:
            differentiated_integrand = edge_derivative(differentiated_integrand, edge)
            differentiated_moment = {mask: output for mask, coefficient in differentiated_moment.items()
                                     if (output := polynomial_derivative(coefficient, edge))}
        expectation = gaussian_expectation(differentiated_integrand)
        for mask in range(64):
            assert expectation.get(mask, {}) == differentiated_moment.get(mask, {}), (name, edges, mask)
            checked += 1
    direct, physical_determinant = direct_unnormalized_source_integral(compensators)
    reconstructed = reconstructed_unnormalized_source_integral(moment)
    for mask in range(64):
        assert direct.get(mask, {}) == reconstructed.get(mask, {}), (name, "source", mask)
    if physical_determinant:
        assert direct[0] == polynomial_constant(physical_determinant)
    else:
        assert 0 not in direct
    assert direct[63] == polynomial_constant(1)
    # Six exact independent internal blocks give all twelve coordinates/site.
    full_scalar_moment = polynomial_power(moment[0], 6)
    forest_values = [sum(coefficient * forest_monomial_integral(power, tree)
                         for power, coefficient in full_scalar_moment.items()) for tree in TREES]
    connected = connected_three_value(full_scalar_moment)
    assert sum(forest_values) == connected
    return {
        "name": name,
        "compensators": list(compensators),
        "one_internal_block_source_subsets_checked": 64,
        "one_internal_block_nonzero_source_coefficients": len(direct),
        "one_internal_block_complete_source_identity": "PASS",
        "one_internal_block_covariance_derivative_coefficients_checked": checked,
        "one_internal_block_covariance_derivative_identity": "PASS",
        "physical_site_determinant": rational_string(physical_determinant),
        "full_36_coordinate_scalar_coefficient": rational_string(physical_determinant ** 6),
        "full_36_coordinate_saturated_source_coefficient": "1",
        "full_36_coordinate_source_identity": "PASS by exact six-factor tensor identity",
        "full_36_coordinate_connected_scalar": rational_string(connected),
        "full_36_coordinate_tree_integrals": [rational_string(value) for value in forest_values],
        "full_36_coordinate_forest_scalar_identity": "PASS",
        "full_36_coordinate_scalar_interpolation_monomials": len(full_scalar_moment),
    }


def main():
    basis_checked = 0
    connected_basis = 0
    for first in range(19):
        for second in range(19 - first):
            for third in range(19 - first - second):
                power = (first, second, third)
                expected = Fraction(sum(bool(exponent) for exponent in power) >= 2)
                obtained = sum(forest_monomial_integral(power, tree) for tree in TREES)
                assert obtained == expected, power
                basis_checked += 1
                connected_basis += bool(expected)
    assert basis_checked == comb(21, 3) == 1330
    cases = [run_case("positive physical operator", (1, 1, 1)),
             run_case("singular physical operator", (1, 2, 1)),
             run_case("indefinite physical operator", (4, 3, 2))]
    degree_counts = []
    for vertices in range(2, 9):
        total = 0
        trees = 0
        for sequence in product(range(vertices), repeat=vertices - 2):
            degrees = [1] * vertices
            for vertex in sequence:
                degrees[vertex] += 1
            total += prod(factorial(degree) for degree in degrees)
            trees += 1
        expected = factorial(vertices - 2) * comb(3 * vertices - 3, vertices - 2)
        assert total == expected
        assert trees == vertices ** (vertices - 2)
        assert total <= factorial(vertices - 2) * 8 ** (vertices - 1)
        degree_counts.append({"vertices": vertices, "trees": trees, "degree_factorial_sum": total})
    result = {
        "status": "PASS",
        "human_operator": "Li Botao",
        "ai_author": "ChatGPT, GPT-6 Astra Pro, operator_extraction research agent",
        "input_commit": "3a1ef24ce9aa14136449c3935b159c9be1332f9c",
        "input_remote_tree": "286c9e9deab9fda28e2d3d507287665524003d3e",
        "arithmetic": "fractions.Fraction; no floating-point comparisons",
        "reference_site_matrix": REFERENCE,
        "reference_site_determinant": rational_string(REFERENCE_DETERMINANT),
        "full_36_coordinate_reference_pfaffian": rational_string(REFERENCE_DETERMINANT ** 6),
        "full_reference_positive": True,
        "sites": 3,
        "complete_majorana_coordinates_per_site": 12,
        "independent_original_source_generators": 36,
        "full_source_tensor_factors": 6,
        "source_subsets_per_internal_block": 64,
        "full_source_subsets_covered_by_tensor_identity": 2 ** 36,
        "full_source_subsets_individually_enumerated": False,
        "spatial_factorization_assumed": False,
        "covariance_parameter_polynomial_basis_maximum_total_degree": 18,
        "complete_covariance_parameter_basis_monomials_checked": basis_checked,
        "connected_basis_monomials": connected_basis,
        "all_source_forest_identity_scope": (
            "The exact six-factor full-source moment has covariance degree at most 18. "
            "The forest identity is checked on every monomial in that polynomial space, "
            "so it holds for all its source coefficients by linearity, including scalar and saturated terms."
        ),
        "cases": cases,
        "complete_prufer_degree_counts": degree_counts,
        "excluded_claims": [
            "No numerical certificate of arbitrary-volume or arbitrary-depth bounds.",
            "No proof of a changing compact law's analytic coefficient bounds.",
            "No complete physical gauge-plus-fermion logarithm or milestone completion.",
            "No enumeration of 2**36 independent source subsets; the complete identity is tensor certified.",
        ],
    }
    target = Path(__file__).with_name("connected_strong_contractions_certificate.json")
    target.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": result["status"], "certificate": str(target),
                      "complete_covariance_parameter_basis_monomials": basis_checked,
                      "source_coefficients_individually_checked": 64 * len(cases),
                      "covariance_derivative_coefficients_checked": sum(
                          case["one_internal_block_covariance_derivative_coefficients_checked"] for case in cases),
                      "full_source_generators": 36,
                      "full_source_identity_method": "exact tensor identity; all 1330 interpolation monomials",
                      "enumerated_labelled_trees": sum(item["trees"] for item in degree_counts)}, indent=2))


if __name__ == "__main__":
    main()
