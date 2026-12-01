#!/usr/bin/env python3
"""Exact finite controls for joint_strong_cumulants.md (standard library).

The two sites each retain twelve Majorana coordinates. Six exact canonical
charge pairs give a tensor certificate covering all 2**24 source subsets.
The source-coefficient classes, not 2**24 expanded polynomials, are checked.
No inverse of an uncompensated physical matrix is used.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, factorial
import json


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


ZERO = ()
ONE = (Q(1),)


def const(x):
    return trim((Q(x),))


def add(a, b):
    out = [Q(0)] * max(len(a), len(b))
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    return trim(out)


def scale(a, x):
    return trim(Q(x) * z for z in a)


def mul(a, b):
    if not a or not b:
        return ZERO
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def derivative(p):
    return trim(i * p[i] for i in range(1, len(p)))


def integrate_01(p):
    return sum((x / (i + 1) for i, x in enumerate(p)), Q(0))


def evaluate(p, x):
    out = Q(0)
    for a in reversed(p):
        out = out * x + a
    return out


def multiply_many(ps):
    out = ONE
    for p in ps:
        out = mul(out, p)
    return out


def wedge_sign(left, right):
    if left & right:
        return 0
    inversions = 0
    for i in range(4):
        if (left >> i) & 1:
            inversions += (right & ((1 << i) - 1)).bit_count()
    return -1 if inversions % 2 else 1


def grassmann_add(a, b):
    out = dict(a)
    for mask, coefficient in b.items():
        value = add(out.get(mask, ZERO), coefficient)
        if value:
            out[mask] = value
        else:
            out.pop(mask, None)
    return out


def grassmann_scale(a, x):
    return {mask: scale(p, x) for mask, p in a.items() if scale(p, x)}


def grassmann_mul(a, b):
    out = {}
    for left, x in a.items():
        for right, y in b.items():
            sign = wedge_sign(left, right)
            if sign:
                mask = left | right
                value = add(out.get(mask, ZERO), scale(mul(x, y), sign))
                if value:
                    out[mask] = value
                else:
                    out.pop(mask, None)
    return out


def left_derivative(a, coordinate):
    out = {}
    for mask, p in a.items():
        if mask & (1 << coordinate):
            count = (mask & ((1 << coordinate) - 1)).bit_count()
            out[mask ^ (1 << coordinate)] = scale(p, (-1) ** count)
    return out


def grassmann_exp_quadratic(a):
    out = {0: ONE}
    power = {0: ONE}
    for degree in (1, 2):
        power = grassmann_mul(power, a)
        out = grassmann_add(out, grassmann_scale(power, Q(1, factorial(degree))))
    assert not grassmann_mul(power, a)
    return out


def pfaffian(matrix, indices):
    if not indices:
        return ONE
    if len(indices) % 2:
        return ZERO
    first = indices[0]
    out = ZERO
    for k in range(1, len(indices)):
        rest = indices[1:k] + indices[k + 1:]
        out = add(out, scale(mul(matrix[first][indices[k]],
                                 pfaffian(matrix, rest)), (-1) ** (k + 1)))
    return out


def moment(polynomial, covariance):
    out = ZERO
    for mask, p in polynomial.items():
        indices = tuple(i for i in range(4) if (mask >> i) & 1)
        out = add(out, mul(p, pfaffian(covariance, indices)))
    return out


def covariance():
    # G(s)=[[3,-s],[-s,3]]/8; C^{-1}=-C in each canonical charge pair.
    out = [[ZERO for _ in range(4)] for _ in range(4)]
    out[0][1] = out[2][3] = const(Q(-3, 8))
    out[0][3] = (Q(0), Q(1, 8))
    out[1][2] = (Q(0), Q(-1, 8))
    for i in range(4):
        for j in range(i + 1, 4):
            out[j][i] = scale(out[i][j], -1)
    return out


def cross_differential(polynomial):
    # Left derivatives: partial_beta partial_alpha, alpha in site 0.
    out = {}
    for alpha, beta, entry in ((0, 3, Q(1, 8)), (1, 2, Q(-1, 8))):
        term = left_derivative(left_derivative(polynomial, alpha), beta)
        out = grassmann_add(out, grassmann_scale(term, entry))
    return out


def source_monomial(mask):
    degree = mask.bit_count()
    # Moving every left-placed eta to the left of its lambda gives this sign.
    return {mask: const((-1) ** (degree * (degree - 1) // 2))}


def direct_source_polynomials(v0, v1):
    comp = grassmann_exp_quadratic({3: const(v0), 12: const(v1)})
    cov = covariance()
    coefficients, exposed_derivatives = [], []
    for mask in range(16):
        polynomial = grassmann_mul(comp, source_monomial(mask))
        coefficients.append(moment(polynomial, cov))
        exposed_derivatives.append(moment(cross_differential(polynomial), cov))
        assert derivative(coefficients[-1]) == exposed_derivatives[-1]
    return coefficients, exposed_derivatives


def action_source_coefficients(v0, v1, s):
    # Invert only the positive reference G(s), never its compensated operator.
    det_g = (Q(9) - s * s) / 64
    inverse_g = [[Q(3, 8) / det_g, (s / 8) / det_g],
                 [(s / 8) / det_g, Q(3, 8) / det_g]]
    charge = [[Q(0), Q(1)], [Q(-1), Q(0)]]
    reference = [[inverse_g[i // 2][j // 2] * charge[i % 2][j % 2]
                  for j in range(4)] for i in range(4)]
    physical = [row[:] for row in reference]
    for site, v in enumerate((v0, v1)):
        physical[2 * site][2 * site + 1] -= v
        physical[2 * site + 1][2 * site] += v
    action = {((1 << i) | (1 << j)): const(-physical[i][j])
              for i in range(4) for j in range(i + 1, 4)
              if physical[i][j]}
    action_exp = grassmann_exp_quadratic(action)
    reference_pf = evaluate(pfaffian([[const(x) for x in row] for row in reference],
                                     tuple(range(4))), Q(0))
    assert reference_pf == Q(1) / det_g
    coefficients = []
    for mask in range(16):
        product_polynomial = grassmann_mul(action_exp, source_monomial(mask))
        coefficients.append(evaluate(product_polynomial.get(15, ZERO), Q(0))
                            / reference_pf)
    return coefficients


def full_tensor_check(coefficients, exposed_derivatives):
    class_count = subset_count = nonzero_connected_count = 0
    degree_counts = [0] * 25
    for masks in combinations_with_replacement(range(16), 6):
        class_count += 1
        multiplicity = factorial(6)
        for count in Counter(masks).values():
            multiplicity //= factorial(count)
        subset_count += multiplicity
        degree_counts[sum(mask.bit_count() for mask in masks)] += multiplicity
        factors = [coefficients[mask] for mask in masks]
        full = multiply_many(factors)
        if any(not factor for factor in factors):
            # Every identically zero coefficient has identically zero derivative.
            assert all(exposed_derivatives[mask] == ZERO
                       for mask in masks if not coefficients[mask])
            actual_cross_derivative = ZERO
        else:
            actual_cross_derivative = ZERO
            for i, mask in enumerate(masks):
                term = multiply_many([exposed_derivatives[mask]]
                                     + factors[:i] + factors[i + 1:])
                actual_cross_derivative = add(actual_cross_derivative, term)
        assert actual_cross_derivative == derivative(full)
        difference = evaluate(full, Q(1)) - evaluate(full, Q(0))
        assert integrate_01(actual_cross_derivative) == difference
        if difference:
            nonzero_connected_count += multiplicity
    assert class_count == comb(21, 6) == 54264
    assert subset_count == 16 ** 6 == 16777216
    assert degree_counts == [comb(24, d) for d in range(25)]
    return {
        "source_subset_identities": subset_count,
        "tensor_permutation_classes_executed": class_count,
        "nonzero_connected_source_coefficients": nonzero_connected_count,
        "all_source_degrees": list(range(25)),
    }


def check_tree_incidence_sum():
    result = {}
    for n in range(2, 8):
        actual = 0
        for prufer in product(range(n), repeat=n - 2):
            degrees = [1] * n
            for vertex in prufer:
                degrees[vertex] += 1
            value = 1
            for degree in degrees:
                value *= factorial(degree)
            actual += value
        expected = factorial(n - 2) * comb(3 * n - 3, n - 2)
        assert actual == expected
        result[str(n)] = actual
    return result


def check_total_cumulance():
    # Conditional covariance is block diagonal between the two sites.
    # The same binary scalar state is shared by their complete compensators.
    b = Q(3, 8)
    a_plus, a_minus = Q(5, 8), Q(1, 4)
    count = 0
    for left_pairs in range(7):
        for right_pairs in range(7):
            left_plus = a_plus ** (6 - left_pairs) * b ** left_pairs
            left_minus = a_minus ** (6 - left_pairs) * b ** left_pairs
            right_plus = a_plus ** (6 - right_pairs) * b ** right_pairs
            right_minus = a_minus ** (6 - right_pairs) * b ** right_pairs
            joint = (left_plus * right_plus + left_minus * right_minus) / 2
            product_of_means = (left_plus + left_minus) * (right_plus + right_minus) / 4
            gauge_covariance = (left_plus - left_minus) * (right_plus - right_minus) / 4
            assert joint - product_of_means == gauge_covariance
            count += 1
    scalar = (a_plus ** 6 - a_minus ** 6) ** 2 / 4
    assert scalar > 0
    p = Q(1, 16)
    for n in range(1, 13):
        assert (p ** n + (p / 2) ** n) / 2 <= p ** n
    mean = (p + p / 2) / 2
    pair = (p * p + (p / 2) ** 2) / 2
    assert pair - mean * mean == p * p / 16 == Q(1, 4096)
    return {
        "complete_site_pair_source_classes": count,
        "conditional_fermion_connected_term": "0",
        "nonzero_joint_scalar_cumulant": str(scalar),
        "rare_label_probability": str(p),
        "distance_independent_rare_label_covariance": str(pair - mean * mean),
    }


def main():
    # Six canonical pair blocks, two coordinates per site in each block.
    site_labels = [site for _ in range(6) for site in (0, 0, 1, 1)]
    assert Counter(site_labels) == {0: 12, 1: 12}
    controls = []
    for v0, v1, name in ((1, 1, "positive_uncompensated"),
                         (2, 2, "singular_uncompensated"),
                         (3, 3, "indefinite_uncompensated"),
                         (0, 0, "zero_compensator")):
        coefficients, exposed_derivatives = direct_source_polynomials(Q(v0), Q(v1))
        for s in (Q(0), Q(1, 2), Q(1)):
            from_action = action_source_coefficients(Q(v0), Q(v1), s)
            assert from_action == [evaluate(p, s) for p in coefficients]
        tensor = full_tensor_check(coefficients, exposed_derivatives)
        scalar_at_one = evaluate(coefficients[0], Q(1)) ** 6
        scalar_at_zero = evaluate(coefficients[0], Q(0)) ** 6
        saturated_at_one = evaluate(coefficients[15], Q(1)) ** 6
        if (v0, v1) == (1, 1):
            assert scalar_at_one == Q(3, 8) ** 6
            assert scalar_at_zero == Q(5, 8) ** 12
            assert scalar_at_one - scalar_at_zero == Q(-53037649, 68719476736)
        if (v0, v1) == (2, 2):
            assert scalar_at_one == 0
            assert saturated_at_one == Q(1, 8) ** 6 > 0
        controls.append({
            "name": name,
            "compensators": [v0, v1],
            "majorana_coordinates_per_site": [12, 12],
            "reference_eigenvalues_per_spin_color": [2, 4],
            "physical_site_eigenvalues_at_s_one": [2 - v0, 4 - v0],
            "source_coefficients_per_exact_pair_block": 16,
            "direct_pfaffian_comparisons": 48,
            "exposed_cross_derivative_comparisons": 16,
            "scalar_at_s_one": str(scalar_at_one),
            "scalar_at_s_zero": str(scalar_at_zero),
            "connected_scalar_difference": str(scalar_at_one - scalar_at_zero),
            "fully_saturated_source_coefficient_at_s_one": str(saturated_at_one),
            **tensor,
        })
    result = {
        "status": "PASS",
        "scope": "Exact finite algebra only; no uniform analytic or physical C12 completion certificate.",
        "arithmetic": "fractions.Fraction; polynomial and Grassmann operations",
        "controls": controls,
        "tree_incidence_sums": check_tree_incidence_sum(),
        "total_cumulance_and_rare_label_control": check_total_cumulance(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
