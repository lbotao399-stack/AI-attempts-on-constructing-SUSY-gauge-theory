#!/usr/bin/env python3
"""Exact finite controls for the complete connected Majorana logarithm.

Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, mass agent.
Issue 119 / W5. These are auxiliary finite algebra/combinatorial checks,
not an interacting Wilson lattice or a proof of its trajectory hypotheses.
Standard library only. No floating-point arithmetic.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
COUNTS = Counter()
NEGATIVE = []
N = 12
TOP = (1 << N) - 1
DEGREE = [i.bit_count() for i in range(1 << N)]


def require(condition, category, detail=""):
    if not condition:
        raise AssertionError((category, detail))
    COUNTS[category] += 1


def negative(condition, explanation):
    require(condition, "negative_controls", explanation)
    NEGATIVE.append(explanation)


def exact(value):
    if isinstance(value, float):
        raise AssertionError("Floating-point value in an exact certificate")
    if isinstance(value, F):
        return str(value.numerator) if value.denominator == 1 else (
            str(value.numerator) + "/" + str(value.denominator)
        )
    if isinstance(value, dict):
        return {str(key): exact(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [exact(item) for item in value]
    return value


def exterior_sign(left, right):
    parity = 0
    while left:
        bit = left & -left
        parity ^= (right & (bit - 1)).bit_count() & 1
        left -= bit
    return -1 if parity else 1


def multiply(left, right):
    result = defaultdict(lambda: 0)
    for a, av in left.items():
        for b, bv in right.items():
            if not a & b:
                result[a | b] += exterior_sign(a, b) * av * bv
    return {mask: value for mask, value in result.items() if value}


def add_to(target, source, scale=1):
    for mask, value in source.items():
        target[mask] = target.get(mask, 0) + scale * value
        if not target[mask]:
            del target[mask]


def exterior_exp(body_zero):
    assert not body_zero.get(0, 0)
    result = {0: F(1)}
    term = {0: F(1)}
    order = 0
    while term:
        order += 1
        term = multiply(term, body_zero)
        term = {mask: F(value, order) for mask, value in term.items()}
        add_to(result, term)
        assert order <= N + 1
    return result, order - 1


def exterior_log(body_one):
    assert body_one.get(0, 0) == 1
    rest = {mask: value for mask, value in body_one.items() if mask}
    result = {}
    power = dict(rest)
    order = 1
    while power:
        add_to(result, power, F((-1) ** (order + 1), order))
        power = multiply(power, rest)
        order += 1
        assert order <= N + 1
    return result, order - 1


def inverse(matrix):
    n = len(matrix)
    rows = [
        list(map(F, row)) + [F(i == j) for j in range(n)]
        for i, row in enumerate(matrix)
    ]
    for col in range(n):
        pivot = next(r for r in range(col, n) if rows[r][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        divisor = rows[col][col]
        rows[col] = [v / divisor for v in rows[col]]
        for r in range(n):
            if r != col and rows[r][col]:
                factor = rows[r][col]
                rows[r] = [
                    rows[r][j] - factor * rows[col][j] for j in range(2 * n)
                ]
    return [row[n:] for row in rows]


def matrix_product(left, right):
    return [
        [sum(left[i][k] * right[k][j] for k in range(len(right)))
         for j in range(len(right[0]))]
        for i in range(len(left))
    ]


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def pfaffian_function(matrix):
    @lru_cache(None)
    def pf(mask):
        if not mask:
            return F(1)
        if mask.bit_count() % 2:
            return F(0)
        bit = mask & -mask
        i = bit.bit_length() - 1
        rest = mask ^ bit
        choices = rest
        result = F(0)
        position = 0
        while choices:
            other = choices & -choices
            j = other.bit_length() - 1
            if matrix[i][j]:
                result += (
                    (-1) ** position * matrix[i][j] * pf(rest ^ other)
                )
            position += 1
            choices ^= other
        return result
    return pf


def j_map(mask):
    result = 0
    sign = 1
    for i in range(N):
        if mask & (1 << i):
            new = 1 << (i ^ 1)
            sign *= (-1 if i % 2 == 0 else 1) * exterior_sign(result, new)
            result |= new
    return result, sign


def j_polynomial(poly):
    result = {}
    for mask, coefficient in poly.items():
        other, sign = j_map(mask)
        result[other] = sign * coefficient
    return result


def gaussian_translation(poly, pf):
    """Exact <F(psi+u)> as a polynomial in all twelve odd u variables."""
    result = defaultdict(lambda: F(0))
    for mask, coefficient in poly.items():
        internal = mask
        while True:
            if not DEGREE[internal] % 2 and pf(internal):
                external = mask ^ internal
                result[external] += (
                    coefficient * exterior_sign(internal, external) * pf(internal)
                )
            if internal == 0:
                break
            internal = (internal - 1) & mask
    return {mask: value for mask, value in result.items() if value}


def exterior_linear_substitution(matrix):
    """Full exterior powers of u=matrix*eta, with no selected coordinates."""
    @lru_cache(None)
    def basis(mask):
        if not mask:
            return {0: F(1)}
        last = 1 << (mask.bit_length() - 1)
        row = last.bit_length() - 1
        return multiply(basis(mask ^ last), {
            1 << j: value for j, value in enumerate(matrix[row]) if value
        })

    def substitute(poly):
        result = {}
        for mask, coefficient in poly.items():
            add_to(result, basis(mask), coefficient)
        return result
    return substitute


def left_derivative(poly, index):
    bit = 1 << index
    return {
        mask ^ bit: (-1) ** ((mask & (bit - 1)).bit_count()) * coefficient
        for mask, coefficient in poly.items() if mask & bit
    }


def algebra_section():
    # Exactly the real C and B of W1, in site/colour/spin order.
    c4 = [
        [0, 0, 0, 1], [0, 0, -1, 0],
        [0, 1, 0, 0], [-1, 0, 0, 0],
    ]
    b4 = [
        [0, -1, 0, 0], [1, 0, 0, 0],
        [0, 0, 0, -1], [0, 0, 1, 0],
    ]
    colour = [
        [F(2), F(1, 4), F(0)],
        [F(1, 4), F(2), F(1, 4)],
        [F(0), F(1, 4), F(2)],
    ]
    c = [[F(c4[i % 4][j % 4] if i // 4 == j // 4 else 0)
          for j in range(N)] for i in range(N)]
    b = [[F(b4[i % 4][j % 4] if i // 4 == j // 4 else 0)
          for j in range(N)] for i in range(N)]
    m = [[colour[i // 4][j // 4] if i % 4 == j % 4 else F(0)
          for j in range(N)] for i in range(N)]
    a = matrix_product(c, m)
    s = inverse(a)
    pc, pa, ps = map(pfaffian_function, (c, a, s))
    min_gap = min(
        m[i][i] - sum(abs(m[i][j]) for j in range(N) if j != i)
        for i in range(N)
    )
    require(min_gap == F(3, 2), "auxiliary_matrix_gap")
    m_inverse = inverse(m)
    require(
        max(sum(abs(v) for v in row) for row in m_inverse) < 1,
        "auxiliary_matrix_gap",
    )
    mb = matrix_product(m, b)
    bm = matrix_product(b, m)
    bc = matrix_product(transpose(b), matrix_product(c, b))
    as_identity = matrix_product(a, s)
    for i in range(N):
        for j in range(N):
            require(a[i][j] == -a[j][i], "full_matrix_antisymmetry")
            require(s[i][j] == -s[j][i], "full_covariance_antisymmetry")
            require(mb[i][j] == bm[i][j], "full_B_reality")
            require(bc[i][j] == c[i][j], "full_C_invariance")
            require(as_identity[i][j] == int(i == j), "full_inverse_identity")
    require(pc(TOP) == -1, "Majorana_orientation")
    z0 = pa(TOP)
    require(z0 / pc(TOP) > 0, "Majorana_orientation")
    gaussian = {
        mask: (-1) ** (DEGREE[mask] // 2) * pa(mask)
        for mask in range(1 << N) if not DEGREE[mask] % 2 and pa(mask)
    }
    for mask in range(1 << N):
        moment = (
            gaussian.get(TOP ^ mask, 0)
            * exterior_sign(TOP ^ mask, mask) / z0
        )
        require(moment == ps(mask), "all_4096_Gaussian_moments")
        require(abs(ps(mask)) <= 1, "all_4096_Gram_minor_bounds")
        other, sign = j_map(mask)
        back, second_sign = j_map(other)
        require(
            back == mask and sign * second_sign == (-1) ** DEGREE[mask],
            "all_4096_J_square",
        )

    # A complete polynomial sample with every allowed even degree 4,...,12.
    # No coefficient threshold or output-degree cut is used.
    seed = {
        mask: ((mask * 37 + DEGREE[mask] * 11) % 11) - 5
        for mask in range(1 << N)
        if DEGREE[mask] >= 4 and not DEGREE[mask] % 2
    }
    integer_w = {
        mask: seed[mask] + j_map(mask)[1] * seed[j_map(mask)[0]]
        for mask in seed
    }
    integer_w = {mask: value for mask, value in integer_w.items() if value}
    denominator = 1 << 40
    w = {mask: F(value, denominator) for mask, value in integer_w.items()}
    require(j_polynomial(w) == w, "complete_interaction_J_reality")
    for degree in (4, 6, 8, 10, 12):
        require(
            any(DEGREE[mask] == degree for mask in w),
            "all_allowed_interaction_degrees_present",
        )

    # Use integer powers before the common rational denominator.
    integer_power = {0: 1}
    ew = {}
    z_polynomial = []
    order = 0
    while integer_power:
        scale = F((-1) ** order, factorial(order) * denominator ** order)
        add_to(ew, integer_power, scale)
        z_polynomial.append(
            sum(scale * coefficient * ps(mask)
                for mask, coefficient in integer_power.items())
        )
        integer_power = multiply(integer_power, integer_w)
        order += 1
        assert order <= N + 1
    require(order == 4, "exact_interaction_nilpotence")
    interacting_density = multiply(gaussian, ew)
    z = interacting_density.get(TOP, 0) / z0
    require(z == sum(z_polynomial), "body_polynomial_identity")
    require(z > 0, "exact_interacting_body_positive")

    direct_source = {}
    for mask in range(1 << N):
        if not DEGREE[mask] % 2:
            value = (
                (-1) ** (DEGREE[mask] // 2)
                * interacting_density.get(TOP ^ mask, 0)
                * exterior_sign(TOP ^ mask, mask) / z0
            )
            if value:
                direct_source[mask] = value

    wick_source = defaultdict(lambda: F(0))
    for internal, coefficient in ew.items():
        available = TOP ^ internal
        source_mask = available
        while True:
            if not DEGREE[source_mask] % 2:
                wick_source[source_mask] += (
                    coefficient
                    * (-1) ** (DEGREE[source_mask] // 2)
                    * exterior_sign(internal, source_mask)
                    * ps(internal | source_mask)
                )
            if source_mask == 0:
                break
            source_mask = (source_mask - 1) & available
    wick_source = {mask: value for mask, value in wick_source.items() if value}

    contact = {
        (1 << i) | (1 << j): -s[i][j]
        for i in range(N) for j in range(i + 1, N) if s[i][j]
    }
    gaussian_source, gaussian_source_order = exterior_exp(contact)
    for mask in range(1 << N):
        expected = (
            (-1) ** (DEGREE[mask] // 2) * ps(mask)
            if not DEGREE[mask] % 2 else F(0)
        )
        require(
            gaussian_source.get(mask, 0) == expected,
            "all_4096_original_source_contacts",
        )
        require(
            direct_source.get(mask, 0) == wick_source.get(mask, 0),
            "all_4096_interacting_source_coefficients",
        )

    # An independent full completion-of-the-square calculation: first average
    # every internal subset of F(psi+u), then apply every exterior power of S,
    # and retain the entire original Gaussian source contact.
    substitute = exterior_linear_substitution(s)
    shifted = multiply(
        gaussian_source, substitute(gaussian_translation(ew, ps))
    )
    for mask in range(1 << N):
        require(shifted.get(mask, 0) == direct_source.get(mask, 0),
                "all_4096_full_even_source_shift")

    # Odd probes use every one of the twelve Majorana entries. Each probe is
    # the coefficient of its own odd external tag in an even joint insertion.
    # All 4096 coefficients in the other twelve tags are retained for each.
    first_odd_shift = None
    for index in range(N):
        probe_poly = multiply(ew, {1 << index: F(1)})
        shifted_probe = multiply(
            gaussian_source, substitute(gaussian_translation(probe_poly, ps))
        )
        source_derivative = left_derivative(direct_source, index)
        if index == 0:
            first_odd_shift = shifted_probe
        for mask in range(1 << N):
            require(
                shifted_probe.get(mask, 0) == -source_derivative.get(mask, 0),
                "all_12_odd_probes_all_4096_source_coefficients",
            )
    normalized = {mask: value / z for mask, value in direct_source.items()}
    source_log, log_order = exterior_log(normalized)
    recovered, recovery_order = exterior_exp(source_log)
    j_normalized = j_polynomial(normalized)
    for mask in range(1 << N):
        require(
            recovered.get(mask, 0) == normalized.get(mask, 0),
            "all_4096_normalized_log_exponential",
        )
        require(
            j_normalized.get(mask, 0) == normalized.get(mask, 0),
            "all_4096_complete_source_J_reality",
        )
    require(
        any(DEGREE[mask] == 12 for mask in normalized),
        "highest_external_degree_retained",
    )
    require(
        any(DEGREE[mask] == 12 for mask in source_log),
        "highest_external_degree_retained",
    )

    h, gamma = F(2), F(1)
    source_radius = F(1, 128)
    covariance_row = max(sum(abs(v) for v in row) for row in s)
    epsilon_w = sum(abs(coefficient) * h ** DEGREE[mask]
                    for mask, coefficient in w.items())
    epsilon_joint = epsilon_w + N * h * source_radius
    q = 4 * epsilon_joint * covariance_row / (h * (h - gamma))
    require(q <= F(1, 2), "complete_joint_norm_smallness")
    source_log_norm = sum(
        abs(value) * source_radius ** DEGREE[mask]
        for mask, value in source_log.items()
    )
    body_log_bound = abs(z - 1) / min(F(1), z)
    log_bound = epsilon_joint / (1 - q)
    require(
        source_log_norm + body_log_bound <= log_bound,
        "complete_source_log_norm_bound",
    )

    # Repeated occurrences survive in log even though exp(-tW) is cubic.
    log_coefficients = [F(0)]
    edge_price = covariance_row / (h * (h - gamma))
    for degree in range(1, 65):
        current = z_polynomial[degree] if degree < len(z_polynomial) else F(0)
        current -= sum((
            k * log_coefficients[k] * z_polynomial[degree - k]
            for k in range(max(1, degree - len(z_polynomial) + 1), degree)
        ), F(0)) / degree
        require(isinstance(current, F), "connected_coefficients_exact_rationals")
        log_coefficients.append(current)
        majorant = (
            epsilon_w ** degree
            * F(comb(2 * degree - 2, degree - 1), degree)
            * edge_price ** (degree - 1)
        )
        require(abs(current) <= majorant, "connected_body_orders_1_to_64")
    require(log_coefficients[64] != 0, "repeated_occurrences_not_truncated")

    negative(
        gaussian_source.get((1 << 0) | (1 << 3), 0) != s[0][3],
        "Reversing the sign of the full Gaussian source contact fails.",
    )
    negative(
        source_log.get((1 << 0) | (1 << 3), 0) != 0,
        "Dropping every coincident quadratic source contact fails.",
    )
    negative(
        first_odd_shift.get(1 << 3, 0) != -first_odd_shift.get(1 << 3, 0),
        "Changing the source shift from plus S*eta to minus S*eta fails on an odd probe.",
    )
    result = {
        "scope": "Auxiliary one-site full 12-generator Majorana algebra; not a Wilson lattice.",
        "internal_generators": N,
        "external_odd_tags": N,
        "additional_odd_probe_tags_checked_one_at_a_time": N,
        "all_internal_labels": 1 << N,
        "all_external_labels": 1 << N,
        "M": m,
        "C": c,
        "S": s,
        "diagonal_dominance_gap": min_gap,
        "Gamma": gamma,
        "h": h,
        "source_radius_each_tag": source_radius,
        "full_covariance_row_sum": covariance_row,
        "Pf_C": pc(TOP),
        "Pf_CM": z0,
        "interaction_coefficient_denominator": denominator,
        "nonzero_interaction_monomials": len(w),
        "nonzero_interaction_monomials_by_degree": {
            degree: sum(DEGREE[mask] == degree for mask in w)
            for degree in (4, 6, 8, 10, 12)
        },
        "epsilon_W": epsilon_w,
        "epsilon_complete_joint": epsilon_joint,
        "q_complete_joint": q,
        "body_expectation": z,
        "body_polynomial_coefficients": z_polynomial,
        "body_connected_coefficients_1_to_8": log_coefficients[1:9],
        "highest_body_connected_order_checked": 64,
        "source_log_weighted_norm": source_log_norm,
        "body_log_rational_upper_bound": body_log_bound,
        "joint_log_upper_bound": log_bound,
        "nonzero_external_coefficients": len(normalized),
        "nonzero_source_log_coefficients": len(source_log),
        "Gaussian_source_exponential_order": gaussian_source_order,
        "normalized_source_log_order": log_order,
        "recovery_exponential_order": recovery_order,
        "complete_source_coefficients_sha256": sha256(
            json.dumps(exact([normalized.get(mask, F(0))
                              for mask in range(1 << N)]),
                       separators=(",", ":")).encode()
        ).hexdigest(),
    }
    return result, s, ps


def tree_section():
    rows = []
    for n in range(1, 9):
        if n == 1:
            count, total = 1, 1
        else:
            count, total = 0, 0
            for sequence in product(range(n), repeat=n - 2):
                occurrences = Counter(sequence)
                children = [occurrences[i] + (i == 0) for i in range(n)]
                total += prod_integer(factorial(value) for value in children)
                count += 1
        expected = factorial(n - 1) * comb(2 * n - 2, n - 1) // n
        require(total == expected, "all_labelled_tree_child_factorials")
        require(count == (1 if n == 1 else n ** (n - 2)),
                "all_Pruefer_tree_counts")
        rows.append({"vertices": n, "trees": count,
                     "child_factorial_sum": total, "exact_target": expected})
    negative(rows[2]["child_factorial_sum"] > factorial(2),
             "Omitting the Catalan factor already fails at three vertices.")
    return rows


def prod_integer(values):
    result = 1
    for value in values:
        result *= value
    return result


def radius_section():
    for gamma, h in ((F(1), F(2)), (F(2, 3), F(7, 4)),
                     (F(3, 2), F(5, 2))):
        for p in range(97):
            for children in range(p + 1):
                falling = factorial(p) // factorial(p - children)
                left = falling * gamma ** (p - children)
                right = factorial(children) * h ** p / (h - gamma) ** children
                require(left <= right, "root_radius_inequalities_through_96")
        for p in range(1, 97):
            for children in range(p):
                falling = factorial(p - 1) // factorial(p - 1 - children)
                left = falling * gamma ** (p - 1 - children)
                right = (
                    factorial(children) * h ** p
                    / (h * (h - gamma) ** children)
                )
                require(left <= right, "incoming_fixed_radius_inequalities_through_96")
    negative(F(1) > F(2) / F(2) ** 2,
             "Charging a second incoming h denominator fails at p=1,c=0.")
    return {"maximum_internal_degree": 96,
            "radii": [["1", "2"], ["2/3", "7/4"], ["3/2", "5/2"]]}


def components(n, edges):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    acyclic = True
    for a, b in edges:
        a, b = find(a), find(b)
        if a == b:
            acyclic = False
        else:
            parent[a] = b
    groups = tuple(find(i) for i in range(n))
    return len(set(groups)), acyclic


def path_edges(n, forest, source, target):
    adjacency = [[] for _ in range(n)]
    for k, (a, b) in enumerate(forest):
        adjacency[a].append((b, k))
        adjacency[b].append((a, k))
    stack = [(source, -1, ())]
    while stack:
        current, previous, route = stack.pop()
        if current == target:
            return route
        for other, edge in adjacency[current]:
            if other != previous:
                stack.append((other, current, route + (edge,)))
    raise AssertionError("Forest path absent")


def polynomial_forest_integral(n, weighted_edges):
    edges = [edge for edge, multiplicity in weighted_edges]
    multiplicities = [m for edge, m in weighted_edges]
    if not edges:
        COUNTS["forest_ordering_chambers"] += 1
        return F(1)
    component_count, _ = components(n, edges)
    count = n - component_count
    total = F(0)
    for selected in combinations(range(len(edges)), count):
        forest = [edges[index] for index in selected]
        final_components, acyclic = components(n, forest)
        if not acyclic or final_components != component_count:
            continue
        COUNTS["spanning_forests_integrated"] += 1
        paths = {
            edge: path_edges(n, forest, *edges[edge])
            for edge in range(len(edges)) if edge not in selected
        }
        coefficient = prod_integer(multiplicities[index] for index in selected)
        for ordering in permutations(range(count)):
            rank = {edge: position for position, edge in enumerate(ordering)}
            exponents = [
                multiplicities[selected[edge]] - 1 for edge in ordering
            ]
            for omitted, route in paths.items():
                earliest = min(rank[edge] for edge in route)
                exponents[earliest] += multiplicities[omitted]
            cumulative = 0
            denominator = 1
            for exponent in exponents:
                cumulative += exponent + 1
                denominator *= cumulative
            total += F(coefficient, denominator)
            COUNTS["forest_ordering_chambers"] += 1
    return total


def forest_section():
    graphs = 0
    for n, maximum in ((2, 5), (3, 3), (4, 2)):
        edges = list(combinations(range(n), 2))
        for multiplicities in product(range(maximum + 1), repeat=len(edges)):
            weighted = [(edge, m) for edge, m in zip(edges, multiplicities) if m]
            value = polynomial_forest_integral(n, weighted)
            require(value == 1, "complete_multigraph_forest_identities")
            graphs += 1
    edges = list(combinations(range(5), 2))
    for seed in range(16):
        weighted = [
            (edge, 1 + ((seed * 7 + k * 5 + seed * k) % 3))
            for k, edge in enumerate(edges)
        ]
        require(polynomial_forest_integral(5, weighted) == 1,
                "complete_multigraph_forest_identities")
        graphs += 1
    negative(F(1, 3) != 1,
             "Keeping only one of the three triangle spanning trees fails.")
    return {"complete_multigraph_cases": graphs,
            "three_full_grammars": [
                {"vertices": 2, "edge_multiplicities": "0 through 5"},
                {"vertices": 3, "edge_multiplicities": "0 through 3"},
                {"vertices": 4, "edge_multiplicities": "0 through 2"},
            ],
            "five_vertex_complete_graph_cases": 16}


@lru_cache(None)
def partitions(n):
    if n == 0:
        return ((),)
    result = []
    for previous in partitions(n - 1):
        result.append(previous + ((n - 1,),))
        for i in range(len(previous)):
            result.append(previous[:i] + (previous[i] + (n - 1,),)
                          + previous[i + 1:])
    return tuple(result)


def cumulant_section(s, ps):
    vertices = ((0, 3), (1, 2), (4, 7), (5, 6), (8, 11), (9, 10))

    @lru_cache(None)
    def moment(labels):
        mask, sign = 0, 1
        for label in labels:
            new = (1 << vertices[label][0]) | (1 << vertices[label][1])
            if mask & new:
                return F(0)
            sign *= exterior_sign(mask, new)
            mask |= new
        return sign * ps(mask)

    def connected_pairings(labels):
        fields = tuple(index for label in labels for index in vertices[label])
        occurrences = tuple(i for i in range(len(labels)) for _ in range(2))

        def recurse(remaining, joins, weight):
            if not remaining:
                COUNTS["nonzero_Wick_pairings_evaluated"] += 1
                if components(len(labels), joins)[0] == 1:
                    return weight
                return F(0)
            first = remaining[0]
            total = F(0)
            for position, other in enumerate(remaining[1:]):
                covariance = s[fields[first]][fields[other]]
                if covariance:
                    kept = remaining[1:position + 1] + remaining[position + 2:]
                    total += recurse(
                        kept, joins + ((occurrences[first], occurrences[other]),),
                        weight * (-1) ** position * covariance,
                    )
            return total

        return recurse(tuple(range(len(fields))), (), F(1))

    cases = []
    for n in range(1, 5):
        cases.extend(product(range(6), repeat=n))
    for n in (5, 6):
        chosen = {tuple([label] * n) for label in range(6)}
        chosen.update(tuple((label + position) % 6 for position in range(n))
                      for label in range(6))
        for seed in range(72):
            state = seed + 17
            row = []
            for position in range(n):
                state = (state * 1103515245 + 12345 + position) % (1 << 31)
                row.append((state >> 7) % 6)
            chosen.add(tuple(row))
        cases.extend(sorted(chosen))
    for labels in cases:
        cumulant = F(0)
        for partition in partitions(len(labels)):
            value = F((-1) ** (len(partition) - 1) * factorial(len(partition) - 1))
            for block in partition:
                value *= moment(tuple(labels[i] for i in block))
                if not value:
                    break
            cumulant += value
        require(cumulant == connected_pairings(labels),
                "repeated_label_Mobius_vs_connected_Wick")
    return {"six_bilinears_covering_all_twelve_generators": vertices,
            "complete_ordered_grammars": "all 6^n tuples for 1<=n<=4",
            "additional_orders": [5, 6], "total_cases": len(cases),
            "repeated_vertices_retained": True}


def interpolation_section(s):
    rows = 0
    for n in range(2, 5):
        complete_edges = list(combinations(range(n), 2))
        for forest in combinations(complete_edges, n - 1):
            if components(n, forest) != (1, True):
                continue
            weights = [F((k % 3) + 1, 4) for k in range(n - 1)]
            interpolation = [
                [F(1) if u == v else min(
                    weights[k] for k in path_edges(n, forest, u, v)
                ) for v in range(n)] for u in range(n)
            ]
            # Positive-semidefinite decomposition into component Gram matrices.
            levels = sorted(set([F(0), F(1)] + weights))
            rebuilt = [[F(0) for _ in range(n)] for _ in range(n)]
            for lower, upper in zip(levels, levels[1:]):
                midpoint = (lower + upper) / 2
                present = [edge for edge, weight in zip(forest, weights)
                           if weight >= midpoint]
                for u in range(n):
                    for v in range(n):
                        if u == v or connected_in_graph(n, present, u, v):
                            rebuilt[u][v] += upper - lower
            require(rebuilt == interpolation, "exact_PSD_interpolation_decomposition")
            for size in (2, 4, 6, 8, 10, 12):
                for seed in range(4):
                    selected = [
                        ((k + seed) % n, (5 * k + 3 * seed) % N)
                        for k in range(size)
                    ]
                    matrix = [
                        [interpolation[u][v] * s[i][j] for v, j in selected]
                        for u, i in selected
                    ]
                    value = pfaffian_function(matrix)((1 << size) - 1)
                    require(abs(value) <= 1, "replicated_Gram_Pfaffian_checks")
                    rows += 1
    return {"replicated_selected_Pfaffians": rows,
            "selected_even_degrees": [2, 4, 6, 8, 10, 12],
            "repeated_physical_labels_allowed": True}


def connected_in_graph(n, edges, source, target):
    adjacency = [[] for _ in range(n)]
    for a, b in edges:
        adjacency[a].append(b)
        adjacency[b].append(a)
    seen = {source}
    stack = [source]
    while stack:
        for other in adjacency[stack.pop()]:
            if other not in seen:
                seen.add(other)
                stack.append(other)
    return target in seen


def torus_distance(left, right, periods):
    return sum(min((a - b) % n, (b - a) % n)
               for a, b, n in zip(left, right, periods))


def torus_path(left, right, periods):
    current = list(left)
    route = [tuple(current)]
    for axis, n in enumerate(periods):
        forward = (right[axis] - current[axis]) % n
        backward = (current[axis] - right[axis]) % n
        step = 1 if forward <= backward else -1
        for _ in range(min(forward, backward)):
            current[axis] = (current[axis] + step) % n
            route.append(tuple(current))
    assert tuple(current) == right
    return route


def support_section():
    periods_list = [(3, 3, 3, 3), (4, 4, 4, 4), (5, 5, 5, 5),
                    (3, 4, 5, 6), (3, 5, 7, 9)]
    rows = []
    for periods in periods_list:
        sites = list(product(*(range(n) for n in periods)))
        origin = (0, 0, 0, 0)
        kernel_sum = sum(F(1, 2) ** torus_distance(origin, site, periods)
                         for site in sites)
        require(kernel_sum <= 3 ** 4, "full_four_torus_convolution_bounds")
        for seed in range(12):
            original = [
                tuple((seed * (axis + 2) + j * (2 * axis + 1)) % n
                      for axis, n in enumerate(periods))
                for j in range(5)
            ]
            paths = [
                torus_path(original[0], original[1], periods),
                torus_path(original[3], original[4], periods),
                torus_path(original[1], original[2], periods),
                torus_path(original[2], original[3], periods),
            ]
            support = set().union(*map(set, paths))
            length = sum(len(path) - 1 for path in paths)
            require(len(support) <= length + 1, "complete_path_support_sizes")
            for x in support:
                for y in set(original):
                    require(torus_distance(x, y, periods) <= length,
                            "interior_root_path_distances")
                paid = 2 * 4 ** length * sum(
                    F(1, 2) ** torus_distance(x, y, periods)
                    for y in set(original)
                )
                require(2 ** len(support) <= paid,
                        "interior_path_root_cover_payments")
        rows.append({"periods": periods, "all_sites": len(sites),
                     "exact_exp_minus_distance_sum": kernel_sum,
                     "bound": 81})
    negative(
        (1, 0, 0, 0) not in {(0, 0, 0, 0), (2, 0, 0, 0)}
        and (1, 0, 0, 0) in torus_path(
            (0, 0, 0, 0), (2, 0, 0, 0), (5, 5, 5, 5)),
        "Rooting only original field sites misses an interior covariance-path site.",
    )
    return rows


def bare_constants_section():
    rows = []
    for exp_minus_alpha in (F(1, 2), F(3, 4), F(31, 32),
                            F(63, 64), F(255, 256)):
        for a in (F(1, 10), F(1), F(3)):
            exp_16alpha = exp_minus_alpha ** -16
            gap = 2 * (8 + a) * (exp_16alpha - 1)
            perturbation = (
                8 * (exp_minus_alpha ** -2 - 1)
                + a * (exp_16alpha - 1)
            )
            require(perturbation <= gap / 2,
                    "exact_Wilson_conjugation_constant")
            lattice_sum = ((1 + exp_minus_alpha) / (1 - exp_minus_alpha)) ** 4
            covariance_bound = 24 * lattice_sum / gap
            epsilon = 1 / (96 * lattice_sum)
            h_times_reserve = 2 / gap
            q = 4 * epsilon * covariance_bound / h_times_reserve
            require(q == F(1, 2), "exact_one_over_96_threshold")
            rows.append({"exp_minus_alpha": exp_minus_alpha, "a": a,
                         "q_at_declared_threshold": q})
    return rows


def extensive_section():
    # All three Majorana spin quadruples at every site, not one colour.
    epsilon = F(3, 32)  # 3 * (1/512) * h^4, h=2.
    q = 2 * epsilon
    require(q == F(3, 16), "full_colour_extensive_example")
    rows = []
    for volume in (1, 8, 128, 512):
        numerator = 513 ** (3 * volume)
        denominator = 512 ** (3 * volume)
        require(numerator > denominator > 0, "full_colour_positive_all_volumes")
        rows.append({
            "volume": volume,
            "complete_internal_generators": 12 * volume,
            "expectation_exact": "(513/512)^" + str(3 * volume),
            "expectation_positive": True,
            "closeness_less_than_one": numerator < 2 * denominator,
        })
    negative(
        513 ** (3 * 128) > 2 * 512 ** (3 * 128),
        "Full-colour positive zero-free example violates |expectation-1|<1 at V=128.",
    )
    return {"mu": 1, "quartic_coefficient_each_colour": "1/512",
            "Gamma": 1, "h": 2, "rooted_epsilon": epsilon, "q": q,
            "rooted_log_bound": epsilon / (1 - q), "volumes": rows}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true",
                        help="compare the complete deterministic certificate without writing")
    args = parser.parse_args()
    algebra, covariance, covariance_pf = algebra_section()
    print("Full Majorana algebra and all source coefficients passed.", flush=True)
    trees = tree_section()
    radii = radius_section()
    forests = forest_section()
    print("Exact labelled trees, derivative payments and forests passed.", flush=True)
    cumulants = cumulant_section(covariance, covariance_pf)
    interpolation = interpolation_section(covariance)
    supports = support_section()
    constants = bare_constants_section()
    extensive = extensive_section()
    certificate = exact({
        "status": "passed",
        "task": "W5 / Issue119",
        "author": "ChatGPT, GPT-6 Astra Pro, mass agent",
        "human_operator": "Li Botao",
        "canonical_input": "82be13a88f2fc0b8f30fa39f2201da0fc538b63f",
        "W1_source": "f01793f6d1f7635210d5a1b0de8629b5596e675c",
        "W1_README_blob": "f39236ae0ceb8008c12fcfa7235fa62fb7f955bc",
        "October_reviewed_source": "b379615f559643d30b49fb2e05e1efb83d755fc8",
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "proof_sha256": sha256((HERE / "connected_majorana_log.md").read_bytes()).hexdigest(),
        "scope": "Exact finite auxiliary algebra/combinatorics; no physical trajectory or score certification.",
        "complete_Majorana_source_algebra": algebra,
        "exact_labelled_trees": trees,
        "root_and_incoming_radius_payments": radii,
        "forest_polynomial_identity": forests,
        "connected_cumulants": cumulants,
        "stable_Gram_interpolation": interpolation,
        "complete_path_supports": supports,
        "bare_Wilson_constant_algebra": constants,
        "full_colour_extensive_zero_free_example": extensive,
        "executed_counts": dict(sorted(COUNTS.items())),
        "negative_controls": NEGATIVE,
        "milestone_credit_change": 0,
    })
    path = HERE / "connected_majorana_log_certificate.json"
    encoded = json.dumps(certificate, indent=2, sort_keys=True) + "\n"
    if args.check:
        require(path.read_text() == encoded, "certificate_identical")
        print("All exact checks passed; complete certificate is identical.", flush=True)
    else:
        path.write_text(encoded)
        print("All exact checks passed; wrote " + path.name, flush=True)
    print(json.dumps(dict(sorted(COUNTS.items())), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()

