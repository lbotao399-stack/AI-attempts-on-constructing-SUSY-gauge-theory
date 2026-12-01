#!/usr/bin/env python3
"""Exact finite controls for nonlinear_variational_reference.md.

One side-three periodic fine block, four outgoing links, every ordered
81-path mean and all 486 Wilson plaquettes. Full SU(2) quaternion jets
through degree four, with a noncommuting field and a site-dependent
noncommuting gauge transformation. This checks only finite algebra,
not the analytic or volume-uniform theorem.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
import hashlib
import json

import sympy as sp

ORDER = 4
ZERO = Fraction(0)
ONE = Fraction(1)
QZERO = (ZERO, ZERO, ZERO, ZERO)
QONE = (ONE, ZERO, ZERO, ZERO)
JZERO = (QZERO,) * (ORDER + 1)
JONE = (QONE,) + (QZERO,) * ORDER
SITES = tuple(product(range(3), repeat=4))
ORIGIN = (0, 0, 0, 0)


def qadd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def qscale(a, factor):
    return tuple(x * factor for x in a)


def qmul(a, b):
    # q_0 I + i q_k sigma_k: the vector cross-product has a minus sign.
    return (
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] - a[2]*b[3] + a[3]*b[2],
        a[0]*b[2] + a[2]*b[0] - a[3]*b[1] + a[1]*b[3],
        a[0]*b[3] + a[3]*b[0] - a[1]*b[2] + a[2]*b[1],
    )


def jmul(a, b):
    result = []
    for n in range(ORDER + 1):
        value = QZERO
        for k in range(n + 1):
            if a[k] != QZERO and b[n-k] != QZERO:
                value = qadd(value, qmul(a[k], b[n-k]))
        result.append(value)
    return tuple(result)


def jdagger(a):
    return tuple((x[0], -x[1], -x[2], -x[3]) for x in a)


def jexp(vector):
    square = sum(x*x for x in vector)
    return (
        QONE,
        (ZERO,) + tuple(x/2 for x in vector),
        (-square/8, ZERO, ZERO, ZERO),
        (ZERO,) + tuple(-square*x/48 for x in vector),
        (square*square/384, ZERO, ZERO, ZERO),
    )


def step(site, direction, count=1):
    out = list(site)
    out[direction] = (out[direction] + count) % 3
    return tuple(out)


def connector(links, offset):
    pos = ORIGIN
    result = JONE
    for direction in range(4):
        for _ in range(offset[direction]):
            result = jmul(result, links[(pos, direction)])
            pos = step(pos, direction)
    assert pos == offset
    return result


def mean(links, direction, connectors):
    total = [QZERO for _ in range(ORDER + 1)]
    for offset in SITES:
        path = connectors[offset]
        pos = offset
        for _ in range(3):
            path = jmul(path, links[(pos, direction)])
            pos = step(pos, direction)
        assert pos == offset
        path = jmul(path, jdagger(connectors[offset]))
        total = [qadd(x, y) for x, y in zip(total, path)]
    return tuple(qscale(x, Fraction(1, 81)) for x in total)


def determinant(a):
    return tuple(
        sum(a[k][component]*a[n-k][component]
            for k in range(n+1) for component in range(4))
        for n in range(ORDER+1)
    )


def positive_square_root(coefficients):
    assert coefficients[0] == 1
    result = [ONE]
    for n in range(1, ORDER+1):
        result.append((coefficients[n] -
                       sum(result[k]*result[n-k] for k in range(1, n)))/2)
    assert all(
        sum(result[k]*result[n-k] for k in range(n+1)) == coefficients[n]
        for n in range(ORDER+1)
    )
    return tuple(result)


def plaquette(links, site, first, second):
    result = jmul(links[(site, first)], links[(step(site, first), second)])
    result = jmul(result, jdagger(links[(step(site, second), first)]))
    return jmul(result, jdagger(links[(site, second)]))


def scalar_add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def quadratic_square(vector):
    return sum(x*x for x in vector)/2


def vector_add(a, b, factor=1):
    return tuple(x+factor*y for x, y in zip(a, b))


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


# Exact Pauli multiplication and the determinant identity, without a
# commuting or single-axis assumption.
a = sp.symbols("a0:4")
b = sp.symbols("b0:4")
def matrix(q):
    return sp.Matrix([[q[0]+sp.I*q[3], q[2]+sp.I*q[1]],
                      [-q[2]+sp.I*q[1], q[0]-sp.I*q[3]]])
assert (matrix(a)*matrix(b)-matrix(qmul(a, b))).applyfunc(sp.expand) == sp.zeros(2)
assert sp.expand(matrix(a).det()-sum(x*x for x in a)) == 0

# The inverse's entire scalar summation is an exact rational identity.
x = sp.symbols("x")
geometric = 1/(1-x)
first_moment = x*sp.diff(geometric, x)
second_moment = x*sp.diff(first_moment, x)
expected = 256*x*(1+x)/(1-x)**3 + 32*x/(1-x)**2 + 1/(1-x)
assert sp.factor(256*second_moment+32*first_moment+geometric-expected) == 0
assert Fraction(57, 199) < Fraction(1, 2)
assert Fraction(120, 49) < 4
bookkeeping = []
for depth in range(1, 9):
    atoms = 6*81**depth + 4*sum(81**s for s in range(depth))
    internal_scalar_coordinates = 12*sum(81**s for s in range(1, depth+1))
    assert atoms < 7*81**depth
    assert internal_scalar_coordinates < 32*81**depth
    dimension = 2048*(depth+1)
    assert 3*649*(depth+1) <= dimension
    assert 1-Fraction(dimension, 8*(dimension+1)) > Fraction(7, 8)
    for degree in range(9):
        assert comb(degree+dimension, dimension) <= (dimension+1)**degree
    bookkeeping.append({
        "depth": depth,
        "action_atoms_per_terminal_cell": atoms,
        "all_oriented_internal_scalar_coordinates_before_forests":
            internal_scalar_coordinates,
        "old_relative_coercivity_denominator_before_9_pi_squared":
            3408*48*depth*2706**(depth-1)+54,
    })

# Infinite-cover stencil counting retains all occurrences before quotienting.
path_counts = []
for direction in range(4):
    edges = set()
    lengths = []
    for offset in SITES:
        occurrences = []
        for base in [ORIGIN, tuple(3 if k == direction else 0 for k in range(4))]:
            pos = list(base)
            for axis in range(4):
                for _ in range(offset[axis]):
                    occurrences.append((tuple(pos), axis))
                    pos[axis] += 1
        pos = list(offset)
        for _ in range(3):
            occurrences.append((tuple(pos), direction))
            pos[direction] += 1
        edges.update(occurrences)
        lengths.append(len(occurrences))
    assert len(edges) <= 648
    assert max(lengths) <= 19
    path_counts.append({
        "direction": direction,
        "ordered_paths": len(SITES),
        "distinct_incoming_oriented_edges_on_cover": len(edges),
        "maximum_incoming_word_length": max(lengths),
    })

vectors = {}
for site in SITES:
    for direction in range(4):
        vectors[(site, direction)] = tuple(Fraction(value, 16) for value in (
            (site[0]+2*site[1]+3*site[2]+direction) % 7 - 3,
            (3*site[0]+site[2]+2*site[3]+2*direction) % 7 - 3,
            (site[1]+2*site[2]+3*site[3]+3*direction) % 7 - 3,
        ))
terminal_vectors = {
    direction: tuple(Fraction(value, 16) for value in
                     (direction+1, 2-direction, 1-2*direction))
    for direction in range(4)
}
links = {key: jexp(value) for key, value in vectors.items()}
terminal = {key: jexp(value) for key, value in terminal_vectors.items()}
gauges = {
    site: jexp(tuple(Fraction(value, 16) for value in (
        site[0]-site[1]+1, site[2]-site[3]+2, site[1]+site[3]-1)))
    for site in SITES
}
for value in list(links.values())+list(terminal.values())+list(gauges.values()):
    assert jmul(value, jdagger(value)) == JONE
transformed_links = {
    (site, direction): jmul(jmul(gauges[site], links[(site, direction)]),
                           jdagger(gauges[step(site, direction)]))
    for site in SITES for direction in range(4)
}
transformed_terminal = {
    direction: jmul(jmul(gauges[ORIGIN], value), jdagger(gauges[ORIGIN]))
    for direction, value in terminal.items()
}
connectors = {site: connector(links, site) for site in SITES}
transformed_connectors = {
    site: connector(transformed_links, site) for site in SITES
}
action = (ZERO,)*(ORDER+1)
transformed_action = (ZERO,)*(ORDER+1)
wilson_quadratic = ZERO
transition_quadratic = ZERO
plaquette_count = 0
noncommuting_pairs = 0
for site in SITES:
    for first, second in combinations(range(4), 2):
        value = plaquette(links, site, first, second)
        transformed_value = plaquette(transformed_links, site, first, second)
        assert transformed_value == jmul(
            jmul(gauges[site], value), jdagger(gauges[site]))
        action = scalar_add(action, tuple(
            4*((ONE if n == 0 else ZERO)-value[n][0])
            for n in range(ORDER+1)))
        transformed_action = scalar_add(transformed_action, tuple(
            4*((ONE if n == 0 else ZERO)-transformed_value[n][0])
            for n in range(ORDER+1)))
        curl = vector_add(vectors[(site, first)],
                          vectors[(step(site, first), second)])
        curl = vector_add(curl, vectors[(step(site, second), first)], -1)
        curl = vector_add(curl, vectors[(site, second)], -1)
        wilson_quadratic += quadratic_square(curl)
        left, right = (ZERO,)+vectors[(site, first)], (ZERO,)+vectors[(site, second)]
        noncommuting_pairs += int(qmul(left, right) != qmul(right, left))
        plaquette_count += 1

transition_coefficients = []
for direction in range(4):
    value = mean(links, direction, connectors)
    transformed_value = mean(transformed_links, direction, transformed_connectors)
    assert transformed_value == jmul(
        jmul(gauges[ORIGIN], value), jdagger(gauges[ORIGIN]))
    length = positive_square_root(determinant(value))
    transformed_length = positive_square_root(determinant(transformed_value))
    assert length == transformed_length
    relative = jmul(jdagger(terminal[direction]), value)
    transformed_relative = jmul(jdagger(transformed_terminal[direction]),
                               transformed_value)
    cost = tuple(4*(length[n]-relative[n][0]) for n in range(ORDER+1))
    transformed_cost = tuple(4*(transformed_length[n]-transformed_relative[n][0])
                             for n in range(ORDER+1))
    assert cost == transformed_cost
    action = scalar_add(action, cost)
    transformed_action = scalar_add(transformed_action, transformed_cost)
    linear_mean = (ZERO, ZERO, ZERO)
    for offset in SITES:
        pos = offset
        for _ in range(3):
            linear_mean = vector_add(linear_mean, vectors[(pos, direction)],
                                     Fraction(1, 81))
            pos = step(pos, direction)
    expected_quadratic = quadratic_square(vector_add(
        linear_mean, terminal_vectors[direction], -1))
    assert cost[2] == expected_quadratic
    transition_quadratic += expected_quadratic
    transition_coefficients.append({
        "direction": direction,
        "coefficients_degrees_zero_through_four": [str(x) for x in cost],
    })
assert noncommuting_pairs > 0
assert action == transformed_action
assert action[0] == action[1] == 0
assert action[2] == wilson_quadratic+transition_quadratic

report = {
    "status": "pass",
    "scope": "Exact finite algebra only; no certification of analytic locality or uniform limits.",
    "arithmetic": "fractions.Fraction and exact SymPy polynomial identities",
    "jet_degree": ORDER,
    "fine_periods": [3, 3, 3, 3],
    "fine_links": len(links),
    "fine_color_coordinates_retained": 3*len(links),
    "terminal_links": len(terminal),
    "terminal_color_coordinates_retained": 3*len(terminal),
    "ordered_paths": 4*len(SITES),
    "wilson_plaquettes": plaquette_count,
    "noncommuting_same_base_direction_pairs": noncommuting_pairs,
    "all_path_means_and_all_plaquette_words_gauge_covariant": True,
    "positive_mean_norm_series_gauge_invariant": True,
    "full_action_coefficients_degrees_zero_through_four": [str(x) for x in action],
    "wilson_quadratic_coefficient": str(wilson_quadratic),
    "transition_quadratic_coefficient": str(transition_quadratic),
    "transition_coefficients": transition_coefficients,
    "symbolic_checks": [
        "full Pauli multiplication",
        "determinant equals quaternion square",
        "entire inverse geometric second-moment identity",
        "57/199 < 1/2",
        "nonlinear derivative ratio 120/49 < 4",
    ],
    "stencil_counts": path_counts,
    "depth_bookkeeping": bookkeeping,
    "script_git_blob": blob(Path(__file__).read_bytes()),
}
output = Path(__file__).with_name("finite_control_certificate.json")
output.write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps({
    "status": report["status"],
    "certificate": str(output),
    "paths": report["ordered_paths"],
    "plaquettes": plaquette_count,
    "noncommuting_pairs": noncommuting_pairs,
    "full_action_coefficients": report[
        "full_action_coefficients_degrees_zero_through_four"],
}, indent=2))

