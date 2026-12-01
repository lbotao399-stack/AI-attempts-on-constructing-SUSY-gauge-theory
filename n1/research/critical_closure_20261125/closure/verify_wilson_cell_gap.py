#!/usr/bin/env python3
"""Exact finite identities used by wilson_cell_gap.md; Python standard library.

This is not a numerical test of uniform gauge or volume estimates. The written
proof supplies those estimates. No physical spinor/color coordinate is removed:
the cell matrices checked here are tensor identities on that full space.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


SITES = tuple(product(range(3), repeat=4))
INDEX = {site: index for index, site in enumerate(SITES)}
VECTORS = ((1, 1, 1), (1, 0, -1), (1, -2, 1))
EIGENVALUES = (Fraction(0), Fraction(1, 2), Fraction(3, 2))


def multiply(values):
    result = 1
    for value in values:
        result *= value
    return result


def add(site, axis, amount=1):
    target = list(site)
    target[axis] += amount
    return tuple(target)


def path_edges(steps):
    site = (0, 0, 0, 0)
    result = []
    for axis in steps:
        result.append((site, axis, 1))
        site = add(site, axis)
    return result


def inverse(word):
    return [(site, axis, -sign) for site, axis, sign in reversed(word)]


def reduce_word(word):
    result = []
    for edge in word:
        if result and result[-1][:2] == edge[:2] and result[-1][2] == -edge[2]:
            result.pop()
        else:
            result.append(edge)
    return result


def root_steps(site):
    return [axis for axis in range(4) for _ in range(site[axis])]


def verify():
    eigenvectors = []
    multiplicities = Counter()
    for mode in SITES:
        vector = [multiply(VECTORS[mode[axis]][site[axis]] for axis in range(4))
                  for site in SITES]
        eigenvalue = sum((EIGENVALUES[k] for k in mode), Fraction(0))
        for site in SITES:
            value = Fraction(0)
            for axis in range(4):
                for sign in (-1, 1):
                    if 0 <= site[axis] + sign <= 2:
                        value += Fraction(vector[INDEX[site]] -
                                          vector[INDEX[add(site, axis, sign)]], 2)
            assert value == eigenvalue * vector[INDEX[site]]
        assert sum(vector) == (81 if mode == (0, 0, 0, 0) else 0)
        assert eigenvalue == 0 or eigenvalue >= Fraction(1, 2)
        eigenvectors.append(vector)
        multiplicities[str(eigenvalue)] += 1
    orthogonality_checks = 0
    for i, first in enumerate(eigenvectors):
        for j, second in enumerate(eigenvectors):
            pairing = sum(a * b for a, b in zip(first, second))
            assert (pairing > 0) if i == j else (pairing == 0)
            orthogonality_checks += 1

    edge_count = swap_count = 0
    for site in SITES:
        for axis in range(4):
            if site[axis] == 2:
                continue
            edge_count += 1
            steps = root_steps(site) + [axis]
            swaps = 0
            pos = len(steps) - 1
            while pos and steps[pos - 1] > axis:
                other = steps[pos - 1]
                before = path_edges(steps)
                corner = before[pos - 1][0]
                steps[pos - 1], steps[pos] = steps[pos], steps[pos - 1]
                after = path_edges(steps)
                plaquette = [(corner, axis, 1),
                             (add(corner, axis), other, 1),
                             (add(corner, other), axis, -1),
                             (corner, other, -1)]
                assert before[:pos - 1] == after[:pos - 1]
                assert before[pos + 1:] == after[pos + 1:]
                relative = before[pos - 1:pos + 1] + inverse(after[pos - 1:pos + 1])
                assert reduce_word(relative) == inverse(plaquette)
                assert all(0 <= coordinate <= 2 for edge in plaquette
                           for coordinate in edge[0])
                swaps += 1
                pos -= 1
            assert steps == root_steps(add(site, axis))
            assert swaps == sum(site[other] for other in range(axis + 1, 4))
            swap_count += swaps
    assert (edge_count, swap_count) == (216, 324)

    budgets = {site: sum((1 + (site[axis] == 1)) *
                        sum(site[other] for other in range(axis + 1, 4))
                        for axis in range(4)) for site in SITES}
    assert max(budgets.values()) == 20
    maximizers = [list(site) for site, value in budgets.items() if value == 20]
    assert maximizers == [[1, 1, 2, 2]]
    table = [[budgets[(1, r1, r2, 2)] for r2 in range(3)] for r1 in range(3)]
    assert table == [[8, 13, 14], [12, 18, 20], [12, 17, 18]]

    first = Fraction(1, 256) + Fraction(3, 2048)
    second = Fraction(8, 256) + Fraction(48, 2048)
    majorant = 8 * first / (1 - first) + second / (1 - second)
    assert majorant == Fraction(24907, 246477) < Fraction(1, 8)
    assert 4 / (1 - 4 * majorant) < 8

    return {
        "schema_version": 1,
        "claim": "Exact finite algebra for the complete first Wilson cell gap",
        "scientific_input": "a573a6a4aab8412655530317e6e4fae2dac7e617",
        "task_issue": 69,
        "arithmetic": "Python integers and fractions.Fraction",
        "tensor_modes": len(eigenvectors),
        "eigenvector_equations": len(eigenvectors) * len(SITES),
        "orthogonality_checks": orthogonality_checks,
        "cell_laplacian_eigenvalue_multiplicities": dict(sorted(multiplicities.items())),
        "internal_edges": edge_count,
        "exact_nonabelian_plaquette_swaps": swap_count,
        "row_budgets_checked": len(budgets),
        "maximum_twice_curvature_coefficient": 20,
        "maximizing_sites": maximizers,
        "reduced_row_budget_table": table,
        "weighted_complex_operator_majorant": str(majorant),
        "inverse_bound_from_neumann_series": str(4 / (1 - 4 * majorant)),
        "uniformity_source": "The written quadratic-form and resolvent proof; not finite sampling",
        "passed": True,
    }


if __name__ == "__main__":
    result = verify()
    destination = Path(__file__).with_name("wilson_cell_gap_certificate.json")
    destination.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, sort_keys=True))
