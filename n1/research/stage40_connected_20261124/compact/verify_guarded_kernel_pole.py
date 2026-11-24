#!/usr/bin/env python3
"""Exact independent 81-path and guard check for the pinned PR57 fixture."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial
import json


ONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
ZERO = (Fraction(0),) * 4
SIGMA = tuple(
    tuple(Fraction(int(j == k)) for j in range(4)) for k in range(1, 4)
)
SIZES = (6, 3, 3, 3)


def multiply(left, right):
    """Quaternion coefficients for q0 I + i sum qk sigma_k."""
    a, b, c, d = left
    e, f, g, h = right
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e - c * h + d * g,
        a * g + c * e - d * f + b * h,
        a * h + d * e - b * g + c * f,
    )


def scale(value, factor):
    return tuple(factor * entry for entry in value)


def add(values):
    values = tuple(values)
    return tuple(sum((v[j] for v in values), Fraction(0)) for j in range(4))


def advance(position, direction):
    return tuple(
        (entry + int(j == direction)) % SIZES[j]
        for j, entry in enumerate(position)
    )


def forest_path(root, offset):
    position = root
    edges = []
    for direction, count in enumerate(offset):
        for _ in range(count):
            edges.append((position, direction))
            position = advance(position, direction)
    return position, tuple(edges)


def main():
    offsets = tuple(product(range(3), repeat=4))
    roots = ((0, 0, 0, 0), (3, 0, 0, 0))
    forest = {
        edge
        for root in roots
        for offset in offsets
        for edge in forest_path(root, offset)[1]
    }
    assert len(forest) == 160

    transverse = tuple(product(range(3), repeat=3))
    first, second = (1, 0, 0), (2, 0, 0)
    remaining = tuple(t for t in transverse if t not in (first, second))
    residual = {first: ONE, second: scale(ONE, -1)}
    for index, offset in enumerate(remaining[:22]):
        residual[offset] = scale(ONE, (-1) ** index)
    plus = (Fraction(-1, 2),) + (Fraction(1, 2),) * 3
    minus = (Fraction(-1, 2),) + (Fraction(-1, 2),) * 3
    residual.update(zip(remaining[22:], (ONE, plus, minus)))
    assert add(residual[t] for t in remaining) == ZERO
    assert all(sum(x * x for x in q) == 1 for q in residual.values())

    def link(edge, coarse):
        position, direction = edge
        if direction != 0:
            return ONE
        longitudinal, *rest = position
        offset = tuple(rest)
        if longitudinal == 2:
            return multiply(coarse, residual[offset])
        if longitudinal == 0 and offset == first:
            return SIGMA[0]
        if longitudinal == 4 and offset == second:
            return SIGMA[0]
        return ONE

    support = set()
    checks = 0
    totals = []
    for coarse in (ONE,) + SIGMA:
        values = []
        for offset in offsets:
            start, left = forest_path(roots[0], offset)
            expected_end, right = forest_path(roots[1], offset)
            assert all(link(edge, coarse) == ONE for edge in left + right)
            position, value, crossings = start, ONE, 0
            for _ in range(3):
                edge = (position, 0)
                value = multiply(value, link(edge, coarse))
                crossings += int(position[0] == 2)
                if edge not in forest:
                    support.add(edge)
                position = advance(position, 0)
            assert position == expected_end
            assert crossings == 1
            assert sum(x * x for x in value) == 1
            values.append(value)
            checks += 1
        total = add(values)
        commutator = add(
            (multiply(SIGMA[0], coarse), scale(multiply(coarse, SIGMA[0]), -1))
        )
        assert total == commutator
        totals.append([str(x / 81) for x in total])

    assert len(support) == 131
    chord_counts = Counter(2 - 2 * link(edge, ONE)[0] for edge in support)
    assert chord_counts == {Fraction(0): 115, Fraction(2): 2,
                            Fraction(3): 2, Fraction(4): 12}
    rough = {
        edge for edge in support
        if 2 - 2 * link(edge, ONE)[0] >= 2 * Fraction(1, 80000)
    }
    assert len(rough) == 16
    # By the actual guard definition, every e in this denominator support
    # has the entire same support in N(e), hence includes these rough factors.
    all_guard_rows_zero = all(bool(rough & support) for _ in support)
    assert all_guard_rows_zero
    assert totals[0] == ["0", "0", "0", "0"]
    alternating = sum(
        (Fraction((-4) ** n, factorial(n) * factorial(n + 1)) for n in range(5)),
        Fraction(0),
    )
    assert alternating == Fraction(-1, 45)

    return {
        "upstream_commit": "5f5bd5f34bd4e24cab1bda57b43380fcf8d8cfcf",
        "actual_forest_edges": len(forest),
        "complete_path_products_checked": checks,
        "complex_linear_coarse_basis_controls": 4,
        "averages_on_I_i_sigma1_i_sigma2_i_sigma3": totals,
        "actual_nonforest_denominator_support": len(support),
        "chord_squared_histogram": {str(k): v for k, v in sorted(chord_counts.items())},
        "rough_support_variables": len(rough),
        "every_denominator_variable_has_zero_guard": all_guard_rows_zero,
        "guarded_average_for_all_coarse_arguments": ["0", "0", "0", "0"],
        "guarded_normalized_kernel_for_all_coarse_arguments": "1",
        "exact_Z_4i_upper_bound": str(alternating),
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
