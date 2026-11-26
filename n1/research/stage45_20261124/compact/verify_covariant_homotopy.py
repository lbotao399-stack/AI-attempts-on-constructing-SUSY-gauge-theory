"""Exact cube and cubical-chain checks, retaining all noncommuting links.

Author: GPT-6 Astra Pro, compact agent. Operator: Li Botao.
24 November 2026, Pacific date. Parent Issue 72.
"""
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import importlib.util
import json

source = Path(__file__).with_name("verify_three_curvature_words.py")
spec = importlib.util.spec_from_file_location("exact_words", source)
words = importlib.util.module_from_spec(spec)
spec.loader.exec_module(words)


def clean(chain):
    return {cell: value for cell, value in chain.items() if value}


def combine(*chains):
    result = defaultdict(int)
    for chain in chains:
        for cell, value in chain.items():
            result[cell] += value
    return clean(result)


def shift(x, axis):
    y = list(x)
    y[axis] += 1
    return tuple(y)


def boundary(chain):
    result = defaultdict(int)
    for (x, axes), coefficient in chain.items():
        for position, axis in enumerate(axes):
            reduced = axes[:position] + axes[position + 1:]
            sign = (-1) ** position
            result[(shift(x, axis), reduced)] += coefficient * sign
            result[(x, reduced)] -= coefficient * sign
    return clean(result)


def homotopy(chain):
    result = defaultdict(int)
    for (x, axes), coefficient in chain.items():
        first_axis = max(axes) + 1 if axes else 0
        for axis in range(first_axis, 4):
            interval = range(0, x[axis]) if x[axis] > 0 else range(x[axis], 0)
            interval_sign = 1 if x[axis] > 0 else -1
            for t in interval:
                y = tuple(x[i] if i < axis else (t if i == axis else 0)
                          for i in range(4))
                result[(y, axes + (axis,))] += (
                    coefficient * (-1) ** len(axes) * interval_sign
                )
    return clean(result)


def plaquette(x, i, j):
    return words.transport([i + 1, j + 1, -i - 1, -j - 1], x)[0]


def conjugated_face(x, prefix_axis, i, j):
    edge = words.edge(x, prefix_axis + 1)
    return words.product([edge, plaquette(shift(x, prefix_axis), i, j),
                          words.inv(edge)])


def cube_check(x, axes):
    i, j, k = axes
    left = [plaquette(x, i, j), conjugated_face(x, j, i, k),
            plaquette(x, j, k)]
    right = [conjugated_face(x, i, j, k), plaquette(x, i, k),
             conjugated_face(x, k, i, j)]
    assert words.product(left) == words.product(right)
    factors = left + [words.inv(u) for u in reversed(right)]
    assert words.product(factors) == words.ONE
    chords = [words.add(u, words.scale(words.ONE, -1)) for u in factors]
    linear = words.ZERO
    for chord in chords:
        linear = words.add(linear, chord)
    quadratic = words.ZERO
    for r, s in combinations(range(6), 2):
        quadratic = words.add(
            quadratic, words.product([chords[r], chords[s], *factors[s + 1:]])
        )
    assert words.add(linear, quadratic) == words.ZERO
    return words.product(left) != words.ONE


def main():
    count = 0
    degree_counts = defaultdict(int)
    for x in product((-1, 0, 1), repeat=4):
        for degree in range(5):
            for axes in combinations(range(4), degree):
                chain = {(x, axes): 1}
                result = combine(boundary(homotopy(chain)),
                                 homotopy(boundary(chain)))
                expected = chain if degree else combine(
                    chain, {((0, 0, 0, 0), ()): -1}
                )
                assert result == clean(expected)
                prism = homotopy(chain)
                assert sum(abs(c) for c in prism.values()) <= sum(abs(t) for t in x)
                assert all(sum(abs(t) for t in y) <= sum(abs(t) for t in x)
                           for y, _ in prism)
                count += 1
                degree_counts[str(degree)] += 1

    cube_count = 0
    nontrivial = 0
    for x in product((-1, 0), repeat=4):
        for axes in combinations(range(4), 3):
            nontrivial += cube_check(x, axes)
            cube_count += 1
    assert nontrivial == cube_count

    certificate = {
        "author": "GPT-6 Astra Pro, compact agent",
        "operator": "Li Botao",
        "date": "2026-11-24 Pacific",
        "parent_issue": 72,
        "cubical_chain_arithmetic": "integer oriented cell chains",
        "chain_identities": count,
        "chain_identities_by_degree": dict(degree_counts),
        "group_arithmetic": "exact rational Hamilton quaternions",
        "complete_noncommuting_cubes": cube_count,
        "nontrivial_three_face_products": nontrivial,
        "checked": [
            "boundary h plus h boundary equals identity minus the root vertex map",
            "prism coefficient count and displacement bounds",
            "both ordered three-swap paths give the same complete group matrix",
            "the exact six-face product equals the identity",
            "the full two-curvature suffix remainder cancels the linear face sum",
        ],
        "scope": (
            "Finite exact identities and geometric counts only. Analytic "
            "weighted sums, nonlinear stationary histories, and C15 closure "
            "remain proof obligations stated in the companion note."
        ),
    }
    destination = Path(__file__).with_name("covariant_homotopy_certificate.json")
    destination.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps({"passed": True, "chain_identities": count,
                      "noncommuting_cubes": cube_count}, indent=2))


if __name__ == "__main__":
    main()
