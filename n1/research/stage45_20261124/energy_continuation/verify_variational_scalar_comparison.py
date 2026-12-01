#!/usr/bin/env python3
"""Exact local words and incidence counts for the scalar comparison.

This certifies the finite patterns used in the accompanying analytic
proof. It does not certify a stationary map, a Pfaffian bound, or iteration.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path


def reduce_word(word):
    result = []
    for edge in word:
        if result and result[-1][:-1] == edge[:-1] and result[-1][-1] == -edge[-1]:
            result.pop()
        else:
            result.append(edge)
    return tuple(result)


def inverse_word(word):
    return tuple((*edge[:-1], -edge[-1]) for edge in reversed(word))


def path_word(directions):
    point = [0] * 4
    word = []
    for direction in directions:
        word.append((*point, direction, 1))
        point[direction] += 1
    return tuple(word)


def swap_to_front(base, direction, number):
    """Move tagged new steps before base, retaining each exact square."""
    tokens = [(d, False, k) for k, d in enumerate(base)]
    tokens += [(direction, True, k) for k in range(number)]
    original = path_word([token[0] for token in tokens])
    loops = []
    faces = []
    for k in range(number):
        position = tokens.index((direction, True, k))
        while position > k:
            before = path_word([token[0] for token in tokens])
            left, right = tokens[position - 1], tokens[position]
            point = [0] * 4
            for token in tokens[:position - 1]:
                point[token[0]] += 1
            tokens[position - 1], tokens[position] = right, left
            after = path_word([token[0] for token in tokens])
            loop = reduce_word(before + inverse_word(after))
            if left[0] == direction:
                assert not loop
            else:
                assert loop
                # Both exchanged steps are positive: the elementary
                # plaquette has this lower corner and this unoriented plane.
                faces.append((tuple(point), tuple(sorted((left[0], direction)))))
                loops.append(loop)
            position -= 1
    final = path_word([token[0] for token in tokens])
    assert [token[0] for token in tokens] == [direction] * number + base
    full_product = tuple(edge for loop in loops for edge in loop)
    assert reduce_word(original + inverse_word(final)) == reduce_word(full_product)
    return faces


def main():
    incidence = Counter()
    lengths = Counter()
    path_count = 0
    for direction in range(4):
        for offset in product(range(3), repeat=4):
            base = [axis for axis in range(4) for _ in range(offset[axis])]
            faces = swap_to_front(base, direction, 3)
            expected = 3 * sum(offset[axis] for axis in range(4) if axis != direction)
            assert len(faces) == expected
            assert len(faces) <= 18
            lengths[len(faces)] += 1
            for point, plane in faces:
                incidence[(tuple(value % 3 for value in point), plane)] += 1
            path_count += 1
    assert path_count == 324
    assert sum(incidence.values()) == 2916
    assert max(incidence.values()) == 108

    panel_count = 0
    panel_incidence = Counter()
    for first, second in combinations(range(4), 2):
        faces = swap_to_front([first] * 3, second, 3)
        assert len(faces) == 9
        assert len(set(faces)) == 9
        assert {plane for _, plane in faces} == {(first, second)}
        for point, plane in faces:
            panel_incidence[(tuple(value % 3 for value in point), plane)] += 1
        panel_count += 1
    assert panel_count == 6
    assert max(panel_incidence.values()) == 1

    # Exact constants in the norm inequalities, with S_W = 2 sum chord^2.
    average_chord_coefficient = Fraction(18 * 108, 81)
    average_wilson_coefficient = average_chord_coefficient / 2
    edge_wilson_coefficient = 4 * average_wilson_coefficient
    coarse_mismatch_coefficient = 2 * 13 * 6
    coarse_wilson_coefficient = (
        coarse_mismatch_coefficient * edge_wilson_coefficient + 13
    )
    assert average_chord_coefficient == 24
    assert average_wilson_coefficient == 12
    assert edge_wilson_coefficient == 48
    assert coarse_mismatch_coefficient == 156
    assert coarse_wilson_coefficient == 7501

    certificate = {
        "input_commit": "8316bf4e302d1e3c734f433907e174c983628666",
        "exact_arithmetic": "integer free-group words and rational constants",
        "averaging_paths_checked": path_count,
        "complete_word_equalities_checked": path_count + panel_count,
        "largest_path_filling": 18,
        "path_filling_size_counts": dict(sorted(lengths.items())),
        "total_plaquette_occurrences": sum(incidence.values()),
        "largest_incidence_per_fine_plaquette": max(incidence.values()),
        "incidence_entries": [
            {"residue": list(residue), "plane": list(plane), "multiplicity": value}
            for (residue, plane), value in sorted(incidence.items())
        ],
        "coarse_plaquette_panels_checked": panel_count,
        "fine_plaquettes_per_coarse_panel": 9,
        "largest_panel_incidence_per_fine_plaquette": 1,
        "average_chord_coefficient": str(average_chord_coefficient),
        "coarse_wilson_coefficient": str(coarse_wilson_coefficient),
        "coarse_kernel_coefficient": str(coarse_mismatch_coefficient),
        "staircase_upper_coefficient": 9,
        "scope": (
            "Finite full-word identities and translated local incidence. "
            "The analytic comparison is proved separately. No stationary "
            "branch, interacting source, infinite-history or milestone claim."
        ),
    }
    path = Path(__file__).with_name("variational_scalar_comparison_certificate.json")
    path.write_text(json.dumps(certificate, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "status": "passed",
        "complete_words": path_count + panel_count,
        "maximum_incidence": 108,
        "lower_comparison_denominator": 7501,
        "certificate": path.name,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
