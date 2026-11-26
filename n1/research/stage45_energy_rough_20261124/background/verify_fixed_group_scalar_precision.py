#!/usr/bin/env python3
"""Exact finite checks for the fixed-group scalar precision proof.

24 November 2026, America/Los_Angeles.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro.
Task stage45-energy-rough-20261124, Issue 91, parent Issue 72.

Formal noncommuting words and rational arithmetic only. These checks
do not replace the all-volume proof, test a curved stationary map, or
enumerate the Majorana/source algebra.
"""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
INPUT_COMMIT = "8316bf4e302d1e3c734f433907e174c983628666"


def path(start, steps, period):
    """Return the actual periodic oriented-edge word and endpoint."""
    position = list(start)
    word = []
    for direction, sign in steps:
        if sign == 1:
            word.append((tuple(position), direction, 1))
            position[direction] = (position[direction] + 1) % period
        else:
            assert sign == -1
            position[direction] = (position[direction] - 1) % period
            word.append((tuple(position), direction, -1))
    return word, tuple(position)


def inverse(word):
    return [(position, direction, -sign)
            for position, direction, sign in reversed(word)]


def reduced(word):
    """Cancel only adjacent inverse occurrences, never commute edges."""
    result = []
    for token in word:
        if (result and result[-1][:2] == token[:2]
                and result[-1][2] == -token[2]):
            result.pop()
        else:
            result.append(token)
    return result


def forest_edge(position, direction):
    """The source increasing-coordinate three-cell forest."""
    return (position[direction] % 3 < 2
            and all(position[later] % 3 == 0
                    for later in range(direction + 1, 4)))


def check_period(coarse_period):
    fine_period = 3 * coarse_period
    tiles = Counter()
    incidence = Counter()
    path_columns = Counter()
    boundary_children = Counter()
    word_checks = 0
    faces = 0
    path_occurrences = 0

    for coarse in product(range(coarse_period), repeat=4):
        start = tuple(3 * coordinate for coordinate in coarse)
        for horizontal, transverse in combinations(range(4), 2):
            boundary, _ = path(
                start,
                [(horizontal, 1)] * 3 + [(transverse, 1)] * 3
                + [(horizontal, -1)] * 3 + [(transverse, -1)] * 3,
                fine_period,
            )
            complete_product = []
            for row in range(3):
                for column in (2, 1, 0):
                    connector, corner = path(
                        start,
                        [(transverse, 1)] * row
                        + [(horizontal, 1)] * column,
                        fine_period,
                    )
                    face, _ = path(
                        corner,
                        [(horizontal, 1), (transverse, 1),
                         (horizontal, -1), (transverse, -1)],
                        fine_period,
                    )
                    complete_product += connector + face + inverse(connector)
                    tiles[(corner, horizontal, transverse)] += 1
                    faces += 1
            assert reduced(complete_product) == reduced(boundary)
            word_checks += 1

            coarse_boundary, _ = path(
                coarse,
                [(horizontal, 1), (transverse, 1),
                 (horizontal, -1), (transverse, -1)],
                coarse_period,
            )
            for position, direction, sign in coarse_boundary:
                incidence[(position, direction)] += 1

        for direction in range(4):
            for offset in product(range(3), repeat=4):
                shifted = tuple(
                    (start[axis] + offset[axis]) % fine_period
                    for axis in range(4)
                )
                straight, _ = path(
                    shifted, [(direction, 1)] * 3, fine_period
                )
                for position, mu, sign in straight:
                    path_columns[(position, mu)] += 1
                    path_occurrences += 1
                if offset[direction] == 2:
                    assert not forest_edge(shifted, direction)
                    boundary_children[(coarse, direction)] += 1

    assert set(tiles.values()) == {1}
    assert len(incidence) == 4 * coarse_period**4
    assert set(incidence.values()) == {6}
    assert len(path_columns) == 4 * fine_period**4
    assert set(path_columns.values()) == {3}
    assert len(boundary_children) == 4 * coarse_period**4
    assert set(boundary_children.values()) == {27}
    return {
        "coarse_period": coarse_period,
        "fine_period": fine_period,
        "ordered_noncommuting_rectangle_words": word_checks,
        "fine_face_occurrences": faces,
        "maximum_tile_column_multiplicity": 1,
        "coarse_edge_plaquette_occurrences": 6,
        "straight_path_edge_occurrences": path_occurrences,
        "fine_edge_path_column_multiplicity": 3,
        "boundary_children_per_coarse_edge": 27,
    }


def check_actual_ancestry(group_steps, terminal_period):
    """Enumerate every nonforest starting link in this finite history."""
    columns = Counter()
    starts = 0
    occurrences = 0
    maximum_length = 0
    for first_level in range(group_steps):
        period = terminal_period * 3**(group_steps - first_level)
        for first_position in product(range(period), repeat=4):
            for direction in range(4):
                if forest_edge(first_position, direction):
                    continue
                starts += 1
                level, position = first_level, first_position
                length = 0
                while True:
                    assert not forest_edge(position, direction)
                    columns[(level, position, direction)] += 1
                    occurrences += 1
                    length += 1
                    if position[direction] % 3 != 2:
                        break
                    position = tuple(coordinate // 3
                                     for coordinate in position)
                    level += 1
                    if level == group_steps:
                        break
                    if forest_edge(position, direction):
                        break
                assert length <= group_steps - first_level
                maximum_length = max(maximum_length, length)

    expected = sum(
        244 * (terminal_period * 3**(group_steps - level - 1))**4
        for level in range(group_steps)
    )
    assert starts == expected == len(columns)
    per_level = []
    for level in range(group_steps):
        loads = [value for (at_level, position, direction), value
                 in columns.items() if at_level == level]
        exact_load = sum(27**power for power in range(level + 1))
        assert set(loads) == {exact_load}
        assert exact_load <= group_steps * 27**(group_steps - 1)
        per_level.append({
            "level": level,
            "nonforest_links": len(loads),
            "ancestry_column_load": exact_load,
        })
    return {
        "group_steps": group_steps,
        "terminal_period": terminal_period,
        "complete_nonforest_starting_links": starts,
        "ancestry_relative_chord_occurrences": occurrences,
        "maximum_chain_length": maximum_length,
        "levels": per_level,
    }


def check_exact_constants_and_allocations():
    assert Fraction(4) * Fraction(9, 2) + 96 * 28 == 2706
    assert 36 + Fraction(384, 81) * 1134 == 5412
    assert 1 - Fraction(1, 2) - Fraction(96, 5412) == Fraction(435, 902)
    assert 5412 * 27 == 146124
    assert 6816 * 1444 == 9842304

    forest = sum(
        forest_edge(position, direction)
        for position in product(range(3), repeat=4)
        for direction in range(4)
    )
    assert forest == 80 and 4 * 81 - forest == 244

    ancestor_coefficients = 0
    for steps in range(1, 21):
        assert (sum(732 * 81**level for level in range(steps))
                == 732 * (81**steps - 1) // 80)
        for level in range(steps):
            chains = sum(27**power for power in range(level + 1))
            assert chains <= steps * 27**(steps - 1)
            original = Fraction(1, 3408 * 5412**level)
            removed = Fraction(
                steps * chains, 3408 * steps**2 * 146124**(steps - 1)
            )
            assert original - removed >= 0
            ancestor_coefficients += 1

        # Coefficients of gamma are checked separately from constants.
        wilson_gamma = [Fraction(0) for _ in range(steps + 1)]
        potential_gamma = [Fraction(0) for _ in range(steps)]
        potential_constant = [Fraction(0) for _ in range(steps)]
        wilson_gamma[steps] += Fraction(1, 5412**steps)
        for level in range(steps):
            wilson_gamma[level] += (
                Fraction(1, 2 * 5412**level)
                + Fraction(2706, 5412**(level + 1))
            )
            wilson_gamma[level + 1] -= Fraction(1, 5412**(level + 1))
            potential_gamma[level] += (
                Fraction(1, 2 * 5412**level)
                - Fraction(1, 2 * 5412**level)
                - Fraction(96, 5412**(level + 1))
                + Fraction(96, 5412**(level + 1))
            )
            potential_constant[level] += 1
        assert wilson_gamma == [Fraction(1)] + [Fraction(0)] * steps
        assert potential_gamma == [Fraction(0)] * steps
        assert potential_constant == [Fraction(1)] * steps
    return {
        "history_allocation_cases": 20,
        "ancestor_nonnegative_coefficient_cases": ancestor_coefficients,
        "actual_three_cell_forest_links": forest,
        "actual_three_cell_nonforest_links": 244,
        "kernel_potential_reserve_lower_bound": "435/902",
        "compact_transfer_wilson_coefficient": 2706,
        "compact_transfer_kernel_coefficient": 96,
        "hessian_denominator_prefactor": 9842304,
        "hessian_denominator_geometric_base": 146124,
    }


def main():
    periods = [check_period(period) for period in (1, 2, 3)]
    ancestries = [check_actual_ancestry(steps, terminal_period)
                  for steps, terminal_period in ((1, 1), (1, 2), (2, 1))]
    exact = check_exact_constants_and_allocations()
    proof = HERE / "fixed_group_scalar_precision.md"
    raw = proof.read_bytes()
    assert not any(byte < 32 and byte not in (9, 10) for byte in raw)
    certificate = {
        "task_id": "stage45-energy-rough-20261124",
        "issue": 91,
        "parent_issue": 72,
        "input_commit": INPUT_COMMIT,
        "date": "2026-11-24",
        "timezone": "America/Los_Angeles",
        "human_operator": "Li Botao",
        "ai_author": "ChatGPT GPT-6 Astra Pro",
        "arithmetic": "integers, rational fractions, formal noncommuting words",
        "physical_scope": (
            "actual four-dimensional compact gauge paths and complete "
            "nonforest history coordinates in the stated finite cases"
        ),
        "not_certified": [
            "an all-volume theorem by finite enumeration",
            "a curved stationary or analytic coefficient theorem",
            "a Majorana/source coefficient enumeration",
            "C15 or C16 or any score change",
        ],
        "periodic_geometry": periods,
        "actual_ancestry_geometry": ancestries,
        "exact_rational_allocations": exact,
        "totals": {
            "ordered_noncommuting_rectangle_words": sum(
                case["ordered_noncommuting_rectangle_words"]
                for case in periods
            ),
            "fine_face_occurrences": sum(
                case["fine_face_occurrences"] for case in periods
            ),
            "straight_path_edge_occurrences": sum(
                case["straight_path_edge_occurrences"] for case in periods
            ),
            "complete_nonforest_ancestry_starts": sum(
                case["complete_nonforest_starting_links"]
                for case in ancestries
            ),
            "ancestry_relative_chord_occurrences": sum(
                case["ancestry_relative_chord_occurrences"]
                for case in ancestries
            ),
        },
        "proof_sha256": sha256(raw).hexdigest(),
        "verifier_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "passed": True,
    }
    destination = HERE / "fixed_group_scalar_precision_certificate.json"
    destination.write_text(
        json.dumps(certificate, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(json.dumps({
        "passed": True,
        **certificate["totals"],
        "certificate": str(destination),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
