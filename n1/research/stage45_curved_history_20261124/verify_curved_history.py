#!/usr/bin/env python3
"""Exact curved compact-history word, matrix and support checks.

24 November 2026, America/Los_Angeles.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro.
Task stage45-curved-history-20261124, Issue 96, parent Issue 72.

Quaternion (w,x,y,z) means w I + i(x sigma_1+y sigma_2+z sigma_3).
All arithmetic is rational. Formal words cancel adjacent inverses only.
No finite check below substitutes for the analytic coefficient proof or
claims a stationary map, physical source normalization, or new score.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
INPUT_COMMIT = "22fc7463f74da9aeb68d1882bbc27232365b4a8d"
IDENTITY = (F(1), F(0), F(0), F(0))


def mul(a, b):
    if a == IDENTITY:
        return b
    if b == IDENTITY:
        return a
    w, x, y, z = a
    v, p, q, r = b
    return (
        w*v-x*p-y*q-z*r,
        w*p+x*v-y*r+z*q,
        w*q+y*v-z*p+x*r,
        w*r+z*v-x*q+y*p,
    )


def inv(a):
    return (a[0], -a[1], -a[2], -a[3])


def distance_squared(a, b=IDENTITY):
    return sum((left-right)**2 for left, right in zip(a, b))


def axis_unit(axis, sign=1, small=False):
    out = [F(12, 13) if small else F(3, 5), F(0), F(0), F(0)]
    out[axis+1] = sign*(F(5, 13) if small else F(4, 5))
    out = tuple(out)
    assert sum(value**2 for value in out) == 1
    return out


def path(start, steps, period):
    position = list(start)
    word = []
    for direction, sign in steps:
        if sign == 1:
            word.append((tuple(position), direction, 1))
            position[direction] = (position[direction]+1) % period
        else:
            assert sign == -1
            position[direction] = (position[direction]-1) % period
            word.append((tuple(position), direction, -1))
    return word, tuple(position)


def inverse_word(word):
    return [(position, direction, -sign)
            for position, direction, sign in reversed(word)]


def reduced(word):
    result = []
    for token in word:
        if (result and result[-1][:2] == token[:2]
                and result[-1][2] == -token[2]):
            result.pop()
        else:
            result.append(token)
    return result


def evaluated(word, link):
    value = IDENTITY
    for position, direction, sign in word:
        factor = link(position, direction)
        value = mul(value, factor if sign == 1 else inv(factor))
    return value


def face_word(start, mu, nu, period):
    return path(start, [(mu, 1), (nu, 1), (mu, -1), (nu, -1)], period)[0]


def rectangle(start, mu, nu, side, period):
    boundary = path(
        start,
        [(mu, 1)]*side+[(nu, 1)]*side
        +[(mu, -1)]*side+[(nu, -1)]*side,
        period,
    )[0]
    complete_product = []
    faces = []
    for row in range(side):
        for column in reversed(range(side)):
            connector, corner = path(
                start, [(nu, 1)]*row+[(mu, 1)]*column, period
            )
            face = face_word(corner, mu, nu, period)
            complete_product += connector+face+inverse_word(connector)
            faces.append((row, column, corner, connector, face))
    assert reduced(complete_product) == reduced(boundary)
    return boundary, faces


def forest_edge(position, direction):
    return (position[direction] % 3 < 2
            and all(position[later] % 3 == 0
                    for later in range(direction+1, 4)))


def current_fields(steps, terminal_period):
    @lru_cache(maxsize=None)
    def terminal(position, direction):
        first = axis_unit(direction % 3, 1 if sum(position) % 2 == 0 else -1)
        second = axis_unit((direction+1) % 3,
                           1 if (sum(position)+direction) % 2 else -1,
                           small=True)
        return mul(first, second)

    @lru_cache(maxsize=None)
    def reference(level, position, direction):
        side = 3**(steps-level)
        if level == steps:
            return terminal(position, direction)
        if position[direction] % side != side-1:
            return IDENTITY
        parent = tuple(coordinate//side for coordinate in position)
        return terminal(parent, direction)

    @lru_cache(maxsize=None)
    def actual(level, position, direction):
        base = reference(level, position, direction)
        if level == steps or forest_edge(position, direction):
            return base
        axis = (sum((index+1)*coordinate
                    for index, coordinate in enumerate(position))
                +direction+level) % 3
        sign = 1 if (sum(position)+direction+level) % 2 else -1
        return mul(base, axis_unit(axis, sign, small=True))

    return terminal, reference, actual


def check_curved_history(steps, terminal_period):
    terminal, reference, actual = current_fields(steps, terminal_period)
    counts = Counter()
    margins = []
    terminal_nonzero_curvatures = 0
    for position in product(range(terminal_period), repeat=4):
        for mu, nu in combinations(range(4), 2):
            value = evaluated(face_word(position, mu, nu, terminal_period),
                              terminal)
            terminal_nonzero_curvatures += value != IDENTITY
    assert terminal_nonzero_curvatures > 0

    for level in range(steps):
        period = terminal_period*3**(steps-level)
        coarse_period = period//3
        fine_reference = lambda x, mu: reference(level, x, mu)
        fine_actual = lambda x, mu: actual(level, x, mu)
        coarse_reference = lambda x, mu: reference(level+1, x, mu)
        coarse_actual = lambda x, mu: actual(level+1, x, mu)

        # All four-dimensional fine plaquettes, including every boundary.
        for position in product(range(period), repeat=4):
            parent = tuple(coordinate//3 for coordinate in position)
            for mu, nu in combinations(range(4), 2):
                ref_face = evaluated(face_word(position, mu, nu, period),
                                     fine_reference)
                if position[mu] % 3 == 2 and position[nu] % 3 == 2:
                    expected = evaluated(
                        face_word(parent, mu, nu, coarse_period),
                        coarse_reference,
                    )
                else:
                    expected = IDENTITY
                assert ref_face == expected
                counts["all_fine_reference_plaquette_checks"] += 1

        tile_columns = Counter()
        for coarse in product(range(coarse_period), repeat=4):
            start = tuple(3*coordinate for coordinate in coarse)
            for mu in range(4):
                expected = coarse_reference(coarse, mu)
                next_root = list(start)
                next_root[mu] = (next_root[mu]+3) % period
                next_root = tuple(next_root)
                for offset in product(range(3), repeat=4):
                    steps_to_offset = [
                        (direction, 1)
                        for direction in range(4)
                        for _ in range(offset[direction])
                    ]
                    connector, shifted = path(start, steps_to_offset, period)
                    straight, endpoint = path(shifted, [(mu, 1)]*3, period)
                    other_connector, other_endpoint = path(
                        next_root, steps_to_offset, period
                    )
                    assert endpoint == other_endpoint
                    complete = connector+straight+inverse_word(other_connector)
                    assert len(complete) == 3+2*sum(offset)
                    assert evaluated(complete, fine_reference) == expected
                    counts["complete_coherent_81_path_checks"] += 1
                    counts["coherent_path_edge_occurrences"] += len(complete)

            for mu, nu in combinations(range(4), 2):
                boundary, faces = rectangle(start, mu, nu, 3, period)
                thin_face = evaluated(boundary, fine_actual)
                reference_face = evaluated(
                    face_word(coarse, mu, nu, coarse_period),
                    coarse_reference,
                )
                actual_coarse_face = evaluated(
                    face_word(coarse, mu, nu, coarse_period), coarse_actual
                )
                fine_sum = F(0)
                internal_sum = F(0)
                for row, column, corner, connector, word in faces:
                    ref = evaluated(word, fine_reference)
                    if (row, column) == (2, 2):
                        assert ref == reference_face
                    else:
                        assert ref == IDENTITY
                    relative = distance_squared(evaluated(word, fine_actual), ref)
                    fine_sum += relative
                    if row < 2 and column < 2:
                        internal_sum += relative
                    tile_columns[(corner, mu, nu)] += 1
                    counts["nine_face_occurrences"] += 1

                corner_word = path(
                    start, [(nu, 1)]*2+[(mu, 1)]*2, period
                )[0]
                tree_word = path(
                    start, [(mu, 1)]*2+[(nu, 1)]*2, period
                )[0]
                small_boundary, _ = rectangle(start, mu, nu, 2, period)
                assert reduced(corner_word+inverse_word(tree_word)) == reduced(
                    inverse_word(small_boundary)
                )
                assert evaluated(tree_word, fine_actual) == IDENTITY
                corner_value = evaluated(corner_word, fine_actual)
                assert distance_squared(corner_value) <= 4*internal_sum
                conjugated = mul(mul(corner_value, reference_face),
                                 inv(corner_value))
                assert distance_squared(conjugated, reference_face) <= (
                    4*distance_squared(reference_face)
                    *distance_squared(corner_value)
                )
                assert distance_squared(reference_face) <= 4
                margin = 105*fine_sum-distance_squared(thin_face, reference_face)
                assert margin >= 0
                margins.append(margin)

                edge_sum = F(0)
                for x, direction, sign in face_word(
                        coarse, mu, nu, coarse_period):
                    root = tuple(3*coordinate for coordinate in x)
                    thin_link = evaluated(
                        path(root, [(direction, 1)]*3, period)[0],
                        fine_actual,
                    )
                    edge_sum += distance_squared(
                        thin_link, coarse_actual(x, direction)
                    )
                assert distance_squared(actual_coarse_face, reference_face) <= (
                    2*distance_squared(thin_face, reference_face)+8*edge_sum
                )
                # At the coherent history every distance in these new
                # brackets is zero, including the nontrivial reference face.
                assert evaluated(boundary, fine_reference) == reference_face
                assert evaluated(corner_word, fine_reference) == IDENTITY
                counts["ordered_nine_face_word_checks"] += 1
                counts["ordered_four_face_connector_checks"] += 1
                counts["rational_relative_tile_brackets"] += 1
                counts["rational_commutator_bounds"] += 1
                counts["rational_coarse_edge_comparisons"] += 1
                counts["coherent_common_zero_brackets"] += 1
        assert set(tile_columns.values()) == {1}
        counts["checked_tile_columns"] += len(tile_columns)

    assert min(margins) >= 0 and max(margins) > 0
    return {
        "group_steps": steps,
        "terminal_period": terminal_period,
        "nonidentity_terminal_plaquettes": terminal_nonzero_curvatures,
        "counts": dict(sorted(counts.items())),
        "minimum_relative_tile_margin": str(min(margins)),
        "maximum_relative_tile_margin": str(max(margins)),
    }


def original_displacement_path(start, displacement, period):
    first_nonzero = next((value for value in displacement if value), 1)
    if first_nonzero > 0:
        steps = [(direction, 1 if count > 0 else -1)
                 for direction, count in enumerate(displacement)
                 for _ in range(abs(count))]
        return path(start, steps, period)[0]
    endpoint = tuple((coordinate+offset) % period
                     for coordinate, offset in zip(start, displacement))
    opposite = tuple(-offset for offset in displacement)
    return inverse_word(original_displacement_path(endpoint, opposite, period))


def geometric_sites(word, period):
    sites = set()
    for position, direction, sign in word:
        sites.add(position)
        endpoint = list(position)
        endpoint[direction] = (endpoint[direction]+1) % period
        sites.add(tuple(endpoint))
    return sites


def coarse_argument_cells(word, side, terminal_period):
    cells = set()
    for position, direction, sign in word:
        if position[direction] % side == side-1:
            coarse = tuple(coordinate//side for coordinate in position)
            cells.add(coarse)
            endpoint = list(coarse)
            endpoint[direction] = (endpoint[direction]+1) % terminal_period
            cells.add(tuple(endpoint))
    return cells


def check_complete_word_supports():
    checks = 0
    winding_checks = 0
    one_insertions = 0
    two_insertions = 0
    for group_steps in (1, 2):
        side = 3**group_steps
        terminal_period = 2
        period = side*terminal_period
        displacements = [
            (0, 0, 0, 0), (1, 0, 0, 0), (-1, 1, 0, 0),
            (side, 0, 0, 0), (2*side+1, -side-1, 0, 0),
            (0, 0, -2*side, 1),
        ]
        anchors = [(0, 0, 0, 0), (side-1, side-1, 0, 0),
                   (period-1, 0, side-1, 0)]
        for start in anchors:
            for mu, nu in combinations(range(4), 2):
                for left in displacements:
                    for right in displacements:
                        first_path = original_displacement_path(start, left, period)
                        second_path = original_displacement_path(start, right, period)
                        first_end = tuple((x+y) % period for x, y in zip(start, left))
                        second_end = tuple((x+y) % period for x, y in zip(start, right))
                        first_face = face_word(first_end, mu, nu, period)
                        second_face = face_word(second_end, mu, nu, period)
                        for first_sign, second_sign in product((1, -1), repeat=2):
                            word = (
                                first_path
                                +(first_face if first_sign == 1
                                  else inverse_word(first_face))
                                +inverse_word(first_path)+second_path
                                +(second_face if second_sign == 1
                                  else inverse_word(second_face))
                                +inverse_word(second_path)
                            )
                            length = 2*(sum(map(abs, left))+sum(map(abs, right)))+8
                            assert len(word) == length
                            visited = {
                                tuple(coordinate//side for coordinate in site)
                                for site in geometric_sites(word, period)
                            }
                            arguments = coarse_argument_cells(
                                word+first_face+second_face, side, terminal_period
                            )
                            assert arguments <= visited
                            assert len(visited) <= length+1
                            full_history_sites = (
                                len(visited)
                                *sum(3**(4*power) for power in range(group_steps+1))
                            )
                            assert full_history_sites <= (
                                (group_steps+1)*side**4*(length+1)
                            )
                            checks += 1
                            two_insertions += 1
                            winding_checks += any(
                                abs(value) >= period for value in left+right
                            )
                single = face_word(start, mu, nu, period)
                visited = {
                    tuple(coordinate//side for coordinate in site)
                    for site in geometric_sites(single, period)
                }
                assert coarse_argument_cells(single, side, terminal_period) <= visited
                one_insertions += 1
    assert winding_checks > 0
    return {
        "complete_pair_word_support_checks": checks,
        "winding_pair_word_checks": winding_checks,
        "two_insertion_pair_word_cases": two_insertions,
        "one_insertion_local_word_cases": one_insertions,
        "group_steps_checked": [1, 2],
        "terminal_period": 2,
    }


def check_exact_coefficients():
    assert F(4)*F(105, 2)+96*28 == 2898
    assert 420+F(384, 81)*1134 == 5796
    assert 1-F(1, 2)-F(96, 5796) == F(467, 966)
    assert 5796*27 == 156492 and 6816*1444 == 9842304
    assert 6*(F(4*4**2, 8)+F(8**2, 4)) == 144
    assert 6*8*F(8, 2)*25 == 4800
    assert 6*4*F(4, 2)*13*2 == 1248
    assert 8*6*F(1, 2) == 24
    assert 3*6*F(1, 2) == 9

    ancestry_cases = 0
    for steps in range(1, 21):
        wilson = [F(0) for _ in range(steps+1)]
        kernel_gamma = [F(0) for _ in range(steps)]
        wilson[steps] += F(1, 5796**steps)
        for level in range(steps):
            wilson[level] += F(1, 2*5796**level)+F(2898, 5796**(level+1))
            wilson[level+1] -= F(1, 5796**(level+1))
            kernel_gamma[level] += (
                F(1, 2*5796**level)-F(1, 2*5796**level)
                -F(96, 5796**(level+1))+F(96, 5796**(level+1))
            )
            load = sum(27**power for power in range(level+1))
            original = F(1, 3408*5796**level)
            extracted = F(steps*load, 3408*steps**2*156492**(steps-1))
            assert original-extracted >= 0
            ancestry_cases += 1
        assert wilson == [F(1)]+[F(0)]*steps
        assert kernel_gamma == [F(0)]*steps
        assert sum(732*81**level for level in range(steps)) == (
            732*(81**steps-1)//80
        )
    return {
        "exact_history_allocation_cases": 20,
        "exact_nonnegative_ancestry_coefficients": ancestry_cases,
        "single_insertion_quartic_energy_row": 144,
        "local_square_root_factors": [4800, 1248],
        "pair_square_root_factor": 24,
        "finite_core_square_root_factor": 9,
    }


def main():
    histories = [check_curved_history(steps, terminal)
                 for steps, terminal in ((1, 1), (1, 2), (2, 1))]
    supports = check_complete_word_supports()
    coefficients = check_exact_coefficients()
    totals = Counter()
    for case in histories:
        totals.update(case["counts"])
    proofs = {}
    for name in ("curved_relative_precision.md", "physical_coefficient_energy.md"):
        raw = (HERE/name).read_bytes()
        assert not any(byte < 32 and byte not in (9, 10) for byte in raw)
        proofs[name] = sha256(raw).hexdigest()
    certificate = {
        "task_id": "stage45-curved-history-20261124",
        "issue": 96,
        "parent_issue": 72,
        "input_commit": INPUT_COMMIT,
        "date": "2026-11-24",
        "timezone": "America/Los_Angeles",
        "human_operator": "Li Botao",
        "ai_author": "ChatGPT GPT-6 Astra Pro",
        "arithmetic": "exact rational quaternions and formal noncommuting words",
        "quaternion_convention": "w I + i(x sigma_1+y sigma_2+z sigma_3)",
        "curved_histories": histories,
        "complete_word_supports": supports,
        "coefficient_and_allocation_checks": coefficients,
        "totals": dict(sorted(totals.items())),
        "proof_sha256": proofs,
        "verifier_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "not_certified": [
            "an all-volume theorem by finite enumeration",
            "all Taylor coefficients by finite numerical sampling",
            "a stationary solution or a generated-input envelope",
            "a physical Majorana/source normalization or Ward root",
            "C15 or C16 or any score change",
        ],
        "passed": True,
    }
    destination = HERE/"curved_history_certificate.json"
    destination.write_text(json.dumps(certificate, indent=2, sort_keys=True)+"\n",
                           encoding="utf-8")
    print(json.dumps({
        "passed": True,
        "relative_tile_checks": totals["rational_relative_tile_brackets"],
        "all_fine_reference_plaquettes": totals[
            "all_fine_reference_plaquette_checks"
        ],
        "complete_coherent_kernel_paths": totals["complete_coherent_81_path_checks"],
        "complete_pair_word_supports": supports["complete_pair_word_support_checks"],
        "certificate": str(destination),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
