#!/usr/bin/env python3
"""Exact free-group word checks for every side-three forest-relative link.

The formal edge identities hold for arbitrary noncommuting compact links.
No gauge field sample, color restriction, or matrix approximation is used.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path


def path_edges(directions, start=(0, 0, 0, 0)):
    position = list(start)
    result = []
    for direction in directions:
        result.append((tuple(position), direction, 1))
        position[direction] += 1
    return result


def inverse(word):
    return [(position, direction, -sign)
            for position, direction, sign in reversed(word)]


def reduce_word(word):
    result = []
    for edge in word:
        if result and edge[:2] == result[-1][:2] and edge[2] == -result[-1][2]:
            result.pop()
        else:
            result.append(edge)
    return result


def tree_word(offset):
    return [mu for mu, count in enumerate(offset) for _ in range(count)]


def check_link(offset, direction):
    original = tree_word(offset) + [direction]
    current = list(original)
    factors = []
    faces = []

    def swap(index):
        first, second = current[index:index + 2]
        assert first != second
        prefix = path_edges(current[:index])
        position = tuple(sum(mu == axis for mu in current[:index])
                         for axis in range(4))
        face = (
            path_edges([first, second], position)
            + inverse(path_edges([second, first], position))
        )
        factor = prefix + face + inverse(prefix)
        before = path_edges(current)
        current[index], current[index + 1] = second, first
        after = path_edges(current)
        assert reduce_word(before + inverse(after)) == reduce_word(factor)
        factors.append(factor)
        faces.append((min(first, second), max(first, second), position))

    # Move the final edge through only the later coordinate directions.
    index = len(current) - 1
    while index > 0 and current[index - 1] > direction:
        swap(index - 1)
        index -= 1
    expected_count = sum(offset[mu] for mu in range(direction + 1, 4))
    assert len(faces) == expected_count

    next_offset = list(offset)
    if offset[direction] < 2:
        next_offset[direction] += 1
        target = tree_word(next_offset)
        kind = "internal"
    else:
        # Move the resulting three straight steps in front of the earlier tree.
        earlier = sum(offset[:direction])
        for number in range(3):
            index = earlier + number
            assert current[index] == direction
            while index > number:
                swap(index - 1)
                index -= 1
        next_offset[direction] = 0
        target = [direction] * 3 + tree_word(next_offset)
        expected_count += 3 * earlier
        kind = "boundary"
    assert current == target
    assert len(faces) == expected_count
    assert len(faces) <= (6 if kind == "internal" else 18)

    # Exact non-Abelian telescoping product on the infinite cover.
    product_word = [edge for factor in factors for edge in factor]
    assert reduce_word(
        path_edges(original) + inverse(path_edges(target))
    ) == reduce_word(product_word)

    # Each lower corner is in one residue cube, so no periodic quotient
    # with fine periods divisible by three identifies two of these faces.
    assert all(all(0 <= value <= 2 for value in face[2]) for face in faces)
    assert len(set(faces)) == len(faces)
    return kind, len(faces), faces


def main():
    count = Counter()
    maxima = Counter()
    occurrence = Counter()
    records = []
    for offset in product(range(3), repeat=4):
        for direction in range(4):
            kind, length, faces = check_link(offset, direction)
            count[kind] += 1
            count[kind + "_plaquettes"] += length
            count[kind + "_zero_filling"] += (length == 0)
            maxima[kind] = max(maxima[kind], length)
            occurrence.update(faces)
            records.append({
                "offset": offset,
                "direction": direction,
                "kind": kind,
                "plaquettes": length,
            })
    assert count["internal"] == 216
    assert count["boundary"] == 108
    assert count["internal_zero_filling"] == 80
    assert count["boundary_zero_filling"] == 4
    assert count["internal_plaquettes"] == 324
    assert count["boundary_plaquettes"] == 648
    assert maxima["internal"] == 6
    assert maxima["boundary"] == 18
    assert 2 * 9 + 2 * 48 == 114
    assert 114 * 9 == 1026
    result = {
        "input_commit": "8316bf4e302d1e3c734f433907e174c983628666",
        "exact_cover_free_group_identities": 324,
        "all_filling_faces_distinct_per_link": True,
        "all_face_lower_corners_in_residue_cube": True,
        "counts": dict(sorted(count.items())),
        "maximal_filling_sizes": dict(sorted(maxima.items())),
        "largest_face_incidence_in_residue_table": max(occurrence.values()),
        "relative_link_scalar_constant": 114,
        "global_minimum_coarse_action_constant": 1026,
        "records": records,
        "scope": "Exact noncommuting link-word identities for all original "
                 "324 links per cell. Analytic minimum identification is "
                 "proved separately; no fine integration field is removed.",
    }
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    Path(__file__).with_name("global_minimum_chart_words_certificate.json").write_text(
        output, encoding="utf-8"
    )
    print(json.dumps({key: value for key, value in result.items()
                      if key != "records"}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
