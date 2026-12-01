#!/usr/bin/env python3
"""Independent exact cover check for the complete normalized-history gap.

Every coefficient key retains an original periodic fine edge and its full
integer deck winding.  Equality is checked before a holonomy is evaluated.
The commuting deck variables may therefore be replaced by the complete
adjoint holonomies of any flat periodic SU(2) connection.  No original
edge, color, or winding occurrence is deleted.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import hashlib
import json


def add(target, source, sign=1):
    for key, value in source.items():
        target[key] += sign * value
        if target[key] == 0:
            del target[key]


def translate(position, direction, amount=1):
    answer = list(position)
    answer[direction] += amount
    return tuple(answer)


def original_key(position, orientation, fine_periods):
    quotients = tuple(divmod(position[k], fine_periods[k]) for k in range(4))
    return (tuple(pair[1] for pair in quotients), orientation,
            tuple(pair[0] for pair in quotients))


def complete_path(root, offset, direction, fine_periods):
    """Ordered root connector, straight triple, reverse end connector."""
    cursor = root
    coefficients = Counter()
    for axis in range(4):
        for _ in range(offset[axis]):
            add(coefficients, {original_key(cursor, axis, fine_periods): 1})
            cursor = translate(cursor, axis)
    for _ in range(3):
        add(coefficients, {original_key(cursor, direction, fine_periods): 1})
        cursor = translate(cursor, direction)
    for axis in reversed(range(4)):
        for _ in range(offset[axis]):
            cursor = translate(cursor, axis, -1)
            add(coefficients, {original_key(cursor, axis, fine_periods): -1})
    assert cursor == translate(root, direction, 3)
    return coefficients


def plaquette(root, first, second, fine_periods):
    coefficients = Counter()
    for position, direction, sign in (
        (root, first, 1),
        (translate(root, first), second, 1),
        (translate(root, second), first, -1),
        (root, second, -1),
    ):
        add(coefficients, {original_key(position, direction, fine_periods): sign})
    return coefficients


def check_quotient(coarse_periods):
    fine_periods = tuple(3 * value for value in coarse_periods)
    roots = tuple(tuple(3 * x for x in point)
                  for point in product(*(range(value) for value in coarse_periods)))
    offsets = tuple(product(range(3), repeat=4))
    paths = {}
    means = {}

    def mean_times_81(root, direction):
        if (root, direction) not in means:
            result = Counter()
            for offset in offsets:
                path = complete_path(root, offset, direction, fine_periods)
                paths[(root, direction, offset)] = path
                add(result, path)
            means[(root, direction)] = result
        return means[(root, direction)]

    fine_occurrences = Counter()
    edge_charges = Counter()
    winding_directions = set()
    rows = 0
    formal_nonzero_rows = 0
    untwisted_zero_rows = 0
    filling_occurrences = 0
    selected_strip_occurrences = 0
    for root in roots:
        for first, second in combinations(range(4), 2):
            # Root shifts are deliberately not reduced modulo a period.
            curl = Counter()
            add(curl, mean_times_81(root, first))
            add(curl, mean_times_81(translate(root, first, 3), second))
            add(curl, mean_times_81(translate(root, second, 3), first), -1)
            add(curl, mean_times_81(root, second), -1)
            filling = Counter()
            row_occurrences = Counter()
            for offset in offsets:
                for along_first, along_second in product(range(3), repeat=2):
                    position = tuple(root[k] + offset[k]
                                     + along_first * (k == first)
                                     + along_second * (k == second)
                                     for k in range(4))
                    add(filling, plaquette(position, first, second, fine_periods))
                    key = original_key(position, (first, second), fine_periods)
                    row_occurrences[key] += 1
                    fine_occurrences[key[:2]] += 1
                    filling_occurrences += 1
            assert curl == filling
            assert sum(row_occurrences.values()) == 729

            selected = Counter()
            unit_offset = tuple(int(k == second) for k in range(4))
            difference = Counter(complete_path(root, unit_offset, first, fine_periods))
            add(difference, complete_path(root, (0, 0, 0, 0), first, fine_periods), -1)
            for shift in range(3):
                position = translate(root, first, shift)
                selected[original_key(position, (first, second), fine_periods)] += 1
                add(difference, plaquette(position, first, second, fine_periods))
                selected_strip_occurrences += 1
            assert not difference
            assert all(count <= row_occurrences[key] for key, count in selected.items())
            edge_charges[(root, first)] += 1

            collapsed = Counter()
            for (position, direction, winding), coefficient in curl.items():
                add(collapsed, {(position, direction): coefficient})
                winding_directions.update(k for k, count in enumerate(winding) if count)
            formal_nonzero_rows += bool(curl)
            untwisted_zero_rows += not collapsed
            rows += 1

    fine_site_count = 1
    for value in fine_periods:
        fine_site_count *= value
    assert len(fine_occurrences) == 6 * fine_site_count
    assert set(fine_occurrences.values()) == {9}
    assert max(edge_charges.values()) == 3
    assert winding_directions == {0, 1, 2, 3}
    if coarse_periods == (1, 1, 1, 1):
        assert formal_nonzero_rows == untwisted_zero_rows == 6
    return {
        "coarse_periods": coarse_periods,
        "fine_periods": fine_periods,
        "complete_paths_at_distinct_lifted_roots": len(paths),
        "coarse_plaquette_rows": rows,
        "nonzero_formal_winding_rows": formal_nonzero_rows,
        "rows_zero_only_after_trivial_holonomy_substitution": untwisted_zero_rows,
        "filling_occurrences": filling_occurrences,
        "selected_strip_occurrences": selected_strip_occurrences,
        "original_fine_plaquette_columns": len(fine_occurrences),
        "column_occurrence_multiplicity": 9,
        "maximum_outgoing_edge_charge": 3,
        "winding_directions_checked": sorted(winding_directions),
    }


def main():
    checks = [check_quotient(periods) for periods in
              ((1, 1, 1, 1), (1, 2, 1, 2), (2, 2, 2, 2))]
    contraction = Fraction(486, 487)
    young = Fraction(1, 972)
    assert (1 + young) * contraction == Fraction(973, 974)
    assert (1 + young) * Fraction(8748, 487) == Fraction(8757, 487)
    assert (1 + 1 / young) * 24 == 23352
    assert 974 * Fraction(8757, 487) == 17514
    assert 974 * 23352 + 1 == 22744849
    assert 3408 * 22744849 == 77514445392
    assert 3408 * 17514 == 59687712
    assert Fraction(3, 8) - Fraction(1, 16) == Fraction(5, 16)
    assert Fraction(77514445392, 16) == 4844652837
    assert Fraction(59687712 * 16, 5) == Fraction(955003392, 5) < 4844652837
    data = Path(__file__).read_bytes()
    report = {
        "status": "PASS",
        "reviewer": "ChatGPT GPT-6 Astra Pro; quartic_full_space_review",
        "scope": "Exact complete cochain identities over formal integer deck translations; no spectral sampling or nonlinear inference.",
        "holonomy_scope": "Identities precede substitution of the commuting unitary adjoint holonomies of any flat periodic connection; every original fine edge and every occurrence is retained.",
        "quotients": checks,
        "total_coarse_curl_rows": sum(c["coarse_plaquette_rows"] for c in checks),
        "total_filling_occurrences": sum(c["filling_occurrences"] for c in checks),
        "source_normalizer_bound": "kappa >= 3*g^2/8 - g^4 >= 5*g^2/16 for 0 < g <= 1/4",
        "actual_scalar_weight_inverse_bound": "4844652837",
        "script_git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }
    destination = Path(__file__).with_name("dissipation_winding_review_certificate.json")
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "coarse_curl_rows": report["total_coarse_curl_rows"],
                      "filling_occurrences": report["total_filling_occurrences"],
                      "certificate": str(destination)}, indent=2))


if __name__ == "__main__":
    main()
