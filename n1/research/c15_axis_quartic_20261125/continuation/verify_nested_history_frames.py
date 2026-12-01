#!/usr/bin/env python3
"""Independent exact two-level, full-link nested-gauge-frame check.

The finite fields take noncommuting SU(2) quaternion-group values. This tests
frame compatibility and exact reconstruction on every 9^4 and 3^4 link; it
does not replace any compact integral or assert a gauge-volume estimate.
"""

from itertools import product
from pathlib import Path
import hashlib
import json

IDENTITY = (1, 0, 0, 0)
UNITS = (IDENTITY, (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def inverse(value):
    return (value[0], -value[1], -value[2], -value[3])


def chord_squared(left, right):
    return sum((x-y)**2 for x, y in zip(left, right))


def advance(site, direction, period):
    result = list(site)
    result[direction] = (result[direction]+1) % period
    return tuple(result)


def sites(period):
    return list(product(range(period), repeat=4))


def forest_edge(site, direction):
    return site[direction] % 3 < 2 and all(site[axis] % 3 == 0 for axis in range(direction+1, 4))


def sample(site, direction, salt):
    number = sum((axis+1)*value+(axis+3)*value**2 for axis, value in enumerate(site))
    value = UNITS[(number+direction+salt) % 4]
    sign = -1 if (number+3*direction+salt) % 3 == 0 else 1
    return tuple(sign*coordinate for coordinate in value)


def staircase_link(parent, site, direction):
    if site[direction] % 3 < 2:
        return IDENTITY
    return parent[(tuple(value//3 for value in site), direction)]


def child_field(parent, period, salt):
    relative = {}
    field = {}
    for site in sites(period):
        for direction in range(4):
            residual = IDENTITY if forest_edge(site, direction) else sample(site, direction, salt)
            relative[(site, direction)] = residual
            field[(site, direction)] = multiply(staircase_link(parent, site, direction), residual)
    return field, relative


def gauge_transform(field, gauge, period):
    return {
        (site, direction): multiply(multiply(gauge[site], field[(site, direction)]), inverse(gauge[advance(site, direction, period)]))
        for site in sites(period) for direction in range(4)
    }


def lifted_gauge(parent_gauge, period):
    return {site: parent_gauge[tuple(value//3 for value in site)] for site in sites(period)}


def forest_frame(field, period):
    frame = {}
    for target in sites(period):
        current = tuple(3*(value//3) for value in target)
        value = IDENTITY
        for direction in range(4):
            for unused in range(target[direction] % 3):
                value = multiply(value, field[(current, direction)])
                current = advance(current, direction, period)
        assert current == target
        frame[target] = value
    return frame


def main():
    terminal_site = (0, 0, 0, 0)
    terminal_values = [IDENTITY, (0, 0, 0, 1), (-1, 0, 0, 0), (0, 0, 0, -1)]
    terminal = {(terminal_site, direction): terminal_values[direction] for direction in range(4)}
    assert all(multiply(a, b) == multiply(b, a) for a in terminal_values for b in terminal_values)
    middle, middle_relative = child_field(terminal, 3, 7)
    fine, fine_relative = child_field(middle, 9, 11)

    nested_staircase = {}
    middle_staircase = {(site, direction): staircase_link(terminal, site, direction) for site in sites(3) for direction in range(4)}
    ancestor_counts = {0: 0, 1: 0, 2: 0}
    for site in sites(9):
        for direction in range(4):
            base = staircase_link(middle_staircase, site, direction)
            nested_staircase[(site, direction)] = base
            factors = []
            if site[direction] % 3 == 2:
                factors.append(middle_relative[(tuple(value//3 for value in site), direction)])
            factors.append(fine_relative[(site, direction)])
            value = base
            for factor in factors:
                value = multiply(value, factor)
            assert value == fine[(site, direction)]
            ancestor_counts[len(factors)] += 1
            # Squared two-factor telescoping/Cauchy bound; identity factors
            # remain in the calculation rather than changing the field space.
            assert chord_squared(value, base) <= len(factors) * sum(chord_squared(factor, IDENTITY) for factor in factors)

    # Arbitrary gauges on each level, anchored only at that level's cell roots.
    middle_gauge = {site: IDENTITY if site == terminal_site else sample(site, 2, 17) for site in sites(3)}
    fine_gauge = {site: IDENTITY if all(value % 3 == 0 for value in site) else sample(site, 1, 23) for site in sites(9)}
    lifted_middle_gauge = lifted_gauge(middle_gauge, 9)
    composed_fine_gauge = {site: multiply(fine_gauge[site], lifted_middle_gauge[site]) for site in sites(9)}
    transformed_middle = gauge_transform(middle, middle_gauge, 3)
    transformed_fine = gauge_transform(fine, composed_fine_gauge, 9)

    first_frame = forest_frame(transformed_fine, 9)
    assert all(first_frame[site] == inverse(fine_gauge[site]) for site in sites(9))
    fine_after_first_frame = gauge_transform(transformed_fine, first_frame, 9)
    assert fine_after_first_frame == gauge_transform(fine, lifted_middle_gauge, 9)

    # The parent's gauge changes child residuals by right-endpoint conjugation.
    residual_checks = 0
    for site in sites(9):
        for direction in range(4):
            residual = multiply(inverse(staircase_link(transformed_middle, site, direction)), fine_after_first_frame[(site, direction)])
            right_cell = tuple(value//3 for value in advance(site, direction, 9))
            expected = multiply(multiply(middle_gauge[right_cell], fine_relative[(site, direction)]), inverse(middle_gauge[right_cell]))
            assert residual == expected
            assert chord_squared(residual, IDENTITY) == chord_squared(fine_relative[(site, direction)], IDENTITY)
            residual_checks += 1

    second_frame = forest_frame(transformed_middle, 3)
    assert all(second_frame[site] == inverse(middle_gauge[site]) for site in sites(3))
    assert second_frame[terminal_site] == IDENTITY
    restored_middle = gauge_transform(transformed_middle, second_frame, 3)
    restored_fine = gauge_transform(fine_after_first_frame, lifted_gauge(second_frame, 9), 9)
    assert restored_middle == middle
    assert restored_fine == fine
    for field, period in [(restored_middle, 3), (restored_fine, 9)]:
        assert all(field[(site, direction)] == IDENTITY for site in sites(period) for direction in range(4) if forest_edge(site, direction))

    report = {
        "status": "passed",
        "human_operator": "Li Botao",
        "ai_reviewer": "ChatGPT, GPT-6 Astra Pro; /root/quartic_full_space_review",
        "scope": "Exact finite complete nested gauge-frame reconstruction; no integration or uniformity claim",
        "fine_links_checked": len(fine),
        "intermediate_links_checked": len(middle),
        "terminal_links_retained": len(terminal),
        "fine_right_endpoint_conjugation_checks": residual_checks,
        "fine_forest_links": sum(forest_edge(site, direction) for site in sites(9) for direction in range(4)),
        "intermediate_forest_links": sum(forest_edge(site, direction) for site in sites(3) for direction in range(4)),
        "ancestor_factors_per_fine_link": ancestor_counts,
        "all_level_gauge_frames_recovered_exactly": True,
        "terminal_field_preserved_exactly": True,
        "noncommuting_relative_links_used": True,
        "all_original_links_and_holonomies_kept": True,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    Path(__file__).with_name("nested_history_frames_certificate.json").write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
