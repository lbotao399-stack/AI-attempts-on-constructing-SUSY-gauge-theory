#!/usr/bin/env python3
"""Exact finite controls for the conditional marked-response theorem.

This is not a test of the actual Wilson--Majorana chart supplier.
All arithmetic is Fraction/integer, including exterior signs and contacts.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial
from pathlib import Path
import json


# A key is (diagnostic square-free mark mask, exterior mask, J power).
# Exterior indices 0,1,2 are retained generators; 3,4,5 are odd tags.
# The finite control retains every coefficient up to J power two.
ONE = {(0, 0, 0): Q(1)}
ZERO = {}


def add(a, b):
    out = dict(a)
    for key, value in b.items():
        out[key] = out.get(key, Q(0)) + value
        if not out[key]:
            del out[key]
    return out


def scale(a, number):
    number = Q(number)
    return {key: value * number for key, value in a.items() if value * number}


def mul(a, b):
    out = {}
    for (ma, ea, ja), ca in a.items():
        for (mb, eb, jb), cb in b.items():
            if ma & mb or ea & eb or ja + jb > 2:
                continue
            inversions = sum((eb & ((1 << i) - 1)).bit_count()
                             for i in range(6) if ea & (1 << i))
            key = (ma | mb, ea | eb, ja + jb)
            out[key] = out.get(key, Q(0)) + ca * cb * (-1) ** inversions
    return {key: value for key, value in out.items() if value}


def product(polynomials):
    out = ONE
    for poly in polynomials:
        out = mul(out, poly)
    return out


def mark(a, index):
    bit = 1 << index
    assert all(not (key[0] & bit) for key in a)
    return {(m | bit, e, j): c for (m, e, j), c in a.items()}


def coefficient(a, mark_mask):
    return {(0, e, j): c for (m, e, j), c in a.items() if m == mark_mask}


def log_unit(a, mark_count):
    assert coefficient(a, 0) == ONE
    rest = add(a, scale(ONE, -1))
    out, power = {}, ONE
    for n in range(1, mark_count + 1):
        power = mul(power, rest)
        out = add(out, scale(power, Q((-1) ** (n + 1), n)))
    assert not mul(power, rest)
    return out


def complete_norm(a):
    # Values of the inherited generic weights in this finite control only.
    return sum(abs(c) * 2 ** (e & 7).bit_count()
               * 3 ** (e >> 3).bit_count() * 5 ** j
               for (_, e, j), c in a.items())


def serial(a):
    return [[m, e, j, str(c)] for (m, e, j), c in sorted(a.items())]


@lru_cache(None)
def partitions(mask):
    if mask == 0:
        return ((),)
    first = mask & -mask
    others = mask ^ first
    out = []
    block_rest = others
    while True:
        block = block_rest | first
        for tail in partitions(mask ^ block):
            out.append((block,) + tail)
        if block_rest == 0:
            break
        block_rest = (block_rest - 1) & others
    return tuple(out)


def compatible(mask):
    return not (mask & 2 and mask & 5)


CONFIGURATIONS = tuple(mask for mask in range(8) if compatible(mask))
WEIGHTS = (Q(1, 64), Q(1, 32), Q(1, 128))


def configuration_weight(mask, weights=WEIGHTS):
    out = Q(1)
    for site in range(3):
        if mask & (1 << site):
            out *= weights[site]
    return out


PARTITION = sum(configuration_weight(mask) for mask in CONFIGURATIONS)


def actual_observables(site_coefficients, mask):
    out = []
    for coefficients in site_coefficients:
        value = {}
        for site in range(3):
            if mask & (1 << site):
                value = add(value, coefficients[site])
        out.append(value)
    return out


def normalized_moment(site_coefficients, subset):
    out = {}
    for mask in CONFIGURATIONS:
        values = actual_observables(site_coefficients, mask)
        term = product(values[j] for j in range(len(values))
                       if subset & (1 << j))
        out = add(out, scale(term, configuration_weight(mask) / PARTITION))
    return out


def gas_marked(site_coefficients):
    activities = []
    for site in range(3):
        activity = scale(ONE, WEIGHTS[site])
        for j, coefficients in enumerate(site_coefficients):
            activity = mul(activity, add(ONE, mark(coefficients[site], j)))
        activities.append(activity)
    return add(add(add(ONE, activities[0]), activities[1]),
               add(activities[2], mul(activities[0], activities[2])))


def compare_gas_and_cumulants(site_coefficients):
    count = len(site_coefficients)
    gas = gas_marked(site_coefficients)
    direct = {}
    for mask in CONFIGURATIONS:
        values = actual_observables(site_coefficients, mask)
        exponential = product(add(ONE, mark(value, j))
                              for j, value in enumerate(values))
        direct = add(direct, scale(exponential, configuration_weight(mask)))
    assert gas == direct
    connected = log_unit(scale(gas, 1 / PARTITION), count)
    checked = 0
    for subset in range(1, 1 << count):
        partition_sum = {}
        for blocks in partitions(subset):
            term = product(normalized_moment(site_coefficients, block)
                           for block in blocks)
            partition_sum = add(partition_sum, scale(
                term, (-1) ** (len(blocks) - 1) * factorial(len(blocks) - 1)))
        assert coefficient(connected, subset) == partition_sum
        checked += 1
    for row in site_coefficients:
        for a in row:
            for other in site_coefficients:
                for b in other:
                    assert complete_norm(mul(a, b)) <= complete_norm(a) * complete_norm(b)
    return {
        "mark_count": count,
        "all_nonempty_subsets_checked": checked,
        "normalized_mgf_terms": len(scale(gas, 1 / PARTITION)),
        "connected_terms": len(connected),
        "top_cumulant_all_coefficients": serial(coefficient(connected, (1 << count) - 1)),
    }


def conflict(a, b):
    return a == b or abs(a - b) == 1


@lru_cache(None)
def connected_sign(labels):
    n = len(labels)
    result = 0
    for blocks in partitions((1 << n) - 1):
        independent = True
        for block in blocks:
            vertices = [i for i in range(n) if block & (1 << i)]
            if any(conflict(labels[i], labels[j])
                   for k, i in enumerate(vertices) for j in vertices[k + 1:]):
                independent = False
                break
        if independent:
            result += (-1) ** (len(blocks) - 1) * factorial(len(blocks) - 1)
    return result


def scalar_poly_mul(a, b, degree):
    out = [Q(0)] * (degree + 1)
    for i, av in enumerate(a):
        for j, bv in enumerate(b):
            if i + j <= degree:
                out[i + j] += av * bv
    return out


def repeated_occurrence_checks():
    degree = 8
    rest = [Q(0), sum(WEIGHTS), WEIGHTS[0] * WEIGHTS[2]]
    power = [Q(1)]
    exact_log = [Q(0)] * (degree + 1)
    for n in range(1, degree + 1):
        power = scalar_poly_mul(power, rest, degree)
        for j, coefficient_ in enumerate(power):
            exact_log[j] += Q((-1) ** (n + 1), n) * coefficient_
    checks = []
    for n in range(1, degree + 1):
        cluster = Q(0)
        for labels in combinations_with_replacement(range(3), n):
            multiplicities = [labels.count(j) for j in range(3)]
            weight = Q(connected_sign(labels))
            for j in range(3):
                weight *= WEIGHTS[j] ** multiplicities[j] / factorial(multiplicities[j])
            cluster += weight
        assert cluster == exact_log[n]
        checks.append(str(cluster))
    assert connected_sign((0, 0, 0, 0)) == -factorial(3)
    return {"maximum_occurrences": degree, "exact_log_coefficients": checks,
            "same_label_four_occurrences": -factorial(3)}


def response_constant_checks():
    results = []
    for count in range(1, 9):
        unmarked = Q(1, 32)
        marked = [Q(j + 1, 1024) for j in range(count)]
        c = Q(4)
        linear = {}
        for j, value in enumerate(marked):
            linear = add(linear, mark(scale(ONE, value), j))
        denominator_inverse = {}
        power = ONE
        for n in range(count + 1):
            denominator_inverse = add(denominator_inverse, scale(
                power, c ** n / (1 - c * unmarked) ** (n + 1)))
            power = mul(power, linear)
        numerator = add(scale(ONE, unmarked), linear)
        coefficient_ = coefficient(mul(numerator, denominator_inverse), (1 << count) - 1)
        expected = Q(factorial(count)) * c ** (count - 1)
        expected /= (1 - c * unmarked) ** (count + 1)
        for value in marked:
            expected *= value
        assert coefficient_ == scale(ONE, expected)
        results.append(str(expected))
    for block in (0, 1, 2, 5):
        for delta in (Q(1), Q(3, 2)):
            c = 4 * Q((2 * block + 1) ** 4) / delta
            unmarked = delta / (16 * (2 * block + 1) ** 4)
            marked = unmarked
            assert c * unmarked == Q(1, 4)
            assert c * (unmarked + marked) == Q(1, 2)
            difference = ((unmarked + marked) / (1 - c * (unmarked + marked))
                          - unmarked / (1 - c * unmarked))
            assert difference == Q(8, 3) * marked
    return {"mixed_response_orders": list(range(1, 9)),
            "exact_mixed_response_coefficients": results,
            "strict_reserve_cases": 8,
            "unmarked_ratio": "1/4", "deformed_ratio": "1/2",
            "exact_boundary_lipschitz_constant": "8/3"}


def negative_controls():
    mean_first = sum(configuration_weight(s) for s in CONFIGURATIONS if s & 1) / PARTITION
    mean_second = sum(configuration_weight(s) for s in CONFIGURATIONS if s & 2) / PARTITION
    joint = sum(configuration_weight(s) for s in CONFIGURATIONS if s & 1 and s & 2) / PARTITION
    covariance = joint - mean_first * mean_second
    assert covariance != joint
    w = Q(1, 7)
    full = scale(product([add(ONE, mark(ONE, 0)), add(ONE, mark(ONE, 1))]), w)
    affine = add(scale(ONE, w), add(mark(scale(ONE, w), 0), mark(scale(ONE, w), 1)))
    full_log = log_unit(scale(add(ONE, full), 1 / (1 + w)), 2)
    affine_log = log_unit(scale(add(ONE, affine), 1 / (1 + w)), 2)
    actual = coefficient(full_log, 3)
    omitted = coefficient(affine_log, 3)
    assert actual == scale(ONE, w / (1 + w) ** 2)
    assert omitted == scale(ONE, -w ** 2 / (1 + w) ** 2)
    assert actual != omitted
    return {
        "omitted_normalized_denominator_detected": True,
        "actual_covariance": str(covariance),
        "incorrect_uncentered_moment": str(joint),
        "omitted_same_activity_mixed_contact_detected": True,
        "actual_mixed_log_coefficient": serial(actual),
        "incorrect_affine_mixed_log_coefficient": serial(omitted),
    }


def certificate():
    scalar_coefficients = [
        [ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE],
        [ONE, ZERO, ONE], [scale(ONE, 2), ONE, ONE],
        [ONE, scale(ONE, -2), scale(ONE, 3)],
    ]
    exterior = lambda a, b, j=0: {(0, (1 << a) | (1 << b), j): Q(1)}
    complete_coefficients = [
        [add(ONE, exterior(0, 1)), exterior(2, 3), ZERO],
        [ZERO, add(ONE, exterior(4, 5, 1)), exterior(0, 3)],
        [exterior(2, 5, 2), ZERO, add(ONE, exterior(1, 4))],
    ]
    return {
        "schema_version": 1,
        "task": "cliff40-10",
        "arithmetic": "exact integers and fractions; no floating point",
        "finite_model": "three-label hard-core path with all repeated logarithm occurrences",
        "partition_function": str(PARTITION),
        "scalar_marked_cumulants": compare_gas_and_cumulants(scalar_coefficients),
        "complete_even_source_cumulants": compare_gas_and_cumulants(complete_coefficients),
        "repeated_occurrences": repeated_occurrence_checks(),
        "response_constants": response_constant_checks(),
        "negative_controls": negative_controls(),
        "excluded_claims": [
            "No actual Wilson--Majorana source-stable chart identity is checked.",
            "No cutoff, volume, all-depth or continuum claim follows from these finite checks.",
            "No Lean theorem is introduced or replayed.",
        ],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("marked_response_certificate.json"))
    args = parser.parse_args()
    text = json.dumps(certificate(), indent=2, sort_keys=True) + "\n"
    if args.check:
        assert args.output.read_text() == text, "certificate differs from exact replay"
        print("PASS: exact marked-response certificate matches")
    else:
        args.output.write_text(text)
        print(f"PASS: wrote {args.output.name}")


if __name__ == "__main__":
    main()
