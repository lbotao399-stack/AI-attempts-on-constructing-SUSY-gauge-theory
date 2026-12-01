#!/usr/bin/env python3
"""Exact finite controls for the October even-exterior cluster extension.

Author: ChatGPT, GPT-6 Astra Pro, coordinating agent; Li Botao operator.
Only Python integer and Fraction arithmetic enters the checks. The finite
models are exterior-algebra controls, not a Wilson conditional measure.
The analytic theorem, physical supplier and scale-uniform claims are
separately stated in gauge/. No physical field is removed by this program.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import cache
import gzip
import hashlib
import itertools
import json
from math import comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORDER = 6
TAGS = 12
ONE = {0: Fraction(1)}


def clean(a):
    return {k: v for k, v in a.items() if v}


def add(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fraction()) + v
    return clean(out)


def scale(a, c):
    return clean({k: c * v for k, v in a.items()})


@cache
def sign(a, b):
    if a & b:
        return 0
    parity = 0
    while a:
        bit = a & -a
        parity ^= (b & (bit - 1)).bit_count() & 1
        a ^= bit
    return -1 if parity else 1


def wedge(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            s = sign(i, j)
            if s:
                key = i | j
                out[key] = out.get(key, Fraction()) + s * x * y
    return clean(out)


def ser_add(a, b):
    return [add(x, y) for x, y in zip(a, b)]


def ser_scale(a, c):
    return [scale(x, c) for x in a]


def ser_mul(a, b):
    out = [{} for _ in range(ORDER + 1)]
    for i, x in enumerate(a):
        if x:
            for j in range(ORDER + 1 - i):
                if b[j]:
                    out[i + j] = add(out[i + j], wedge(x, b[j]))
    return out


def ser_log(a):
    assert a[0] == ONE
    b = [dict(x) for x in a]
    b[0] = {}
    power = [ONE] + [{} for _ in range(ORDER)]
    out = [{} for _ in range(ORDER + 1)]
    for k in range(1, ORDER + 1):
        power = ser_mul(power, b)
        out = ser_add(out, ser_scale(power, Fraction((-1) ** (k + 1), k)))
    return out


def ser_exp(a):
    assert not a[0]
    power = [ONE] + [{} for _ in range(ORDER)]
    out = [ONE] + [{} for _ in range(ORDER)]
    for k in range(1, ORDER + 1):
        power = ser_mul(power, a)
        out = ser_add(out, ser_scale(power, Fraction(1, factorial(k))))
    return out


def ser_inv(a):
    assert a[0] == ONE
    out = [ONE]
    for k in range(1, ORDER + 1):
        value = {}
        for j in range(1, k + 1):
            value = add(value, wedge(a[j], out[k - j]))
        out.append(scale(value, -1))
    return out


def compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, length - 1):
                yield (first,) + rest


def graph_edges(n, code):
    return {(i, j) for bit, (i, j) in enumerate(itertools.combinations(range(n), 2))
            if code >> bit & 1}


@cache
def connected_weight(n, code):
    """Independent component recurrence for sum of signed connected subgraphs."""
    if n == 1:
        return 1
    edges = graph_edges(n, code)
    full = (1 << n) - 1
    independent = [all(not (s >> i & 1 and s >> j & 1) for i, j in edges)
                   for s in range(full + 1)]
    values = [0] * (full + 1)
    for size in range(1, n + 1):
        for subset in range(1, full + 1):
            if subset.bit_count() != size:
                continue
            root = subset & -subset
            value = int(independent[subset])
            proper = (subset - 1) & subset
            while proper:
                if proper & root and independent[subset ^ proper]:
                    value -= values[proper]
                proper = (proper - 1) & subset
            values[subset] = value
    return values[full]


def occurrence_weight(labels, edges):
    code = 0
    for bit, (i, j) in enumerate(itertools.combinations(range(len(labels)), 2)):
        a, b = labels[i], labels[j]
        if a == b or (min(a, b), max(a, b)) in edges:
            code |= 1 << bit
    return connected_weight(len(labels), code)


def activity(i):
    a = {0: Fraction((-1) ** i, 17 + i)}
    pairs = [(2 * i, 2 * i + 1), ((2 * i + 8) % TAGS, (2 * i + 9) % TAGS)]
    for j, pair in enumerate(pairs):
        a = add(a, {sum(1 << x for x in pair): Fraction((-1) ** j, i + j + 2)})
    indices = {2 * i, 2 * i + 1, (2 * i + 4) % TAGS, (2 * i + 5) % TAGS}
    a = add(a, {sum(1 << x for x in indices): Fraction(1, i + 5)})
    assert all(k.bit_count() % 2 == 0 for k in a)
    return a


def hardcore_gas(activities, edges):
    out = [{} for _ in range(ORDER + 1)]
    n = len(activities)
    for subset in range(1 << n):
        if any(subset >> i & 1 and subset >> j & 1 for i, j in edges):
            continue
        value = ONE
        for i in range(n):
            if subset >> i & 1:
                value = wedge(value, activities[i])
        degree = subset.bit_count()
        out[degree] = add(out[degree], value)
    return out


def cluster_log(activities, edges):
    powers = []
    for a in activities:
        row = [ONE]
        for _ in range(ORDER):
            row.append(wedge(row[-1], a))
        powers.append(row)
    out = [{} for _ in range(ORDER + 1)]
    repeated = 0
    for k in range(1, ORDER + 1):
        for counts in compositions(k, len(activities)):
            labels = tuple(i for i, count in enumerate(counts) for _ in range(count))
            coefficient = occurrence_weight(labels, edges)
            denominator = 1
            value = ONE
            for i, count in enumerate(counts):
                denominator *= factorial(count)
                value = wedge(value, powers[i][count])
            out[k] = add(out[k], scale(value, Fraction(coefficient, denominator)))
            repeated += int(max(counts) > 1)
    return out, repeated


def encode(poly):
    return [[k, str(v.numerator), str(v.denominator)] for k, v in sorted(poly.items())]


def exterior_checks():
    # Complete basis, not just coefficients appearing in the graph examples.
    count = 0
    for mask in range(1 << TAGS):
        indices = [i for i in range(TAGS) if mask >> i & 1]
        for generator in range(TAGS):
            expected = 0 if generator in indices else (-1) ** sum(i > generator for i in indices)
            assert sign(mask, 1 << generator) == expected
            count += 1
    for n in range(1, ORDER + 1):
        complete = (1 << comb(n, 2)) - 1
        assert connected_weight(n, complete) == (-1) ** (n - 1) * factorial(n - 1)
        assert connected_weight(n, 0) == int(n == 1)
    # A dense quadratic element of the complete twelve-generator algebra.
    dense = {(1 << i) | (1 << j): Fraction(((i + 2) ** 3 * (j + 3) ** 2) % 101 - 50, 128)
             for i in range(TAGS) for j in range(i + 1, TAGS)}
    power = ONE
    logarithm = {}
    powers = []
    for k in range(1, TAGS // 2 + 1):
        power = wedge(power, dense)
        powers.append(len(power))
        logarithm = add(logarithm, scale(power, Fraction((-1) ** (k + 1), k)))
    assert power.get((1 << TAGS) - 1)
    assert not wedge(power, dense)
    value, power = ONE, ONE
    for k in range(1, TAGS // 2 + 1):
        power = wedge(power, logarithm)
        value = add(value, scale(power, Fraction(1, factorial(k))))
    assert value == add(ONE, dense)
    return {"basis_generator_checks": count, "dense_power_nonzero_coefficients": powers,
            "dense_log_coefficients": len(logarithm), "full_saturation_nonzero": True}, encode(logarithm)


def p_add(a, b):
    return add(a, b)


def p_mul(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            key = tuple(u + v for u, v in zip(i, j))
            out[key] = out.get(key, Fraction()) + x * y
    return clean(out)


def derivative(poly, axis):
    # Left multiplication by exp(i t sigma_axis / 2), on full SU(2) quaternion coordinates.
    fields = [((1, -1), (0, 1), (3, 1), (2, -1)),
              ((2, -1), (3, -1), (0, 1), (1, 1)),
              ((3, -1), (2, 1), (1, -1), (0, 1))]
    out = {}
    for powers, coefficient in poly.items():
        for variable, degree in enumerate(powers):
            if degree:
                target, s = fields[axis][variable]
                new = list(powers)
                new[variable] -= 1
                new[target] += 1
                key = tuple(new)
                out[key] = out.get(key, Fraction()) + coefficient * degree * Fraction(s, 2)
    return clean(out)


def ordered_jet_checks():
    f = {(2, 0, 0, 0): Fraction(1), (0, 1, 1, 0): Fraction(2), (0, 0, 0, 1): Fraction(-3)}
    g = {(1, 0, 0, 2): Fraction(2), (0, 2, 1, 0): Fraction(-1), (0, 0, 1, 0): Fraction(5)}
    fg = p_mul(f, g)
    words = [word for j in range(ORDER + 1) for word in itertools.product(range(3), repeat=j)]
    jets = []
    for poly in (f, g, fg):
        data = {(): poly}
        for word in words[1:]:
            data[word] = derivative(data[word[1:]], word[0])
        jets.append(data)
    unshuffles = 0
    for word in words:
        rhs = {}
        for subset in range(1 << len(word)):
            left = tuple(a for i, a in enumerate(word) if subset >> i & 1)
            right = tuple(a for i, a in enumerate(word) if not (subset >> i & 1))
            rhs = p_add(rhs, p_mul(jets[0][left], jets[1][right]))
            unshuffles += 1
        assert rhs == jets[2][word], word
    coordinates = [{tuple(int(i == j) for i in range(4)): Fraction(1)} for j in range(4)]
    for poly in coordinates + [f, g, fg]:
        bracket = p_add(derivative(derivative(poly, 1), 0), scale(derivative(derivative(poly, 0), 1), -1))
        assert bracket == derivative(poly, 2)
    assert derivative(derivative(f, 1), 0) != derivative(derivative(f, 0), 1)
    norms = []
    for data in jets:
        by_order = [max(sum(abs(v) for v in data[word].values())
                        for word in words if len(word) == j) for j in range(ORDER + 1)]
        norms.append(sum(Fraction(1, factorial(j)) * value for j, value in enumerate(by_order)))
    assert norms[2] <= norms[0] * norms[1]
    return {"ordered_words": len(words), "ordered_unshuffles": unshuffles,
            "noncommuting_derivations": True, "bracket_checks": 7,
            "factorial_jet_norms": [str(x) for x in norms],
            "exact_submultiplicativity_margin": str(norms[0] * norms[1] - norms[2])}


def support_reserve_checks():
    # Exact formal-series proof certificate: (1-t)^5 sum (2n+1)^4 t^n.
    numerator = [sum((-1) ** j * comb(5, j) * (2 * (n - j) + 1) ** 4
                     for j in range(n + 1)) for n in range(5)]
    assert numerator == [1, 76, 230, 76, 1]
    # For every n >= 5 the remaining coefficient is a polynomial in n.
    # These are ALL five coefficients of that polynomial, not sampled n.
    tail_polynomial = [comb(4, k) * 2 ** k *
                       sum((-1) ** j * comb(5, j) * (1 - 2 * j) ** (4 - k)
                           for j in range(6)) for k in range(5)]
    assert tail_polynomial == [0] * 5
    # Repetition and signed cancellation are substantive, independently tested.
    assert connected_weight(3, 7) == 2
    unsigned_connected_triangle_count = 4
    assert abs(connected_weight(3, 7)) != unsigned_connected_triangle_count
    a = activity(0)
    gas = hardcore_gas([a], set())
    assert ser_log(gas)[2] == scale(wedge(a, a), Fraction(-1, 2))
    assert ser_log(gas)[2] != scale(wedge(a, a), -1)
    return {"origin_to_hit_generating_numerator": numerator,
            "all_coefficients_of_tail_polynomial": tail_polynomial,
            "signed_triangle_weight": 2, "unsigned_connected_triangle_count": 4,
            "omitting_repeated_occurrence_factorial_fails": True}


def run():
    exterior, dense = exterior_checks()
    tables = {"dense_twelve_generator_log": dense, "models": []}
    model_count = coefficient_count = repeated_count = source_count = 0
    for n in range(1, 5):
        activities = [activity(i) for i in range(n)]
        for code in range(1 << comb(n, 2)):
            edges = graph_edges(n, code)
            gas = hardcore_gas(activities, edges)
            direct = ser_log(gas)
            clusters, repeats = cluster_log(activities, edges)
            assert direct == clusters, (n, code)
            assert ser_exp(direct) == gas
            scalar = [{0: p[0]} if p.get(0) else {} for p in gas]
            scalar_log = ser_log(scalar)
            soul_log = ser_add(direct, ser_scale(scalar_log, -1))
            ratio = ser_mul(gas, ser_inv(scalar))
            assert ser_exp(soul_log) == ratio
            assert all(not p.get(0) for p in soul_log)
            model_count += 1
            coefficient_count += sum(len(p) for p in direct)
            source_count += sum(len(p) for p in ratio)
            repeated_count += repeats
            tables["models"].append({"labels": n, "conflict_graph": code,
                "log_coefficients_by_order": [encode(p) for p in direct],
                "normalized_coefficients_by_order": [encode(p) for p in ratio]})
    jets = ordered_jet_checks()
    reserves = support_reserve_checks()
    raw = (json.dumps(tables, sort_keys=True, separators=(",", ":")) + "\n").encode()
    packed = gzip.compress(raw, compresslevel=9, mtime=0)
    certificate = {
        "schema_version": 1,
        "author": "ChatGPT, GPT-6 Astra Pro, coordinating agent; operator Li Botao",
        "arithmetic": "integers and fractions only",
        "scope": "Finite even-exterior algebra identities, complete normalized coefficients through formal order six, full twelve-generator dense saturation, and ordered SU(2) gauge-derivative identities. No physical conditional-measure bound, infinite expansion, or milestone credit is certified.",
        "source_inputs": {"canonical": "82be13a88f2fc0b8f30fa39f2201da0fc538b63f", "october_archive": "3456e5e75cf8d4cd558955a5c7638fba2d68f464", "cluster_reproduction": "42404cfdde804e3fbac854066dbb43e9c1c7cae3"},
        "formal_order": ORDER, "exterior_generators": TAGS,
        "hard_core_graphs": model_count, "nonzero_log_coefficients": coefficient_count,
        "nonzero_normalized_coefficients": source_count,
        "repeated_occurrence_multisets": repeated_count,
        "exterior_checks": exterior, "ordered_jet_checks": jets,
        "support_reserve_checks": reserves,
        "complete_tables_sha256": hashlib.sha256(raw).hexdigest(),
        "compressed_tables_sha256": hashlib.sha256(packed).hexdigest(),
        "status": "passed"}
    return (json.dumps(certificate, indent=2, sort_keys=True) + "\n").encode(), packed


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Compare complete replay bytes to committed outputs.")
    parser.add_argument("--output-directory", type=Path, default=HERE)
    args = parser.parse_args()
    certificate, tables = run()
    paths = [(args.output_directory / "grassmann_cluster_certificate.json", certificate),
             (args.output_directory / "grassmann_cluster_tables.json.gz", tables)]
    for path, content in paths:
        if args.check:
            assert path.read_bytes() == content, f"Replay differs: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
    print(certificate.decode(), end="")


if __name__ == "__main__":
    main()
