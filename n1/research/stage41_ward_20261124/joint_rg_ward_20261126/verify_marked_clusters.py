#!/usr/bin/env python3
"""Exact finite marked-source controls; no physical-measure certificate."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import importlib.util
from itertools import combinations
import json
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
VENDOR = HERE / "vendor" / "verify_grassmann_clusters.py"
SPEC = importlib.util.spec_from_file_location("original_w5_cluster_verifier", VENDOR)
w5 = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(w5)
INTERNAL_MASK = (1 << 12) - 1


def ordered_monomial(indices, value):
    out = {0: value}
    for index in indices:
        out = w5.wedge(out, {1 << index: Fraction(1)})
    return out


def mark(i):
    """Every source spinor tag, linear/cubic/fifth-degree and source contacts."""
    out = {}
    for a in range(4):
        start = (4 * i + a) % 12
        for degree in (1, 3, 5):
            indices = [12 + a] + [(start + j) % 12 for j in range(degree)]
            term = ordered_monomial(
                indices, Fraction((-1) ** (i + a + degree), 23 + i + a + degree)
            )
            out = w5.add(out, term)
        out = w5.add(
            out,
            ordered_monomial(
                [12 + a, 12 + (a + 1) % 4], Fraction(a + 1, 37 + 3 * i + a)
            ),
        )
    assert out
    assert all(mask.bit_count() % 2 == 0 for mask in out)
    return out


def marked_gas(activities, marks, edges):
    """Differentiate the finite compatible-set gas directly."""
    out = [{} for _ in range(w5.ORDER + 1)]
    for subset in range(1 << len(activities)):
        if any(subset >> i & 1 and subset >> j & 1 for i, j in edges):
            continue
        selected = [i for i in range(len(activities)) if subset >> i & 1]
        for chosen in selected:
            term = w5.ONE
            for i in selected:
                term = w5.wedge(term, marks[i] if i == chosen else activities[i])
            out[len(selected)] = w5.add(out[len(selected)], term)
    return out


def marked_log(activities, marks, edges, allow_repeats=True):
    """Independent signed connected-occurrence formula, with one mark."""
    powers, marked_powers = [], []
    for activity, derivative in zip(activities, marks):
        row = [w5.ONE]
        drow = [{}]
        for n in range(w5.ORDER):
            drow.append(w5.add(w5.wedge(drow[n], activity),
                              w5.wedge(row[n], derivative)))
            row.append(w5.wedge(row[n], activity))
        powers.append(row)
        marked_powers.append(drow)
    out = [{} for _ in range(w5.ORDER + 1)]
    repeated = 0
    for degree in range(1, w5.ORDER + 1):
        for counts in w5.compositions(degree, len(activities)):
            if not allow_repeats and max(counts) > 1:
                continue
            labels = tuple(i for i, count in enumerate(counts) for _ in range(count))
            coefficient = w5.occurrence_weight(labels, edges)
            if not coefficient:
                continue
            denominator = 1
            for count in counts:
                denominator *= factorial(count)
            derivative = {}
            for chosen, count in enumerate(counts):
                if not count:
                    continue
                term = w5.ONE
                for i, exponent in enumerate(counts):
                    term = w5.wedge(
                        term,
                        marked_powers[i][exponent] if i == chosen else powers[i][exponent],
                    )
                derivative = w5.add(derivative, term)
            out[degree] = w5.add(
                out[degree], w5.scale(derivative, Fraction(coefficient, denominator))
            )
            repeated += max(counts) > 1
    return out, repeated


def tail(q, m):
    if q == 0:
        return Fraction(1) if m == 0 else Fraction(0)
    return q ** m * ((m + 1) - m * q) / (1 - q) ** 2


def run():
    vendor_bytes = VENDOR.read_bytes()
    vendor_blob = hashlib.sha1(
        b"blob " + str(len(vendor_bytes)).encode() + b"\0" + vendor_bytes
    ).hexdigest()
    assert vendor_blob == "b4a3b176bf27687deb52b9a856b5b761947fc670"
    activities = [w5.activity(i) for i in range(3)]
    marks = [mark(i) for i in range(3)]
    internal_seen = 0
    source_seen = 0
    for polynomial in activities + marks:
        for mask in polynomial:
            internal_seen |= mask & INTERNAL_MASK
            source_seen |= mask & ~INTERNAL_MASK
    assert internal_seen == INTERNAL_MASK
    assert source_seen == ((1 << 16) - 1) ^ INTERNAL_MASK

    models = []
    coefficient_count = 0
    repeated_count = 0
    missing_contact_failures = 0
    missing_repeat_failures = 0
    full_saturation_seen = False
    for code in range(1 << len(list(combinations(range(3), 2)))):
        edges = w5.graph_edges(3, code)
        gas = w5.hardcore_gas(activities, edges)
        gas_derivative = marked_gas(activities, marks, edges)
        direct = w5.ser_mul(w5.ser_inv(gas), gas_derivative)
        connected, repeated = marked_log(activities, marks, edges)
        assert direct == connected
        assert w5.ser_mul(gas, connected) == gas_derivative
        repeated_count += repeated
        coefficient_count += sum(len(row) for row in direct)
        full_saturation_seen |= any(
            mask & INTERNAL_MASK == INTERNAL_MASK for row in direct for mask in row
        )
        without_contacts = [
            {mask: value for mask, value in polynomial.items() if mask & INTERNAL_MASK}
            for polynomial in marks
        ]
        bad_contact = w5.ser_mul(
            w5.ser_inv(gas), marked_gas(activities, without_contacts, edges)
        )
        assert bad_contact != direct
        missing_contact_failures += 1
        bad_repeat, _ = marked_log(activities, marks, edges, allow_repeats=False)
        assert bad_repeat != direct
        missing_repeat_failures += 1
        models.append({
            "conflict_graph": code,
            "marked_coefficients_by_occurrence_order": [w5.encode(row) for row in direct],
        })
    assert full_saturation_seen

    tail_checks = 0
    for q in (Fraction(0), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2),
              Fraction(3, 4), Fraction(9, 10)):
        for m in range(7):
            for end in range(m, 13):
                finite = sum((j + 1) * q ** j for j in range(m, end + 1))
                assert tail(q, m) == finite + tail(q, end + 1)
                tail_checks += 1

    assert 1 / (1 - Fraction(1, 2)) ** 2 == 4
    assert Fraction(1, 3) / (1 - Fraction(1, 2)) ** 2 == Fraction(4, 3)
    assert Fraction(1, 3) / (1 - Fraction(1, 4)) ** 2 == Fraction(16, 27)
    assert 1 / (1 - Fraction(16, 27)) == Fraction(27, 11)
    tables = (json.dumps(models, sort_keys=True, separators=(",", ":")) + "\n").encode()
    return {
        "status": "passed",
        "author": "ChatGPT, GPT-6 Astra Pro, coordinating agent; operator Li Botao",
        "scope": (
            "Exact finite marked gas/log identities through occurrence order six "
            "on eight conflict graphs, with twelve Majorana algebra generators "
            "and four additional source generators. The examples retain source-only "
            "contacts and full internal saturation. No physical conditional-law, "
            "full supersymmetry transformation, or scale-uniform estimate is certified."
        ),
        "arithmetic": "integers and fractions only",
        "input_commit": "aac65b7e7e20d09d761487254c62fb962c06301c",
        "vendor_git_blob": "b4a3b176bf27687deb52b9a856b5b761947fc670",
        "vendor_sha256": hashlib.sha256(VENDOR.read_bytes()).hexdigest(),
        "formal_occurrence_order": w5.ORDER,
        "conflict_graphs": len(models),
        "majorana_generators": 12,
        "source_generators": 4,
        "nonzero_marked_coefficients": coefficient_count,
        "repeated_occurrence_multisets": repeated_count,
        "full_internal_saturation_retained": full_saturation_seen,
        "omitted_source_contact_failures_detected": missing_contact_failures,
        "omitted_repeated_label_failures_detected": missing_repeat_failures,
        "exact_tail_identities": tail_checks,
        "conditional_one_third_gain": {
            "q_one_half_multiplier": "4/3",
            "q_one_quarter_multiplier": "16/27",
            "geometric_sum_at_q_one_quarter": "27/11",
            "physical_one_third_gain_proved": False,
        },
        "complete_finite_tables_sha256": hashlib.sha256(tables).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path, default=HERE / "marked_cluster_verification.json")
    args = parser.parse_args()
    result = (json.dumps(run(), indent=2, sort_keys=True) + "\n").encode()
    if args.check:
        assert args.output.read_bytes() == result, "Replay differs"
    else:
        args.output.write_bytes(result)
    print(result.decode(), end="")


if __name__ == "__main__":
    main()
