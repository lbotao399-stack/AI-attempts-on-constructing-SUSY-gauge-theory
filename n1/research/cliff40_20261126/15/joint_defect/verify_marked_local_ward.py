"""Exact finite controls for the complete marked-activity Ward estimate.

Requires sympy for the commuting-coordinate body cancellation.  No physical
cutoff, volume or scale-uniformity claim is made by this finite calculation.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import factorial
import json
from pathlib import Path
import sympy as sp


def clean(p):
    return {m: a for m, a in p.items() if a != 0}


def add(*polynomials):
    out = defaultdict(lambda: 0)
    for polynomial in polynomials:
        for mask, coefficient in polynomial.items():
            out[mask] += coefficient
    return clean(out)


def scale(p, scalar):
    return clean({m: scalar * a for m, a in p.items()})


def mul(p, q):
    out = defaultdict(lambda: 0)
    for a, av in p.items():
        for b, bv in q.items():
            if a & b:
                continue
            swaps = sum((b & ((1 << k) - 1)).bit_count()
                        for k in range(12) if a & (1 << k))
            out[a | b] += (-1 if swaps & 1 else 1) * av * bv
    return clean(out)


def simplified(p):
    return clean({m: sp.cancel(a) for m, a in p.items()})


def norm(p):
    return sum(abs(a) for a in p.values())


def odd_variation(p, u):
    """Q u=chi_1, Q chi_2=2u, with the full graded Leibniz rule."""
    out = {}
    for mask, coefficient in p.items():
        out = add(out, mul({1: sp.diff(coefficient, u)}, {mask: 1}))
        if mask & 2:
            position = (mask & 1).bit_count()
            out = add(out, {mask ^ 2: (-1) ** position * 2 * u * coefficient})
    return simplified(out)


def body_control():
    u = sp.Symbol("u", real=True)
    body = 1 + u * u
    pairs = {3 << (2 * r): 1 for r in range(6)}
    gas = add({0: body}, pairs)
    assert odd_variation(gas, u) == {}
    power = {0: 1}
    log_normalized = {}
    for degree in range(1, 7):
        power = mul(power, pairs)
        log_normalized = add(log_normalized, scale(
            power, (-1) ** (degree + 1) / (degree * body ** degree)))
    assert max(m.bit_count() for m in log_normalized) == 12
    assert len(log_normalized) == 63
    expected = {1: -2 * u / body}
    actual = odd_variation(log_normalized, u)
    assert simplified(add(actual, scale(expected, -1))) == {}
    total = add(actual, {1: 2 * u / body})
    assert simplified(total) == {}
    return {"generators": 12, "complete_log_coefficients": 63,
            "maximum_exterior_degree": 12,
            "normalized_log_ward": "-2*u*chi_1/(1+u^2)",
            "complete_density_ward": "0"}


@lru_cache(None)
def connected_coefficient(labels):
    count = len(labels)
    if count == 1:
        return 1
    edges = [(i, j) for i in range(count) for j in range(i + 1, count)
             if labels[i] == labels[j] or abs(labels[i] - labels[j]) == 1]
    result = 0
    for mask in range(1 << len(edges)):
        adjacency = [set() for _ in labels]
        edge_count = 0
        for index, (i, j) in enumerate(edges):
            if mask & (1 << index):
                adjacency[i].add(j)
                adjacency[j].add(i)
                edge_count += 1
        reached, frontier = {0}, [0]
        while frontier:
            for j in adjacency[frontier.pop()]:
                if j not in reached:
                    reached.add(j)
                    frontier.append(j)
        if len(reached) == count:
            result += (-1) ** edge_count
    return result


def activity_control():
    u = sp.Symbol("u", real=True)
    pairs = {3 << (2 * r): sp.Rational(1, 65536) for r in range(6)}
    symbolic = [
        add({0: sp.Rational(1, 8192)}, pairs),
        add({0: sp.Rational(1, 16384) + u / 32768,
             (1 << 0) | (1 << 2): sp.Rational(1, 65536)},
            scale(pairs, sp.Rational(1, 2))),
        add({0: sp.Rational(1, 32768) + u * u / 65536,
             (1 << 1) | (1 << 3): sp.Rational(1, 65536)},
            scale(pairs, sp.Rational(1, 4))),
    ]

    def evaluate(p):
        return {m: F(sp.Rational(a).numerator, sp.Rational(a).denominator)
                for m, a in simplified({m: sp.sympify(a).subs(u, sp.Rational(1, 3))
                                        for m, a in p.items()}).items()}

    w = [evaluate(p) for p in symbolic]
    marked = [evaluate(odd_variation(p, u)) for p in symbolic]
    supports = [{0}, {0, 1}, {1}]
    gamma, gamma_ward = F(1, 64), F(1, 1024)
    q = 4 * gamma  # B=0, delta=1.  e^|support| is bounded above by 3^|support|.
    for x in [0, 1]:
        assert sum(norm(w[i]) * 3 ** len(supports[i])
                   for i in range(3) if x in supports[i]) <= gamma
        assert sum(norm(marked[i]) * 3 ** len(supports[i])
                   for i in range(3) if x in supports[i]) <= gamma_ward

    gas = [{0: F(1)}, add(*w), mul(w[0], w[2])]
    gas_ward = [{}, add(*marked),
                add(mul(marked[0], w[2]), mul(w[0], marked[2]))]
    inverse = [{0: F(1)}]
    for n in range(1, 5):
        inverse.append(scale(add(*(mul(gas[k], inverse[n - k])
                                   for k in range(1, min(2, n) + 1))), -1))
    direct_ward = [{}]
    for n in range(1, 5):
        direct_ward.append(add(*(mul(inverse[n - k], gas_ward[k])
                                 for k in range(1, min(2, n) + 1))))

    receipts = []
    negative_controls = {}
    for n in range(1, 5):
        graph_sum = {}
        distinct_labels_only = {}
        rooted_prices = [F(0), F(0)]
        tuples = 0
        for labels in product(range(3), repeat=n):
            signed = connected_coefficient(labels)
            if not signed:
                continue
            tuples += 1
            full_marked_term = {}
            for mark in range(n):
                p = marked[labels[mark]]
                for position in range(n):
                    if position != mark:
                        p = mul(p, w[labels[position]])
                full_marked_term = add(full_marked_term, p)
            complete = scale(full_marked_term, F(signed, factorial(n)))
            graph_sum = add(graph_sum, complete)
            if len(set(labels)) == len(labels):
                distinct_labels_only = add(distinct_labels_only, complete)
            union = set().union(*(supports[i] for i in labels))
            for x in union:
                rooted_prices[x] += norm(complete)
        assert add(graph_sum, scale(direct_ward[n], -1)) == {}
        if n == 2:
            omitted_repeats = add(distinct_labels_only, scale(direct_ward[n], -1))
            omitted_denominator = add(gas_ward[n], scale(direct_ward[n], -1))
            assert omitted_repeats and omitted_denominator
            negative_controls = {
                "deleted_repeated_labels_error_coefficients": len(omitted_repeats),
                "deleted_normalizer_response_error_coefficients": len(omitted_denominator)}
        upper = n * gamma_ward * q ** (n - 1)
        assert all(price <= upper for price in rooted_prices)
        receipts.append({"occurrences": n, "connected_label_tuples": tuples,
                         "nonzero_ward_coefficients": len(graph_sum),
                         "rooted_prices": [str(x) for x in rooted_prices],
                         "upper_bound": str(upper)})

    # Exact geometric tail: subtract the first m terms from the full sum.
    for m in range(13):
        full = gamma_ward / (1 - q) ** 2
        finite_prefix = sum(n * gamma_ward * q ** (n - 1)
                            for n in range(1, m + 1))
        closed_tail = gamma_ward * q ** m * ((m + 1) - m * q) / (1 - q) ** 2
        assert full - finite_prefix == closed_tail
    # Independent scalar series calculation for the mixed budget constant.
    t, s = sp.symbols("t s")
    g, gx, ga, gax = map(sp.Rational, [F(1, 64), F(1, 1024), F(1, 2048), F(1, 4096)])
    maj = g + t * gx + s * ga + t * s * gax
    exact_mixed = sp.diff(maj / (1 - 4 * maj), t, s).subs({t: 0, s: 0})
    assert exact_mixed == gax / (1 - 4 * g) ** 2 + 8 * gx * ga / (1 - 4 * g) ** 3
    return {"gamma": str(gamma), "gamma_ward": str(gamma_ward),
            "q": str(q), "occurrence_checks": receipts,
            "exact_tail_checks": 13, "mixed_bound": str(exact_mixed),
            "negative_controls": negative_controls}


if __name__ == "__main__":
    certificate = {"status": "all exact finite checks passed",
                   "body_cancellation": body_control(),
                   "marked_connected_gas": activity_control(),
                   "scope": "Finite algebra controls; physical activity supplier and all-scale closure remain open."}
    output = Path(__file__).with_name("marked_local_ward_certificate.json")
    output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps(certificate, indent=2))
