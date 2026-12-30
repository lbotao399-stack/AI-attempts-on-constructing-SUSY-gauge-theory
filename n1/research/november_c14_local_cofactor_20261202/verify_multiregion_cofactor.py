#!/usr/bin/env python3
"""Exact finite checks for multiregion_cofactor_bound.md.

Uses Fraction throughout. These are algebra fixtures, not samples of the
Wilson gauge integral and not evidence of a new milestone.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
from random import Random
import argparse
import hashlib
import json
from pathlib import Path


CHECKS = {}


def check(group, condition, message):
    if not condition:
        raise AssertionError(f"{group}: {message}")
    CHECKS[group] = CHECKS.get(group, 0) + 1


def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return tuple(p)


def add(p, q):
    out = [F(0)] * max(len(p), len(q))
    for i, a in enumerate(p):
        out[i] += a
    for i, a in enumerate(q):
        out[i] += a
    return trim(out)


def multiply(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def value(p, s, order=0):
    return sum((p[k] * F(factorial(k), factorial(k - order))
                * s ** (k - order)
                for k in range(order, len(p))), F(0))


def zeros(n):
    return [[F(0) for _ in range(n)] for _ in range(n)]


def set_pair(matrix, i, j, x):
    x = F(x)
    matrix[i][j] = x
    matrix[j][i] = -x


def polynomial_pfaffian(matrix, labels):
    """The full Pfaffian with every cross-label entry multiplied by s."""
    n = len(matrix)
    if n % 2:
        raise ValueError("odd total dimension")
    entry = [[((F(0), matrix[i][j]) if labels[i] != labels[j]
               else (matrix[i][j],)) for j in range(n)] for i in range(n)]

    @lru_cache(None)
    def pf(indices):
        if not indices:
            return (F(1),)
        first = indices[0]
        answer = (F(0),)
        for position in range(1, len(indices)):
            other = indices[position]
            if not matrix[first][other]:
                continue
            remaining = indices[1:position] + indices[position + 1:]
            term = multiply(entry[first][other], pf(remaining))
            if position % 2 == 0:
                term = tuple(-x for x in term)
            answer = add(answer, term)
        return answer

    return pf(tuple(range(n)))


def odd_count(labels, active_dimension):
    counts = {}
    for label in labels[active_dimension:]:
        counts[label] = counts.get(label, 0) + 1
    number = sum(x % 2 for x in counts.values())
    if number % 2:
        raise AssertionError("odd number of odd source groups")
    return number // 2


def source_entry_price(matrix, active_dimension):
    # Upper bound for half the nuclear norm of the source augmentation.
    return sum((abs(matrix[i][j])
                for i in range(len(matrix))
                for j in range(max(i + 1, active_dimension), len(matrix))), F(0))


def crossing_entry_price(matrix, labels):
    # A skew entry pair has nuclear norm twice its absolute entry.
    return sum((abs(matrix[i][j]) for i in range(len(matrix))
                for j in range(i + 1, len(matrix))
                if labels[i] != labels[j]), F(0))


def audit_fixture(name, matrix, labels, active_dimension):
    n = len(matrix)
    check(name, n == len(labels) and n % 2 == 0, "dimensions")
    check(name, all(matrix[i][j] == -matrix[j][i]
                    for i in range(n) for j in range(n)), "skew symmetry")
    active_counts = {}
    for label in labels[:active_dimension]:
        active_counts[label] = active_counts.get(label, 0) + 1
    check(name, all(v % 2 == 0 for v in active_counts.values()),
          "each active block has even dimension")
    row_bound = max((sum(abs(x) for x in matrix[i][:active_dimension])
                     for i in range(active_dimension)), default=F(0))
    check(name, row_bound <= 1,
          "real skew active contraction from its one/infinity norms")
    source_price = source_entry_price(matrix, active_dimension)
    check(name, source_price < 1, "rational exponential envelope admitted")
    # exp(b) <= sum_{k>=0} b^k = 1/(1-b), for 0<=b<1.
    minor_envelope = 1 / (1 - source_price)
    crossing_price = crossing_entry_price(matrix, labels)
    h = odd_count(labels, active_dimension)
    p = polynomial_pfaffian(matrix, labels)
    check(name, all((p[k] if k < len(p) else 0) == 0 for k in range(h)),
          "all Taylor coefficients below h vanish")
    check(name, abs(value(p, F(1))) <= minor_envelope
          * crossing_price ** h / factorial(h), "full endpoint power bound")
    for s in (F(0), F(1, 3), F(1, 2), F(1)):
        for order in range(n // 2 + 2):
            check(name, abs(value(p, s, order))
                  <= minor_envelope * crossing_price ** order,
                  "all-order derivative bound")
    return p


def audit_matching_incidence(name, matrix, labels, active_dimension):
    h = odd_count(labels, active_dimension)
    matchings = 0

    def walk(indices, active_cross, leakage_cross, contact_cross):
        nonlocal matchings
        if not indices:
            matchings += 1
            check(name, active_cross + leakage_cross + contact_cross >= h,
                  "every matching uses at least h crossing entries")
            check(name, active_cross >= max(h - leakage_cross - contact_cross, 0),
                  "source/contact restoration leaves the required active crossings")
            return
        i = indices[0]
        for k in range(1, len(indices)):
            j = indices[k]
            if not matrix[i][j]:
                continue
            a, b, c = active_cross, leakage_cross, contact_cross
            if labels[i] != labels[j]:
                if j < active_dimension:
                    a += 1
                elif i < active_dimension:
                    b += 1
                else:
                    c += 1
            walk(indices[1:k] + indices[k + 1:], a, b, c)

    walk(tuple(range(len(matrix))), 0, 0, 0)
    check(name, matchings > 0, "nonempty exact matching control")
    return matchings


def sharp_active_fixture(h, local_mass):
    groups = 2 * h
    active = 2 * groups
    matrix = zeros(active + groups)
    labels = [i // 2 for i in range(active)] + list(range(groups))
    for i in range(groups):
        set_pair(matrix, 2 * i, 2 * i + 1, local_mass)
        set_pair(matrix, 2 * i, active + i, F(1, 8))
    for i in range(0, groups, 2):
        set_pair(matrix, 2 * i + 1, 2 * (i + 1) + 1, F(1, 8))
    return matrix, labels, active


def run(source_cache=None):
    results = {"sharp_orders": [], "matching_terms": 0}
    for h in (1, 2, 3):
        for local_mass in (F(0), F(1, 4)):
            matrix, labels, active = sharp_active_fixture(h, local_mass)
            name = f"sharp_h{h}_mass_{local_mass}"
            p = audit_fixture(name, matrix, labels, active)
            expected = F(1, 8) ** (3 * h)
            check(name, len(p) == h + 1 and abs(p[h]) == expected,
                  "onset is exactly h; it cannot be increased")
            results["matching_terms"] += audit_matching_incidence(
                name, matrix, labels, active)
            vacuum = polynomial_pfaffian([row[:active] for row in matrix[:active]],
                                          labels[:active])
            if local_mass == 0:
                check(name, value(vacuum, F(1)) == 0 and value(p, F(1)) != 0,
                      "singular active vacuum is saturated by the original source border")
            else:
                check(name, value(vacuum, F(1)) != 0, "nonsingular companion")
            results["sharp_orders"].append({"h": h, "singular": local_mass == 0,
                                             "coefficient_absolute": str(expected)})

    # Four odd regions, two genuine source-leakage crossings, no active crossings.
    active = 8
    matrix = zeros(12)
    labels = [i // 2 for i in range(active)] + list(range(4))
    for i in range(4):
        set_pair(matrix, 2 * i, 2 * i + 1, F(1, 4))
    for a, source in ((0, 0), (1, 1), (4, 2), (5, 3)):
        set_pair(matrix, a, active + source, F(1, 8))
    p = audit_fixture("source_leakage", matrix, labels, active)
    check("source_leakage", len(p) == 3 and abs(p[2]) == F(1, 8) ** 4 * F(1, 4) ** 2,
          "restored source leakage produces the full nonzero second-order coefficient")
    check("source_leakage", value(p, F(0)) == 0 and value(p, F(1)) != 0,
          "discarding leakage would discard an actual coefficient")
    results["matching_terms"] += audit_matching_incidence(
        "source_leakage", matrix, labels, active)

    # Four odd regions, two regular contact crossings, no active-source columns.
    matrix = zeros(12)
    for i in range(4):
        set_pair(matrix, 2 * i, 2 * i + 1, F(1, 4))
    set_pair(matrix, 8, 9, F(1, 8))
    set_pair(matrix, 10, 11, F(1, 8))
    p = audit_fixture("cross_contacts", matrix, labels, active)
    check("cross_contacts", len(p) == 3 and abs(p[2]) == F(1, 4) ** 4 * F(1, 8) ** 2,
          "complete regular contacts give exactly two powers")
    results["matching_terms"] += audit_matching_incidence(
        "cross_contacts", matrix, labels, active)

    # A contact inside a region removes two rows and preserves its odd parity.
    active = 4
    matrix = zeros(8)
    for i in range(2):
        set_pair(matrix, 2 * i, 2 * i + 1, F(1, 4))
    set_pair(matrix, 4, 5, F(1, 8))
    set_pair(matrix, 6, 7, F(1, 8))
    odd_labels = [0, 0, 1, 1, 0, 0, 0, 1]
    p = audit_fixture("same_region_contact", matrix, odd_labels, active)
    check("same_region_contact", len(p) == 2 and p[1] != 0,
          "three plus one source rows require one crossing after internal contact")
    results["matching_terms"] += audit_matching_incidence(
        "same_region_contact", matrix, odd_labels, active)
    even_labels = [0, 0, 1, 1, 0, 0, 1, 1]
    p = audit_fixture("even_region_control", matrix, even_labels, active)
    check("even_region_control", len(p) == 1 and p[0] != 0,
          "even regions have no false parity suppression")

    # Combining source-free groups changes only the comparison, never the endpoint.
    small, small_labels, small_active = sharp_active_fixture(2, F(1, 4))
    active = 12
    matrix = zeros(16)
    for i in range(small_active):
        for j in range(i + 1, small_active):
            set_pair(matrix, i, j, small[i][j])
        for source in range(4):
            set_pair(matrix, i, active + source, small[i][small_active + source])
    set_pair(matrix, 8, 9, F(1, 4))
    set_pair(matrix, 10, 11, F(1, 4))
    set_pair(matrix, 9, 10, F(1, 8))  # source-free/source-free interaction
    set_pair(matrix, 1, 8, F(1, 64))
    separate_labels = [i // 2 for i in range(active)] + list(range(4))
    merged_labels = [i // 2 if i < 8 else 4 for i in range(active)] + list(range(4))
    separate = audit_fixture("separate_free_groups", matrix, separate_labels, active)
    merged = audit_fixture("merged_free_group", matrix, merged_labels, active)
    check("merged_free_group", value(separate, F(1)) == value(merged, F(1)) != 0,
          "the entire physical endpoint survives merging free groups")
    check("merged_free_group",
          crossing_entry_price(matrix, separate_labels)
          - crossing_entry_price(matrix, merged_labels) == F(1, 8),
          "source-free interactions leave the crossing budget exactly")

    # Exact pair counting on an admitted periodic active-set geometry.
    period, rho = 36, 2
    sites = (0, 1, 9, 10, 18, 19, 27, 28, 5, 14, 23, 32)
    site_labels = (0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4)
    marked = set(range(8))
    distance = lambda a, b: min((a - b) % period, (b - a) % period)
    for i, x in enumerate(sites):
        for j, y in enumerate(sites):
            if site_labels[i] != site_labels[j]:
                check("marked_cluster_geometry", distance(x, y) >= rho,
                      "distinct whole-component groups retain the gap")
                check("marked_cluster_geometry", i in marked or j in marked,
                      "every cross-group pair touches a marked component")
    for q in (F(1, 3), F(1, 2), F(2, 3)):
        pair_sum = sum((q ** (2 * distance(sites[i], sites[j]))
                        for i in range(len(sites)) for j in range(i + 1, len(sites))
                        if site_labels[i] != site_labels[j]), F(0))
        all_ordered = sum((q ** (2 * distance(sites[i], sites[j]))
                           for i in range(len(sites)) for j in range(len(sites))
                           if site_labels[i] != site_labels[j]), F(0))
        marked_ordered = sum((q ** (2 * distance(sites[i], sites[j]))
                              for i in marked for j in range(len(sites))
                              if site_labels[i] != site_labels[j]), F(0))
        check("marked_cluster_geometry", 2 * pair_sum == all_ordered,
              "global ordered-pair factor")
        check("marked_cluster_geometry", pair_sum <= marked_ordered,
              "marked pairs counted at least once")
        check("marked_cluster_geometry",
              24 * pair_sum <= min(12 * all_ordered, 24 * marked_ordered),
              "both nuclear-norm bounds may be minimized")

    # Dense exact noncommuting fixtures: active, leakage and contact cross terms coexist.
    random = Random(20261202)
    for fixture in range(24):
        active = 8
        matrix = zeros(12)
        source_labels = ([0, 1, 2, 3] if fixture % 3 == 0 else
                         [0, 0, 0, 1] if fixture % 3 == 1 else [0, 0, 1, 1])
        labels = [i // 2 for i in range(active)] + source_labels
        for i in range(12):
            for j in range(i + 1, 12):
                denominator = 128 if j < active else 512
                set_pair(matrix, i, j, F(random.randint(-2, 2), denominator))
        audit_fixture(f"dense_{fixture:02d}", matrix, labels, active)
        if fixture < 3:
            results["matching_terms"] += audit_matching_incidence(
                f"dense_{fixture:02d}", matrix, labels, active)

    for k in range(1, 65):
        shell = sum(2 ** j * comb(4, j) * comb(k - 1, j - 1)
                    for j in range(1, min(4, k) + 1))
        check("geometric_constants", F(shell) == F(8, 3) * k ** 3 + F(16, 3) * k,
              "exact four-dimensional shell")
        check("geometric_constants", shell <= 8 * k ** 3,
              "shell majorant used in the Wilson cut")
    for q in (F(1, 3), F(1, 2), F(2, 3), F(3, 4)):
        full = q * (1 + 4 * q + q ** 2) / (1 - q) ** 4
        z = q * q
        for rho in range(1, 33):
            tail = z ** rho * (rho ** 3 / (1 - z)
                    + 3 * rho ** 2 * z / (1 - z) ** 2
                    + 3 * rho * z * (1 + z) / (1 - z) ** 3
                    + z * (1 + 4 * z + z ** 2) / (1 - z) ** 4)
            check("geometric_constants", tail <= q ** rho * full,
                  "exact exponential-half tail inequality")
    for r in range(1, 17):
        check("geometric_constants", comb(2 * r, 2) * 2 == 2 * r * (2 * r - 1),
              "full contact-pair coefficient")
    check("geometric_constants", F(1, 2) * 12 * 2 * 8 == 96,
          "spin-color block, inverse and shell constants")
    check("geometric_constants", 12 * 2 * 8 == 192,
          "marked-component pair count retains its factor two")

    if source_cache is not None:
        manifest_path = Path(__file__).with_name("multiregion_source_manifest.json")
        manifest = json.loads(manifest_path.read_text())
        for source in manifest["sources"]:
            path = Path(source_cache) / source["commit"] / source["path"]
            content = path.read_bytes()
            digest = hashlib.sha1(b"blob " + str(len(content)).encode()
                                  + b"\0" + content).hexdigest()
            check("source_pins", digest == source["git_blob_sha"],
                  "exact pinned Git blob: " + source["path"])

    results.update({"checks_by_group": CHECKS,
                    "total_exact_checks": sum(CHECKS.values()),
                    "rational_arithmetic_only": True,
                    "physical_haar_integral_evaluated": False,
                    "lean_proof": False,
                    "score_change_requested": False})
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--source-cache", type=Path)
    args = parser.parse_args()
    result = run(args.source_cache)
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(f"PASS: {result['total_exact_checks']} exact checks; "
              f"{result['matching_terms']} complete matching terms audited.")
        print("Scope: finite algebra and geometry; no Haar integral, Lean proof or score claim.")
