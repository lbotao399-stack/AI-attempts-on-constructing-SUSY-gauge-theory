#!/usr/bin/env python3
"""Independent finite checks of the October YM absolute-sums combinatorics.

Only integer and rational arithmetic is used.  This is not a Lean replay or
a proof of the physical estimates/volume-uniform analytic theorem.  The
complete finite coefficient tables are retained in deterministic gzip JSON.

Source: YM@b379615f559643d30b49fb2e05e1efb83d755fc8,
submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/.
Relevant declarations: Trees.total_fanout, Trees.parent_fanout, Graph.mass,
Graph.pay, Ursell.blocked, Ursell.coefficient, Gas.term, Gas.price_log.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import gzip
import hashlib
from itertools import combinations, product
import json
from math import comb, factorial, prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def connected(vertices, edges):
    if vertices == 1:
        return True
    seen = {0}
    while True:
        old = len(seen)
        for left, right in edges:
            if left in seen or right in seen:
                seen.update((left, right))
        if len(seen) == old:
            return len(seen) == vertices


def determinant(matrix):
    """Exact rational elimination; independent of graph sub-enumeration."""
    matrix = [[Fraction(x) for x in row] for row in matrix]
    result = Fraction(1)
    for column in range(len(matrix)):
        pivot = next((i for i in range(column, len(matrix))
                      if matrix[i][column]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != column:
            matrix[pivot], matrix[column] = matrix[column], matrix[pivot]
            result = -result
        value = matrix[column][column]
        result *= value
        for row in range(column + 1, len(matrix)):
            ratio = matrix[row][column] / value
            for j in range(column + 1, len(matrix)):
                matrix[row][j] -= ratio * matrix[column][j]
    return result


def graph_checks():
    records = []
    cache = {}
    subgraphs_checked = 0
    for vertices in range(1, 6):
        pairs = tuple(combinations(range(vertices), 2))
        for mask in range(1 << len(pairs)):
            edges = tuple(edge for j, edge in enumerate(pairs) if mask >> j & 1)
            counts = Counter()
            for submask in range(1 << len(edges)):
                selected = tuple(edge for j, edge in enumerate(edges)
                                 if submask >> j & 1)
                subgraphs_checked += 1
                if connected(vertices, selected):
                    counts[len(selected)] += 1
            signed = sum((-1) ** degree * count for degree, count in counts.items())
            trees = counts[vertices - 1]
            require(abs(signed) <= trees, (vertices, mask, "tree bound"))
            laplacian = [[0] * vertices for _ in range(vertices)]
            for left, right in edges:
                laplacian[left][left] += 1
                laplacian[right][right] += 1
                laplacian[left][right] -= 1
                laplacian[right][left] -= 1
            minor = [row[1:] for row in laplacian[1:]]
            require(determinant(minor) == trees, (vertices, mask, "tree count"))
            cache[vertices, mask] = signed
            records.append({"vertices": vertices, "edge_mask": mask,
                            "connected_by_edge_count": dict(sorted(counts.items())),
                            "signed_mass": signed, "tree_count": trees})
    complete = [record for record in records
                if record["edge_mask"] == (1 << comb(record["vertices"], 2)) - 1]
    for record in complete:
        n = record["vertices"]
        require(record["signed_mass"] == (-1) ** (n - 1) * factorial(n - 1),
                (n, "complete incompatibility"))
    return records, cache, {"potential_graphs": len(records),
                            "subgraphs_enumerated": subgraphs_checked,
                            "complete_graphs": complete}


def parent_checks():
    records = []
    for n in range(7):
        total = 0
        histogram = Counter()
        maps = 0
        for parent in product(range(n + 1), repeat=n):
            children = Counter(parent)
            cost = prod(factorial(children[i]) for i in range(n + 1))
            total += cost
            histogram[cost] += 1
            maps += 1
        expected = comb(2 * n, n) * factorial(n)
        bound = 4 ** n * factorial(n)
        require(total == expected <= bound, (n, "parent factorial sum"))
        records.append({"n": n, "parent_maps": maps, "factorial_sum": total,
                        "binomial_times_factorial": expected,
                        "four_power_times_factorial": bound,
                        "fanout_histogram": dict(sorted(histogram.items()))})
    return records


def compositions(total, slots):
    if slots == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, slots - 1):
            yield (first,) + rest


def polynomial_product(left, right, degree):
    result = {}
    for a, avalue in left.items():
        for b, bvalue in right.items():
            exponent = tuple(x + y for x, y in zip(a, b))
            if sum(exponent) <= degree:
                result[exponent] = result.get(exponent, Fraction(0)) + avalue * bvalue
    return {key: value for key, value in result.items() if value}


def logarithm_coefficients(gas_without_constant, degree):
    """Literal finite formal sum of (-1)^(k+1)(gas-1)^k/k."""
    current = gas_without_constant
    result = {}
    for k in range(1, degree + 1):
        for exponent, value in current.items():
            result[exponent] = (result.get(exponent, Fraction(0))
                                + Fraction((-1) ** (k + 1), k) * value)
        current = polynomial_product(current, gas_without_constant, degree)
    return {key: value for key, value in result.items() if value}


def coefficient_checks(graph_cache):
    all_records = []
    coefficient_count = 0
    overlap_cross_checks = 0
    degree = 8
    cases = []
    for labels in range(1, 5):
        pairs = tuple(combinations(range(labels), 2))
        exponents = [exponent for total in range(1, degree + 1)
                     for exponent in compositions(total, labels)]
        for mask in range(1 << len(pairs)):
            incompatible = {(i, i) for i in range(labels)}
            for j, (left, right) in enumerate(pairs):
                if mask >> j & 1:
                    incompatible.update(((left, right), (right, left)))

            @lru_cache(None)
            def all_graphs(counts):
                # Sum of signs over all edge subsets is product_e(1-1).
                if any(count > 1 for count in counts):
                    return 0
                return int(all(not (counts[i] and counts[j])
                               for i, j in pairs if (i, j) in incompatible))

            @lru_cache(None)
            def component_mass(counts):
                # Partition every graph by its root's connected component.
                root = next(i for i, count in enumerate(counts) if count)
                result = all_graphs(counts)
                ranges = [range(count + 1) for count in counts]
                ranges[root] = range(1, counts[root] + 1)
                for part in product(*ranges):
                    if part == counts:
                        continue
                    rest = tuple(a - b for a, b in zip(counts, part))
                    exterior = all_graphs(rest)
                    if not exterior:
                        continue
                    multiplicity = prod(comb(counts[i] - (i == root),
                                             part[i] - (i == root))
                                        for i in range(labels))
                    result -= multiplicity * component_mass(part) * exterior
                return result

            gas = {}
            for chosen in product((0, 1), repeat=labels):
                if any(chosen) and all_graphs(chosen):
                    gas[chosen] = Fraction(1)
            logarithm = logarithm_coefficients(gas, degree)
            coefficients = []
            for counts in exponents:
                mass = component_mass(counts)
                value = Fraction(mass, prod(factorial(count) for count in counts))
                require(value == logarithm.get(counts, Fraction(0)),
                        (labels, mask, counts, "literal logarithm"))
                if sum(counts) <= 5:
                    occurrences = [i for i, count in enumerate(counts)
                                   for _ in range(count)]
                    occurrence_mask = sum(1 << j for j, (left, right)
                                          in enumerate(combinations(range(len(occurrences)), 2))
                                          if (occurrences[left], occurrences[right]) in incompatible)
                    require(graph_cache[len(occurrences), occurrence_mask] == mass,
                            (labels, mask, counts, "exhaustive graph cross-check"))
                    overlap_cross_checks += 1
                coefficients.append([list(counts), mass, value.numerator, value.denominator])
                coefficient_count += 1
            # Explicit signed specialization; this does not assert physical applicability.
            weights = tuple(Fraction((-1) ** (i + 1), 2 ** (i + 3))
                            for i in range(labels))
            gas_value = Fraction(1) + sum((prod(weights[i] ** exponent[i]
                                                for i in range(labels))
                                          for exponent in gas), Fraction(0))
            require(gas_value > 0, (labels, mask, "signed finite gas control"))
            record = {"labels": labels, "incompatibility_mask": mask,
                      "gas_monomials": [list(key) for key in sorted(gas)],
                      "logarithm_coefficients": coefficients,
                      "signed_weights": [str(value) for value in weights],
                      "signed_gas_value": str(gas_value)}
            all_records.append(record)
            cases.append({"labels": labels, "incompatibility_mask": mask,
                          "coefficients_checked": len(coefficients),
                          "signed_gas_value": str(gas_value)})
    return all_records, {"max_total_degree": degree, "hard_core_models": len(cases),
                         "coefficients_checked": coefficient_count,
                         "exhaustive_graph_cross_checks": overlap_cross_checks,
                         "cases": cases}


def exact_reserve_checks():
    # Algebraic consequences at the source's admitted ratio 1/2.
    # No assertion is made here that a physical input satisfies Ready/Bikes.
    records = []
    for exponent in range(9):
        partial = sum((Fraction(1, 2) ** j for j in range(exponent, 32)), Fraction(0))
        residual = 2 * Fraction(1, 2) ** 32
        tail = 2 * Fraction(1, 2) ** exponent
        require(partial + residual == tail, (exponent, "geometric tail"))
        records.append({"minimum_degree_index": exponent,
                        "terms_through_index_31": str(partial),
                        "remaining_tail": str(residual), "complete_tail": str(tail)})
    ratio = Fraction(1, 2)
    restoration = 1 / (1 - ratio)
    imported_pledge_multiplier = 10
    combined = imported_pledge_multiplier * restoration
    require(restoration == 2 and combined == 20, "imported-constant arithmetic")
    return {"degree_tails_per_unit_gamma": records,
            "regular_multiplier_at_half": str(restoration),
            "imported_source_constants": {"forced_pledge_multiplier": imported_pledge_multiplier,
                                           "admitted_ratio": str(ratio)},
            "forced_restoration_multiplier": str(restoration),
            "forced_combined_multiplier": str(combined),
            "scope": "Only arithmetic is checked; source constants and physical hypotheses are imported."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    graph_records, graph_cache, graph_summary = graph_checks()
    parents = parent_checks()
    coefficients, coefficient_summary = coefficient_checks(graph_cache)
    tables = {"graph_records": graph_records, "parent_records": parents,
              "coefficient_models": coefficients}
    raw = (json.dumps(tables, separators=(",", ":"), sort_keys=True) + "\n").encode()
    compressed = gzip.compress(raw, compresslevel=9, mtime=0)
    table_file = args.output / "coefficient_tables.json.gz"
    table_file.write_bytes(compressed)
    summary = {
        "status": "passed",
        "scope": "Exact finite combinatorics only; not physical RG closure or Lean replay.",
        "human_operator": "Li Botao",
        "ai_author": "ChatGPT, GPT-6 Astra Pro, /root",
        "input_project_commit": "b2ba9e673f985dfd852b977a58725540593ff1a6",
        "source_review_commit": "b379615f559643d30b49fb2e05e1efb83d755fc8",
        "source_original_commit": "3456e5e75cf8d4cd558955a5c7638fba2d68f464",
        "arithmetic": "Python integers and fractions.Fraction; no floating point",
        "graphs": graph_summary,
        "parents": parents,
        "logarithm": coefficient_summary,
        "reserve_arithmetic": exact_reserve_checks(),
        "complete_tables": {"path": table_file.name, "uncompressed_bytes": len(raw),
                            "compressed_bytes": len(compressed),
                            "uncompressed_sha256": hashlib.sha256(raw).hexdigest(),
                            "compressed_sha256": hashlib.sha256(compressed).hexdigest()},
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (args.output / "exact_combinatorics.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": summary["status"],
                      "potential_graphs": graph_summary["potential_graphs"],
                      "subgraphs_enumerated": graph_summary["subgraphs_enumerated"],
                      "parent_maps": sum(record["parent_maps"] for record in parents),
                      "hard_core_models": coefficient_summary["hard_core_models"],
                      "coefficients_checked": coefficient_summary["coefficients_checked"],
                      "exhaustive_graph_cross_checks": coefficient_summary["exhaustive_graph_cross_checks"],
                      "table_bytes": len(compressed)}, indent=2))


if __name__ == "__main__":
    main()
