#!/usr/bin/env python3
"""Exact finite checks; the fixtures are not a physical Wilson lattice."""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from math import factorial, prod
from pathlib import Path
import random


@lru_cache(None)
def partitions(mask):
    if mask == 0:
        return ((),)
    first = mask & -mask
    remaining = mask ^ first
    answer = []
    for part in partitions(remaining):
        answer.append((first,) + part)
        for i, block in enumerate(part):
            answer.append(part[:i] + (block | first,) + part[i + 1:])
    return tuple(answer)


def partition_checks():
    values = {}
    pair_checks = 0
    cut_checks = 0
    for n in range(2, 9):
        all_mask = (1 << n) - 1
        expected = sum(factorial(len(p) - 1)
                       for p in partitions((1 << (n - 1)) - 1))
        values[str(n)] = expected
        for r, s in combinations(range(n), 2):
            pair = (1 << r) | (1 << s)
            actual = sum(factorial(len(p) - 1) for p in partitions(all_mask)
                         if any(block & pair == pair for block in p))
            assert actual == expected
            pair_checks += 1
        if n <= 7:
            for left in range(1, all_mask):
                if not left & 1:
                    continue
                right = all_mask ^ left
                coefficients = defaultdict(int)
                for p in partitions(all_mask):
                    key = tuple(sorted(piece for block in p
                                       for piece in (block & left, block & right)
                                       if piece))
                    coefficients[key] += (-1) ** (len(p) - 1) * factorial(len(p) - 1)
                assert all(v == 0 for v in coefficients.values())
                cut_checks += 1
    assert values == {"2": 1, "3": 2, "4": 6, "5": 26,
                      "6": 150, "7": 1082, "8": 9366}
    return {"merged_pair_checks": pair_checks,
            "independent_cut_polynomial_checks": cut_checks,
            "partition_factors_by_order": values}


def moments(observables, probability):
    n = len(observables)
    result = [Fraction(1)] + [Fraction(0)] * ((1 << n) - 1)
    for mask in range(1, 1 << n):
        result[mask] = sum((p * prod(observables[j][k] for j in range(n)
                                    if mask & (1 << j))
                            for k, p in enumerate(probability)), Fraction(0))
    return result


def cumulant(observables, probability):
    m = moments(observables, probability)
    return sum(((-1) ** (len(p) - 1) * factorial(len(p) - 1)
                * prod(m[b] for b in p)
                for p in partitions((1 << len(observables)) - 1)), Fraction(0))


def complete_mass_identity():
    # All eight states of a three-spin positive auxiliary law are integrated.
    states = list(product((-1, 1), repeat=3))
    identity_checks = 0
    score_negative_controls = 0
    record = []
    for mass in (Fraction(-1, 7), Fraction(0), Fraction(1, 5)):
        weight = []
        weight_derivative = []
        obs = [[] for _ in range(6)]
        obs_derivative = [[] for _ in range(6)]
        for x, y, z in states:
            factors = [3 + mass * x, 3 + mass * y, 3 + mass * z,
                       5 + mass * x * y * z]
            slopes = [x, y, z, x * y * z]
            weight.append(prod(factors))
            weight_derivative.append(sum(slopes[i] * prod(factors[j] for j in range(4)
                                                          if i != j) for i in range(4)))
            for j in range(6):
                base = Fraction((j + 1) * x + (j + 2) * y * z + (-1) ** j * z,
                                j + 3)
                slope = Fraction(x * y + (j + 1) * z, j + 2)
                obs[j].append(base + mass * slope)
                obs_derivative[j].append(slope)
        normalizer = sum(weight)
        normalizer_derivative = sum(weight_derivative)
        p = [w / normalizer for w in weight]
        p_derivative = [(dw * normalizer - w * normalizer_derivative) / normalizer ** 2
                        for w, dw in zip(weight, weight_derivative)]
        score = [dw / w for w, dw in zip(weight, weight_derivative)]
        assert sum(p) == 1 and sum(p_derivative) == 0
        for n in range(1, 7):
            m = moments(obs[:n], p)
            m_derivative = [Fraction(0)] * (1 << n)
            for mask in range(1, 1 << n):
                labels = [j for j in range(n) if mask & (1 << j)]
                m_derivative[mask] = sum(
                    p_derivative[k] * prod(obs[j][k] for j in labels)
                    + p[k] * sum(obs_derivative[j][k] *
                                 prod(obs[i][k] for i in labels if i != j)
                                 for j in labels)
                    for k in range(len(states)))
            lhs = sum(
                (-1) ** (len(part) - 1) * factorial(len(part) - 1)
                * sum(m_derivative[b] * prod(m[c] for c in part if c != b)
                      for b in part)
                for part in partitions((1 << n) - 1))
            explicit = sum(cumulant(obs[:j] + [obs_derivative[j]] + obs[j + 1:n], p)
                           for j in range(n))
            connected_score = cumulant(obs[:n] + [score], p)
            assert lhs == explicit + connected_score
            identity_checks += 1
            if connected_score:
                assert lhs != explicit
                score_negative_controls += 1
            record.append({"mass": str(mass), "order": n,
                           "derivative": str(lhs), "connected_score": str(connected_score)})
    assert score_negative_controls == identity_checks
    return {"all_states": len(states), "identity_checks": identity_checks,
            "omitted_score_controls": score_negative_controls, "values": record}


def distance(x, y):
    return sum(abs(a - b) for a, b in zip(x, y))


def tree_from_prufer(n, sequence):
    degree = [1] * n
    for vertex in sequence:
        degree[vertex] += 1
    edges = []
    for vertex in sequence:
        leaf = next(i for i, d in enumerate(degree) if d == 1)
        edges.append((leaf, vertex))
        degree[leaf] -= 1
        degree[vertex] -= 1
    leaves = [i for i, d in enumerate(degree) if d == 1]
    edges.append(tuple(leaves))
    return edges


def geometric_checks():
    rng = random.Random(104149)
    count = 0
    nonmetric_count = 0
    for n in range(2, 9):
        for _ in range(128):
            supports = []
            for j in range(n):
                point = tuple(rng.randrange(-4, 5) for _ in range(4))
                support = {point}
                for k in range(rng.randrange(4)):
                    step = list(point)
                    step[rng.randrange(4)] += rng.choice((-1, 1))
                    point = tuple(step)
                    support.add(point)
                supports.append(support)
            lengths = {(i, j): min(distance(x, y) for x in supports[i] for y in supports[j])
                       for i, j in combinations(range(n), 2)}
            def edge(i, j):
                return lengths[tuple(sorted((i, j)))] if i != j else 0
            nonmetric_count += int(any(edge(i, k) > edge(i, j) + edge(j, k)
                                       for i, j, k in product(range(n), repeat=3)))
            parent = list(range(n))
            def find(i):
                while parent[i] != i:
                    i = parent[i]
                return i
            mst = []
            for (i, j), length in sorted(lengths.items(), key=lambda p: (p[1], p[0])):
                if find(i) != find(j):
                    parent[find(i)] = find(j)
                    mst.append((i, j, length))
            assert len(mst) == n - 1
            removed = max(mst, key=lambda e: e[2])
            graph = [[] for _ in range(n)]
            for i, j, length in mst:
                if (i, j, length) != removed:
                    graph[i].append(j)
                    graph[j].append(i)
            left = {removed[0]}
            frontier = [removed[0]]
            while frontier:
                for j in graph[frontier.pop()]:
                    if j not in left:
                        left.add(j)
                        frontier.append(j)
            right = set(range(n)) - left
            assert all(edge(i, j) >= removed[2] for i in left for j in right)
            assert (n - 1) * removed[2] >= sum(e[2] for e in mst)
            count += 1
    # A connected middle support can meet both endpoints, violating the metric triangle inequality.
    a, b, c = {(0,)}, {(0,), (1,), (2,)}, {(2,)}
    sd = lambda x, y: min(distance(i, j) for i in x for j in y)
    assert sd(a, c) > sd(a, b) + sd(b, c)
    return {"support_tree_cases": count, "nonmetric_random_cases": nonmetric_count,
            "explicit_nonmetric_control": True}


def rooted_counts():
    checks = 0
    tree_counts = {}
    for n in range(2, 7):
        trees = 0
        for sequence in product(range(n), repeat=n - 2):
            edges = tree_from_prufer(n, sequence)
            adjacency = [[] for _ in range(n)]
            for i, j in edges:
                adjacency[i].append(j)
                adjacency[j].append(i)
            for root in range(n):
                children = [0] * n
                visited = {root}
                stack = [root]
                while stack:
                    i = stack.pop()
                    for j in adjacency[i]:
                        if j not in visited:
                            visited.add(j)
                            stack.append(j)
                            children[i] += 1
                for extra in range(n):
                    powers = [degree + 2 * (i == extra) for i, degree in enumerate(children)]
                    assert sum(powers) == n + 1
                    assert prod(factorial(k) for k in powers) <= factorial(n + 1)
                    checks += 1
            trees += 1
        assert trees == n ** (n - 2)
        tree_counts[str(n)] = trees
        unsimplified = Fraction(2, 3) * 25 * n ** 3 * n ** (n - 2) * factorial(n + 1) / factorial(n)
        simplified = Fraction(50, 3) * (n + 1) * n ** (n + 1)
        assert unsimplified == simplified
        # Mass score raises cumulant order by one while keeping the original n!.
        assert factorial(n + 1) // factorial(n) == n + 1
    return {"root_placement_checks": checks, "labeled_tree_counts": tree_counts,
            "normalized_constants": True}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.write and args.check:
        parser.error("choose one mode")
    result = {
        "scope": "Exact finite algebra and geometry only; not a Wilson trajectory certificate.",
        "partition": partition_checks(),
        "mass": complete_mass_identity(),
        "geometry": geometric_checks(),
        "rooted": rooted_counts(),
        "status": "passed",
    }
    path = Path(__file__).with_name("every_order_connected_mass_response_certificate.json")
    serialized = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write:
        path.write_text(serialized)
    else:
        assert path.read_text() == serialized, "certificate differs"
    print(json.dumps({"status": result["status"],
                      "partition_pairs": result["partition"]["merged_pair_checks"],
                      "independent_cuts": result["partition"]["independent_cut_polynomial_checks"],
                      "mass_identities": result["mass"]["identity_checks"],
                      "omitted_score_controls": result["mass"]["omitted_score_controls"],
                      "support_tree_cases": result["geometry"]["support_tree_cases"],
                      "root_placements": result["rooted"]["root_placement_checks"]},
                     sort_keys=True))


if __name__ == "__main__":
    main()
