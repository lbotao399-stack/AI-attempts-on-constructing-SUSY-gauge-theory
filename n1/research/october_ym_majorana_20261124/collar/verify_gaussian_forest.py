"""Integrate the forest formula on covariance monomials in exact arithmetic."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def connected(vertices, edges):
    reached = {vertices[0]}
    for _ in vertices[1:]:
        for left, right in edges:
            if left in reached or right in reached:
                reached.update((left, right))
    return len(reached) == len(vertices)


def path_first_edge(vertices, edge_order):
    # The first edge in increasing interpolation order is the minimum
    # on the path between components that this edge first joins.
    groups = [{v} for v in vertices]
    minimum = {}
    for rank in reversed(range(len(edge_order))):
        left, right = edge_order[rank]
        a = next(group for group in groups if left in group)
        b = next(group for group in groups if right in group)
        assert a != b
        for u in a:
            for v in b:
                minimum[tuple(sorted((u, v)))] = rank
        groups.remove(a)
        groups.remove(b)
        groups.append(a | b)
    return minimum


def tree_domains(vertices, edges):
    out = []
    for tree in combinations(edges, len(vertices) - 1):
        if connected(vertices, tree):
            ids = tuple(edges.index(edge) for edge in tree)
            for ordered in permutations(tree):
                first = path_first_edge(vertices, ordered)
                out.append((ids, [first[e] for e in edges]))
    return out


def tree_integral(powers, domains, size):
    total = Fraction(0)
    for tree_ids, path_mins in domains:
        multiplicity = prod(powers[i] for i in tree_ids)
        if not multiplicity:
            continue
        remaining = list(powers)
        for i in tree_ids:
            remaining[i] -= 1
        integrand = [0] * (size - 1)
        for degree, position in zip(remaining, path_mins):
            integrand[position] += degree
        # On 0<t_1<...<t_k<1, recursively integrate the lowest t.
        cumulative = 0
        denominator = 1
        for degree in integrand:
            cumulative += degree + 1
            denominator *= cumulative
        total += Fraction(multiplicity, denominator)
    return total


def check(size):
    vertices = tuple(range(size))
    edges = tuple(combinations(vertices, 2))
    domains = tree_domains(vertices, edges)
    seen = 0
    for powers in product(range(3), repeat=len(edges)):
        active_edges = [e for e, power in zip(edges, powers) if power]
        expected = int(connected(vertices, active_edges))
        assert tree_integral(powers, domains, size) == expected
        seen += 1
    print(f'{size} collars: {seen} Gaussian multiplier monomials, '
          f'{len(domains)} ordered tree domains')


if __name__ == '__main__':
    for n in (2, 3, 4):
        check(n)
