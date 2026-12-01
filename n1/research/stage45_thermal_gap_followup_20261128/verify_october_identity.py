"""Finite replay for the October identity-coarse kernel comparison."""

from fractions import Fraction
from itertools import product
from math import cos, exp, log, sqrt


def check_weights():
    # For L=3, each residue of the J-fold one-axis box convolution
    # has precisely one third of its integer roll count.
    tested = 0
    counts = {0: 1}
    for order in range(1, 13):
        expanded = {}
        for old, n in counts.items():
            for step in (-1, 0, 1):
                expanded[old + step] = expanded.get(old + step, 0) + n
        counts = expanded
        assert [sum(n for offset, n in counts.items() if offset % 3 == j)
                for j in range(3)] == [3**(order - 1)] * 3
        tested += 1
    return tested


CELLS = tuple(range(4))
EDGES = tuple((i, (i + 1) % len(CELLS)) for i in CELLS)
SITE_PATCH = {i: frozenset((i, (i + 1) % len(CELLS))) for i in CELLS}
EDGE_PATCH = {edge: SITE_PATCH[edge[0]] | SITE_PATCH[edge[1]] for edge in EDGES}
TAGS = tuple(product((0, 1), repeat=len(CELLS)))


def site_mass(x, state):
    total = sum(state[i] for i in SITE_PATCH[x])
    if total == 0:
        return (Fraction(1, 2), Fraction(1, 2))
    if total % 2:
        return (0, 1)  # allow exact zeros in a rough branch
    return (Fraction(3, 4), Fraction(1, 4))


def edge_bound(edge, state):
    return sum(state[x] ** 2 for x in EDGE_PATCH[edge])


def edge_factor(edge, state, tags):
    cap = edge_bound(edge, state)
    tag_parity = sum(tags[x] for x in edge if any(state[y] for y in SITE_PATCH[x]))
    exponent = max(0, cap - tag_parity)
    return Fraction(1, 2 ** exponent)


def expectation(state, edges):
    weights = [site_mass(x, state) for x in CELLS]
    value = 0
    for tags in TAGS:
        term = 1
        for x in CELLS:
            term *= weights[x][tags[x]]
        for edge in edges:
            term *= edge_factor(edge, state, tags)
        value += term
    return value


def check_tag_deletion():
    cases = 0
    for labels in product((0, 1, 2), repeat=len(CELLS)):
        first = {x for x in CELLS if labels[x] == 1}
        second = {x for x in CELLS if labels[x] == 2}
        if not first or not second:
            continue
        cross = tuple(e for e in EDGES
                      if first & EDGE_PATCH[e] and second & EDGE_PATCH[e])
        rest = tuple(e for e in EDGES if e not in cross)
        for amplitudes in product((1, 2), repeat=len(CELLS)):
            left = tuple(amplitudes[x] if x in first else 0 for x in CELLS)
            right = tuple(amplitudes[x] if x in second else 0 for x in CELLS)
            both = tuple(a+b for a,b in zip(left, right))
            reduced = expectation(both, rest)
            assert reduced == expectation(left, rest) * expectation(right, rest)
            cost = 2 ** sum(edge_bound(edge, both) for edge in cross)
            ratio = expectation(both, EDGES) / (
                expectation(left, EDGES) * expectation(right, EDGES))
            assert Fraction(1, cost) <= ratio <= cost
            cases += 1
    return cases


def reduced_haar(h, slices=8192):
    """Simpson replay of the one-dimensional scaled Haar integral."""
    b = min(sqrt(2*h), 8.0)

    def integrand(s):
        return 2*s*s*exp(-s*s)*sqrt(max(0, 2 - s*s/h))

    stack = integrand(0) + integrand(b)
    for j in range(1, slices):
        stack += (2 if j % 2 == 0 else 4) * integrand(b*j/slices)
    return stack*b/(3*slices)


def compare_kernel(g):
    t = (1+2*cos(3*g/2))/3
    h = 4/g**2
    # October uses the same polar direction I for all fields on this family.
    # This is the logarithm of the C12 ratio per edge divided by g^2.
    return (1.5*log(t)-log(reduced_haar(h*t)/reduced_haar(h))) / g**2


def main():
    print(f"{check_weights()} exact modulo-three convolution orders")
    print(f"{check_tag_deletion()} exact hidden-tag deletion cases")
    for g in (0.2, 0.1, 0.05, 0.02):
        estimate = compare_kernel(g)
        assert abs(estimate + 9/8) < 0.03
        print(f"g={g:.2f}: scaled C12 log-ratio per coarse cell {estimate:.10f}")


if __name__ == "__main__":
    main()
