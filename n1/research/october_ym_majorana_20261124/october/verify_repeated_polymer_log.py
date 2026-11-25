"""Check the October hard-core graph mass for the three labelled supports."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial


def graph_masses(size):
    edges = tuple(combinations(range(size), 2))
    masses = []
    for mask in range(1 << len(edges)):
        adjacency = [0] * size
        for index, (left, right) in enumerate(edges):
            if mask & (1 << index):
                adjacency[left] |= 1 << right
                adjacency[right] |= 1 << left
        reached = 1
        pending = 1
        while pending:
            current = pending & -pending
            pending ^= current
            found = adjacency[current.bit_length() - 1] & ~reached
            reached |= found
            pending |= found
        sign = (-1) ** mask.bit_count()
        masses.append(sign if reached == (1 << size) - 1 else 0)
    # At entry M, sum the signed connected graphs whose edges are a subset of M.
    for index in range(len(edges)):
        bit = 1 << index
        for mask in range(len(masses)):
            if mask & bit:
                masses[mask] += masses[mask ^ bit]
    return edges, masses


def supports(side):
    origin = (0, 0, 0, 0)
    step = (1 % side, 0, 0, 0)
    return ({origin}, {origin, step}, {step})


def formula(side, i, j, k):
    degree = i + j + k
    sign = (-1) ** (degree - 1)
    if side == 1:
        return Fraction(sign * factorial(degree - 1), factorial(i) * factorial(j) * factorial(k))
    if j:
        return Fraction(sign * comb(i + j - 1, i) * comb(k + j - 1, k), j)
    return Fraction(sign, degree) if i == 0 or k == 0 else Fraction(0)


def verify(max_degree=6):
    sides = (1, 2, 3)
    checked = Counter()
    for side in sides:
        regions = supports(side)
        allowed = {
            subset for size in range(4) for subset in combinations(range(3), size)
            if all(regions[i].isdisjoint(regions[j]) for i, j in combinations(subset, 2))
        }
        assert allowed == {(), (0,), (1,), (2,)} | ({(0, 2)} if side > 1 else set())
    for size in range(1, max_degree + 1):
        edges, masses = graph_masses(size)
        for side in sides:
            regions = supports(side)
            total = Counter()
            for word in product(range(3), repeat=size):
                mask = sum(1 << bit for bit, (left, right) in enumerate(edges)
                           if regions[word[left]] & regions[word[right]])
                multiplicities = tuple(word.count(i) for i in range(3))
                total[multiplicities] += masses[mask]
            for powers, mass in total.items():
                actual = Fraction(mass, factorial(size))
                assert actual == formula(side, *powers), (side, powers, actual)
            checked[side] += len(total)
    return checked


if __name__ == "__main__":
    counts = verify()
    for side, count in counts.items():
        print(f"side {side}: {count} exact coefficients, degrees 1 through 6")
