"""Finite algebra of the Wilson curvature prescription, by OpenAI Codex GPT-6.

The checks concern the exact counting and test operations. No continuum
bound or spectrum of the interacting measure is inferred here.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

checks = Counter()
rng = Random(270122208)


def verify(label, test):
    if not test:
        raise AssertionError((label, checks[label]))
    checks[label] += 1


def powers():
    # Twice the exponent of a. Include all numbers of mobile
    # components, allowing the maximal count even if a graph is impossible.
    for p, h, q, r in product(range(14), range(8), range(4), range(1, 12)):
        moving = p + r + (q == 1)
        for u in range(moving // 2 + 1):
            excess = moving - 2 * u
            if h == 1 and q == 0 and excess == 0:
                continue
            before = 5 * p + 3 * (q + h) + 4 * r - 8 * u - 8 * (q >= 2)
            gain = 4 * (excess == 0)
            if q == 0 and (p + h) % 2 == 0:
                verify(
                    "ordinary", before == p + 3 * h + 4 * excess and before + gain >= 4
                )
            if (p + h + q) % 2 != 1:
                continue
            raw = before - (4 if q == 0 else 1)
            table = p + 3 * h + 4 * excess + (-4, -2, -3, 0)[q]
            verify("front", raw == table)
            verify("after", raw + gain >= 1)
            if q == 0:
                verify("derivation", before - 1 + gain >= 4)
            if q <= 1:
                current = before + (-4 if q == 0 else 1)
                verify("current", current + gain >= 1)


def matchings(edges):
    if not edges:
        yield ()
        return
    x = edges[0]
    yield from matchings(edges[1:])
    rest = [p for p in edges[1:] if x[0] not in p and x[1] not in p]
    for z in matchings(rest):
        yield (x,) + z


def taylor(f, x, y):
    # Value and derivative at the other label, in a one-dimensional
    # monomial test. Use exact fractions also when an endpoint is zero.
    return y**f + (f * y ** (f - 1) * (x - y) if f else 0)


def test_term(data, matching):
    active = {x for pair in matching for x in pair}
    ans = prod(x**d for i, (_, d, x) in enumerate(data) if i not in active)
    for i, j in matching:
        left, d, x = data[i]
        right, e, y = data[j]
        xy = taylor(d, x, y) * y**e
        yx = taylor(e, y, x) * x**d
        ans *= (xy + yx) / 2 if left == right else xy if left == "F" else yx
    return ans


def subtraction(data, edges):
    return sum((-1) ** len(m) * test_term(data, m) for m in matchings(edges))


def algebra():
    for n in range(2, 9):
        for _ in range(60):
            # Labels 0 and 1 make an isolated eligible pair. The remaining
            # graph can have triangles and ambiguous choices of partner.
            types = ["F"] + [rng.choice(("F", "E", "L")) for _ in range(n - 1)]
            data = [(k, rng.randrange(4), F(rng.randint(-6, 6), 5)) for k in types]
            rest = [
                (i, j)
                for i, j in combinations(range(2, n), 2)
                if "F" in (types[i], types[j]) and rng.choice((True, False))
            ]
            edges = [(0, 1)] + rest
            value = subtraction(data, edges)
            first = test_term(data[:2], ()) - test_term(data[:2], ((0, 1),))
            tail = subtraction(data[2:], [(i - 2, j - 2) for i, j in rest])
            verify("isolated", value == first * tail)
            verify("order", value == subtraction(data, list(reversed(edges))))
            # A local F paired with a one-power test has zero remainder
            # even with arbitrary simultaneous choices elsewhere.
            linear = [("F", 1, data[0][2]), ("L", 2, data[1][2])] + data[2:]
            verify("linear", subtraction(linear, edges) == 0)
    for d, x, y in product(range(2, 9), range(-6, 7), range(-6, 7)):
        # Exact first jet plus the binomial remainder.
        difference = x**d - taylor(d, x, y)
        remainder = sum(
            comb(d, j) * y ** (d - j) * (x - y) ** j for j in range(2, d + 1)
        )
        verify("Taylor", difference == remainder)
        verify(
            "second",
            abs(difference)
            <= d * (d - 1) * max(abs(x), abs(y)) ** (d - 2) * (x - y) ** 2 // 2,
        )


def pair_geometry():
    # At each tuple compare the common prescription with the unique
    # matching of mobile positions, allowing odd fermion labels in it.
    for groups in range(1, 5):
        n = 2 * groups
        points = [8 * i + j for i in range(groups) for j in range(2)]
        for types in product(("F", "E", "L"), repeat=n):
            if "F" not in types:
                continue
            graph = [
                (i, j)
                for i, j in combinations(range(n), 2)
                if abs(points[i] - points[j]) <= 2
            ]
            eligible = [p for p in graph if "F" in (types[p[0]], types[p[1]])]
            complete = [m for m in matchings(graph) if 2 * len(m) == n]
            verify("unique", len(complete) == 1)
            verify(
                "isolation",
                any(
                    all(a == b or set(a).isdisjoint(b) for b in eligible)
                    for a in eligible
                ),
            )
            verify(
                "perfect",
                len(eligible)
                == sum("F" in (types[i], types[j]) for i, j in complete[0]),
            )
    # Aligned count for periodic roots on all four axes.
    for side in (9, 27, 81):
        for cells in range(2, 11):
            for radius in range(1, side // 2):
                length = side * cells
                near = sum(
                    min(x % side, side - x % side) <= radius for x in range(length)
                )
                verify(
                    "root-volume",
                    near**4 * side**4 == length**4 * (2 * radius + 1) ** 4,
                )


def static_lists():
    # Tensor multiplicities at a single end before and after one added spin.
    for size in range(4):
        for labels in product(range(6), repeat=size):
            dim = prod(j + 1 for j in labels)
            for s in (0, 1, 2, 3, 9, 18, 73):
                current = Counter({s: 1})
                for partner in labels:
                    after = Counter()
                    for j, n in current.items():
                        for k in range(abs(j - partner), j + partner + 1, 2):
                            after[k] += n
                    current = after
                verify("multiplicity", sum(current.values()) <= dim)
                verify(
                    "dimension",
                    sum((k + 1) * n for k, n in current.items()) == (s + 1) * dim,
                )


if __name__ == "__main__":
    powers()
    algebra()
    pair_geometry()
    static_lists()
    print(dict(checks))
    print("PASS", sum(checks.values()))
