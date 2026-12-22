"""Exact grouping and entropy tests for Issue 305, Li Botao and Codex GPT-6 /root."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod

from sympy import Matrix, Poly, symbols

hits = Counter()


def test(name, condition):
    if not condition:
        raise AssertionError(name)
    hits[name] += 1


def kind(i, j):
    if i == 4 or j == 4:
        return 2
    return 0 if abs(i - j) <= 1 else 1


def degrees(i, j):
    a = kind(i, j)
    return (1 + abs(i - j), 0) if a == 0 else (0, 4 if a == 2 else (1 + abs(i - j)))


def crosses(i, j, b):
    return (i <= b) != (j <= b)


def selector(edges, b):
    return tuple(
        sum(crosses(i, j, b) and (kind(i, j) == 0) == short for i, j in edges)
        for short in (True, False)
    )


def good(count):
    return count[0] <= 1 and count[1] <= 2


def entry(i, j, x, y):
    if abs(i - j) > 3:
        return 0
    v = 1 + (i * 7 + 3 * j) % 11
    if j == 0:
        return v + x * (1 + i)
    if j == 6:
        return v - y * (7 - i)
    return v


def grouped():
    cuts = (2, 3, 4)
    all_indices = range(7)
    by_record = defaultdict(lambda: [0] * 4)
    totals = Counter()
    used = Counter()
    first_changed = 0
    for n in range(8):
        for slots in combinations(all_indices, n):
            for perm in permutations(slots):
                edges = list(zip(slots, perm, strict=True))
                if any(abs(i - j) > 3 for i, j in edges):
                    continue
                du = sum(degrees(i, j)[0] for i, j in edges)
                dv = sum(degrees(i, j)[1] for i, j in edges)
                test("short incidence", sum(selector(edges, b)[0] for b in cuts) <= du)
                test("other incidence", sum(selector(edges, b)[1] for b in cuts) <= dv)
                sign = (-1) ** sum(
                    a > b for index, a in enumerate(perm) for b in perm[index + 1 :]
                )
                totals[du, dv] += sign * prod(entry(i, j, 2, 3) for i, j in edges)
                if du > 9 or dv > 12:
                    continue
                b = next((c for c in cuts if good(selector(edges, c))), None)
                test("cut exists", b is not None)
                if b != cuts[0]:
                    first_changed += 1
                cross = tuple((i, j) for i, j in edges if crosses(i, j, b))
                left = tuple((i, j) for i, j in edges if i <= b and j <= b)
                endpoints = tuple(
                    tuple(
                        sorted(
                            e[t]
                            for e in cross
                            if (e[t] <= b) == low and (kind(*e) == 0) == short
                        )
                    )
                    for t, low, short in product((0, 1), (True, False), (True, False))
                )
                for c in cuts:
                    if c >= b:
                        break
                    computed = list(selector(left, c))
                    for i, j in cross:
                        computed[int(kind(i, j) != 0)] += int(min(i, j) <= c)
                    test(
                        "first good cut record",
                        tuple(computed) == selector(edges, c) and not good(computed),
                    )
                rec = (
                    b,
                    endpoints,
                    tuple(
                        sum(
                            degrees(i, j)[t]
                            for i, j in edges
                            if (i <= b) == a and (j <= b) == b1
                        )
                        for a, b1, t in product((True, False), (True, False), (0, 1))
                    ),
                )
                used[rec] += 1
                for index, (x, y) in enumerate(product((2, 4), (3, 6))):
                    by_record[rec][index] += sign * prod(
                        entry(i, j, x, y) for i, j in edges
                    )
    test(
        "full retained grouping",
        sum(row[0] for row in by_record.values())
        == sum(c for (i, j), c in totals.items() if i <= 9 and j <= 12),
    )
    for a, b, c, d in by_record.values():
        test("group rank one", a * d == b * c)
    test("nontrivial sums", max(used.values()) > 4 and first_changed > 50)
    z, w = symbols("z w")
    a = Matrix(
        7,
        7,
        lambda i, j: int(i == j)
        + entry(i, j, 2, 3) * z ** degrees(i, j)[0] * w ** degrees(i, j)[1],
    )
    direct = Poly(a.det(method="domain-ge"), z, w)
    test(
        "full signed determinant",
        dict(direct.terms()) == {key: v for key, v in totals.items() if v},
    )
    for u, v in product(range(17), range(21)):
        test(
            "truncated bidegree",
            sum(c for (i, j), c in direct.terms() if i <= u and j <= v)
            == sum(c for (i, j), c in totals.items() if i <= u and j <= v),
        )


def information():
    for n in (2, 4, 8):
        words = list(product((0, 1), repeat=n))
        for selector_id in range(3):
            p = {
                x: Q(
                    (1 + sum(x) % 2 * 125)
                    if selector_id == 0
                    else (
                        1
                        + sum((i + 1 + selector_id) * v for i, v in enumerate(x))
                        ** selector_id
                    )
                )
                for x in words
            }
            total = sum(p.values())
            p = {k: v / total for k, v in p.items()}
            q = {x: prod(Q(1 + i + x[i], 3 + 2 * i) for i in range(n)) for x in words}
            test("probabilities", sum(p.values()) == sum(q.values()) == 1)
            for level in range(n.bit_length() - 1):
                for residue in range(2**level):
                    left = list(range(residue, n, 2 ** (level + 1)))
                    right = list(range(residue + 2**level, n, 2 ** (level + 1)))
                    test(
                        "doubled gap",
                        min(abs(i - j) for i in left for j in right) == 2**level,
                    )
                    groups = [left, right, left + right]
                    marginal = []
                    for group in groups:
                        md = Counter()
                        for x in words:
                            key = tuple(x[i] for i in range(n) if i not in group)
                            md[key] += p[x]
                        marginal.append(md)
                    for x in words:
                        marg = [
                            md[tuple(x[i] for i in range(n) if i not in group)]
                            for md, group in zip(marginal, groups, strict=True)
                        ]
                        kernels = [
                            prod(Q(1 + i + x[i], 3 + 2 * i) for i in group)
                            for group in groups
                        ]
                        rx, ry, rxy = [
                            p[x] / (m * k) for m, k in zip(marg, kernels, strict=True)
                        ]
                        mutual = p[x] * marg[2] / (marg[0] * marg[1])
                        test("pointwise log identity", rx * ry == rxy * mutual)
                        if not selector_id and len(left) == 1:
                            test("parity dependence", mutual != 1)


def powers():
    for j in range(1, 201):
        beta = 2 ** (8 * j)
        s = Q(1, 2 ** (12 * j))
        r = 2 ** (3 * j)
        test("power for short", beta * r * s == Q(1, 2**j))
        test("retained degree", beta**2 * r * Q(1, beta**6) <= Q(1, beta**3))
        test("lost by one degree", beta**2 * r * s > 1)
        for n in range(1, 41):
            test("binary sum", sum(2**i for i in range(n)) == 2**n - 1)
            d = 2**n * r
            test(
                "local endpoint quotient",
                Q(beta**8 * r, d) / Q(r * s, d) == beta**8 / s,
            )


if __name__ == "__main__":
    grouped()
    information()
    powers()
    print(dict(hits))
    print("PASS", sum(hits.values()))
