"""Exact finite tests for thermal sewing and its spectral weights. Issue 305.
Li Botao, operator. OpenAI Codex GPT-6 /root.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

hits = Counter()


def check(name, truth):
    if not truth:
        raise AssertionError(name)
    hits[name] += 1


def scales():
    old, new = Q(3, 4), Q(6, 7)
    check("gain", new - old == Q(3, 28))
    check("log endpoint", 4 * new / 3 == Q(8, 7))
    check("iterated log endpoint", 4 * (1 + new) / 3 == Q(52, 21))
    check("old critical log fails", 3 * Q(1, 4) == old and 1 + old > 0)
    check("new critical log", 3 * Q(1, 4) < new)
    for i in range(144):
        q = Q(i, 126)
        check("interior", 3 * q / 4 - new < 0)
        check("derivative allowance", Q(7, 6) < Q(4, 3) < 2)
    for j in range(-10, 11):
        p = Q(52, 21) + Q(j, 100)
        check("edge", (1 + new - 3 * p / 4 < 0) == (j > 0))
    for n in range(1, 85):
        t = Q(1, 2 ** (4 * n))
        u = Q(1, 2 ** (7 * n))
        d = t ** (-4)
        exponent = t * (d - 1)
        check("gain for join", exponent >= t ** (-3) / 2)
        check("two losses", 1 / exponent + d * u**4 <= 3 * t**3)
        check("Fourier floor", t**5 / u <= t**3)
        check("outer cost", (t**3 / u**2) * u**2 == t**3)
        check("exponential split", exponent / 2 - exponent / 4 == exponent / 4)


def levels():
    for k in range(2, 18):
        z = Q(1, 2**k)
        for j in range(1, 40):
            check("damping", (z ** (4 * max(j - 1, 1))) / (z**j) <= z**j)
        check("sum", sum(z**j for j in range(1, 40)) < 1)
    for m in range(2, 9):
        weights = [Q(2 * i + 1, m * m) for i in range(m)]
        check("product probabilities", sum(weights) == 1)
        # Nonnegative kernel with normalized diagonal and exact off-diagonal zeros.
        gram = [[Q((i % 3) == (j % 3)) for j in range(m)] for i in range(m)]
        mass = sum(
            weights[i] * weights[j] * gram[i][j] for i in range(m) for j in range(m)
        )
        retained = sum(
            weights[i] * weights[j] for i in range(m) for j in range(m) if gram[i][j]
        )
        check("cancel on support", retained == mass < 1)
        check("diagonal probability", mass >= Q(1, 3))
        for j in range(m):
            total = sum(weights[: j + 1])
            partial = sum(
                weights[x] * weights[y] * gram[x][y]
                for x in range(j + 1)
                for y in range(j + 1)
            )
            check("common level", total**2 <= 3 * partial <= 3 * mass)
        for j in range(1, 9):
            damped = sum(
                weight * Q(1, 2 ** ((i + 1) * j)) for i, weight in enumerate(weights)
            )
            check("fiber", damped**2 <= mass)


def floors():
    # Half product for two copies of each singular slot.
    for raw in product([Q(0), Q(1, 27), Q(1, 4), Q(1)], repeat=4):
        d = sorted(raw)
        for r in range(5):
            raised = d[r:] + [Q(1)] * r
            check("saturated response", prod(raised) == prod(d[r:]))
            if d[0] == 0 and r and d[r - 1] == 0 and 0 not in d[r:]:
                check("surviving kernel", prod(raised) > 0 == prod(d))
            for j in range(1, 9):
                m = Q(1, 2**j)
                massive = [m * m + (1 - m * m) * x * x for x in d]
                lhs = prod(max(x, m) for x in raised) ** 2
                check("mass comparison", lhs <= prod(massive) / m ** (2 * r))
                check("rank deletion", prod(d[r:]) ** 2 <= prod(massive) / m ** (2 * r))
                check(
                    "floor without division",
                    prod(max(x, m) for x in d) ** 2 <= prod(massive),
                )
    for logs in product([0, 1, 2, 3, 8, 35], repeat=4):
        for j in range(1, 13):
            lhs = j * sum(x > j for x in logs)
            rhs = sum(max(0, 2 * x - j) for x in logs)
            check("tail count", lhs <= rhs)


if __name__ == "__main__":
    scales()
    levels()
    floors()
    print(dict(hits))
    print("PASS", sum(hits.values()))
