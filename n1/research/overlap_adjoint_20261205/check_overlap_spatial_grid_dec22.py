"""Issue 305. Exact finite geometry, convolution and budget tests. Codex GPT-6 /root."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product

hits = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    hits[label] += 1


def windows():
    for period, length, n in [(32, 4, 2), (48, 4, 3), (96, 8, 4), (144, 6, 6)]:
        step = period // n
        for offset in range(period):
            marks = [(offset + j * step) % period for j in range(n)]
            active = [
                {(x + length + i) % period for i in range(length - 1)} for x in marks
            ]
            for j, bonds in enumerate(active):
                check(
                    "one layer margin",
                    all(
                        (y + t) % period not in bonds for y in marks for t in (-1, 0, 1)
                    ),
                )
                for p in range(2):
                    check(
                        "enough free", sum(t % 2 == p for t in bonds) * 2 >= length - 2
                    )
                for k, mark in enumerate(marks):
                    edge = {(mark + i) % period for i in range(step)}
                    check(
                        "other products held",
                        bonds <= edge if k == j else not (bonds & edge),
                    )
                    if k != j:
                        check(
                            "other staples held",
                            not any(
                                (t + shift) % period in bonds
                                for t in active[k]
                                for shift in (-1, 0, 1)
                            ),
                        )
            for i in range(period):
                for sign in (-1, 1):
                    check("no shared face", i % 2 != ((i + sign) % period) % 2)
        for v in range(period):
            check(
                "cover factor",
                sum((v - x) % period in marks for x in range(period)) ** 3 == n**3,
            )
    for counts in ([13, 12, 15], [18, 24, 21, 25], [30, 31, 32, 33]):
        period = sum(counts)
        length = min(counts) // 3
        for i, j in product(range(len(counts)), repeat=2):
            t = sum(counts[:i]) + length
            s = sum(counts[:j])
            for offset in range(period):
                window = {(t + offset + x) % period for x in range(length - 1)}
                check(
                    "unequal end slices",
                    not any((s + offset + k) % period in window for k in (-1, 0, 1)),
                )
                if i != j:
                    check(
                        "unequal intervals",
                        all(
                            (s + offset + k) % period not in window
                            for k in range(counts[j])
                        ),
                    )


def multiply(a, b):
    return tuple(a[i] for i in b)


def convolution():
    group = list(permutations(range(3)))
    unit = group[0]
    for a, b in product(group, repeat=2):
        image = Counter(multiply(multiply(a, x), b) for x in group)
        check("noncommuting translates", image == Counter(group))
        for j in range(1, 16):
            # A convex mixture of an atom and uniform counting probability.
            prob = Counter({unit: Q(1)})
            word = unit
            for p in range(j):
                g = (a, b)[p % 2]
                word = multiply(word, g)
                prob = Counter(
                    {multiply(x, g): Q(1, 18) + Q(2, 3) * prob[x] for x in group}
                )
            check("mass", sum(prob.values()) == 1)
            check(
                "supremum mixing",
                max(abs(6 * prob[x] - 1) for x in group) == 5 * Q(2, 3) ** j,
            )
            check("ordered word", prob[word] == Q(1, 6) + Q(5, 6) * Q(2, 3) ** j)


def scales():
    for i in range(1, 100):
        beta = 2 ** (64 * i)
        n = 2**i
        check("growing family", n**4 * Q(1, 2 ** (8 * i)) == Q(1, 2 ** (4 * i)))
        check("strict endpoint", (2 ** (2 * i)) ** 4 * Q(1, 2 ** (8 * i)) == 1)
        check("grid cost", 4 * n * n**3 == 4 * n**4)
        check("bad subset", n**4 * Q(1, beta) < Q(1, 2 ** (8 * i)))


if __name__ == "__main__":
    windows()
    convolution()
    scales()
    print(dict(hits))
    print("PASS", sum(hits.values()))
