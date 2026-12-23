"""Finite identities for the local overlap frame on a thermal tile."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod

checks = Counter()


def verify(key, value):
    if not value:
        raise ArithmeticError(key)
    checks[key] += 1


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def cross(x, y):
    return tuple(
        x[(i + 1) % 3] * y[(i + 2) % 3] - x[(i + 2) % 3] * y[(i + 1) % 3]
        for i in range(3)
    )


def transform(rotation, x):
    return tuple(dot(row, x) for row in rotation)


def frames():
    for p in permutations(range(3)):
        for signs in product((-1, 1), repeat=3):
            rotation = [
                tuple(s * (j == k) for k in range(3))
                for s, j in zip(signs, p, strict=True)
            ]
            if cross(rotation[0], rotation[1]) != rotation[2]:
                continue
            for r in range(1, 7):
                u = (F(3, 5), F(4, 5), F(0))
                v = (-u[1], u[0], F(0))
                x = tuple(r * z for z in u)
                for s in range(-6, 7):
                    y = tuple(s * h + 3 * j for h, j in zip(u, v, strict=True))
                    first = tuple(z / r for z in transform(rotation, x))
                    second = tuple(
                        (z - s * w) / 3
                        for z, w in zip(transform(rotation, y), first, strict=True)
                    )
                    third = cross(first, second)
                    axes = (first, second, third)
                    verify("right handed", third == transform(rotation, cross(u, v)))
                    verify(
                        "orthogonality",
                        all(
                            dot(axes[i], axes[j]) == (i == j)
                            for i, j in product(range(3), repeat=2)
                        ),
                    )
                    verify(
                        "mixed lengths",
                        [dot(a, transform(rotation, x)) for a in axes] == [r, 0, 0],
                    )
                    verify("magnetic square", dot(x, x) == r * r)
                    verify(
                        "two-column determinant",
                        dot(x, x) * dot(y, y) - dot(x, y) ** 2 == 9 * r * r,
                    )
    # Rank deficiency cannot be resolved by normalizing both columns separately.
    for x in product((-1, 0, 1), repeat=3):
        verify("collinear exceptional set", not any(cross(x, x)))


def open_faces():
    # In a four-dimensional cubical grid, a negative plaquette at x.
    def face(x, i, j):
        p = tuple(v - (k == i) for k, v in enumerate(x))
        q = tuple(v - (k == j) for k, v in enumerate(x))
        u = tuple(v - (k == j) for k, v in enumerate(p))
        return {(p, i): -1, (u, j): -1, (u, i): 1, (q, j): 1}

    for side in range(2, 8):
        seen = Counter()
        inside = 0
        for x in product(range(side), repeat=4):
            if min(x[:3]) == 0:
                continue
            inside += 1
            a, b = face(x, 0, 1), face(x, 0, 2)
            verify(
                "two private bonds",
                len(a.keys() - b.keys()) == len(b.keys() - a.keys()) == 3,
            )
            for edge in set(a) | set(b):
                verify(
                    "negative face internal",
                    min(edge[0]) >= 0 and edge[0][edge[1]] + 1 < side,
                )
            for i, j in ((1, 2), (2, -1), (0, 3)):
                verify(
                    "adjoint curl lower",
                    sum(
                        (i * a.get(e, 0) + j * b.get(e, 0)) ** 2
                        for e in set(a) | set(b)
                    )
                    >= i * i + j * j,
                )
            seen.update(a.keys())
            seen.update(b.keys())
        verify("omitted sites", side**4 - inside <= 3 * side**3)
        verify("bounded multiplicity", max(seen.values()) <= 6)
        verify("occupied fraction", inside == side * (side - 1) ** 3)
    for n in range(2, 43):
        verify(
            "periodic face diagonal",
            F(3 * (n**4 - 1), 6 * n**4) == (1 - F(1, n**4)) / 2,
        )


def average_and_scales():
    for n in range(2, 9):
        for a in product((-1, 0, 1), repeat=n):
            mean = F(sum(a), n)
            deviation = sum((x - mean) ** 2 for x in a)
            verify(
                "pair deviation",
                deviation == sum((x - y) ** 2 for x, y in combinations(a, 2)) / F(n),
            )
            verify(
                "line Poincare",
                deviation <= n * n * sum((a[i] - a[i - 1]) ** 2 for i in range(1, n)),
            )
    length, delta, threshold = F(1, 12), F(1, 60), F(1, 10)
    verify("Gaussian entropy", length > 4 * delta)
    verify("chart error", F(1, 2) - 5 * length >= length)
    verify("regularized frame bias", length - delta > delta)
    verify("mean fluctuation", 2 * length - delta > delta)
    verify("crossing cost", length > 2 * delta)
    verify("profile projection", threshold - length == delta)
    verify("adjoint link error", F(1, 2) - F(7, 2) * length >= delta)
    verify("cutoff discard", F(1, 2) - 4 * threshold > delta)
    verify("sea entropy", 1 + 4 * delta < 2)
    verify("source weighted volume", F(3, 2) - F(4, 3) > 4 * delta)
    verify("two-column high error", 2 * delta - F(1, 40) == F(1, 120))
    verify("series entropy", (1 + F(1, 40)) / 2 == F(41, 80) < 1)


def sign(p):
    return (-1) ** sum(i > j for i, j in combinations(p, 2))


def pf(a, order):
    if not order:
        return 1
    return sum(
        (-1) ** (j + 1) * a[order[0]][order[j]] * pf(a, order[1:j] + order[j + 1 :])
        for j in range(1, len(order))
        if a[order[0]][order[j]]
    )


def paired_words():
    for n in range(7):
        indices = tuple(range(2 * n))
        for shift in (0, 1, -1):
            m = [[(2 + i) ** j + shift * (i == j) for j in range(n)] for i in range(n)]
            a = [[0] * (2 * n) for _ in indices]
            for i, j in product(range(n), repeat=2):
                a[i][n + j], a[n + j][i] = m[i][j], -m[i][j]
                a[n + i][n + j] = (i - j) * (1 + shift)
            mixed_det = sum(
                sign(p) * prod(-m[i][p[i]] for i in range(n))
                for p in permutations(range(n))
            )
            field = sign(indices[::-1]) * pf(a, indices)
            verify("field order", field == (-1) ** comb(n, 2) * mixed_det)
            verify("reversed skew", pf(a, indices[::-1]) == field)
    for q in range(1, 9):
        weights = [F(1, i + 3) for i in range(q)]
        for j in range(q + 1):
            verify(
                "exterior radius",
                factorial(j) * sum(prod(z) for z in combinations(weights, j))
                <= sum(weights) ** j,
            )
    for den in range(1, 15):
        for m, x in product((F(i, den) for i in range(den + 1)), repeat=2):
            # Complex unitary 2D-1 via a rational point on the unit circle.
            re = 1 / (1 + x * x)
            im = x / (1 + x * x)
            shifted = (m + (1 - m) * re) ** 2 + ((1 - m) * im) ** 2
            verify("half circle", re * re + im * im == re)
            verify("massive square", shifted == m * m + (1 - m * m) * re)
            verify("both lower bounds", shifted >= max(m * m, re))
    for p in range(1, 7):
        for a, b, c in product(range(1, 5), repeat=3):
            low, high = F(a, c), F(b, c)
            verify(
                "commuting quadratic split",
                (low + high) ** p
                == sum(comb(p, j) * low**j * high ** (p - j) for j in range(p + 1)),
            )
            verify("quartet saturation", F(c) ** 2 * F(a, c) * F(b, c) == a * b)
            verify("first singular degree", (4 * p) // 2 == 2 * p)


if __name__ == "__main__":
    frames()
    open_faces()
    average_and_scales()
    paired_words()
    print(f"PASS {sum(checks.values())} exact checks in {len(checks)} groups")
    for key, value in sorted(checks.items()):
        print(f"{value:8d}  {key}")
