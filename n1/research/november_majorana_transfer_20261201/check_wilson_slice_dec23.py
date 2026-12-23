"""Exact finite diagnostics for local Wilson rows on the thermal cube."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod

checks = Counter()


def verify(label, assertion):
    if not assertion:
        raise ArithmeticError(label)
    checks[label] += 1


def paths():
    for width in (3, 9, 27):
        for length in (1, 2, 3, 5):
            for ternary in (False, True):
                classes = set()
                skipped = 0
                for offsets in product(range(width), repeat=3):
                    place = width // 3
                    runs = []
                    if ternary:
                        while place:
                            for i, x in enumerate(offsets):
                                digit = (x // place) % 3
                                if digit:
                                    runs.append((i, digit * place, place))
                            place //= 3
                    else:
                        runs = [(i, x, x) for i, x in enumerate(offsets) if x]
                    if (ternary and (not runs or runs[0][2] < length)) or (
                        not ternary and offsets[0] < length
                    ):
                        skipped += 1
                        continue
                    i, k, u = runs[0]
                    classes.add((i, k, u) if ternary else (0, length))
                    verify("private first run", k >= length)
                    verify("first direction", ternary or i == 0)
                    verify(
                        "remaining positive path",
                        sum(j for _, j, _ in runs) == sum(offsets)
                        and sum(offsets) >= length,
                    )
                    if k == length and len(runs) > 1:
                        verify("no return", k + runs[1][1] > length)
                verify("omitted strip", skipped <= 3 * length * width**2)
                verify("group count", len(classes) <= (18 if ternary else 1))
    # Adjoint diagonal rotations of the four-element sign subgroup of SO(3).
    subgroup = [v for v in product((-1, 1), repeat=3) if prod(v) == 1]
    for i, j in product(range(3), repeat=2):
        verify("one rotation has zero mean", sum(v[i] for v in subgroup) == 0)
        verify(
            "two shared rotations",
            sum(v[i] * v[j] for v in subgroup) == 4 * (i == j),
        )


def thermal_times():
    for n in range(4, 18):
        for p in range(1, min(6, n + 1)):
            for times in combinations(range(n), p):
                gaps = [times[j] - times[j - 1] for j in range(1, p)]
                gaps.append(n + times[0] - times[-1])
                v = min(F(n, 4), min(gaps))
                largest = max(gaps)
                left = (n / F(2) - v) / p
                right = F(v, p)
                verify("longest gap", p * largest >= n)
                verify("left and right", left <= largest and right <= min(gaps))
                verify("one interval assigned once", p != 1 or left + right <= n)
                verify(
                    "Holder exponents",
                    (n - left - right) / n + F(1, 2 * p) == 1,
                )
                verify("unequal thermal sides", n - 2 * v >= 2 * v)
        for length in range(1, n // 2 + 1):
            for p in range(1, 5):
                good = sum(
                    all(
                        min(abs(x - y), n - abs(x - y)) >= length
                        for x, y in combinations(points, 2)
                    )
                    for points in product(range(n), repeat=p)
                )
                verify(
                    "time ties and near pairs",
                    n**p - good <= comb(p, 2) * (2 * length - 1) * n ** (p - 1),
                )
            for x, y in product((1, 2, 5), repeat=2):
                weight = x ** (n - length) * y**length
                verify(
                    "energy variation",
                    weight * max(x, y) ** length <= (x**n + y**n) * min(x, y) ** length,
                )
                if 4 * length <= n:
                    verify(
                        "Hilbert Schmidt high energy",
                        x ** (n - 2 * length)
                        * y ** (2 * length)
                        * max(x, y) ** (2 * length)
                        <= (x**n + y**n) * min(x, y) ** (2 * length),
                    )
                if n % 2 == 0:
                    midpoint = (x * y) ** (n // 2)
                    verify(
                        "two weights at midpoint",
                        (x**n + y**n) * min(x, y) ** (n // 2)
                        <= 2 * midpoint * max(x, y) ** (n // 2),
                    )
    for n in range(36, 143):
        count = 2 * (n // 8)
        sizes = [5 if i < n - 4 * count else 4 for i in range(count)]
        verify("even slab partition", sum(sizes) == n and count % 2 == 0)
        starts = [1 + sum(sizes[:i]) for i in range(count)]
        verify("interior marks", all(x + 1 < n for x in starts))
        verify(
            "five translates",
            {(x + j) % n for x in starts for j in range(5)} == set(range(n)),
        )
        verify(
            "replicated volumes",
            (sum(count * size for size in sizes)) ** 4 == (n * count) ** 4,
        )
    for beta, degree in product(range(4, 20), range(1, 8)):
        theta = F(1, 8 * (2 * beta) ** (degree - 1))
        for z in range(2 * beta + 1):
            verify("moment tilt", 2 * theta * z**degree <= F(z, 4))
    for n, distance in product(range(2, 13), (3, 9, 27)):
        for width in range(1, (distance + 1) // 2):
            marks = range(0, n * distance, distance)
            omitted = {
                (t + i) % (n * distance) for t in marks for i in range(1 - width, width)
            }
            verify("terminal strips", len(omitted) == n * (2 * width - 1))
            verify("adjacent reservations", 2 * width < distance)


def hermite(q, x):
    return sum(
        F((-1) ** j * factorial(q), 2**j * factorial(j) * factorial(q - 2 * j))
        * x ** (q - 2 * j)
        for j in range(q // 2 + 1)
    )


def gaussian_moment(n):
    return prod(range(1, n, 2)) if n % 2 == 0 else 0


def gaussian_modes():
    # Exact integration of the Hermite polynomial at a conditional Gaussian.
    for q, r, y in product(range(13), (F(1, 3), F(3, 5), F(1, 2)), range(-3, 4)):
        conditional = F(0)
        for j in range(q // 2 + 1):
            d = q - 2 * j
            conditional += F(
                (-1) ** j * factorial(q), 2**j * factorial(j) * factorial(d)
            ) * sum(
                comb(d, i)
                * (r * y) ** (d - i)
                * (1 - r**2) ** (i // 2)
                * gaussian_moment(i)
                for i in range(0, d + 1, 2)
            )
        verify("Hermite transfer", conditional == r**q * hermite(q, y))
        if q:
            verify("degree independent restriction", (r * r) ** q <= r * r)
        v = r + 1 / r - 2
        h = 1 / r - r
        verify("Gaussian eigenvalue", h * h == v * (v + 4) and r * (2 + v + h) == 2)
    # Rank-three curl on the complete four dimensional two-site frequency grid.
    planes = list(combinations(range(4), 2))
    diagonal = [F(0)] * len(planes)
    for z in product((-2, 0), repeat=4):
        squared = sum(x * x for x in z)
        if not squared:
            continue
        rows = [
            [z[i] * (j == t) - z[j] * (i == t) for t in range(4)] for i, j in planes
        ]
        projection = [
            [F(sum(x * y for x, y in zip(a, b, strict=True)), squared) for b in rows]
            for a in rows
        ]
        for i, j in product(range(6), repeat=2):
            verify(
                "orthogonal curl projection",
                sum(projection[i][k] * projection[k][j] for k in range(6))
                == projection[i][j],
            )
        verify("curl rank", sum(projection[i][i] for i in range(6)) == 3)
        for i, row in enumerate(projection):
            diagonal[i] += row[i]
    verify("finite variance", all(x / 16 == F(15, 32) for x in diagonal))
    # Integrating 1-t^2+t^4-t^6 < 1/(1+t^2) on (0,1) bounds pi from below.
    lower = 4 * sum(F((-1) ** j, 2 * j + 1) for j in range(4))
    verify("positive color determinant", F(3, 2) > 4 / lower)


def sign(permutation):
    return (-1) ** sum(x > y for x, y in combinations(permutation, 2))


def pfaffian(matrix, indices):
    if not indices:
        return 1
    return sum(
        (-1) ** (j + 1)
        * matrix[indices[0]][indices[j]]
        * pfaffian(matrix, indices[1:j] + indices[j + 1 :])
        for j in range(1, len(indices))
        if matrix[indices[0]][indices[j]]
    )


def contacts():
    for p, shift in product(range(8), (-1, 0, 2)):
        block = [[(i + 2) ** j + shift * (i == j) for j in range(p)] for i in range(p)]
        determinant = sum(
            sign(pi) * prod(block[i][pi[i]] for i in range(p))
            for pi in permutations(range(p))
        )
        matrix = [[0] * (2 * p) for _ in range(2 * p)]
        for i, j in product(range(p), repeat=2):
            matrix[i][p + j] = block[i][j]
            matrix[p + j][i] = -block[i][j]
        order = tuple(range(2 * p))
        value = pfaffian(matrix, order)
        verify("field order determinant", value == (-1) ** comb(p, 2) * determinant)
        verify(
            "reflection reversal", pfaffian(matrix, order[::-1]) == (-1) ** p * value
        )
        verify("exterior to field order", sign(order[::-1]) == (-1) ** p)
    for degree in range(1, 9):
        x, y = F(3, 5), F(-2, 7)
        gram = [[x * x, x * y], [x * y, y * y]]
        verify("reflection rank one", gram[0][0] * gram[1][1] == gram[0][1] ** 2)
        weights = [F(i, 10) for i in range(1, degree + 1)]
        for p in range(1, degree + 1):
            verify(
                "summable radii",
                factorial(p) * sum(prod(t) for t in combinations(weights, p))
                <= sum(weights) ** p,
            )


if __name__ == "__main__":
    paths()
    thermal_times()
    gaussian_modes()
    contacts()
    print(f"PASS {sum(checks.values())} exact checks in {len(checks)} groups")
    for key, value in sorted(checks.items()):
        print(f"{value:8d}  {key}")
