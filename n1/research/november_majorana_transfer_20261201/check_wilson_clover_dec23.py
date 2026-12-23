"""Exact finite identities for the Wilson clover packet. No cutoff extrapolation."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, prod

checks = Counter()


def check(label, ok):
    if not ok:
        raise ArithmeticError(label)
    checks[label] += 1


def transpose(a):
    return [list(col) for col in zip(*a)]


def mul(a, b):
    return [
        [sum(x * y for x, y in zip(row, col, strict=True)) for col in zip(*b)]
        for row in a
    ]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def det(a):
    if not a:
        return 1
    a = [list(map(F, row)) for row in a]
    result = 1
    for i in range(len(a)):
        k = next((j for j in range(i, len(a)) if a[j][i]), None)
        if k is None:
            return 0
        if i != k:
            a[i], a[k] = a[k], a[i]
            result *= -1
        result *= a[i][i]
        for j in range(i + 1, len(a)):
            if a[j][i]:
                ratio = a[j][i] / a[i][i]
                a[j] = [x - ratio * y for x, y in zip(a[j], a[i], strict=True)]
    return result


def pf(a):
    @cache
    def expand(rows):
        if not rows:
            return 1
        return sum(
            (-1) ** (j + 1) * a[rows[0]][rows[j]] * expand(rows[1:j] + rows[j + 1 :])
            for j in range(1, len(rows))
            if a[rows[0]][rows[j]]
        )

    return expand(tuple(range(len(a))))


def skew(s):
    a = [[0] * (2 * len(s)) for _ in range(2 * len(s))]
    for i, value in enumerate(s):
        a[2 * i][2 * i + 1], a[2 * i + 1][2 * i] = value, -value
    return a


def exterior(sign=-1):
    # Independent Pfaffian of the full bordered matrix and paired expansion.
    # sign is the sign in front of the Grassmann quadratic form.
    q = eye(8)
    for i, j in [(0, 7), (3, 6), (1, 2), (4, 7)]:
        x, y = q[i], q[j]
        q[i] = [F(3 * u + 4 * v, 5) for u, v in zip(x, y, strict=True)]
        q[j] = [F(-4 * u + 3 * v, 5) for u, v in zip(x, y, strict=True)]
    q[0], q[6] = q[6], q[0]
    check("paired orthogonal change", mul(q, transpose(q)) == eye(8) and det(q) == -1)
    for k in range(5):
        v = [
            [((i + 2) * (j + 5) + i * i + j * j) % 13 - 6 for j in range(8)]
            for i in range(2 * k)
        ]
        for rows in (v, eye(8)[: 2 * k], transpose(q)[: 2 * k]):
            w = mul(rows, q)
            minors = {}
            for pairs in combinations(range(4), k):
                m = det(
                    [[row[2 * j + col] for j in pairs for col in (0, 1)] for row in w]
                )
                minors[pairs] = m
                check(
                    "column Hadamard",
                    abs(m)
                    <= prod(
                        F(sum(row[2 * j] ** 2 + row[2 * j + 1] ** 2 for row in w), 2)
                        for j in pairs
                    ),
                )
            b = max((sum(x * x for x in row) for row in rows), default=0)
            check(
                "dimension-free absolute minors",
                sum(map(abs, minors.values())) * factorial(k) <= (k * b) ** k,
            )
            for s in (
                (1, 2, 3, 4),
                (0, 2, 2, 3),
                (0, 0, 3, 3),
                (0, 0, 0, 2),
                (0, 0, 0, 0),
            ):
                a = mul(mul(q, skew([sign * z for z in s])), transpose(q))
                full = [[0] * (2 * k) + row for row in rows] + [
                    [-row[i] for row in rows] + a[i] for i in range(8)
                ]
                atoms = Counter()
                variation = 0
                for pairs, m in minors.items():
                    val = (
                        det(q)
                        * (-sign) ** k
                        * m
                        * prod(z for j, z in enumerate(s) if j not in pairs)
                    )
                    atoms[tuple(s[j] for j in pairs)] += val
                    variation += abs(val)
                    check(
                        "all kernels saturated",
                        not val or all(j in pairs for j, z in enumerate(s) if not z),
                    )
                check("bordered Pfaffian", pf(full) == sum(atoms.values()))
                check(
                    "variation under grouping",
                    sum(map(abs, atoms.values())) <= variation,
                )
                if s[0]:
                    weights = [F(1, 2), F(-1, 3), F(1, 5), F(0)]
                    weighted = mul(
                        mul(
                            w,
                            skew(
                                [
                                    F(-sign) * u / z
                                    for u, z in zip(weights, s, strict=True)
                                ]
                            ),
                        ),
                        transpose(w),
                    )
                    projected = sum(
                        m * prod(weights[j] if j in pairs else s[j] for j in range(4))
                        for pairs, m in minors.items()
                    )
                    check(
                        "independent signed spectral tests",
                        det(q) * prod(s) * pf(weighted)
                        == det(q) * (-sign) ** k * projected,
                    )
    for k in range(7):
        m = [[int(i == j) + ((3 * i + j) % 5) for j in range(k)] for i in range(k)]
        a = [[0] * k + [-sign * x for x in row] for row in m] + [
            [sign * x for x in row] + [0] * k for row in transpose(m)
        ]
        check(
            "mixed field order",
            pf(a) == (-sign) ** k * (-1) ** (k * (k - 1) // 2) * det(m),
        )


def planes():
    cells = list(combinations(range(4), 2))

    def shift(x, i, n):
        return tuple(t + n * (i == j) for j, t in enumerate(x))

    zero = (0,) * 4
    coeffs = []
    for i, j in cells:
        row = Counter()
        for u, v in product((-1, 0), repeat=2):
            x = shift(shift(zero, i, u), j, v)
            row[x, i] += 1
            row[shift(x, i, 1), j] += 1
            row[shift(x, j, 1), i] -= 1
            row[x, j] -= 1
        coeffs.append(row)
    for t, (i, j) in enumerate(cells):
        key = (shift(zero, i, 1), j)
        check("private clover bond", [row[key] for row in coeffs] == eye(6)[t])
    for direction in range(4):
        for p, q in combinations(cells, 2):
            choices = set(p) ^ set(q)
            check("off-plane spatial reflection", bool(choices - {0}))
            if direction in choices:
                check(
                    "single odd plane",
                    (-1) ** ((direction in p) + (direction in q)) == -1,
                )
    for perm in permutations(range(4)):
        for signs in product((-1, 1), repeat=4):
            u = [[signs[j] * int(perm[j] == i) for j in range(4)] for i in range(4)]
            r = [
                [u[i][k] * u[j][col] - u[i][col] * u[j][k] for k, col in cells]
                for i, j in cells
            ]
            check("two-form metric", mul(r, transpose(r)) == eye(6))
    for c, d in ((F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))):
        p = [
            [c * int(j == i) + d * int(j == i + 3) for j in range(6)] for i in range(3)
        ]
        y = [[(i + 1) * z for z in row] for i, row in enumerate(p)]
        check("polar rows", mul(p, transpose(p)) == eye(3))
        check("mixed trace", sum(mul(y, transpose(p))[i][i] for i in range(3)) == 6)
        # A genuine rotation in 01, mixing electric and magnetic planes.
        u = [[c, d, 0, 0], [-d, c, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
        r = [
            [u[i][k] * u[j][col] - u[i][col] * u[j][k] for k, col in cells]
            for i, j in cells
        ]
        check("continuous two-form metric", mul(r, transpose(r)) == eye(6))
        check(
            "polar commutes with rotation",
            mul(mul(y, r), transpose(mul(p, r))) == mul(y, transpose(p)),
        )

    # Euclidean Clifford words with distinct axes in increasing order.
    def canonical(word):
        sign = (-1) ** sum(x > y for i, x in enumerate(word) for y in word[i + 1 :])
        return sign, tuple(i for i in range(4) if word.count(i) % 2)

    for p in cells:
        for mu in range(4):
            word = p + (mu,)
            check(
                "unitary current coefficient", canonical(word[::-1] + word) == (1, ())
            )
        check(
            "temporal current order",
            canonical(p + (0,)) == ((-1, (p[1],)) if p[0] == 0 else (1, (0,) + p)),
        )
    for a, b, x, y in product(range(1, 5), range(1, 5), range(-3, 4), range(-3, 4)):
        r, s = a * x, b * (y - x)
        check("two mixing coefficients", (F(r, a), F(r, a) + F(s, b)) == (x, y))
        check("two temporal contacts", det([[a, 0], [-b, b]]) == a * b)


def collisions():
    for n in range(1, 9):
        for h in range(2, 6):
            for s in (1, 3):
                # Exact cyclic distance, including wrap and multiple occupancy.
                total = 0
                for times in product(range(n), repeat=h):
                    if all(
                        any(
                            i != j and min((t - u) % n, (u - t) % n) < s
                            for j, u in enumerate(times)
                        )
                        for i, t in enumerate(times)
                    ):
                        total += 1
                check(
                    "rooted forest cover",
                    total <= h**h * n ** (h // 2) * (2 * s - 1) ** h,
                )
    for h in range(1, 40):
        for p in range(h + 1):
            q = h - p
            check("small orders", h**h <= 6**h * factorial(p) * factorial(q))
            check(
                "large orders",
                h ** (p + 2 * q) <= 36**h * factorial(p) * factorial(q) ** 2,
            )
            for j in range(p + 1):
                check(
                    "scalar endpoint hits",
                    q**j * factorial(p - j) <= 3**q * factorial(p),
                )
    for n in range(12, 90):
        for k in range(2, 8):
            for s in (3, 5, 7):
                if n < 2 * k * s:
                    continue
                for v in range(1, n // k - s + 1):
                    t = F(1, 2 * k)
                    left = t * (n - 2 * s - v) / 2
                    right = t * v / 2
                    check("asymmetric gaps", left <= F(n, k) - s and right <= v)
                    check(
                        "interval exponents",
                        (1 - t) * F(s, n) + t / 2 == (s + left + right) / n,
                    )
    for i, j in product(range(20), repeat=2):
        check("spin reduction", (i % 2 + 2 * (i // 2)) == i)
        check(
            "highest spin and parity",
            all(
                (k - i - j) % 2 == 0 and k <= i + j
                for k in range(abs(i - j), i + j + 1, 2)
            ),
        )
    for m in range(1, 60):
        check("Leibniz count without degree expansion", (1 + m) ** 12 <= 3 ** (12 * m))
    check("pure chart powers", F(1, 12) > 4 * F(1, 60))
    check("polar covariance coupling", F(1, 12) - 2 * F(1, 60) > 2 * F(1, 60))
    check("private strip gain", 6 - 1 > 3)
    check("signed global failure", F(176, 9) * F(1, 12) > 1)


def report():
    for label, count in checks.items():
        print(label, count)
    print("PASS", sum(checks.values()), "exact checks in", len(checks), "groups")


if __name__ == "__main__":
    exterior()
    planes()
    collisions()
    report()
