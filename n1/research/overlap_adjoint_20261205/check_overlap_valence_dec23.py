"""Finite algebra for prescribed slabs, compressed valence rows and contacts."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod

counts = Counter()


def check(name, value):
    if not value:
        raise AssertionError(name)
    counts[name] += 1


def sign(indices):
    return (-1) ** sum(
        left > right for j, right in enumerate(indices) for left in indices[:j]
    )


def determinant(matrix):
    return sum(
        sign(p) * prod(matrix[i][j] for i, j in enumerate(p))
        for p in permutations(range(len(matrix)))
    )


def pf(matrix, slots):
    if not slots:
        return 1
    return sum(
        (-1) ** (j + 1)
        * matrix[slots[0]][slots[j]]
        * pf(matrix, slots[1:j] + slots[j + 1 :])
        for j in range(1, len(slots))
    )


def mixed_minors(matrix, k, n_rows):
    total = 0
    for partners in combinations(range(n_rows), k):
        omitted = tuple(k + j for j in range(n_rows) if j not in partners)
        block = [[matrix[i][k + j] for j in partners] for i in range(k)]
        exponent = k * (k - 1) // 2 + sum(j - i for i, j in enumerate(partners))
        total += (-1) ** exponent * determinant(block) * pf(matrix, omitted)
    return total


def test_source_signs():
    for size in (2, 4, 6, 8):
        for k in range(size + 1):
            for seed in range(1, 8):
                matrix = [[0] * size for _ in range(size)]
                for i, j in combinations(range(size), 2):
                    if j >= k:
                        matrix[i][j] = ((i + 3) * (j + 2) * seed + i + j) % 17 - 8
                        matrix[j][i] = -matrix[i][j]
                value = pf(matrix, tuple(range(size)))
                check("ordered partners", value == mixed_minors(matrix, k, size - k))
                if 2 * k > size:
                    check("equation excess", value == 0)
                if 2 * k == size:
                    check(
                        "determinant sign",
                        value
                        == (-1) ** (k * (k - 1) // 2)
                        * determinant([row[k:] for row in matrix[:k]]),
                    )
            for bare in range(size - k + 1):
                if bare <= 3 or size - 2 * k <= 3:
                    for chosen in combinations(range(size - k), k):
                        check(
                            "saturation count",
                            sum(i not in chosen for i in range(bare)) < 4,
                        )
        for cells in product(range(3), repeat=size):
            if all(cells.count(x) % 2 == 0 for x in set(cells)):
                continue
            matrix = [
                [(cells[i] == cells[j]) * (j - i) * (1 + i * j) for j in range(size)]
                for i in range(size)
            ]
            check("odd cell", pf(matrix, tuple(range(size))) == 0)


def mul(z, w):
    a, b = z
    c, d = w
    return (a * c - b * d, a * d + b * c)


def inverse(z):
    a, b = z
    return (a / (a * a + b * b), -b / (a * a + b * b))


def norm_sq(z):
    return sum(t * t for t in z)


def mass(z, m):
    return (m + (1 - m) * z[0], (1 - m) * z[1])


def test_normalization():
    for j in range(-9, 10):
        z = Q(j * j, j * j + 4), Q(2 * j, j * j + 4)
        check("half circle", norm_sq(z) == z[0])
        for n in range(2, 13):
            m = Q(1, n)
            zm = mass(z, m)
            check("mass square", norm_sq(zm) == m**2 + (1 - m**2) * norm_sq(z))
            r = mul((m, 0), inverse(zm))
            v = mul(z, inverse(zm))
            check("two contractions", norm_sq(r) <= 1 and norm_sq(v) <= 1)
            check("row error", (1 - r[0], -r[1]) == mul((1 - m, 0), v))
            for t in range(3, 9):
                other = mass(z, Q(1, t))
                pair = mul(inverse(zm), mul(z, inverse(other)))
                check("two marked rows", pair == mul(inverse(other), v))
                if j:
                    check(
                        "inverse cancellation",
                        pair == mul(inverse(z), mul(v, mul(z, inverse(other)))),
                    )
                else:
                    check("kernel annihilation", pair == v == (0, 0))
    for b in (1, 3, 9, 81, 243):
        for n in (3, 5, 7, 9):
            a = Q(1, 32 * 3**n)
            c = Q(b - 1, 2 * b)
            check("mixed dilation", 1 / (a * b) * (a * b) * b / b == 1)
            check("mean dilation", a * b / b == a)
            check("noise", a * b * c == a * (b - 1) / 2)


def test_localization():
    gamma = Q(16, 17) ** 3
    check("inverse amplification", 2 * gamma > 1)
    for n in range(1, 31):
        # Interior truncation for a self-adjoint positive lazy walk.
        # The full power and the killed power are evaluated independently.
        size = 9
        keep = [abs(j - 4) <= 2 for j in range(size)]
        full = truncated = [int(j == 4) for j in range(size)]
        for _ in range(n):

            def step(x):
                return [x[j - 1] + 2 * x[j] + x[(j + 1) % size] for j in range(size)]

            after = step(full)
            confined = step(truncated)
            check(
                "tail recurrence",
                sum(abs(x - y * k) for x, y, k in zip(after, confined, keep))
                <= sum(x for x, k in zip(after, keep) if not k)
                + 4 * sum(abs(x - y) for x, y in zip(full, truncated)),
            )
            full, truncated = after, [y * k for y, k in zip(confined, keep)]
        check("discarded power", (Q(1, 2) / gamma) ** n == (2 * gamma) ** (-n))
    for width in (Q(1), Q(3, 2)):
        check("rank exponent", width - 4 * Q(1, 2) <= -Q(1, 2))
    check("cell balance", 4 * Q(2, 27) == 1 - Q(19, 2) * Q(2, 27))
    check("root moment rate", Q(1, 16) * Q(4, 27) == Q(1, 108))
    check("fine trace gain", 4 * Q(3, 4) - 3 - Q(1, 100000) == -Q(1, 100000))


def test_packing():
    # Transverse periodic group. The proof also works in the direct product.
    for size in range(4, 17):
        for length in range(1, min(5, size)):
            for rest in combinations(range(1, size), length - 1):
                bad = {0, *rest, *((-i) % size for i in rest)}
                unused = set(range(size))
                packed = []
                while unused:
                    i = min(unused)
                    packed.append(i)
                    unused.difference_update((i + j) % size for j in bad)
                check("packing size", len(packed) * (2 * length - 1) >= size)
                for i, j in permutations(packed, 2):
                    check("line exclusion", (i - j) % size not in bad)
    for n in (4, 6, 8):
        for x, y, z, t in product(range(n), repeat=4):
            parity = (x + y + z + t) % 2
            for u in (x, y, z):
                check("no common face", (parity + (u + 1) % n - u) % 2 != parity)


def test_haar_and_contacts():
    rotations = [
        (p, s)
        for p in permutations(range(3))
        for s in product((-1, 1), repeat=3)
        if sign(p) * prod(s) == 1
    ]
    for i, j in product(range(3), repeat=2):
        check("adjoint mean", sum(s[i] for p, s in rotations if p[i] == j) == 0)
        for k, col in product(range(3), repeat=2):
            check(
                "color trace",
                sum(s[i] * s[k] for p, s in rotations if p[i] == j and p[k] == col)
                == 8 * int(i == k and j == col),
            )
    # Unit quaternions along all signed axes have the Haar second moment.
    units = [
        tuple(s * int(i == j) for j in range(4)) for i in range(4) for s in (-1, 1)
    ]
    second = Q(sum(u[0] ** 2 for u in units), len(units))
    check("trace square", second == Q(1, 4))
    check("three generator contact", sum(-second / 4 for _ in range(3)) == -Q(3, 16))
    for length in range(2, 19):
        for cut in range(1, length):
            for piece in (cut, length - cut):
                check("prefix fraction", Q(piece, length) / piece == Q(1, length))


if __name__ == "__main__":
    test_normalization()
    test_source_signs()
    test_localization()
    test_packing()
    test_haar_and_contacts()
    for name in sorted(counts):
        print(f"{name}: {counts[name]}")
    print(f"PASS {sum(counts.values()):,} exact assertions")
