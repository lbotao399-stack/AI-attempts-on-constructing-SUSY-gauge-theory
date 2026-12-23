"""Issue 305. Exact finite diagnostics for overlap_independent_origin_dec23.md.

OpenAI Codex GPT-6, human operator Li Botao. Standard library only.
The matrices are algebraic circle fixtures, not the interacting gauge law.
No angular estimate, thermodynamic limit or uniform probability is tested.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod

checks = Counter()


def require(label, condition):
    if not condition:
        raise AssertionError(label)
    checks[label] += 1


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return [list(row) for row in zip(*a)]


def add(a, b, factor=1):
    return [
        [x + factor * y for x, y in zip(u, v, strict=True)]
        for u, v in zip(a, b, strict=True)
    ]


def mul(a, *args):
    for b in args:
        cols = tr(b)
        a = [
            [sum(x * y for x, y in zip(row, col, strict=True)) for col in cols]
            for row in a
        ]
    return a


def scale(t, a):
    return [[t * x for x in row] for row in a]


def inverse(a):
    """Return determinant and inverse by simultaneous exact elimination."""
    n = len(a)
    aug = [list(row) + e for row, e in zip(a, eye(n), strict=True)]
    det = F(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if aug[i][j]), None)
        if pivot is None:
            return F(0), None
        if pivot != j:
            aug[j], aug[pivot] = aug[pivot], aug[j]
            det = -det
        k = aug[j][j]
        det *= k
        aug[j] = [x / k for x in aug[j]]
        for i in range(n):
            if i != j and aug[i][j]:
                value = aug[i][j]
                aug[i] = [x - value * y for x, y in zip(aug[i], aug[j], strict=True)]
    return det, [row[n:] for row in aug]


def fine(a, b):
    # A zero block represents an exact kernel. On each other block
    # (1 - u J)^-1 is real normal on the half-overlap circle, J^2=-1.
    d = scale(0, eye(4))
    for k, u in ((0, a), (2, b)):
        if u is not None:
            v = F(1, 1 + u * u)
            d[k][k] = d[k + 1][k + 1] = v
            d[k][k + 1], d[k + 1][k] = -u * v, u * v
    return d


def row(u):
    c, s = F(1 - u * u, 1 + u * u), F(2 * u, 1 + u * u)
    return [[c, F(0), s, F(0)], [F(0), c, F(0), s]]


def shifted(d, t, q):
    return add(d, mul(tr(q), q), t)


def determinant_test(a, m, n):
    # (16) with a second identical block for the Majorana fixture.
    h = mul(tr(a), a)
    k = mul(h, h, h)
    num = inverse(add(k, eye(4), F(1, n**6)))[0] ** 2
    den = inverse(h)[0] ** 6
    if m is None:
        require("singular polynomial test", num > 0 and not den)
        return
    g = mul(tr(m), m)
    f = scale(F(1, n**6), mul(g, g, g))
    big = inverse(add(eye(4), f))[0]
    require("inverse free determinant", num == den * big**2)
    require("pair expansion", 1 + 2 * sum(f[i][i] for i in range(4)) <= 2 * big)
    require("power test", (num**4 <= n * den**4) == (big**8 <= n))


def matrices():
    # Double the real four by four fixture by a second identical copy.
    # Its |det|^(1/2) is the undoubled real determinant. Terminal r=4.
    i2, i4 = eye(2), eye(4)
    qs = [row(u) for u in (0, 1, F(1, 2), F(-1, 3))]
    for b, (a1, a2) in product(
        (3, 9, 81), combinations_with_replacement((None, 0, F(1, 7), -2, 19, 10000), 2)
    ):
        n, t, c = 32 * b, F(2, b - 1), F(b - 1, 2 * b)
        d = fine(a1, a2)
        p, g = inverse(d)
        require("fine circle", add(d, tr(d)) == scale(2, mul(tr(d), d)))
        determinant_test(d, g, n)
        values = []
        for q in qs:
            require("real coisometry", mul(q, tr(q)) == i2)
            a = shifted(d, t, q)
            det, m = inverse(a)
            values.append((a, det))
            require("monotone density", det >= p >= 0)
            determinant_test(a, m, n)
            if m is None:
                require("absent top", p == 0)
                continue
            x = scale(t, mul(q, m, tr(q)))
            one = add(i2, x, -1)
            resp = scale(1 + t, one)
            top = c**2 * det
            require("real part right", add(m, tr(m)) == mul(tr(m), add(a, tr(a)), m))
            require("real part left", add(m, tr(m)) == mul(m, add(a, tr(a)), tr(m)))
            require("rank determinant", p == det * inverse(one)[0])
            require("shifted equation", mul(d, m, tr(q)) == mul(tr(q), one))
            require(
                "response circle", add(resp, tr(resp)) == scale(2, mul(tr(resp), resp))
            )
            require("top contact", top * inverse(resp)[0] == (c * (1 + t)) ** 2 * p)
            loss = add(i2, resp, -1)
            require(
                "quadratic defect",
                add(i2, mul(tr(resp), resp), -1) == mul(tr(loss), loss),
            )
            deficit = 1 - inverse(resp)[0]
            require(
                "vacuum comparison",
                0 <= deficit <= 2 * sum(y * y for v in loss for y in v),
            )
            if not p:
                require("rescued exact zero", inverse(one)[0] == 0 and deficit == 1)
                continue
            restored = add(m, mul(m, tr(q), inverse(one)[1], q, m), t)
            require("shift deletion", restored == g)
            inner = inverse(add(i2, mul(q, g, tr(q)), t))[1]
            require("shift insertion", add(g, mul(g, tr(q), inner, q, g), -t) == m)
            require("normal inverse", add(g, tr(g)) == scale(2, i4))
            require("shift contraction", mul(m, tr(q)) == mul(g, tr(q), inner))
        for (a, det), q, (_, other) in (
            (z, q, v) for z in values for q, v in zip(qs, values, strict=True)
        ):
            both = inverse(shifted(a, t, q))[0]
            require("two origin comparison", both >= max(det, other))


def origin_laws():
    # A finite translation orbit. Independence and size bias give
    # different probabilities even though the translated masses agree.
    mass = (F(2), F(3), F(10), F(0))
    passed = (True, True, False, False)
    for s in range(4):
        translated = [mass[(i - s) % 4] for i in range(4)]
        require("translation", sum(mass) == sum(translated))
    independent = sum(
        mass[i] * passed[(i - s) % 4] for i, s in product(range(4), repeat=2)
    ) / (4 * sum(mass))
    biased = sum(
        mass[(i - s) % 4] * passed[(i - s) % 4] for i, s in product(range(4), repeat=2)
    ) / (4 * sum(mass))
    require("independent field", independent == F(1, 2) and biased == F(1, 3))
    # Sample nonconstant directional widths, each missing one coordinate.
    for base in (3, 9):
        for seed in range(6):
            total = 0
            third = [0] * 4
            for x in product(range(base), repeat=4):
                ms = []
                for i in range(4):
                    u, v, w = x[:i] + x[i + 1 :]
                    h = (2 * u + v * w + seed * i + w) % base
                    width = base if h == 0 else (3 if h % 3 == 0 else 1)
                    ms.append(width)
                    third[i] += width**3
                total += prod(ms)
            require("four projections", total**3 * base**4 <= prod(third))


def string_costs():
    # d' and the cube root of d'' are integers. Enumerate unordered
    # strings; the cost and the count of witnesses are permutation invariant.
    types = ((1, 0), (2, 1), (1, 2), (5, 0), (1, 3), (11, 2), (65, 1))
    for h in (3, 9):
        for data in combinations_with_replacement(types, h):
            length = sum(F(1, v + w**3) for v, w in data)
            strong = sum(4 * length * v >= h for v, _ in data)
            close = sum(4 * length * w**3 >= h for _, w in data)
            require("separate witnesses", max(strong, close) * 4 >= h)
            if strong * 4 >= h:
                require(
                    "endpoint price",
                    4**4 * length**3 * sum(v**3 for v, _ in data) >= h**4,
                )
            if close * 4 >= h:
                require(
                    "margin price", 4**4 * length * sum(w for _, w in data) ** 3 >= h**4
                )


def exponents():
    require("rank power", F(1, 2) == 6 * F(1, 12))
    require("density comparison", F(7, 48) == F(1, 4) * (F(1, 2) + F(1, 12)) < F(1, 6))
    require("width endpoint", (6 + F(4, 13)) / 7 == F(82, 91) < F(12, 13))
    require("width collar", 4 / (4 + F(1, 3)) == F(12, 13))
    require("two powers", 4 - 4 * F(12, 13) == F(4, 13))
    require("slack", F(4, 13) - F(1, 6) - F(1, 78) == F(5, 39) > F(1, 8))
    require("source powers", F(1, 8) / 3 == F(1, 24) and F(1, 8) / 6 == F(1, 48))
    for k in range(129):
        x = F(k, 17)
        require("rank scalar", (1 + 96 * x) ** 6 <= 97**6 * (1 + x**6))
        require(
            "ordered log derivative",
            6 * x**5 / (1 + x**6) + x**5 / (2 * (1 + x**6)) <= F(13, 2),
        )


if __name__ == "__main__":
    matrices()
    origin_laws()
    string_costs()
    exponents()
    for key in sorted(checks):
        print(f"{key}: {checks[key]}")
    print(f"PASS {sum(checks.values()):,} exact finite checks")
