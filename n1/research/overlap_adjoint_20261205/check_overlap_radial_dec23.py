"""Finite overlap reflection, disjoint spectral bands and local corrections.

Li Botao, operator. OpenAI Codex GPT-6 /root. The two-site charge model
tests algebra, not the physical ensemble or any limiting estimate.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb

checks = Counter()


def check(topic, value):
    if not value:
        raise AssertionError((topic, checks[topic]))
    checks[topic] += 1


def exponential(terms):
    # Multiply the exact exterior factors 1 + coefficient * xi_i xi_j.
    out = {0: F(1)}
    for i, j, value in terms:
        if not value or i == j:
            continue
        pair = (1 << i) | (1 << j)
        for mask, coeff in list(out.items()):
            if mask & pair:
                continue
            n = int(i > j) + (mask >> i).bit_count() + (mask >> j).bit_count()
            new = mask | pair
            out[new] = out.get(new, 0) + (-1) ** n * value * coeff
    return {k: v for k, v in out.items() if v}


def mat(f):
    return tuple(tuple(f(i, j) for j in range(8)) for i in range(8))


def trans(a):
    return tuple(zip(*a))


def mul(a, b):
    return mat(lambda i, j: sum(a[i][k] * b[k][j] for k in range(8)))


def plus(a, b, c=1):
    return mat(lambda i, j: a[i][j] + c * b[i][j])


def scale(c, a):
    return mat(lambda i, j: c * a[i][j])


def quadratic(kernel, base=0):
    return [
        (i + base, j + base, kernel[i][j]) for i in range(8) for j in range(i + 1, 8)
    ]


eye = mat(lambda i, j: int(i == j))
zero = scale(0, eye)
c = mat(lambda i, j: (2 * ((i // 2) % 2) - 1) * (-1) ** i if j == i ^ 1 else 0)
cinv = trans(c)
s = mat(lambda i, j: (-1, 1, 1, -1)[i % 4] if i + j == 7 else 0)
check("donor charge", mul(c, cinv) == eye and c == scale(-1, cinv))
check("signed permutation", mul(s, s) == eye and s == trans(s))
check("reflection reversal", mul(mul(s, cinv), s) == c)

# D is the orthogonal projection onto the equal-site summand. It lies
# on the overlap circle. Its four-slot null space crosses the two halves.
d = mat(lambda i, j: F(1, 2) if i % 4 == j % 4 else F(0))
p = plus(eye, d, -1)
check("normal circle", mul(trans(d), d) == d and d == trans(d))
check("disjoint bands", mul(p, d) == zero and mul(p, p) == p)
check("quartet", sum(p[i][i] for i in range(8)) == 4)
for m in (F(1, 81), F(2, 9), F(5, 7), F(1)):
    dm = plus(d, p, m)
    inv = plus(d, p, 1 / m)
    check("inverse", mul(dm, inv) == eye)
    check("reflection", mul(s, dm) == mul(dm, s))
    for band in (p, d, eye):
        b = mul(mul(band, inv), cinv)
        check("skew band", b == scale(-1, trans(b)))
    for z1, z2 in product(range(-3, 4), repeat=2):
        b = plus(scale(z1, mul(mul(p, inv), cinv)), mul(mul(d, inv), cinv), z2)
        check("independent marks", b == mul(plus(scale(z1 / m, p), d, z2), cinv))
        if z1 == z2:
            check("remove split", b == scale(z1, mul(inv, cinv)))

    for eps in (F(0), F(1, 12), -F(1, 5)):
        # A local charge-compatible row matrix. The reflected half
        # exchanges its two spin pairs. There is no inverse in a row.
        a = mat(lambda i, j: 1 + eps * (1, -1, -1, 1)[i // 2] if i == j else 0)
        local = mul(a, cinv)
        check("local reflection", mul(s, a) == mul(a, s))
        check("skew subtraction", trans(local) == scale(-1, local))
        check(
            "cross block absent",
            all(not local[i][j] for i in range(4) for j in range(4, 8)),
        )
        if eps and m != 1:
            check("noncommuting", mul(a, dm) != mul(dm, a))
        after = mul(mul(mul(a, inv), cinv), trans(a))
        residual = plus(after, local, -1)
        check("residual", residual == mul(mul(mul(a, inv), plus(a, dm, -1)), cinv))
        check("reflected contraction", mul(mul(s, residual), s) == trans(residual))
        if m != 1:
            check("cross contraction survives", residual[0][5] != 0)
        for i, j in product(range(4), repeat=2):
            # Four equations from opposite halves followed by two
            # ordinary tags. The direct integral uses both site pairs.
            ids = [i, i ^ 1, 7 - j, 7 - (j ^ 1), j, 7 - i]
            q = len(ids)
            rows = [tuple(2 * x for x in a[t]) for t in ids[:4]] + [
                tuple(F(x, 2) for x in eye[t]) for t in ids[4:]
            ]
            terms = quadratic(mul(c, dm), q)
            terms += [
                (k, q + col, x)
                for k, row in enumerate(rows)
                for col, x in enumerate(row)
            ]
            correction = [
                (k, col, -4 * local[ids[k]][ids[col]])
                for k in range(4)
                for col in range(k + 1, 4)
            ]
            integrated = {
                mask % (1 << q): v
                for mask, v in exponential(terms + correction).items()
                if mask >> q == 255
            }
            vacuum = integrated[0]
            check("positive orientation", vacuum == m**2)
            mix = mul(mul(a, inv), cinv)
            ordinary = mul(inv, cinv)
            expected = []
            for k, x in enumerate(ids):
                for col in range(k + 1, q):
                    y = ids[col]
                    if col < 4:
                        value = 4 * residual[x][y]
                    elif k < 4:
                        value = mix[x][y]
                    else:
                        value = F(1, 4) * ordinary[x][y]
                    expected.append((k, col, value))
            check(
                "all signs",
                integrated == {u: vacuum * v for u, v in exponential(expected).items()},
            )

for k in range(1, 90):
    check("coefficient tail", 0 < F(comb(2 * k, k), 4**k) <= 1)
    for tau_over_a in range(8 * k, 8 * k + 8):
        check("positive support", 2 * k - 1 < F(tau_over_a, 4))
    for x in (F(1, 2), F(1), F(4), F(9), F(49)):
        t = 1 - x / 64
        check("geometric tail", 0 <= t**k / (1 - t) <= 128 * F(127, 128) ** k)

# Count exactly how many free lines of a given parity appear when
# averaging translations of a fixed sublist on a periodic 3D slice.
for side in (4, 6, 8, 10):
    points = tuple(product(range(side), repeat=3))
    for q in range(1, 9):
        offsets = {(i % side, (i // 2) % side, (3 * i) % side) for i in range(4 * q)}
        translated = Counter()
        for x in points:
            if sum(x) % 2:
                continue
            for y in offsets:
                if sum(y) % 2:
                    continue
                translated[tuple((col + r) % side for col, r in zip(x, y))] += 1
        for y in points:
            check("free line frequency", translated[y] * 2 <= 8 * q)
            if sum(y) % 2:
                check("conditioned line", translated[y] == 0)
print(f"Overlap radial: {sum(checks.values())} exact checks")
print(dict(sorted(checks.items())))
