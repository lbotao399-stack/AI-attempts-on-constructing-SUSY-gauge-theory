"""Finite exact checks of transported overlap rows and their mixed contacts.

OpenAI Codex GPT-6 /root under Li Botao. No asymptotic or ensemble result
is inferred from these checks.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from random import Random

rng = Random(2026122301)
checks = Counter()


def check(topic, condition):
    if not condition:
        raise AssertionError((topic, checks[topic]))
    checks[topic] += 1


# Exterior exponential, left tags followed by six field slots.
# Even decomposable monomials commute and square to zero.
def exponential(terms):
    out = {0: F(1)}
    for i, j, value in terms:
        if not value or i == j:
            continue
        bits = (1 << i) | (1 << j)
        for mask, coeff in list(out.items()):
            if mask & bits:
                continue
            swaps = int(i > j)
            for slot in (i, j):
                swaps += (mask >> slot).bit_count()
            new = mask | bits
            out[new] = out.get(new, 0) + (-1) ** swaps * value * coeff
    return {k: v for k, v in out.items() if v}


def skew_pair(x, y, weights):
    return sum(
        w * (x[i] * y[i + 1] - x[i + 1] * y[i]) for i, w in zip(range(0, 6, 2), weights)
    )


def berezin(m, rows):
    # C is the direct sum of [0,1; -1,0]. D has four zero slots.
    # D_m has eigenvalues m,m,m,m,1,1. C^{-1}=-C.
    a = F(1, 4)
    q = len(rows)
    weights = [m, m, F(1)]
    terms = [(q + 2 * j, q + 2 * j + 1, w) for j, w in enumerate(weights)]
    for i, row in enumerate(rows):
        for j, value in enumerate(row):
            w = 2 * weights[j // 2] if i < 2 else F(1, 2)
            terms.append((i, j + q, value * w))
    terms.append((0, 1, skew_pair(rows[0], rows[1], weights) / a))
    poly = exponential(terms)
    raw = {mask % (1 << q): value for mask, value in poly.items() if mask >> q == 63}
    if m:
        prediction = []
        for i, x in enumerate(rows):
            for j in range(max(2, i + 1), q):
                factors = [1, 1, 1] if i < 2 else [a / w for w in weights]
                prediction.append((i, j, -skew_pair(x, rows[j], factors)))
        expected = {s: m * m * v for s, v in exponential(prediction).items()}
        check("full source polynomial", raw == expected)
    else:
        check("massless vacuum", raw.get(0, 0) == 0)
        for mask in range(1 << q):
            eq = (mask & 3).bit_count()
            ord_count = (mask >> 2).bit_count()
            if eq >= ord_count or ord_count - eq < 4:
                check("null-sector saturation", raw.get(mask, 0) == 0)
    return raw


basis = [tuple(int(i == j) for i in range(6)) for j in range(6)]
special = basis[4:] + basis
for m in (F(0), F(1, 81), F(1, 3), F(1)):
    raw = berezin(m, special)
    check("two-pair saturation", raw[0b00111100] == F(1, 16))
    check("equation correction", raw.get(3, 0) == 0)
    check("all tags", raw[255] == -F(1, 16))
    for _ in range(12):
        rows = [tuple(rng.randrange(-2, 3) for _ in range(6)) for _ in range(7)]
        berezin(m, rows)


# The time window used by each of the two translated endpoints is last.
for n in (8, 12, 16):
    for length in range(2, n // 2):
        for residue in range(length):
            windows = [
                set(range(t - length, t))
                for t in range(length, n)
                if t % length == residue
            ]
            check(
                "disjoint time windows",
                sum(map(len, windows)) == len(set().union(*windows)),
            )
        for cutoff in range(length, n + 1):
            for t in range(length, n):
                start = max(0, t - cutoff)
                check("six-run prefix", start <= t - length)
                for seam in range(n):

                    def sign(u, v):
                        return (-1) ** ((v + seam) // n - (u + seam) // n)

                    check("spin seam", sign(0, start) * sign(start, t) == sign(0, t))
                    check("seam Jacobian", sign(0, t) ** 12 == 1)
for n in (4, 6):
    sites = list(product(range(n), repeat=3))
    for shift in sites[1:]:
        for parity in range(2):
            use = Counter()
            for x in sites:
                if sum(x) % 2 == parity:
                    y = tuple((a + b) % n for a, b in zip(x, shift))
                    use[x] += 1
                    use[y] += 1
                    check("distinct lines", x != y)
            check("conditional influence", max(use.values()) <= 2)
        for axis in range(3):
            y = tuple((x + int(i == axis)) % n for i, x in enumerate(shift))
            check("free bond parity", (sum(y) - sum(shift)) % 2 == 1)


# Powers in the common event, low projection, inverse and two mass windows.
t = F(1, 10)
h = F(1, 25)
gain = min(F(1, 2) - 4 * t, t - h, 3 * h / 2, F(1, 12))
check("powers", gain == F(3, 50))
check("powers", 2 * gain - F(1, 10) == F(1, 50))
check("powers", gain - F(1, 20) == F(1, 100))
check("powers", F(3, 2) - 1 - F(1, 3) == F(1, 6))
for integer in range(2, 30):
    for gap in (0, 1, 2):
        beta = integer**25 + gap
        check("floor", integer**25 <= beta < (integer + 1) ** 25)
        check("floor", beta <= (2 * integer) ** 25)
for i, j in product(range(17), repeat=2):
    s, m = F(i, 16), F(j, 16)
    squared = m**2 + (1 - m**2) * s**2
    check("sea singular values", max(m, s) ** 2 <= squared <= 1)


# Fine positive links indexed by (axis, start). Axis order t,x,y,z.
def path(root, end, kind, short):
    delta = [y - x for x, y in zip(root, end)]
    t, x, y, z = delta
    if kind == "tree":
        pieces = [
            (i, d * (delta[i] // d % 3))
            for d in (729, 243, 81, 27, 9, 3, 1)
            for i in range(4)
        ]
    elif kind == "four":
        pieces = [(1, x), (2, y), (3, z), (0, t)]
    else:
        pieces = [
            (2, y),
            (3, z),
            (1, max(x - short, 0)),
            (0, max(t - short, 0)),
            (1, min(x, short)),
            (0, min(t, short)),
        ]
    links = []
    u = list(root)
    for axis, length in pieces:
        for _ in range(length):
            links.append((axis, tuple(u)))
            u[axis] += 1
    check("path endpoints", tuple(u) == end)
    return links


def cancel(left, right):
    common = 0
    for x, y in zip(reversed(left), reversed(right)):
        if x != y:
            break
        common += 1
    return left[: len(left) - common], right[: len(right) - common]


def classify(root, end, kind, other):
    origin = (0,) * 4
    large = path(origin, end, kind, 30)
    small = path(root, end, other, 30)
    first, second = cancel(large, small)
    if kind == other == "tree":
        check("nested trees", not second and first == path(origin, root, "tree", 30))
        return
    if kind == other:
        order = (1, 2, 3, 0) if kind == "four" else (2, 3, 1, 0)
        diff = [i for i in order if root[i]]
        if not diff or diff[-1] == order[0]:
            check(
                "fixed connector",
                not second and first == path(origin, root, kind, 30)
                if kind == "four"
                else (
                    not second
                    and all(axis == 2 for axis, _ in first)
                    and len(first) == root[2]
                ),
            )
            return
        last = diff[-1]
        private = [(i, point) for i, point in first if i == last]
        check(
            "moving connector",
            len(private) == root[last] and all(i != last for i, _ in second),
        )
        check(
            "moving transverse coordinate",
            all(pt[order[0]] == end[order[0]] for _, pt in private),
        )
    else:
        counts = Counter(large + small)
        t, x, y, z = end
        if "tree" in (kind, other):
            selected = [(0, (u, x, y, z)) for u in range(t - 30, t - 15)]
        else:
            selected = [(1, (t - 30, u, y, z)) for u in range(x - 30, x)]
        check("private segment", all(counts[e] == 1 for e in selected))


for indices in product(range(3), repeat=4):
    root = tuple(243 * i for i in indices)
    end = tuple(u + k for u, k in zip(root, (112, 122, 117, 145)))
    for types in product(("tree", "four", "six"), repeat=2):
        classify(root, end, *types)


# The proper signed permutation group has the two adjoint moments used
# in the example. It is only a finite test, not a gauge sampler.
rotations = []
for perm in permutations(range(3)):
    inversions = sum(x > y for i, x in enumerate(perm) for y in perm[i + 1 :])
    for signs in product((-1, 1), repeat=3):
        if prod(signs) * (-1) ** inversions == 1:
            rotations.append(
                tuple(signs[i] * int(perm[i] == j) for i in range(3) for j in range(3))
            )
check("octahedral order", len(rotations) == 24)
for i, j in product(range(9), repeat=2):
    check("Haar first moment", sum(r[i] for r in rotations) == 0)
    check("Haar second moment", sum(r[i] * r[j] for r in rotations) == 8 * int(i == j))
print("overlap thermal rows:", sum(checks.values()), "exact checks")
print(dict(sorted(checks.items())))
