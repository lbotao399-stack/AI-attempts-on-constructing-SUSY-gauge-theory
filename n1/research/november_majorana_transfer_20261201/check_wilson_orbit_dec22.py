"""Finite algebra and geometry accompanying the Wilson orbit proof.

OpenAI Codex GPT-6 /root under Li Botao. This file does not bound a
continuum probability, perform the signed SYM integral or grade a gate.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random


checks = Counter()
rng = Random(202612220731)
axes = range(4)


def verify(name, condition):
    if not condition:
        raise AssertionError((name, checks[name]))
    checks[name] += 1


# Two disjoint pairs of vertices with a bridge. Parallel internal edges
# make the orbit normalizer a function of the internal holonomy.
group = (-4, -3, -2, -1, 1, 2, 3, 4)


def mul(x, y):
    a, b = abs(x), abs(y)
    sign = 1 if x * y > 0 else -1
    if a == 1 or b == 1:
        return sign * a * b
    if a == b:
        return -sign
    return sign * (9 - a - b) * (1 if (b - a) % 3 == 1 else -1)


def inv(x):
    return x if abs(x) == 1 else -x


def rot(a, x, b):
    return mul(mul(a, x), inv(b))


def weight(u, v):
    def h(x):
        return 15 if x == 1 else 1 if x == -1 else 3

    return h(u) * h(v)


def normal(u, v):
    return sum(weight(rot(a, u, b), rot(a, v, b)) for a, b in product(group, repeat=2))


for x, y, z in product(group, repeat=3):
    verify("group", mul(x, inv(x)) == 1 and mul(mul(x, y), z) == mul(x, mul(y, z)))
verify("orbit", len({normal(1, v) for v in group}) > 1)
lost = 0
for left, right in product((1, 2, -1, 4), repeat=2):
    mass = raw = biased = 0
    for a, b, c, d in product(group, repeat=4):
        u, v = rot(a, 2, b), rot(a, left, b)
        x, y = rot(c, 3, d), rot(c, right, d)
        bridge = rot(b, 4, c)
        auxiliary = 1 + (u == 1) * 3 + (x == v) * (bridge == 2) * 7
        numerator = weight(u, v) * weight(x, y)
        mass += numerator
        raw += auxiliary
        biased += auxiliary * numerator
        verify("orbit", mul(mul(inv(b), bridge), c) == 4)
    verify("orbit", mass == normal(2, left) * normal(3, right))
    verify(
        "orbit",
        F(raw, 8**4) * F(mass, normal(2, left) * normal(3, right)) == F(raw, 8**4),
    )
    lost += biased * 8**4 != raw * mass
verify("orbit", lost > 0)


def site_set(side):
    return list(product(range(side), repeat=4))


def step(site, axis, offset, side):
    result = list(site)
    result[axis] = (result[axis] + offset) % side
    return tuple(result)


# Count all axial path edge uses directly, both directions included.
for side in range(2, 6):
    sites = site_set(side)
    used = Counter()
    for start, end in product(sites, repeat=2):
        here = list(start)
        for axis in axes:
            lo = min(here[axis], end[axis])
            hi = max(here[axis], end[axis])
            for level in range(lo, hi):
                here[axis] = level
                used[tuple(here), axis] += 1
            here[axis] = end[axis]
    verify("paths", len(used) == 4 * (side - 1) * side**3)
    for (site, axis), count in used.items():
        exact = 2 * (site[axis] + 1) * (side - 1 - site[axis]) * side**3
        verify("paths", count == exact and count <= side * len(sites))


def face(site, i, j, side):
    return (
        ((site, i), 1),
        ((step(site, i, 1, side), j), 1),
        ((step(site, j, 1, side), i), -1),
        ((site, j), -1),
    )


# Random integer combinations of interior plaquette boundaries.
# Compute the curl on the entire periodic cube, including discarded
# faces, and the full derivative norm without Fourier transformation.
for side in range(4, 8):
    sites = site_set(side)
    for trial in range(4):
        field = defaultdict(int)
        for site in product(range(1, side - 2), repeat=4):
            for i, j in combinations(axes, 2):
                coefficient = rng.randint(-6, 6)
                for edge, sign in face(site, i, j, side):
                    field[edge] += coefficient * sign
        for i in axes:
            verify("curl", sum(field[site, i] for site in sites) == 0)
        squares = derivatives = 0
        for site in sites:
            divergence = sum(
                field[site, i] - field[step(site, i, -1, side), i] for i in axes
            )
            verify("curl", divergence == 0)
            for i, j in product(axes, repeat=2):
                derivatives += (field[step(site, i, 1, side), j] - field[site, j]) ** 2
            for i, j in combinations(axes, 2):
                terms = [sign * field[edge] for edge, sign in face(site, i, j, side)]
                if max(site[i], site[j]) == side - 1:
                    verify("curl", not any(terms))
                squares += sum(terms) ** 2
        verify("curl", squares == derivatives > 0)


# Discrete Poincare and the omitted-site Holder inequality on every
# binary length field on a single four-dimensional unit cube.
edges = [(x, x ^ (1 << i)) for x in range(16) for i in axes if (x >> i) & 1]
for mask in range(1 << 16):
    count = mask.bit_count()
    boundary = sum(((mask >> x) ^ (mask >> y)) & 1 for x, y in edges)
    variance16 = count * (16 - count)
    verify("omitted", 2 * variance16 <= 16 * boundary)
    subset = (mask * 73 + 23) & 65535
    size = subset.bit_count()
    both = (subset & mask).bit_count()
    second = both * (16 - count) ** 2 + (size - both) * count**2
    fourth = count * (16 - count) ** 4 + (16 - count) * count**4
    verify("omitted", second**2 <= size * fourth)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


# Exact real-coordinate polarization with nonorthogonal images of
# independent input directions, including the unequal Dirac weights.
for scale in range(1, 14):
    for trial in range(83):

        def vector():
            return [rng.randint(-9, 9) for _ in range(24)]

        def weighted(values):
            return values[:12] + [x * scale for x in values[12:]]

        y, z, e = weighted(vector()), weighted(vector()), vector()
        a = [x + v for x, v in zip(y, z, strict=True)]
        b = [x + v for x, v in zip(a, weighted(e), strict=True)]
        verify("dual", dot(y, weighted(e)) == dot(weighted(y), e))
        verify(
            "dual",
            2 * dot(y, b) - dot(y, y)
            == dot(a, a) - dot(z, z) + 2 * dot(weighted(y), e),
        )
        verify("dual", dot(b, b) >= 2 * dot(y, b) - dot(y, y))


# Epsilon powers, including all three Gaussian variations, box
# boundary, worst trace price, subset cost and dense-box dimension.
g = F(29, 4)
length = -1
radius = F(1, 4) - g
rho = -2
gap = 1 + 2 * g
verify("powers", g + 7 * length == F(1, 4))
verify("powers", g - F(17, 8) + 5 * length == F(1, 8))
verify("powers", g + 2 * length - 1 > 0)
verify("powers", 7 - 2 * g == -radius - 2 * g == -F(15, 2))
verify("powers", F(1, 2) + 2 * radius + 2 * g == 1)
verify("powers", 5 + 4 * radius == -23 < -2 * g)
verify("powers", g - 1 - 5 == F(5, 4))
verify("powers", 2 * g - 2 == F(25, 2))
verify("powers", rho + 4 * g - gap == F(23, 2))
verify("powers", 3 * g - gap == F(25, 4))
verify("powers", 4 * length - 1 - 4 * radius == 23)
verify("powers", gap / (2 * g) == F(31, 29) > F(18, 17))
for k in range(2, 17):
    # Epsilon=k^-4 gives integral L, R and g^-1.
    eps = F(1, k**4)
    coupling = F(1, k**29)
    side = k**4
    radius = k**28
    verify("boxes", eps**5 * radius**4 == eps**6 / coupling**4)
    for widths in product((radius, radius + 1, 2 * radius), repeat=4):
        volume = prod(widths)
        covered = prod((q - 2) // side for q in widths) * side**4
        threshold = -(-(eps * volume) // (3 * side**4))
        verify("boxes", volume - covered <= 4 * (side + 1) * F(volume, radius))
        verify(
            "boxes", volume - covered + 2 * (threshold - 1) * side**4 <= eps * volume
        )
        verify("boxes", threshold * F(1, side**2) >= eps**7 * volume / 3)

print(dict(checks))
print(f"PASS {sum(checks.values())} finite orbit, curl, dual and box assertions")
