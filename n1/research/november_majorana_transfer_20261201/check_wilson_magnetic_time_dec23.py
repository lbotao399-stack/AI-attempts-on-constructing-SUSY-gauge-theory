"""Exact finite identities for the six-plane Wilson calculation.

These checks exercise signs, degeneracies and counts, not uniform estimates.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt
from random import Random

checks = Counter()
rng = Random(2701223)


def require(name, value):
    if not value:
        raise AssertionError(name)
    checks[name] += 1


def spins():
    for ell in range(24):
        n = ell + 1
        for s in range(1, 18):
            dims = range(abs(ell - s), ell + s + 1, 2)
            require("spin multiplicity", sum(j + 1 for j in dims) == n * (s + 1))
            trace = 0
            for j in dims:
                k = j - ell
                current8 = j * (j + 2) - ell * (ell + 2) - s * (s + 2)
                trace += (j + 1) * current8
                require("untraced Casimir", 2 * n * k + k * k == s * (s + 2) + current8)
                for theta in (Q(0), Q(1, 7), Q(1)):
                    # Divide the linear lower bounds by h, use theta_l/h.
                    first = -k * n * theta - Q(s * s + s, 2)
                    second = -theta * current8 / 2 - s * s - 2 * s
                    require("signed angular term", first >= second)
            require("spin trace of angular term", trace == 0)

    def tail(j):
        return max(j - 11, 0)

    for j in range(12, 44):
        for k in range(j + 1):
            for step in (-1, 1):
                if k + step < 0:
                    continue
                old, new = (j, k), (j - 1, k + step)
                require("charge cap", sum(new) <= sum(old))
                lost = Counter(label for v in old for label in range(12, v + 1))
                lost.subtract(label for v in new for label in range(12, v + 1))
                require(
                    "charge potential",
                    sum((+lost).values()) <= 2 and max(+lost, default=0) <= j,
                )
                require(
                    "charge series length",
                    sum(lost.values()) == sum(map(tail, old)) - sum(map(tail, new)),
                )


def step(x, axis, shift):
    return tuple((v + shift * (k == axis)) % 3 for k, v in enumerate(x))


def boundary(form, adjoint):
    # Matrices are stored as dictionaries keyed by (site, oriented plane).
    out = Counter()
    for (x, axes), value in form.items():
        if adjoint:
            for k, i in enumerate(axes):
                face = axes[:k] + axes[k + 1 :]
                sign = (-1) ** k
                out[step(x, i, 1), face] += sign * value
                out[x, face] -= sign * value
        else:
            for i in set(range(3)) - set(axes):
                face = tuple(sorted((*axes, i)))
                sign = (-1) ** face.index(i)
                out[step(x, i, -1), face] += sign * value
                out[x, face] -= sign * value
    return out


def hodge():
    sites = list(product(range(3), repeat=3))
    for x, axes in product(sites, combinations(range(3), 2)):
        unit = {(x, axes): 1}
        a = boundary(unit, True)
        b = boundary(unit, False)
        require("boundary squared", not any(boundary(a, True).values()))
        total = boundary(a, False)
        total.update(boundary(b, True))
        scalar = Counter({(x, axes): 6})
        for i, sign in product(range(3), (-1, 1)):
            scalar[step(x, i, sign), axes] -= 1
        require("spatial Hodge identity", total == scalar)
        # Sample a unit clover and compare its two reciprocal displacements.
        i, j = axes
        leaves = [step(step(x, i, -u), j, -v) for u, v in product(range(2), repeat=2)]
        source = {(y, axes): Q(1, 4) for y in leaves}
        curl = boundary(boundary(source, True), False)
        for y in sites:
            direct = sum(
                curl[step(step(y, i, -u), j, -v), axes]
                for u, v in product(range(2), repeat=2)
            ) / Q(4)
            stencil = 0
            for u, v in product((-1, 0, 1), repeat=2):
                z = step(step(y, i, u), j, v)
                value = 4 * (z == x) - sum(
                    step(z, t, direction) == x for t in axes for direction in (-1, 1)
                )
                stencil += Q((2 - abs(u)) * (2 - abs(v)) * value, 16)
            require("two clover displacements", direct == stencil)


def contacts():
    planes = list(combinations(range(4), 2))
    angles = [
        (Q(0), Q(1)),
        (Q(3, 5), Q(4, 5)),
        (Q(-3, 5), Q(4, 5)),
        (Q(1), Q(0)),
        (Q(-1), Q(0)),
    ]
    for sample in product(angles, repeat=3):
        sine, cosine = zip((0, 1), *sample, strict=True)
        momentum = [2 * v for v in sine]
        u = sum(v * v for v in momentum)
        if not u:
            continue
        # Incidence matrix from one-forms to two-forms at zero time frequency.
        rows = [
            [momentum[i] * (j == t) - momentum[j] * (i == t) for t in range(4)]
            for i, j in planes
        ]
        projection = [
            [sum(v * w for v, w in zip(r, s, strict=True)) / u for s in rows]
            for r in rows
        ]
        require("projection rank", sum(projection[j][j] for j in range(6)) == 3)
        for a, (i, j) in enumerate(planes):
            for b, (k, other) in enumerate(planes):
                raw = projection[a][b]
                require(
                    "projection square",
                    sum(projection[a][t] * projection[t][b] for t in range(6)) == raw,
                )
                value = raw * cosine[i] * cosine[j] * cosine[k] * cosine[other]
                if i == k == 0:
                    require(
                        "electric symbol",
                        value
                        == (2 * sine[j] * cosine[j])
                        * (2 * sine[other] * cosine[other])
                        / u,
                    )
                elif i == 0 or k == 0:
                    require("zero frequency cross term", value == 0)
                elif a == b:
                    unfiltered = (momentum[i] ** 2 + momentum[j] ** 2) / u
                    require(
                        "magnetic filter",
                        value == unfiltered * (cosine[i] * cosine[j]) ** 2,
                    )
                    require(
                        "magnetic loss",
                        0 <= unfiltered - value <= sine[i] ** 2 + sine[j] ** 2,
                    )
    for d in range(1, 26):
        counts = Counter(j - k for j, k in product(range(d), repeat=2))
        require("aperture normalization", counts[0] == d)
        require(
            "Fejer half-angle loss",
            Q(1, 2) - Q(counts[1] + counts[-1], 4 * d) == Q(1, 2 * d),
        )


def times():
    for d in (1, 2, 3, 5, 9, 15):
        for ratio in (Q(0), Q(2, 5), Q(33, 34), Q(1), Q(7, 6)):
            full = sum(ratio ** abs(j - i) for i, j in product(range(d), repeat=2))
            half = sum(ratio ** (j - i) for j in range(d) for i in range(j + 1))
            triangle = sum((1 - Q(k, d)) * ratio**k for k in range(d))
            require("triangular restoration", full + d == 2 * half == 2 * d * triangle)
        for u, v in product((-3 * d, 0, 2 * d), (6 * d, 7 * d)):
            cut = 4 * d
            reflected_cut = 2 * u + d - 1 - cut
            reflected = list(range(2 * u - v, 2 * u - v + d))
            actual = [2 * u + d - 1 - y for y in reversed(range(v, v + d))]
            require("reflected start", reflected == actual)
            for j in range(d):
                for i in range(j + 1):
                    left, right = cut - u + i - d + 1, cut - u - j
                    require(
                        "cut distances",
                        (left, right) == (u + i - reflected_cut, cut - (u + j)),
                    )
                    require(
                        "single exterior", left + right + j - i == cut - reflected_cut
                    )

    for g in range(7, 20):
        for shift, ratio in product(range(-5, 6), (Q(0), Q(5, 6), Q(17, 18), Q(1))):
            require(
                "neutral time shift",
                abs(ratio**g - ratio ** (g + shift))
                <= Q(abs(shift), g - abs(shift) + 1),
            )
    for power in range(1, 9):
        for r, t in product((Q(0), Q(5, 9), Q(31, 32), Q(1), Q(4, 3)), repeat=2):
            # Distinct left and right transfer spectra; no commutation.
            b = sum(t**j for j in range(power))
            require("moved column", t**power + (1 - r) * b + (r - t) * b == 1)
    for k in range(1, 13):
        for r in (Q(3, 4), Q(4, 5), Q(15, 16)):
            upper = k + 18
            require(
                "tail capture",
                1 / (1 - r)
                <= 2 * sum(r**j for j in range(k, upper + 1)) / Q(3, 4) ** k,
            )


def derivatives():
    for _ in range(180):
        f, g, a, b, c, d, ell, hess, y = [rng.randint(-30, 30) for _ in range(9)]
        # f,g are lifted half-kernels; a,b and c,d their first/second jets.
        af, bg = a - Q(ell, 2) * f, b - Q(ell, 2) * g
        cf = c - ell * a + (Q(ell * ell, 4) - Q(hess, 2)) * f
        dg = d - ell * b + (Q(ell * ell, 4) - Q(hess, 2)) * g
        require(
            "one crossing undifferentiated spectator",
            y * (f * bg - af * g) == y * (f * b - a * g),
        )
        require(
            "two crossing scalar correction",
            cf * g + f * dg - 2 * af * bg == c * g + f * d - 2 * a * b - hess * f * g,
        )
        require("polarize square", (a + b) ** 2 - (a - b) ** 2 == 4 * a * b)

        # Bilinear skew integration by parts for two independent inputs.
        x, z = (tuple(rng.randint(-9, 9) for _ in range(3)) for _ in range(2))

        def skew(v):
            return (a * v[1] + b * v[2], -a * v[0] + c * v[2], -b * v[0] - c * v[1])

        def dot(v, w):
            return sum(v[i] * w[i] for i in range(3))

        mixed = dot(skew(x), skew(z))
        require(
            "skew twice",
            dot(skew(skew(x)), z) + dot(x, skew(skew(z))) - 2 * mixed == -4 * mixed,
        )


def pressure():
    for n in (12, 36, 108):
        for width, depth in product(range(1, n + 1), repeat=2):
            length = 7 * n
            blocks = length * (n // 4) * (n // width) * (n // depth)
            require("rectangle count", 16 * width * depth * blocks >= length * n**3)
        for length in (n, 3 * n, n**3):
            require(
                "replica seam cost", Q(length * n**3, n * (2 * length)) == Q(n * n, 2)
            )
            for count in (n * n, n * n + 1, n**3):
                require(
                    "layer interpolation",
                    Q(length * (n * n + count), 2 * length * count) <= 1,
                )
            for r in range(1, n // 4):
                require(
                    "one vacuum in Holder",
                    Q(3 * r, length) + Q(length - 3 * r, length) == 1,
                )
    # A finite mesh of parameters for the rounded integer frequency test.
    for cap in range(1, 14):
        for t in range(-16 * cap, 16 * cap + 1):
            v = Q(t, 2)
            k = round(v / 16)
            require("frequency cutoff", abs(k) <= cap)
            require("rounded quadratic", k * v - 4 * k * k >= v * v / 64 - 2)


def path(site, interleaved):
    x = [0] * 4
    yield tuple(x)
    for length in [3, 1] if interleaved else [1]:
        for axis in [0, 1, 2, 3] if interleaved else [1, 2, 3, 0]:
            steps = (site[axis] - x[axis]) // length
            for _ in range(steps * length):
                x[axis] += 1
                yield tuple(x)


def patterns():
    for interleaved in (False, True):
        parent = {}
        for x in product(range(9), repeat=4):
            walk = list(path(x, interleaved))
            require(
                "path length and endpoint", len(walk) == 1 + sum(x) and walk[-1] == x
            )
            require(
                "identical prefix",
                all(parent.setdefault(v, u) == u for u, v in zip(walk, walk[1:])),
            )
            if not interleaved:
                require("vertical suffix", walk[-1 - x[0]] == (0, *x[1:]))
        require("one parent except the root", len(parent) == 9**4 - 1)
    for size in range(1, 6):
        choices = [(-1, *[v for v in range(size) if v != j]) for j in range(size)]
        for targets in product(*choices):
            cycles = set()
            for start in range(size):
                chain = []
                i = start
                while i >= 0 and i not in chain:
                    chain.append(i)
                    i = targets[i]
                if i >= 0:
                    cycles.add(frozenset(chain[chain.index(i) :]))
            c = len(cycles)
            v = sum(map(len, cycles))
            require("cycle sizes", 2 * c <= v <= size)
            for surplus in range(0, size + 1, 2):
                power = 4 * c + size - v - 2 * size - surplus // 2
                require(
                    "two trees exponent",
                    power == -surplus // 2 - (size - v) - 2 * (v - 2 * c),
                )
                require(
                    "only matched cycles",
                    (power == 0) == (not surplus and size == v == 2 * c),
                )
    for k in range(7):
        for pi in permutations(range(k)):
            word = [j for i in range(k) for j in (i, k + pi[i])]
            inversions = sum(i > j for t, i in enumerate(word) for j in word[t + 1 :])
            sign = sum(i > j for t, i in enumerate(pi) for j in pi[t + 1 :])
            require("equation sign", inversions == k * (k - 1) // 2 + sign)


def scales():
    for j in range(1, 41):
        b, d, n = 3 ** (5 * j), 3 ** isqrt(j), 36 * 3 ** (6 * j)
        a = Q(1, 36 * b)
        require(
            "period and cell",
            n * a == 3**j and a * b == Q(1, 36) and n % b == b % d == 0,
        )
        require("interval restoration", Q(d, b**4) * b**3 * (b // d) == 1)
        require("quadrature", (a**4 * d) * (b // d) * b**3 == Q(1, 36**4))
        require("odd powers squared", a**3 * a**5 == (a**4) ** 2)
        if j >= 3:
            require("surface margin", b**3 >= d * n**2)
        for p in range(0, 8, 2):
            for q in range(8):
                r = p + q
                for v in range(r // 2 + 1):
                    require(
                        "cell contact powers",
                        4 * v - 5 * p // 2 - 2 * q == -p // 2 - 2 * (r - 2 * v),
                    )


if __name__ == "__main__":
    spins()
    hodge()
    contacts()
    times()
    derivatives()
    pressure()
    patterns()
    scales()
    print(f"PASS {sum(checks.values())} exact checks in {len(checks)} groups")
