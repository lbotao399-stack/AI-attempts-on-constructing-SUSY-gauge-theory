"""Finite identities only. No certificate of analytic estimates or grades."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial
from random import Random

checks = Counter()
rng = Random(27020261223)


def require(label, statement):
    if not statement:
        raise AssertionError(label)
    checks[label] += 1


one, xaxis, yaxis, zaxis = [tuple(Q(i == j) for i in range(4)) for j in range(4)]
zero = (Q(0),) * 4


def scale(a, v):
    return tuple(a * i for i in v)


def add(*vectors):
    return tuple(map(sum, zip(*vectors, strict=True)))


def mul(v, w):
    a, b, c, d = v
    e, f, g, h = w
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def inv(v):
    return v[0], -v[1], -v[2], -v[3]


def conj(u, v):
    return mul(mul(u, v), inv(u))


units = [scale(sign, v) for sign in (-1, 1) for v in (one, xaxis, yaxis, zaxis)]
hurwitz = units + list(product((Q(-1, 2), Q(1, 2)), repeat=4))


def group_power(v, n):
    a = one
    for _ in range(n):
        a = mul(a, v)
    return a


# In this graph there are both reversed and forward tree bonds, two
# branches and a chord whose endpoints have different prefixes.
edges = ((0, 1), (2, 1), (0, 3), (3, 4), (4, 2), (1, 4))
moves = ((0, 1), (1, 2), (0, 3), (3, 4))


def prefixes(u):
    p = {0: one}
    for a, b in moves:
        v = u[a, b] if (a, b) in u else inv(u[b, a])
        p[b] = mul(p[a], v)
    return p


def rotate(u, p, rotations):
    def hit(e, i):
        return conj(inv(p[e[i]]), rotations[e, i])

    return {e: mul(mul(hit(e, 0), u[e]), hit(e, 1)) for e in u}


def undo(v, rotations):
    u, p = {}, {0: one}
    for a, b in moves:
        forward = (a, b) in v
        e = (a, b) if forward else (b, a)
        left = mul(rotations[e, 0], rotations[e, 1])
        if not forward:
            left = inv(left)
        old = mul(conj(inv(p[a]), inv(left)), v[e] if forward else inv(v[e]))
        u[e] = old if forward else inv(old)
        p[b] = mul(p[a], old)
    for e in v:
        if e not in u:
            u.update(rotate({e: v[e]}, p, {k: inv(r) for k, r in rotations.items()}))
    return u


def trees():
    nongroup = 0
    for _ in range(120):
        u = {e: rng.choice(hurwitz) for e in edges}
        p = prefixes(u)
        r = {key: rng.choice(hurwitz) for key in product(edges, range(2))}
        v = rotate(u, p, r)
        require("nonparallel triangular inverse", u == undo(v, r))
        v2 = rotate(v, prefixes(v), r)
        if v2 != rotate(u, p, {k: mul(w, w) for k, w in r.items()}):
            nongroup += 1
        color = rng.choice(units[1:4])
        r = {k: group_power(color, rng.randrange(4)) for k in r}
        v = rotate(u, p, r)
        q = prefixes(v)
        for j in p:
            require(
                "parallel transported color",
                conj(inv(p[j]), color) == conj(inv(q[j]), color),
            )
        require(
            "parallel flow",
            rotate(v, q, r) == rotate(u, p, {k: mul(w, w) for k, w in r.items()}),
        )
        g = {j: rng.choice(hurwitz) for j in p}
        ug = {(a, b): mul(mul(g[a], u[a, b]), inv(g[b])) for a, b in u}
        rg = {k: conj(g[0], w) for k, w in r.items()}
        require(
            "cancel internal rotations",
            rotate(ug, prefixes(ug), rg)
            == {(a, b): mul(mul(g[a], v[a, b]), inv(g[b])) for a, b in u},
        )
    require("noncommuting substitution is not a flow", nongroup > 0)


order = 7


def exp_leg(v):
    return [scale(Q(1, factorial(j)), group_power(v, j)) for j in range(order + 1)]


def displaced(u, left, right):
    a, b = exp_leg(left), exp_leg(right)
    return [
        add(*(mul(mul(a[i], u), b[n - i]) for i in range(n + 1)))
        for n in range(order + 1)
    ]


def series_exp(v):
    assert v[0] == 0
    p = [Q(1)]
    for n in range(1, order + 1):
        p.append(sum(j * v[j] * p[n - j] for j in range(1, n + 1)) / n)
    return p


def kinetic():
    mixed = 0
    for _ in range(80):
        u, v = rng.choices(hurwitz, k=2)
        first_left, r, m, n = [
            scale(Q(rng.randint(-4, 4), 2), rng.choice(units[1:4])) for _ in range(4)
        ]
        first = displaced(u, first_left, r)
        second = displaced(v, scale(-1, m), scale(-1, n))
        # K(U,V) with opposite endpoint shifts. q0(V U^-1) is the
        # Euclidean four-coordinate product before continuation.
        raw = [
            sum(mul(second[j], inv(first[i - j]))[0] for j in range(i + 1))
            for i in range(order + 1)
        ]
        split = [
            sum(second[j][k] * first[i - j][k] for j in range(i + 1) for k in range(4))
            for i in range(order + 1)
        ]
        require("separate the real arrays", split == raw)
        left = mul(v, inv(u))
        backward = mul(inv(v), u)
        target = sum(
            (first_left[k] + m[k]) * left[k] - (r[k] + n[k]) * backward[k]
            for k in range(1, 4)
        )
        require("clover orientation at both ends", raw[1] == target)
        cross = mul(second[1], inv(first[1]))[0]
        if cross:
            mixed += 1
        require(
            "mixed Hessian contact",
            raw[2] == mul(second[2], inv(u))[0] + mul(v, inv(first[2]))[0] + cross,
        )
        remainder = [Q(0), Q(0)] + [-a for a in raw[2:]]
        a, b = series_exp([Q(0)] + raw[1:]), series_exp(remainder)
        for degree in range(order + 1):
            require(
                "raw exponential through degree seven",
                sum(a[j] * b[degree - j] for j in range(degree + 1))
                == target**degree / factorial(degree),
            )
            # Scalar log v w is continued on the two half arguments.
            p = raw[degree]
            cost = p * (1 + (-1) ** degree) / 2
            correction = p * (degree == 0) - cost
            require("center exactly restored", correction + cost == p * (degree == 0))
            if degree == 1:
                require("center has no linear term", correction == 0)
    require("nonzero adjacent mixed terms tested", mixed > 0)


def thermal():
    for ratio in (Q(0), Q(1, 9), Q(3, 4), Q(1)):
        for t, u in product(range(10), repeat=2):
            # Unit initial vector and independent innovations of variance 1-r^2.
            gram = ratio ** (t + u) + (1 - ratio**2) * sum(
                ratio ** (t + u - 2 * j) for j in range(1, min(t, u) + 1)
            )
            require("time Gram including kernel", gram == ratio ** abs(t - u))
    for _ in range(1000):
        a, b, c, d, e = (rng.randint(-33, 33) for _ in range(5))
        v = b - Q(d, 2) * a
        w = c - d * b + (Q(d * d, 4) - Q(e, 2)) * a
        require(
            "logarithmic Fock lift cancellation",
            2 * a * w - 2 * v * v == 2 * a * c - 2 * b * b - e * a * a,
        )
    for length in (36, 108, 324):
        for ratio in (Q(11, 10), Q(5, 4), Q(2)):
            for lag in range(length // 2 + 1):
                require("high-ratio moment", ratio**lag <= ratio ** (length - 2))
        for mu, lam in product(range(1, 6), repeat=2):
            lhs = 4 * lam**length * Q(mu, lam) ** (length - 2)
            require("thermal tail weights", lhs == 4 * mu ** (length - 2) * lam**2)


def heat():
    # Nonabelian finite-group model for the Haar averaging identity.
    # h_s is a delta-to-Haar mixture with nontrivial multiplier s.
    def h(s, v):
        return 1 - s + len(units) * s * (v == one)

    for s, t in product((Q(1, 5), Q(2, 3), Q(1)), repeat=2):
        for v, w in product(units, repeat=2):
            y = sum(h(s, mul(v, inv(r))) * h(t, mul(r, w)) for r in units) / len(units)
            require("ordered heat convolution", y == h(s * t, mul(v, w)))
    for width in range(1, 6):
        for spins in product(range(5), repeat=width):
            total = sum(spins)
            c = sum(j * (j + 2) for j in spins)
            require("total Casimir", c <= total * (total + 2))
            require("local Casimir", c <= width * max(spins) * (max(spins) + 2))
            require("nontrivial heat exponent", c >= 3 * sum(j > 0 for j in spins))
    for k in range(15):
        for other in range(10):
            parts = list(range(abs(k - other), k + other + 1, 2))
            require(
                "charge tensor dimensions",
                sum(j + 1 for j in parts) == (k + 1) * (other + 1),
            )
            require("charge propagation", max(parts) <= k + other)


def spine():
    for length in (1, 2, 4, 7):
        for _ in range(40):
            links = rng.choices(hurwitz, k=length)
            base = rng.choices(hurwitz, k=length + 1)
            rotations = [one]
            for u in links:
                rotations.append(mul(rotations[-1], u))
            for i, u in enumerate(links):
                require(
                    "spine gauge",
                    mul(mul(rotations[i], u), inv(rotations[i + 1])) == one,
                )
            require("root heat untouched", conj(rotations[0], base[0]) == base[0])
            for u, r in zip(base, rotations, strict=True):
                require("off-root holonomy character", conj(r, u)[0] == u[0])
    for width in range(1, 7):
        # Power series for sum (s+1)^3 u^s = (1+4u+u^2)/(1-u)^4
        ways = [1] + [0] * 9
        ref = list(ways)
        for _ in range(width):
            ways = [
                sum((s + 1) ** 3 * ways[i - s] for s in range(i + 1))
                for i in range(len(ways))
            ]
            ref = [
                v + (4 * ref[i - 1] if i else 0) + (ref[i - 2] if i >= 2 else 0)
                for i, v in enumerate(ref)
            ]
            for _ in range(4):
                for i in range(1, len(ref)):
                    ref[i] += ref[i - 1]
        require("spine list sum", ways == ref)
    for radius in (1, 2, 4):
        for positions in product(range(9), repeat=4):
            near = [
                j for j in range(1, 4) if abs(positions[j] - positions[0]) <= radius
            ]
            masks = [
                all(abs(positions[j] - positions[0]) > radius for j in range(1, i))
                and (i == 4 or abs(positions[i] - positions[0]) <= radius)
                for i in range(1, 5)
            ]
            require(
                "first close time partition",
                sum(masks) == 1 and masks[(near[0] if near else 4) - 1],
            )


def scales():
    for j in range(12):
        b = 3**j
        n = 36 * b * b
        a = Q(1, 36 * b)
        require("physical cell", b * a == Q(1, 36) and n * a == b)
        require("curvature counting norm", a**4 * b**4 == Q(1, 36**4))
        require("gluino slice and time", a**5 * b**3 * b**2 == Q(1, 36**5))
        require("mixed row contraction", 3 + 5 == 2 * 4 and a**4 * b**4 == (a * b) ** 4)
        require("full gluino counting norm", a**5 * b**4 == a * Q(1, 36**4))
        for d in (Q(1, 2), Q(1, 13), Q(1, 111)):
            t = d / a
            require(
                "coefficient majorant substitution", 16 * t * t * a * a / d**2 == 16
            )


if __name__ == "__main__":
    trees()
    kinetic()
    thermal()
    heat()
    spine()
    scales()
    print(f"PASS {sum(checks.values())} exact checks in {len(checks)} groups")
