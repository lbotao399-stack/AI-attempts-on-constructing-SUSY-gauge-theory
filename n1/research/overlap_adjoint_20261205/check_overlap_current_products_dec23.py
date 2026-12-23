"""Exact finite controls on overlap current contacts and dyadic subdivision.

These calculations do not test probabilities, limiting estimates or resolvent
bounds in the original integrated hierarchy.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from random import Random

from sympy import I, Matrix, diag, eye, kronecker_product, zeros

counts = Counter()


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    counts[name] += 1


one = (Q(1), Q(0), Q(0), Q(0))


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def path(*values):
    v = one
    for x in values:
        v = mul(v, x)
    return v


def inv(x):
    return x[0], -x[1], -x[2], -x[3]


def norm2(x):
    return sum(k * k for k in x)


def squares():
    # Independent links in the ungauged 3-by-3 grid. Basis order is
    # 1,-i sigma_1,-i sigma_2,-i sigma_3.
    rng = Random(30520261223)

    def unit():
        x = [rng.randrange(-13, 14) for _ in range(3)]
        n = norm2(x)
        return (Q(1 - n, 1 + n), *(Q(2 * j, 1 + n) for j in x))

    wrong = 0
    for _ in range(100):
        h = {(i, j): unit() for i, j in product(range(2), range(3))}
        v = {(i, j): unit() for i, j in product(range(3), range(2))}
        small = []
        for j, i in product((0, 1), (1, 0)):
            t = path(*(v[0, m] for m in range(j)), *(h[m, j] for m in range(i)))
            u = path(h[i, j], v[i + 1, j], inv(h[i, j + 1]), inv(v[i, j]))
            small.append(path(t, u, inv(t)))
            check("unit quaternion", mul(small[-1], inv(small[-1])) == one)
        outer = path(
            h[0, 0],
            h[1, 0],
            v[2, 0],
            v[2, 1],
            inv(h[1, 2]),
            inv(h[0, 2]),
            inv(v[0, 1]),
            inv(v[0, 0]),
        )
        check("ordered square", path(*small) == outer)
        wrong += path(*reversed(small)) != outer
        err = [outer[j] - sum(u[j] for u in small) for j in range(1, 4)]
        chords = sum(2 * (1 - u[0]) for u in small)
        # Telescoping a product gives a bound by the sum of pairwise
        # products of the chords, at most 3/2 of their square sum.
        check("quadratic chord remainder", 4 * norm2(err) <= 9 * chords**2)
    check("reversed order rejected", wrong == 100)


def spectra():
    for u in range(-16, 17):
        # Real + i imaginary point on the half-overlap circle.
        x, y = Q(u * u, 1 + u * u), Q(u, 1 + u * u)
        check("circle", x * x + y * y == x)
        for j in range(17):
            m = Q(j, 16)
            b, c = m + (1 - m) * x, (1 - m) * y
            s = m * m + (1 - m * m) * x
            check("mass identity", b * b + c * c == s >= max(x, m * m))
            check("excess", b - s == m * (1 - m) * (1 - x) >= 0)
            if s:
                check("positive scalar", b / s >= 1)
                if not m:
                    check("Hermitian part", b / s == 1)
                for length in (1, 2, 5, 9):
                    # Positive Majorana exponent gives the negative inverse.
                    z = -sum((1 - s) ** k for k in range(length))
                    check("truncation sign", 1 + s * z == (1 - s) ** length)
    check("inverse tail", 3 - 2 * Q(1, 4) == Q(5, 2) > 2)
    check("floor logs", 2 * Q(1, 4) + 2 - 3 == -Q(1, 2))
    check("chord tail", Q(1, 2) - 1 - Q(1, 440) < 0)
    check("bad box", 1 - 1 - Q(1, 440) < 0)

    def avg(n, filt):
        # The zero Laurent coefficient is the normalized torus integral.
        def cos(k):
            return Q(comb(k, k // 2), 2**k) if not k % 2 else Q()

        return sum(
            (-1) ** j * comb(n, j) * ((cos(j) + cos(j + 1)) / 2 if filt else cos(j))
            for j in range(n + 1)
        )

    def moment(*indices):
        return prod(avg(indices.count(i), i in (0, 1)) for i in range(4))

    a = sum(moment(i) for i in range(2))
    b = sum(moment(i, j) for i, j in product(range(2), range(4)))
    check("filtered moments", (a, b, a * a / b) == (Q(1, 4), Q(7, 8), Q(1, 14)))


def spin():
    e = Matrix([[0, 1], [-1, 0]])
    x, z = Matrix([[0, 1], [1, 0]]), diag(1, -1)
    c = kronecker_product(x, e)
    g = [
        kronecker_product(z, eye(2)),
        *(kronecker_product(I * e, t) for t in (x, -I * e, z)),
    ]
    planes = [g[i] * g[j] for i, j in combinations(range(4), 2)]
    p = zeros(16)
    for i, j in product(range(4), repeat=2):
        positive = zeros(4)
        for h in planes:
            a, b = h * g[i], h * g[j]
            check("charge reversal", c.inv() * b.T * c == -b.H)
            positive += a * (-c.inv()) * b.T * c
        block = int(i == j) * eye(4) - g[i] * g[j] / 4
        check("positive residue after color", 3 * positive == 24 * block)
        p[4 * i : 4 * i + 4, 4 * j : 4 * j + 4] = block
        if i == j:
            check("spin trace", (3 * positive).trace() == 72)
    check("projection", p * p == p == p.H and p.rank() == 12)
    check("gamma trace", Matrix.hstack(*g) * p == zeros(4, 16))
    # Kramers/contact signs with distinct colors. The inverse charge
    # carries an equation index first. Two negative hits give a positive pair.
    for a, b in product(planes, repeat=2):
        v, w = a * g[0], b * g[2]
        check("mixed inverse charge", c * (-c.inv()) * v.T == -v.T)
        check("nonzero separated spin blocks", v.det() * w.det() == 1)
        for i, j in product(range(4), repeat=2):
            # Test the mixed minor formula using dense independent columns.
            u, r = Matrix([1, 2, -1, 1]), Matrix([-2, 1, 3, -1])
            hit = c * (-c.inv())
            rows = Matrix.hstack(hit * v.T * u, hit * w.T * r)
            check(
                "minus determinant",
                -rows.extract([i, j], [0, 1]).det()
                == -(u.T * v)[i] * (r.T * w)[j] + (u.T * v)[j] * (r.T * w)[i],
            )


def jets():
    rng = Random(2026122305)
    for n in range(2, 11, 2):
        sites = [Q(rng.randrange(-10, 11), 5) for _ in range(n)]
        powers = [rng.randrange(1, 7) for _ in range(n)]
        weights = {
            (i, j): Q(rng.randrange(-9, 10), 2) for i, j in combinations(range(n), 2)
        }

        def coefficients(i, j):
            z, w = (sites[i] + sites[j]) / 2, (sites[i] - sites[j]) / 2
            a, b = powers[i], powers[j]
            return [
                sum(
                    comb(a, k)
                    * comb(b, r - k)
                    * z ** (a + b - r)
                    * w**k
                    * (-w) ** (r - k)
                    for k in range(max(0, r - b), min(a, r) + 1)
                )
                for r in range(a + b + 1)
            ]

        for i, j in weights:
            co = coefficients(i, j)
            check("exchange", co == coefficients(j, i))
            check(
                "normal jet", sum(co) == sites[i] ** powers[i] * sites[j] ** powers[j]
            )

        def expansion(edges):
            out = {0: Q(1)}
            for (i, j), w in edges:
                pair = (1 << i) | (1 << j)
                for mask, coeff in tuple(out.items()):
                    if mask & pair:
                        continue
                    sg = (-1) ** (
                        (mask >> (i + 1)).bit_count() + (mask >> (j + 1)).bit_count()
                    )
                    out[mask | pair] = out.get(mask | pair, Q()) + sg * w * coeff
            return out

        for first in range(n + 1):
            contractions = {
                e: v * sites[e[0]] ** powers[e[0]] * sites[e[1]] ** powers[e[1]]
                for e, v in weights.items()
            }
            jets = {
                e: -v * sum(coefficients(*e)[:4])
                for e, v in weights.items()
                if e[0] >= first
            }
            terms = list(contractions.items()) + list(jets.items())
            rng.shuffle(terms)

            # Independent Laplace recursion for the residual contraction.
            def pf(ids):
                if not ids:
                    return Q(1)
                i, *r = ids
                return sum(
                    (-1) ** k
                    * (contractions[i, j] + jets.get((i, j), Q()))
                    * pf(r[:k] + r[k + 1 :])
                    for k, j in enumerate(r)
                )

            check(
                "partial matching", expansion(terms)[(1 << n) - 1] == pf(list(range(n)))
            )
    for p, u, r in product(range(13), repeat=3):
        if p >= u and (p - u) % 2 == 0:
            e = Q(p + u, 2) + r
            check("integer power", e.denominator == 1 and (e >= 1 or p == u == r == 0))


if __name__ == "__main__":
    squares()
    spectra()
    spin()
    jets()
    print(dict(counts))
    print("PASS", sum(counts.values()))
