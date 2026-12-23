"""Finite tests of ordered differences, color sharing and local profiles.

These checks do not perform the normalized gauge integrations or prove
the regulator limits. The overlap checker supplies its own ordered frame.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
from runpy import run_path

from sympy import I, Matrix, diag, eye, zeros

early = run_path(str(Path(__file__).with_name("check_wilson_repeated_dec23.py")))
check, counts, axes = early["check"], early["counts"], range(4)


def derivative_words():
    # Compute the entire signed displacement polynomial of each word on
    # two axes. Test moments on all monomials up to its full degree.
    for n in range(6):
        for word in product(((0, 1), (0, -1), (1, 1), (1, -1)), repeat=n):
            terms = Counter({(0, 0): 1})
            for nu, s in word:
                step = Counter()
                for x, coefficient in terms.items():
                    d = tuple(a + s * int(j == nu) for j, a in enumerate(x))
                    step[d] += s * coefficient
                    step[x] -= s * coefficient
                terms = step
            for i in range(n + 1):
                for j in range(n + 1 - i):
                    moment = sum(c * u**i * v**j for (u, v), c in terms.items())
                    expected = (
                        factorial(i) * factorial(j)
                        if (i + j == n and i == sum(t == 0 for t, _ in word))
                        else 0
                    )
                    check("ordered derivative moment", moment == expected)
    # The height is the sum over all orders at a vertex, including hits.
    for t in range(2, 8):
        for e, z in product(range(t - 1, min(2 * t + 4, 13)), range(t + 1)):
            for w in range(z + 1):
                for unhit, hit in product(range(5), repeat=2):
                    j = 3 * e + 2 * z + unhit + hit - 4 * (t - 1)
                    net = 4 * (t - 1) - 3 * e - 2 * w - unhit - hit
                    check("partial differential count", net + max(0, j + 1) >= 1)
    for n in range(1, 10):
        steps = range(n + 1)
        for powers in product(steps, repeat=2):
            for orders in ((1, n), (n, 0), (n, 1), (n, n)):
                # Sum over disjoint full-vertex choices before the limit.
                old = (3, 5)
                new = [factorial(u) if p == u else 0 for p, u in zip(powers, orders)]
                actual = sum(
                    prod((b - a) if bit else a for a, b, bit in zip(old, new, choice))
                    for choice in product(range(2), repeat=2)
                )
                check("two full changes", actual == prod(new))


def spin_profile(gamma, charge, chir, time):
    one = eye(4)
    frame = [(one + s * chir).columnspace() for s in (1, -1)]
    pairs = list(product(*frame))
    mapping = Matrix.hstack(
        *[Matrix([(x.T * charge * g * y)[0] for g in gamma]) for x, y in pairs]
    )
    check("vector isomorphism", mapping.rank() == 4)
    _, rows = early["stencils"](gamma, time)
    scale = -1 if time == 0 else 2
    for v in axes:
        weights = mapping.inv().col(v)
        symmetric = zeros(4)
        asymmetric = zeros(4)
        for b, (x, y) in zip(weights, pairs):
            symmetric += b * (y * x.T + x * y.T) * charge / 2
            asymmetric += b * (y * x.T - x * y.T) * charge
        check("symmetric gradient", symmetric == gamma[v] / 4)
        check("asymmetric gradient", asymmetric == gamma[v] * chir / 2)
        for dyad, kind in [(symmetric, "symmetric"), (asymmetric, "asymmetric")]:
            coeff = defaultdict(lambda: zeros(4))
            for (mu, nu), items in rows.items():
                for (axis, d), c in items.items():
                    coeff[d] += scale * c * gamma[mu] * gamma[nu] * dyad * gamma[axis]
            for rho in axes:
                full = sum((d[rho] * a for d, a in coeff.items()), zeros(4))
                projected = sum(
                    (
                        d[rho] * a
                        for d, a in coeff.items()
                        if all(
                            (i == time and time == 0) or u == 0 for i, u in enumerate(d)
                        )
                    ),
                    zeros(4),
                )
                target = gamma[v] * gamma[rho] - 4 * int(rho == v) * one
                expect = (
                    scale * target / 4
                    if kind == "symmetric"
                    else -scale * target * chir / 2
                )
                check("profile curl", full == expect)
                check(
                    "projected curl",
                    projected == (expect / 2 if time == rho == 0 else zeros(4)),
                )
                if kind == "asymmetric" and v == rho:
                    check(
                        "axial profile", full == (F(-3, 2) if time == 0 else 3) * chir
                    )
                if kind == "symmetric":
                    half = int(v == rho) * one / 2
                    kinetic = gamma[v] * gamma[rho] / 2
                    if time == 0:
                        check("Wilson local profile", full == 2 * half - kinetic / 2)
                    else:
                        for m in [F(0), F(1, 7), F(1, 2), F(1)]:
                            check(
                                "overlap local profile",
                                full - (-4 * half + (1 - m) * kinetic) == m * kinetic,
                            )
    for q in range(2, 13):
        # Integration by parts on the unit circle for integer frequencies.
        for v, x, z in product(range(-3, 4), repeat=3):
            y = -(v + x + (q - 1) * z)
            check(
                "diagonal derivative",
                (q - 1) * z + y + F(q, 2) * v == -x + (F(q, 2) - 1) * v,
            )
    for q in [2, 4]:
        for assignment in permutations(range(q)):
            factor = (-1) ** (q * (q - 1) // 2) * early["sign"](assignment)
            entries = charge * ((1 if time == 0 else -1) * charge.inv())
            check(
                "spin selection",
                factor * prod(entries[i, j] for i, j in enumerate(assignment))
                == (-1 if q == 2 else 1) * int(assignment == tuple(range(q))),
            )


def color():
    rotations = early["cube_group"]()
    for i, j, k, ell in product(range(3), repeat=4):
        check(
            "color second",
            sum(r[i, j] * r[k, ell] for r in rotations) == 8 * int(i == k and j == ell),
        )
    for i in range(3):
        check("shared pair", sum(r.row(i).dot(r.row(i)) for r in rotations) == 24)
        check(
            "different columns",
            sum(p.row(i).dot(q.row(i)) for p, q in product(rotations, repeat=2)) == 0,
        )


def wilson():
    zero = zeros(2)
    eps = Matrix([[0, 1], [-1, 0]])
    charge = zero.row_join(eps).col_join(eps.row_join(zero))
    gamma = [diag(1, 1, -1, -1)] + [
        zero.row_join(I * s).col_join((-I * s).row_join(zero))
        for s in (Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), diag(1, -1))
    ]
    spin_profile(gamma, charge, prod(gamma, start=eye(4)), 0)


if __name__ == "__main__":
    derivative_words()
    color()
    wilson()
    print("Wilson jets PASS", sum(counts.values()), dict(counts))
