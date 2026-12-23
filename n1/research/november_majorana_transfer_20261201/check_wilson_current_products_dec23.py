"""Finite Wilson checks. No integrated analytic estimate is inferred from them."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, prod
from random import Random

from sympy import I, Matrix, Rational, diag, eye, kronecker_product, zeros

checks = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    checks[label] += 1


def spin_test():
    ident = eye(4)
    e = Matrix([[0, 1], [-1, 0]])
    x = Matrix([[0, 1], [1, 0]])
    h = diag(1, -1)
    charge = kronecker_product(x, e)
    gamma = (kronecker_product(h, eye(2)),) + tuple(
        kronecker_product(I * e, s) for s in (x, -I * e, h)
    )
    planes = [gamma[i] * gamma[j] for i, j in combinations(range(4), 2)]
    for i, g in enumerate(gamma):
        check("Hermitian", g.H == g)
        for j, q in enumerate(gamma):
            check("Clifford", g * q + q * g == 2 * int(i == j) * ident)
        for p in planes:
            check("charge transpose", -charge * (p * g).T * charge == -(p * g).H)
    projection = zeros(16)
    for (i, g), (j, q) in product(enumerate(gamma), repeat=2):
        gram = sum(((p * g) * (p * q).H for p in planes), zeros(4))
        block = int(i == j) * ident - g * q / 4
        check("sum on six planes", gram == 8 * block)
        projection[4 * i : 4 * i + 4, 4 * j : 4 * j + 4] = block
    check("rank twelve", projection.rank() == 12)
    check("projection", projection == projection.H == projection**2)
    check("gamma trace", Matrix.hstack(*gamma) * projection == zeros(4, 16))

    # A one-cell algebra fixture, with the time sign and noncommuting SO(3) links.
    rx = Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]])
    ry = Matrix([[0, 0, 1], [0, 1, 0], [-1, 0, 0]])
    check("noncommuting", rx * ry != ry * rx)
    c = kronecker_product(charge, eye(3))
    a = []
    for g, t in zip(gamma, (-rx, ry, rx * ry, ry * rx), strict=True):
        k = (
            kronecker_product(ident - g, eye(3) - t) / 2
            + kronecker_product(ident + g, eye(3) - t.T) / 2
        )
        check("increment", k.H * k == k + k.H)
        a.append(k)
    d = sum(a, zeros(12))
    check("charge skew", (c * d).T == -c * d)
    check(
        "Gram identity",
        (
            4 * (d.H + d)
            - d.H * d
            - sum(((x - y).H * (x - y) for x, y in combinations(a, 2)), zeros(12))
        ).expand()
        == zeros(12),
    )
    di = d.inv().expand()
    check(
        "inverse inequality certificate",
        8 * (di.H + di) / 2 - eye(12)
        == (di.H * (4 * (d.H + d) - d.H * d) * di).expand(),
    )
    contraction = di * (-c)
    check("skew inverse", contraction.T == -contraction)
    rho = (eye(12) - d.H * d / 100).expand()
    u = zeros(12)
    for n in range(1, 6):
        u += (rho ** (n - 1) * d.H * (-c) / 100).expand()
        check(
            "full polynomial error", contraction - u == (rho**n * contraction).expand()
        )
        check("skew truncation", u.T == -u)
    # On a vanishing operator the polynomial is defined without division.
    z = zeros(12)
    check("singular polynomial", (eye(12) - z.H * z / 100) ** 5 * z.H * (-c) == z)


def moment_test():
    # Exact expectation of cos(k)^n by the zero Laurent coefficient.
    def moment(n):
        return F(comb(n, n // 2), 2**n) if n % 2 == 0 else F()

    def average(dpower, filtered):
        return sum(
            (-1) ** j
            * comb(dpower, j)
            * ((moment(j) + moment(j + 1)) / 2 if filtered else moment(j))
            for j in range(dpower + 1)
        )

    def entry(i, j=None):
        return prod(average(int(k == i) + int(k == j), k < 2) for k in range(4))

    x = sum(entry(i) for i in range(2))
    y = sum(entry(i, j) for i, j in product(range(2), range(4)))
    check("first moment", x == F(1, 4))
    check("second moment", y == F(7, 8))
    check("strict threshold", x * x / y == F(1, 14))
    check("diagonal spin trace", F(3 * 4) * F(3, 4) * x * x / y == F(9, 14))
    check("geometric exponent", F(7, 2) - 2 * F(31, 29) == F(79, 58) > 1)
    check("bad box exponent", 2 - F(12, 29) == F(46, 29) > 1)


def pfaffian_comparison():
    rng = Random(2701223)
    for n in (2, 4, 6, 8, 10):
        edges = list(combinations(range(n), 2))
        bare = {e: rng.randrange(-6, 7) for e in edges}
        # A mixed scalar test monomial with independent normal derivatives
        # for disjoint pairs. Taylor weights depend on both labels.
        sites = [F(rng.randrange(-10, 11), 4) for _ in range(n)]
        degrees = [rng.randrange(1, 6) for _ in range(n)]

        def jets(i, j):
            z = (sites[i] + sites[j]) / 2
            w = (sites[i] - sites[j]) / 2
            u, v = degrees[i], degrees[j]
            coeff = [F() for _ in range(u + v + 1)]
            for k, power in product(range(u + 1), range(v + 1)):
                coeff[k + power] += (
                    comb(u, k)
                    * comb(v, power)
                    * z ** (u + v - k - power)
                    * w**k
                    * (-w) ** power
                )
            check("midpoint test", sum(coeff) == sites[i] ** u * sites[j] ** v)
            return sum(coeff[:4])

        jet = {(i, j): jets(i, j) for i, j in edges}
        for i, j in edges:
            check("pair reversal", jet[i, j] == jets(j, i))

        @cache
        def pf(labels):
            if not labels:
                return 1
            first, *rest = labels
            return sum(
                (-1) ** k * bare[first, j] * pf(tuple(rest[:k] + rest[k + 1 :]))
                for k, j in enumerate(rest)
            )

        for current_start in range(n + 1):
            currents = [e for e in edges if e[0] >= current_start]

            def exterior(weights, ordered):
                coeff = {0: 1}
                for i, j in ordered:
                    bits = (1 << i) | (1 << j)
                    for mask, value in list(coeff.items()):
                        if mask & bits:
                            continue
                        sign = (-1) ** (
                            (mask >> (i + 1)).bit_count()
                            + (mask >> (j + 1)).bit_count()
                        )
                        coeff[mask | bits] = (
                            coeff.get(mask | bits, 0) + value * sign * weights[i, j]
                        )
                return coeff

            # First remove any collection of disjoint current pairs,
            # then integrate all slots that have not been removed.
            negatives = {e: -bare[e] * jet[e] for e in currents}
            terms = exterior(negatives, currents)
            order = currents.copy()
            rng.shuffle(order)
            check("independent removal order", terms == exterior(negatives, order))
            result = 0
            for mask, value in terms.items():
                rem = tuple(i for i in range(n) if not (mask >> i) & 1)
                sign = (-1) ** sum((mask >> (i + 1)).bit_count() for i in rem)
                result += (
                    value * sign * pf(rem) * prod(sites[i] ** degrees[i] for i in rem)
                )
            weighted = {
                (i, j): bare[i, j]
                * (
                    sites[i] ** degrees[i] * sites[j] ** degrees[j]
                    - (jet[i, j] if i >= current_start else 0)
                )
                for i, j in edges
            }
            expected = exterior(weighted, edges)[(1 << n) - 1]
            check("joint cubic subtraction", expected == result)
        pf.cache_clear()


def powers():
    for h, p, u, r in product(range(7), repeat=4):
        if (p + u - h) % 2:
            continue
        exponent = Rational(3 * h + p + u, 2) + r
        check(
            "positive integral power",
            exponent.is_integer and (exponent >= 1 or not any((h, p, u, r))),
        )
        check("pair gain", exponent == Rational(3 * h + p + u, 2) + r * (1 - 4 + 4))
    for labels in range(16):
        for cycles in range(labels // 2 + 1):
            for cyclic in range(2 * cycles, labels + 1):
                exponent = 4 * cycles + labels - cyclic - 2 * labels
                check(
                    "placement",
                    exponent == -(labels - cyclic) - 2 * (cyclic - 2 * cycles) <= 0,
                )


if __name__ == "__main__":
    spin_test()
    moment_test()
    pfaffian_comparison()
    powers()
    print(dict(checks))
    print("PASS", sum(checks.values()))
