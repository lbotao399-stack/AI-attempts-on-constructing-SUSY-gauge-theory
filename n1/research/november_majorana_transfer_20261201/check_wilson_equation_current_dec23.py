"""Exact finite checks of the Wilson current / equation contact packet.

No integration or cutoff limit is certified by this file. Use Python 3.10+.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod

checks = Counter()


def check(name, result):
    if not result:
        raise AssertionError(name)
    checks[name] += 1


def sign(word):
    return (-1) ** sum(i > j for i, j in combinations(word, 2))


def matrix(n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def mul(left, right):
    return matrix(
        len(left), lambda i, j: sum(left[i][k] * right[k][j] for k in range(len(left)))
    )


def transpose(x):
    return tuple(zip(*x))


def spin():
    # Each spatial gamma is stored as an integer matrix times a power of i.
    # The phase of the product gamma_mu (C gamma_mu) is always real.
    t = matrix(4, lambda i, j: (i == j) * (1 if i < 2 else -1))
    e = ((0, 1), (-1, 0))
    charge = matrix(4, lambda i, j: (i // 2 != j // 2) * e[i % 2][j % 2])
    pauli = (((0, 1), (1, 0)), ((0, -1), (1, 0)), ((1, 0), (0, -1)))

    def lift(p):
        return matrix(4, lambda i, j: (j // 2 - i // 2) * p[i % 2][j % 2])

    gamma = (t,) + tuple(lift(p) for p in pauli)
    phase = (1, -1, 1, -1)  # square of the phase, sigma_2 carries i
    for mu, nu, i, j in product(range(4), repeat=4):
        x = mul(gamma[mu], gamma[nu])[i][j] + mul(gamma[nu], gamma[mu])[i][j]
        check("Clifford", x == 2 * phase[mu] * (mu == nu) * (i == j))
    total = Counter()
    for mu, g in enumerate(gamma):
        cg = mul(charge, g)
        check("charge symmetry", transpose(cg) == cg)
        # Double (6), retaining both orders of the two bilinear variables.
        coeff = Counter()
        for i, j, k in permutations(range(3)):
            ji = sign((i, k, j))
            for alpha, delta, rho, sigma in product(range(4), repeat=4):
                w = (4 * i + delta, 4 * j + rho, 4 * k + sigma)
                key = alpha, tuple(sorted(w))
                coeff[key] += (
                    sign(w) * ji * phase[mu] * g[alpha][delta] * cg[rho][sigma]
                )
        for alpha, word in product(range(4), combinations(range(12), 3)):
            check("one-axis integral coefficients", coeff[alpha, word] % 2 == 0)
            total[alpha, word] += coeff[alpha, word]
        if mu == 0:
            check("time-axis coefficient", coeff[0, (0, 4, 11)] == 4)
            check("equation first sign", sign((2, 1, 0)) * coeff[0, (0, 4, 11)] == -4)
    for value in total.values():
        check("four-axis Fierz", value == 0)


def colors():
    # Signed rotations of the cube integrate this conjugation exactly.
    rotations = []
    for p, f in product(permutations(range(3)), product((-1, 1), repeat=3)):
        if sign(p) * prod(f) == 1:
            rotations.append(matrix(3, lambda i, j: (j == p[i]) * f[i]))
    check("rotation order", len(rotations) == 24)
    for i, j in product(range(3), repeat=2):
        unit = matrix(3, lambda u, v: int(u == i and v == j))
        images = [mul(mul(r, unit), transpose(r)) for r in rotations]
        for u, v in product(range(3), repeat=2):
            check(
                "relative loop trace",
                sum(m[u][v] for m in images) == 8 * (i == j) * (u == v),
            )

    def epsilon(w):
        return sign(w) if len(set(w)) == 3 else 0

    for m in rotations:
        for i, j, k in product(range(3), repeat=3):
            value = sum(
                sign(p) * m[i][p[0]] * m[j][p[1]] * m[k][p[2]]
                for p in permutations(range(3))
            )
            check("common corner", value == epsilon((i, j, k)))
    # Nontrivial neighbor: tracing the first and third colors can leave a vector.
    m = ((0, -1, 0), (1, 0, 0), (0, 0, 1))
    cross = [
        sum(epsilon((i, k, j)) * m[k][i] for i, k in product(range(3), repeat=2))
        for j in range(3)
    ]
    check("neighbor trace", cross == [0, 0, 2])
    for j in range(3):
        check("equal bond trace", sum(epsilon((i, i, j)) for i in range(3)) == 0)


def grassmann():
    # Unnormalized coefficients in exterior order 0,...,5.
    # The equations are (A lambda)_i. The charge has been absorbed
    # in the chosen equation rows, so their mixed contact is delta.
    size = 6

    def exterior(x, y):
        out = Counter()
        for a, b in product(x, y):
            if not a & b:
                s = (-1) ** sum(
                    (b & ((1 << i) - 1)).bit_count()
                    for i in range(size)
                    if a & (1 << i)
                )
                out[a | b] += s * x[a] * y[b]
        return {mask: v for mask, v in out.items() if v}

    def determinant(x):
        return sum(
            sign(p) * prod(x[i][j] for i, j in enumerate(p))
            for p in permutations(range(len(x)))
        )

    for rank in (2, 4, 6):
        # Congruence by an integral unipotent matrix keeps rank unchanged.
        q = matrix(size, lambda i, j: int(i == j) + (i > j) * ((2 * i + j) % 5 - 2))
        skew = matrix(
            size, lambda i, j: (max(i, j) < rank) * (i // 2 == j // 2) * (j - i)
        )
        a = mul(mul(q, skew), transpose(q))
        equation = [{1 << j: v for j, v in enumerate(row) if v} for row in a]
        ordinary = [{1 << i: 1} for i in range(size)]
        weight = {0: 1}
        for i, j in combinations(range(size), 2):
            weight = exterior(weight, {0: 1, (1 << i) | (1 << j): -a[i][j]})

        @lru_cache(None)
        def normal(rows):
            if not rows:
                return {0: 1}
            result = Counter(exterior(equation[rows[0]], normal(rows[1:])))
            for n in range(1, len(rows)):
                c = (-1) ** n * a[rows[n]][rows[0]]
                for mask, v in normal(rows[1:n] + rows[n + 1 :]).items():
                    result[mask] += c * v
            return dict(result)

        @lru_cache(None)
        def reading(rows, slots):
            x = normal(rows)
            for j in slots:
                x = exterior(x, ordinary[j])
            return exterior(x, weight).get((1 << size) - 1, 0)

        for k in range(1, 5):
            for n in (k - 2, k, k + 2):
                if not 0 <= n <= size:
                    continue
                for rows, slots in product(
                    combinations(range(size), k), combinations(range(size), n)
                ):
                    slots = tuple(reversed(slots))
                    value = 0
                    for subset in combinations(range(n), k):
                        d = determinant(
                            [[int(i == slots[j]) for j in subset] for i in rows]
                        )
                        rest = tuple(slots[j] for j in range(n) if j not in subset)
                        value += (-1) ** sum(subset) * d * reading((), rest)
                    check(f"Berezin rank {rank}", value == reading(rows, slots))
        if rank == 4:
            check(
                "corank two saturation",
                reading((), ()) == 0 and reading((), (4, 5)) != 0,
            )
        normal.cache_clear()
        reading.cache_clear()


def paths():
    def route(end):
        steps = []
        x = [0] * 4
        for d in (9, 3, 1):
            for i in range(4):
                for _ in range(d * (end[i] // d % 3)):
                    steps.append((tuple(x), i))
                    x[i] += 1
        return steps

    for end in product(range(9), repeat=4):
        path = route(end)
        root = tuple(3 * (x // 3) for x in end)
        fixed = route(root)
        check("ternary prefix", path[: len(fixed)] == fixed)
        for i in range(4):
            if end[i] % 3 < 2:
                neighbor = tuple(v + (j == i) for j, v in enumerate(end))
                check("same 3-cell", route(neighbor)[: len(fixed)] == fixed)
        for x, i in fixed:
            if i == 0:
                check("high time segment", all(v % 3 == 0 for v in x[1:]))
    for d in (1, 3, 9, 27):
        for D in (1, 3, 9, 27):
            if d % D:
                continue
            for u, t in product(range(-4 * d, 5 * d, d), range(-33, 34)):
                reflected = 2 * u + d - 1 - t
                check("reflected center", t % D == (-1 - reflected) % D)
                check("reflected interval", (2 * u - t) % D == (-t) % D)


def counts():
    leading = {(1, 0, 0): -2, (2, 1, 0): -2, (2, 0, 1): -7, (3, 2, 0): 2, (3, 1, 1): -3}
    for ell, c, n in product(range(7), range(2), range(9)):
        k = ell + c + 1
        for p, u, q in product(range(ell + 1), range(c + 1), (1, 2, 3)):
            if ell - p + c - u + q != k:
                continue
            mobile = p + n + c - u + (q == 1)
            for groups in range(mobile // 2 + 1):
                excess = mobile - 2 * groups
                power2 = (
                    -1
                    + 3 * q
                    + 5 * p
                    + 4 * (n + c - u)
                    - 4 * u
                    - 8 * (groups + (q >= 2))
                )
                check("minor exponent", power2 == leading[q, p, u] + 4 * excess)
                check("root recovery", power2 + 8 >= 1)
                if q == 2 and excess == 0:
                    continue  # isolated scalar, or isolated lone colors
                if power2 <= 0:
                    check("Taylor gain", power2 + 4 >= 1)
                    check("free site gain", power2 + 5 >= 1)
    for m in range(18):
        for v in range(m + 1):
            for cycles in range(v // 2 + 1):
                power = 4 * cycles + m - v - 2 * m
                check(
                    "cycle exponent",
                    power <= 0 and (power == 0) == (2 * cycles == v == m),
                )


if __name__ == "__main__":
    spin()
    colors()
    grassmann()
    paths()
    counts()
    print("PASS", sum(checks.values()))
    for name in sorted(checks):
        print(name, checks[name])
