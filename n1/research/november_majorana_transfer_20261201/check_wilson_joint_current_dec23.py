"""Finite identities for the Wilson contact and joint one-front estimates.

Use Python 3.10+. This does not test a uniform limit of a path integral.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod

checks = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    checks[label] += 1


def filter_test():
    # Exponents of exp(i k_j/2), j=1,2,3. The temporal momentum is zero.
    zero = (0, 0, 0)

    def multiply(a, b):
        out = Counter()
        for i, v in a.items():
            for j, w in b.items():
                out[tuple(x + y for x, y in zip(i, j))] += v * w
        return {k: v for k, v in out.items() if v}

    def basis(i, sign):
        return tuple(sign * int(i == j) for j in (1, 2, 3))

    def cosine(i):
        if i == 0:
            return {zero: 1}
        return {basis(i, s): Fraction(1, 2) for s in (-1, 1)}

    def difference(i):
        if i == 0:
            return {}
        return {basis(i, s): s for s in (-1, 1)}

    def star(a):
        return {tuple(-z for z in k): v for k, v in a.items()}

    def incidence(i, j):
        filt = multiply(cosine(i), cosine(j))
        return {
            j: multiply(filt, difference(i)),
            i: {k: -v for k, v in multiply(filt, difference(j)).items()},
        }

    lap = Counter()
    stencil = Counter({zero: 4})
    for i in range(4):
        for s in (-2, 2):
            stencil[basis(i, s)] -= Fraction(1, 2)
        lap.update(multiply(star(difference(i)), difference(i)))
    check("both hops", lap == {k: 2 * v for k, v in stencil.items()})
    for p, q in product(combinations(range(4), 2), repeat=2):
        x = incidence(*p)
        y = incidence(*q)
        out = Counter()
        for axis in x.keys() & y.keys():
            out.update(multiply(star(x[axis]), y[axis]))
        for k in out:
            check("integer frequencies", all(j % 2 == 0 for j in k))
        check("clover plane matrix", out[zero] / 2 == Fraction(p == q, 4))
        check("reflection", out == star(out))
    check(
        "uniform mass bound",
        Fraction(1, 4) - Fraction(2, 3 * 2592) == Fraction(971, 3888),
    )


def spin_test():
    # Integer Clifford matrices up to phases; charge is real.
    def matrix(entry):
        return tuple(tuple(entry(i, j) for j in range(4)) for i in range(4))

    def transpose(x):
        return tuple(zip(*x))

    def mul(x, y):
        return matrix(lambda i, j: sum(x[i][k] * y[k][j] for k in range(4)))

    def scale(x, c):
        return matrix(lambda i, j: c * x[i][j])

    unit = matrix(lambda i, j: int(i == j))
    skew = ((0, 1), (-1, 0))
    charge = matrix(lambda i, j: (i // 2 != j // 2) * skew[i % 2][j % 2])
    time = matrix(lambda i, j: (i == j) * (1 if i < 2 else -1))
    pauli = (((0, 1), (1, 0)), ((0, -1), (1, 0)), ((1, 0), (0, -1)))

    def lift(sigma):
        return matrix(lambda i, j: (j // 2 - i // 2) * sigma[i % 2][j % 2])

    gamma = (time, *(lift(sigma) for sigma in pauli))
    squares = (1, -1, 1, -1)
    chir = mul(mul(gamma[0], gamma[1]), mul(gamma[2], gamma[3]))
    check("inversion square", mul(chir, chir) == unit)
    check("inversion charge", mul(mul(transpose(chir), charge), chir) == charge)
    for m in gamma:
        check("vector sign", mul(mul(chir, m), chir) == scale(m, -1))
    ci = scale(charge, -1)
    check("charge inverse", mul(charge, ci) == unit)
    for i, j in combinations(range(4), 2):
        plane = mul(gamma[i], gamma[j])
        check(
            "plane square", mul(plane, plane) == scale(unit, -squares[i] * squares[j])
        )
        check("plane even", mul(mul(chir, plane), chir) == plane)
        for row in (plane, *(mul(plane, m) for m in gamma)):
            eq_first = mul(ci, transpose(row))
            check("ordered spin column", mul(charge, eq_first) == transpose(row))
            check("nonzero response", sum(abs(v) for r in row for v in r) == 4)


def powers():
    # Twice the exponent, computed before and after the placement count.
    cases = ((None, 0), ("S", 0), ("S", 1), *(("B", i) for i in range(4)))
    for (front, q), p, h, n in product(cases, range(9), range(6), range(10)):
        if (p + h + q) % 2 != (front is not None):
            continue
        moving = p + n + (q == 1)
        for pairs in range(moving // 2 + 1):
            excess = moving - 2 * pairs
            if not excess and h == 1 and q < 2:
                continue  # a lone fixed triplet needs a mobile companion
            full = 5 * p + 4 * n + 3 * (q + h)
            if front:
                full += -4 if q == 0 else (1 if front == "S" else -1)
            full -= 8 * (pairs + (q >= 2))
            offset = 0
            if front == "B":
                offset = (-4, -2, -3, 0)[q]
            if front == "S" and not q:
                offset = -4
            check("placement exponent", full == p + 3 * h + 4 * excess + offset)
            if front == "B" and p == h + q - 1:
                by_hit = (4 * h - 5, 4 * h - 2, 4 * h - 2, 4 * h + 2)
                check("one surplus equation", by_hit[q] + 4 * excess == full)
                gain = 4 if q in (1, 2) and h == excess == 0 else 0
                check("one surplus gain", full + gain >= 2)
                if gain:
                    check("one surplus needs explicit clover", n > 0)
            if full > 0:
                continue
            check("all mobile pairs", excess == 0)
            if p == h == 0 and (not front or (front, q) in (("S", 1), ("B", 3))):
                check("retained power", full == 0)
                continue
            if h == 1 and q == 2:
                check("fixed patch meets anchor", p == 0 and full + 8 >= 1)
                continue
            check("mixed pair necessary", (p + (q == 1)) % 2 and n % 2)
            check("Taylor gain", full + 4 >= 1)


def sign(order):
    return (-1) ** sum(i > j for i, j in combinations(order, 2))


def partner_check():
    # Compare deleting a specified partner first to the simultaneous minor.
    def parity(n, slots):
        left = tuple(i for i in range(n) if i not in slots)
        return (-1) ** (len(slots) * (len(slots) - 1) // 2) * sign(slots + left)

    for n in range(1, 7):
        for k in range(1, n + 1):
            for slots in permutations(range(n), k):
                expected = parity(n, slots)
                for i, j in enumerate(slots):
                    reduced = tuple(v - (v > j) for v in slots if v != j)
                    # Bring equation i first, cross all k-1 other equations
                    # and the j earlier partner columns to hit the selected slot.
                    actual = (-1) ** (i + k - 1 + j) * parity(n - 1, reduced)
                    check("left derivative signs", actual == expected)
    for k, ell in product(range(8), repeat=2):
        for pairs in range(k // 2 + 1):
            for degree in (1, 3):
                check(
                    "front parity",
                    (-1) ** ((k + ell - 2 * pairs) * degree) == (-1) ** (k + ell),
                )


def taylor():
    # Original labels: ordinary 0,1 and equations 2,3 hitting one B.
    # A clover index starts at 4. Both triples use the same front label.
    def weight(edges, omit):
        total = 0
        for k in range(len(edges) + 1):
            for chosen in combinations(edges, k):
                vertices = [v for e in chosen for v in e]
                if len(set(vertices)) != len(vertices):
                    continue
                pairs = {e[0]: e[1] for e in chosen}
                total += (-1) ** k * prod(
                    x[i] ** 2
                    if i not in pairs
                    else 2 * x[i] * x[pairs[i]] - x[pairs[i]] ** 2
                    for i in range(4 + omit, 7)
                )
        return total

    candidates = ((5, 1), (6, 1), (5, 2, 7), (6, 3, 7))
    for delta in range(-3, 4):
        x = (10, 4, 7, 8, 10 + delta, 5, 9)
        for mask in range(16):
            edges = tuple(e for i, e in enumerate(candidates) if mask >> i & 1)
            check(
                "isolated Taylor factor",
                weight(((4, 0),) + edges, 0) == delta**2 * weight(edges, 1),
            )
        check(
            "triple overlap",
            weight(candidates[2:], 1)
            == 5**2 * 9**2 - (2 * 5 * 7 - 7**2) * 9**2 - 5**2 * (2 * 9 * 8 - 8**2),
        )


if __name__ == "__main__":
    filter_test()
    spin_test()
    powers()
    partner_check()
    taylor()
    for key, count in sorted(checks.items()):
        print(f"{key}: {count}")
    print(f"PASS {sum(checks.values()):,} exact assertions")
