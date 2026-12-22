"""Rational finite tests for the two-column insertion. OpenAI Codex GPT-6 /root."""

from fractions import Fraction as F
from itertools import product
from math import comb

checks = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def matrix(n, m, entry):
    return tuple(tuple(entry(i, j) for j in range(m)) for i in range(n))


def tr(a):
    return tuple(zip(*a))


def mul(*terms):
    a = terms[0]
    for b in terms[1:]:
        if len(a[0]) != len(b):
            raise ValueError("dimension mismatch")
        a = tuple(
            tuple(sum(x * y for x, y in zip(row, col)) for col in tr(b)) for row in a
        )
    return a


def plus(a, b, sign=1):
    return matrix(len(a), len(a[0]), lambda i, j: a[i][j] + sign * b[i][j])


def hs(a, b):
    return sum(x * y for r, s in zip(a, b) for x, y in zip(r, s))


def diag(labels, power):
    return matrix(
        len(labels), len(labels), lambda i, j: labels[i] ** power if i == j else F(0)
    )


# Entries of the roots of the two positive transfers. The spectator
# space has a different dimension and repeated spectral values.
left = (F(2, 5), F(3, 7), F(4, 3))
right = (F(4, 5), F(7, 3), F(3, 4), F(3, 4))
x = matrix(3, 4, lambda i, j: F(i - 2 * j + 3, 2 + i + j))
y = matrix(3, 4, lambda i, j: F(2 * i - j - 1, 4 + i + j))
a = matrix(3, 3, lambda i, j: F(i - 3 * j + 2, i + j + 1))


def shift(z, twice):
    return mul(diag(left, twice), z, diag(right, -twice))


for r in range(-19, 20):
    check(hs(shift(x, r), shift(y, -r)) == hs(x, y))
    for s in range(12):
        lhs = hs(mul(diag(left, r), x), mul(a, diag(left, -2 * s - r), y))
        rhs = hs(shift(x, r), mul(a, diag(left, -2 * s), shift(y, -r)))
        check(lhs == rhs)
        # The last centered operator between T^(1/2) on both sides.
        lhs = hs(mul(diag(left, r), x), mul(diag(left, 1), a, diag(left, -1 - r), y))
        check(lhs == hs(shift(x, r + 1), mul(a, shift(y, -r - 1))))

for n in range(36, 181, 3):
    for s in range(1, n // 2):
        check(F(1, 2) + F(s, n) + F(n - 2 * s, 2 * n) == 1)
        for v in (n // 3 - 1, n // 3, n // 3 + 1):
            twice_a = s + ((v - 1 - s) % 2)
            check((v - 1 - twice_a) % 2 == (v - 1 - 2 * s + twice_a) % 2 == 0)
            check((v - twice_a) + (v - 2 * s + twice_a) + 2 * s == 2 * v)

# Noncommuting B, X and kinetic multipliers, with open intermediate
# slots. Arbitrary polynomial replacements must give the same error order.
for d, e in product(range(2, 6), repeat=2):
    left_root = tuple(F(i + 1, i + 4) for i in range(d))
    right_root = tuple(F(i + 2, i + 3) for i in range(e))
    b = matrix(d, d, lambda i, j: F(1, i + j + 1) + int(i == j))
    c = matrix(e, d, lambda i, j: F(i - 2 * j, i + j + 1))
    x0 = matrix(d, e, lambda i, j: F(i + j + 1, 3 + i + 2 * j))
    t = mul(diag(left_root, 1), b, diag(left_root, 1))
    exact = mul(diag(left_root, 1), b, x0, diag(right_root, 2), c, diag(left_root, 1))
    for order in range(6):
        p = matrix(
            d,
            e,
            lambda i, j: x0[i][j]
            * sum(
                (2 * (right_root[j] - left_root[i]) / left_root[i]) ** h
                for h in range(order + 1)
            ),
        )
        err = plus(
            mul(diag(left_root, -1), x0, diag(right_root, 1)),
            mul(diag(left_root, 1), p, diag(right_root, -1)),
            -1,
        )
        main = mul(t, diag(left_root, 1), p, c, diag(left_root, 1))
        check(
            plus(main, mul(t, err, diag(right_root, 1), c, diag(left_root, 1))) == exact
        )
        exact_p = mul(diag(left_root, -2), x0, diag(right_root, 2))
        check(mul(t, diag(left_root, 1), exact_p, c, diag(left_root, 1)) == exact)

# Independent copies of one crossing subtraction. Each copy must
# be differentiated even if every copy uses the same bond.
for h in range(1, 10):
    for hits in range(h + 1):
        value = sum((-1) ** (h - j) * comb(h, j) * j**hits for j in range(h + 1))
        if hits < h:
            check(value == 0)
        else:
            fact = 1
            for j in range(1, h + 1):
                fact *= j
            check(value == fact)

print(f"PASS {checks} exact assertions")
