"""Exact checks of the spatial filter and the two determinant cutoffs, Issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root.
"""

from collections import Counter
from fractions import Fraction as Q
from math import comb

from sympy import I, Matrix, Poly, Rational as R, diag, eye, symbols, zeros

hits = Counter()


def test(label, value):
    if not value:
        raise AssertionError(label)
    hits[label] += 1


def rational_filter():
    for level in range(1, 17):
        omega = Q(1, 2**level)
        u = omega**3
        slots = [0] + [Q(1, 2**i) for i in range(55)]
        for x in slots:
            f = (omega**2 / (x * x + omega**2)) ** 3
            den = x * x + (omega * f) ** 2
            test("gapped at zero", den >= omega**2 / 64 and den <= 4)
            test("trace control squared", omega**2 * f**2 <= 64 * f**2 * den)
            if x < omega:
                test("lower band", f >= Q(1, 8))
                test("lower divisor", den <= (2 / u) ** 2 * max(x, u) ** 2)
            else:
                test("upper divisor", den <= x * x * (1 + f) ** 2)
            for power in range(1, 14):
                mass = Q(1, 2**power)
                small = mass**3
                a = small**2 + (1 - small**2) * x**2
                b = mass**2 + (1 - mass**2) * x**2
                test("circle under perturbation", a <= b and small**2 <= mass**4 * b)
                test("floor independence", mass * mass <= b <= 1)
    for k in range(1, 16):
        m = diag(0, R(1, 2**k), R(-2, 3))
        f = (eye(3) + 16 * m * m).inv() ** 3
        q = (m + I * f / 4).inv()
        test(
            "complex shift",
            (eye(3) - m * q - I * f * q / 4).applyfunc(lambda v: v.cancel())
            == zeros(3),
        )
        test(
            "determinant divisor",
            (q.det() * q.det().conjugate() * (m * m + f * f / 16).det()).cancel() == 1,
        )


def linearization():
    for k in range(1, 5):
        for j in range(1, 5):
            mass = R(1, 9 + k + j)
            gamma = diag(1, -1)
            h = Matrix([[2, R(1, j)], [R(1, j), -1]])
            step = eye(2) - h**2 / 64
            q = Matrix([[1, -k], [j, 2]])
            test(
                "noncommuting local assembly",
                step * q != q * step and h * gamma != gamma * h,
            )

            def group(first, length):
                return (
                    (1 - mass)
                    * h
                    * sum(
                        (
                            R(comb(2 * i, i), 4**i) * step ** (i - first)
                            for i in range(first, first + length)
                        ),
                        zeros(2),
                    )
                    / 16
                )

            m0 = (1 + mass) * gamma / 2 + group(0, k)
            full = (1 + mass) * gamma / 2 + group(0, k * (j + 1))
            alpha = R(101, 100)
            b = alpha * step**k
            a = eye(2 * (1 + j))
            a[:2, :2] = m0 * q
            for n in range(1, j + 1):
                a[:2, 2 * n : 2 * n + 2] = group(n * k, k) / alpha**n
                a[2 * n : 2 * n + 2, 2 * n - 2 : 2 * n] = -b * (q if n == 1 else eye(2))
            test(
                "Schur finite chain", a.det(method="domain-ge") == full.det() * q.det()
            )
            test(
                "order after elimination",
                a[:2, :2] - a[:2, 2:] * a[2:, 2:].inv() * a[2:, :2] == full * q,
            )
            test("unit auxiliary determinant", a[2:, 2:].det() == 1)
            test("no matrix inverse required", (a[:2, :2] - full * q).rank() > 0)


def bidegrees():
    z, w = symbols("z w")
    for k in range(1, 7):
        a = Matrix(
            [
                [1 + z, z**2, w**3, -(w**k)],
                [-(z**2), 1 - z, z**2, 2 * w**k],
                [w**3, z**2, 1 + 3 * z, 0],
                [2 * w**k, -(w**k), 0, 1],
            ]
        )
        f = Poly(a.det(method="domain-ge"), z, w)
        for u in range(0, 9):
            for v in range(0, 17):
                low = sum(c for (i, j), c in f.terms() if i <= u and j <= v)
                first = sum(c for (i, j), c in f.terms() if j > v)
                second = sum(c for (i, j), c in f.terms() if i > u and j <= v)
                test("two tails", low + first + second == f.eval({z: 1, w: 1}))
                test(
                    "long tail taken first",
                    first
                    == sum(c for (j,), c in Poly(f.eval(z, 1), w).terms() if j > v),
                )
    for jump in range(2, 65):
        for r in range(1, 129):
            for dx in ((jump - 1) * r + 1, jump * r, (jump + 1) * r - 1):
                test("bin distance", (jump - 1) * r <= dx and (1 + jump) * r <= 3 * dx)


if __name__ == "__main__":
    rational_filter()
    linearization()
    bidegrees()
    print(dict(hits))
    print("PASS", sum(hits.values()))
