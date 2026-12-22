"""Exact finite checks, Issue 305. Li Botao, operator. OpenAI Codex GPT-6 /root."""

from collections import Counter
from fractions import Fraction as Q

from sympy import I, Matrix, Rational as R, diag, eye, zeros

hits = Counter()


def check(name, value):
    if not value:
        raise AssertionError(name)
    hits[name] += 1


def rotation(x):
    return Matrix([[1 - x * x, -2 * x], [2 * x, 1 - x * x]]) / (1 + x * x)


def tilted():
    for i in range(1, 15):
        t = R(1, 4)
        tiny = R(1, 2 ** (3 * i + 10))
        u = rotation(R(i, i + 1))
        v = rotation(R(2, 2 * i + 1))
        b = u * diag(tiny, R(1, 2)) * v.T
        a = zeros(2).row_join(b).col_join(b.T.row_join(zeros(2)))
        e = diag(u * diag(1, 0) * u.T, v * diag(1, 0) * v.T)
        s = diag(1, R(31, 32), 1, R(31, 32))
        c, p = s * a * s.inv(), s * e * s.inv()
        check("Hermitian and nonnormal", a == a.T and c * c.T != c.T * c)
        check("repeated low space", a * e == e * a and a**2 * e == tiny**2 * e)
        check("oblique", p**2 == p and p.T != p)
        check("small tilt", ((c - a).T * (c - a)).trace() < t**2 / 4)
        r = (c**2 + t**2 * eye(4)).inv()
        f = (t * t * r) ** 3
        q = c * r * (eye(4) + t * t * r + (t * t * r) ** 2)
        g = eye(4) - f + p
        check("both orders", c * q == q * c == eye(4) - f)
        expected = (
            (2 - (t * t / (t * t + tiny * tiny)) ** 3)
            * (1 - (t * t / (t * t + R(1, 4))) ** 3)
        ) ** 2
        check("clipped product", g.det() == expected and expected > 0)
        err = g.inv() * p * c.inv()
        check("two slots", err.rank() == 2)
        check("exact inverse", g.inv() * q + err == c.inv())
        check(
            "block orientation",
            c.inv()[2:, :2] == s[:2, :2] * b.inv() * s[:2, :2].inv(),
        )
        check("zero limit", ((2 - 1) * (1 - (t * t / (t * t + R(1, 4))) ** 3)) ** 2 > 0)
        check("raw loss", (eye(4) - f).det() < 256 * tiny**4 / t**4)


def bands():
    for j in range(1, 65):
        t = Q(1, 2 ** (4 * j))
        u = Q(1, 2 ** (7 * j))
        d = t**-4
        check("scale equalities", u**4 == t**7 and d * u**4 == t**3)
        check("rank and log", d * u**4 * (t * d) == 1)
        check("old power fails", u**2 / t > t**3)
        check("two errors", u**2 + u**4 / t**2 <= 2 * t**3)
        for k in range(-3 * j, 50):
            x = t * Q(2) ** k
            f = (t * t / (x * x + t * t)) ** 3
            check("lower gap", 1 - f >= x * x / (x * x + t * t))
            check("band count", d * (x**4 + u**4) <= 2 * d * x**4)
            if k >= 0:
                check("upper sixth", f <= Q(2) ** (-6 * k) and f <= Q(1, 8))
                check("dyadic summation", d * x**4 * f <= Q(2) ** (-2 * k))
            else:
                check("lower logarithm", 1 - f >= Q(2) ** (2 * k - 1))
            q = x / (x * x + t * t) + t * t * x / (x * x + t * t) ** 2
            cost = x**4 * (1 / x - q)
            check("row remainder", 0 < cost <= min(x**3, t**4 / x))


def pair(t):
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def fourth(a):
    return ((a * a.H) ** 2).trace().expand()


def repeated(a):
    from sympy import kronecker_product

    return kronecker_product(a, eye(2))


def residual():
    for k in range(1, 15):
        f = diag(*[Matrix([pair(R(i + k, i + 2 * k + 1))]) for i in range(3)])
        fe = diag(*[Matrix([pair(R(-i - 1, k + 1))]) for i in range(2)])
        check("coisometry", f * f.T == eye(3) and fe * fe.T == eye(2))
        a = Matrix([[k, 2, 0], [2, -1, k], [0, k, 3]])
        a0 = Matrix([[1, 0, 1], [0, -2, 1], [1, 1, k + 1]])
        free = repeated(a0)
        t = Matrix([[2, 1], [0, k], [-1, 2]]) / 5
        t0 = Matrix([[1, 0], [k, 1], [0, 1]]) / 6
        tf = repeated(t0)
        mismatch = a * f - f * free
        check("unrelated frames", mismatch.rank() == 3)
        check("repeated fourth power", fourth(tf * fe.T) <= fourth(t0))
        h = diag(*[Matrix([[R(k, k + i + 3), R(-i, k + 2)]]) for i in range(3)])
        r = t0 * t0.T
        bound = sum(
            (h.row(i) * h.row(i).T)[0] * (h.row(j) * h.row(j).T)[0] * r[i, j] ** 2
            for i in range(3)
            for j in range(3)
        )
        check("block bound", fourth(h * tf) <= bound)
        z = R(1, 13) + I * R(2, 3)
        w = (a - z * eye(3)).inv()
        free_column = repeated((a0 - z * eye(3)).inv() * t0)
        x = f * free_column * fe.T
        g = t - (a - z * eye(3)) * x
        check(
            "residual",
            (g - (t * fe - f * tf - mismatch * free_column) * fe.T).expand()
            == zeros(3, 2),
        )
        target = t.T * w * t - fe * tf.T * free_column * fe.T
        terms = (t.T * f - fe * tf.T) * free_column * fe.T + x.T * g + g.T * w * g
        check("two-sided expansion", (target - terms).expand() == zeros(2))
        check("second error required", (g.T * w * g).expand() != zeros(2))
        check("complex order", (x.H * g - x.T * g).expand() != zeros(2))
        for j in range(-5, 6):
            x0, r0 = R(j, k), R(1, k + 1)
            s = sum(
                R(1, 2) / (x0 - u * I * r0) + u * r0 / (4 * I) / (x0 - u * I * r0) ** 2
                for u in [-1, 1]
            )
            check(
                "Cauchy coefficients",
                (s - x0 / (x0**2 + r0**2) - r0**2 * x0 / (x0**2 + r0**2) ** 2).expand()
                == 0,
            )


if __name__ == "__main__":
    tilted()
    residual()
    bands()
    print(dict(hits))
    print("PASS", sum(hits.values()))
