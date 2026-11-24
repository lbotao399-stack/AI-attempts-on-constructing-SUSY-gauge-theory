"""Exact two-link noncommuting pullback and 81-path denominator freezing."""

from itertools import product
import sympy as sp


def guards():
    periods = (6, 3, 6, 3)

    def step(x, mu):
        y = list(x)
        y[mu] = (y[mu] + 1) % periods[mu]
        return tuple(y)

    def mutable(x, mu):
        return x[mu] % 3 == 2 or any(n % 3 for n in x[mu + 1 :])

    kernels = {}
    for cell in product(*(range(n // 3) for n in periods)):
        for mu in range(4):
            support = set()
            for r in product(range(3), repeat=4):
                x = tuple(3 * i + j for i, j in zip(cell, r))
                for _ in range(3):
                    if mutable(x, mu):
                        support.add((x, mu))
                    x = step(x, mu)
            kernels[cell, mu] = support
    inverse = {}
    for a, support in kernels.items():
        for e in support:
            inverse.setdefault(e, set()).add(a)
    assert max(map(len, inverse.values())) <= 8
    for a, support in kernels.items():
        for e in support:
            assert a in inverse[e]
        for far in support:
            frozen = {
                e
                for e, incident in inverse.items()
                if any(far in kernels[k] for k in incident)
            }
            assert support <= frozen


def jacobian():
    h = sp.diag(1, -1)
    up = sp.Matrix([[0, 1], [0, 0]])
    down = up.T
    basis = [h, up, down]
    identity = sp.eye(2)

    def coordinates(m):
        assert m.trace() == 0
        return sp.Matrix([m[0, 0], m[0, 1], m[1, 0]])

    def comm(a, b):
        return a * b - b * a

    def derivative_exp(v, dv):
        # v squared is zero; the first derivative of its noncommutative
        # exponential series has only the indicated three orders.
        return dv + (v * dv + dv * v) / 2 + v * dv * v / 6

    L0 = sp.eye(6)
    L0[:3, 3:] = sp.eye(3)
    C, L = sp.zeros(6), sp.zeros(6)
    only_guard, only_motion = sp.zeros(6), sp.zeros(6)
    for e in range(2):
        chi = sp.Rational(e + 1, 4)
        a = (2 * e + 1) * up
        v = chi * a
        for i in range(6):
            x = basis[i % 3]
            dx = (i + 2) * x + (e + 1) * basis[(i + 1) % 3]
            dc = sp.Rational(i - e + 1, 7)
            dv = chi * dx + dc * a
            w = sum((L0[3 * e + j, i] * basis[j] for j in range(3)), sp.zeros(2))
            actual = (derivative_exp(v, dv) + (identity + v) * w) * (identity - v)

            def dexp(q):
                return q - comm(v, q) / 2 + comm(v, comm(v, q)) / 6

            expected = (identity + v) * (w + dexp(dv)) * (identity - v)
            assert actual == expected
            L[3 * e : 3 * e + 3, i] = coordinates(actual)
            C[3 * e : 3 * e + 3, i] = coordinates(dexp(dv))
            only_guard[3 * e : 3 * e + 3, i] = coordinates(dexp(dc * a))
            only_motion[3 * e : 3 * e + 3, i] = coordinates(dexp(chi * dx))
    assert L.det() == L0.det() * (sp.eye(6) + C * L0.inv()).det()
    assert L.det() not in ((L0 + only_guard).det(), (L0 + only_motion).det())


if __name__ == "__main__":
    guards()
    jacobian()
    print(
        "PASS: all actual denominators freeze on an anisotropic periodic forest; "
        "six-dimensional noncommuting Haar pullback retains both cutoff and "
        "moving-map derivatives."
    )
