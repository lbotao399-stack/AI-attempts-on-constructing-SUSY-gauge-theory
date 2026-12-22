"""Issue #305. Finite exact tests of the common boundary calculation.

Li Botao, human operator. OpenAI Codex GPT-6. No uniform limit is tested.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from sympy import (
    I,
    Matrix,
    Rational as Q,
    Symbol,
    cancel,
    conjugate,
    diag,
    diff,
    expand,
    eye,
    simplify,
    zeros,
)

hits = Counter()


def verify(name, truth):
    if not truth:
        raise AssertionError(name)
    hits[name] += 1


def regulated_columns():
    z, s, x = (Symbol(name) for name in ("z", "s", "x"))
    f = 1 / (x - s * z)
    poles = (f.subs(z, I) + f.subs(z, -I)) / 2
    derivative = (diff(f, z).subs(z, I) - diff(f, z).subs(z, -I)) / (4 * I)
    exact = x / (x**2 + s**2) + x * s**2 / (x**2 + s**2) ** 2
    verify("matched pole", cancel(poles + derivative - exact) == 0)
    for power in range(1, 8):
        # The product formula with the residual in both slots.
        H = Matrix([[power, I], [-I, -2]])
        T = Matrix([[Q(power, 3)], [I]])
        fH = Matrix([[2, -1], [-1, 0]])
        fT = Matrix([[Q(1, 3)], [Q(power, 4)]])
        for t in (Q(1, 16), Q(1, 4)):
            pole = (I + Q(1, 6)) * t
            L = (fH - pole * eye(2)).inv() * fT
            R = (H - pole * eye(2)).inv()
            G = T - (H - pole * eye(2)) * L
            Gstar = T - (H - conjugate(pole) * eye(2)) * L.conjugate()
            lhs = T.H * R * T - fT.H * L
            rhs = (T.H - fT.H) * L + L.T * G + Gstar.H * R * G
            verify("two errors", simplify((lhs - rhs)[0]) == 0)
    for i in range(3, 21):
        low = F(1, 2**i)
        for j in range(1, i):
            high = F(1, 2**j)
            for e in (2, 4):
                total = sum(
                    (v := F(1, 2**k)) * min(1, (high / v) ** e) for k in range(i + 1)
                )
                verify("two column shells", total <= 3 * high)
                verify("last shell", low**3 * low ** (-2) <= high)


def orthogonal(k, flip=False):
    a = Q(k, 17)
    return (
        Matrix([[1 - a**2, -2 * a], [2 * a, 1 - a**2]])
        * diag(1, -1 if flip else 1)
        / (1 + a**2)
    )


def matrix_of_rows(N, A, E, C, L, b):
    """Slot order z0,z1,u0,u1,v0,v1."""
    d = N[0].rows
    W = eye(6 * d)

    def add(i, j, block):
        W[i * d : (i + 1) * d, j * d : (j + 1) * d] += block

    for i in (0, 1):
        for j in (0, 1):
            add(i, j, N[i])
            add(i + 2, j, E[i] * (eye(d) - C[i]) / b**2)
            add(i + 4, j, L[i] / b)
        add(i, i + 2, A[i] * b**2)
        add(i + 2, i + 4, E[i] / b)
    return W


def six_rows():
    one = eye(2)
    for k in range(1, 13):
        # Reflections and rotations make the left/right order observable.
        Zref, Rref = orthogonal(1), orthogonal(-2, True)
        Dref = (Rref - Zref) / 2
        Z = (orthogonal(k), orthogonal(1 - k))
        R = (orthogonal(2 - k, True), orthogonal(k - 4, True))
        if k % 4 == 0:
            R = (R[0], -R[0])
        B = [(Z[i] - Zref) / 2 for i in (0, 1)]
        G = [(R[i] - Z[i]) / 2 for i in (0, 1)]
        V = [Matrix([[1, k], [3, -1]]) / 53, Matrix([[2, -3], [k, 2]]) / 79]
        C, L, T, H, U = [], [], [], [], []
        for i in (0, 1):
            s = B[i] * Zref.T
            C.append(s * (one + s).inv() + B[i] * (Rref.T - Zref.T))
            L.append(V[i] * Rref.T)
            T.append(C[i] + L[i])
            H.append(T[i] * (one - T[i]).inv())
            U.append(B[i] + G[i] - Dref - H[i] * Rref)
            f = T[i] - s * (one + s).inv()
            verify("first finite cancellation", f == 2 * B[i] * Dref.T + L[i])
            verify(
                "second finite cancellation",
                U[i]
                == G[i]
                - Dref
                - 2 * s * Dref
                - (one - T[i]).inv() * f * (one + s) * Rref,
            )
            verify("linear part", (s + f) * Rref == B[i] + V[i])
        R0 = (one + H[0] + H[1]) * Rref
        M = R0.inv()
        Rt, Zt = (R[0] + R[1]) / 2, (Z[0] + Z[1]) / 2
        verify("restored pair", R0 + U[0] + U[1] == Rt)
        Q0 = R0.T * R0 - Zt.T * Zt
        verify(
            "inverse correction",
            M - (Zt.T * Zt).inv() * R0.T == -(Zt.T * Zt).inv() * Q0 * M,
        )
        delta, e = G[0] - G[1], Z[0] - Z[1]
        q = Rt.T * Rt - Zt.T * Zt
        verify("Gram identity", q == -delta.T * delta - (e.T * delta + delta.T * e) / 2)
        verify("normalization", Zt.T * Zt == one - e.T * e / 4)
        N, A, E = [], [], []
        for i, j in ((0, 1), (1, 0)):
            D = (one - T[i] * T[j]).inv()
            verify(
                "ordered factors",
                (one - T[i]) * (one + H[0] + H[1]) * (one - T[j]) == D.inv(),
            )
            verify("ordered inverse", M == Rref.T * (one - T[j]) * D * (one - T[i]))
            A.append(U[i] * Rref.T * (one - T[i]))
            N.append(A[i] * (one - C[j] * D * (one - T[i])))
            E.append(L[j] * D)
            verify("elimination", U[i] * M == N[i] - A[i] * E[i] * (one - C[i] - L[i]))
        for b in (Q(1), Q(7, 3)):
            W = matrix_of_rows(N, A, E, C, L, b)
            main = W[:4, :4] - W[:4, 4:] * W[4:, 4:].inv() * W[4:, :4]
            verify(
                "two block rows",
                main == eye(4) + (U[0] * M).col_join(U[1] * M) * one.row_join(one),
            )
            verify("trace", W.trace() - 12 == (N[0] + N[1]).trace())
            full = W.det(method="domain-ge")
            verify("six row determinant", full == (Rt * M).det())
            verify("mixed zero", (full == 0) == (k % 4 == 0))
            verify(
                "relative product",
                (Rt * Zt.inv()).det() == full * (R0 * Zt.inv()).det(),
            )


def complementary_weights():
    n = 3
    for k in range(1, 5):
        A = [Matrix([[Q(k, 7)]]), Matrix([[Q(-2, 11)]])]
        C = [Matrix([[Q(1, 3)]]), Matrix([[Q(k, 19)]])]
        L = [Matrix([[Q(2, 5)]]), Matrix([[Q(-1, 6)]])]
        W = matrix_of_rows(L, A, C, C, L, Q(k, 3))
        perm = [0, 4, 3, 1, 5, 2]
        W = W.extract(perm, perm)
        weights = (2, 3, 5)
        h = diag(*weights)
        a = h * W[:n, :] * diag(h.inv(), 2 * eye(n))
        b = h * W[n:, :] * diag(2 * eye(n), h.inv())
        total = 0
        for c in combinations(range(2 * n), n):
            rest = tuple(j for j in range(2 * n) if j not in c)
            S = tuple(j for j in range(n) if j not in c)
            T = tuple(j - n for j in c if j >= n)
            w = 4 ** len(S) * prod(weights[j] for j in S + T)
            v = a[:, c].det() * b[:, rest].det()
            verify(
                "complement multipliers", v == w * W[:n, c].det() * W[n:, rest].det()
            )
            total += (-1) ** (sum(c) - n * (n - 1) // 2) * v / w
        verify("weighted Laplace sum", total == W.det())


def strip():
    for n in range(1, 25):
        H = diag(3, *([2] * (n - 1)))
        for j in range(n - 1):
            H[j, j + 1] = H[j + 1, j] = -1
        G = H.inv()
        for j in range(n):
            verify("far Green row", G[-1, j] == Q(2 * j + 1, 2 * n + 1))
        for mass in (Q(1, 7), Q(1), Q(5)):
            R = (H + mass * eye(n)).inv()
            for i, j in product(range(n), repeat=2):
                verify("inverse comparison", 0 <= R[i, j] <= G[i, j])
        for length in range(1, n + 1):
            verify(
                "endpoint decay",
                sum(G[-1, j] ** 2 for j in range(length)) <= Q(length**3, n**2),
            )

    a, b, c, d, e, f = (Symbol(u, real=True) for u in "abcdef")
    field = Matrix([a, b, c, d])
    D = Matrix([[1, -2], [2, 1], [0, 1]])
    offset = Matrix([2, -1, 4])
    x, y, z = field[:2, :], field[2:, :], Matrix([e, f])
    energy = x.dot(x) + ((y - x).dot(y - x) + (z - y).dot(z - y)) / 2
    for layer in [x, y]:
        energy += (D * layer + offset).dot(D * layer + offset) / 2
    grad = Matrix([diff(energy, u) for u in field])
    H = diag(3 * eye(2) + D.T * D, 2 * eye(2) + D.T * D)
    H[:2, 2:] = H[2:, :2] = -eye(2)
    center = -H.inv() * (D.T * offset).col_join(D.T * offset)
    verify(
        "affine gradient",
        simplify(grad - H * (field - center) + zeros(2, 1).col_join(z)) == zeros(4, 1),
    )
    h = Matrix([3, 2, 0, 0])
    v = H.inv() * h
    verify(
        "remote sign",
        expand(v.dot(grad) + v[2:, :].dot(z) - h.dot(field - center)) == 0,
    )


def quaternion_product(x, y):
    a, b = x[1:, :], y[1:, :]
    return Matrix([x[0] * y[0] - a.dot(b)]).col_join(x[0] * b + y[0] * a + a.cross(b))


def gauge():
    star = diag(1, -1, -1, -1)
    unit = Matrix([1, 0, 0, 0])
    t = Symbol("t", real=True)
    for k in range(1, 5):
        w = Matrix([1 - k * k, 2 * k, 0, 0]) / (1 + k * k)
        v = Matrix([0, 0, 1, 0])
        turn = ((1 - t * t / 4) * unit + t * v) / (1 + t * t / 4)
        u = quaternion_product(turn, w)
        verify("unit motion", cancel(u.dot(u) - 1) == 0)
        verify("left tangent", u.diff(t).subs(t, 0) == quaternion_product(v, w))
        verify(
            "inverse order",
            (star * u).diff(t).subs(t, 0) == -quaternion_product(star * w, v),
        )
        chord = u - w
        verify(
            "chord real",
            cancel(quaternion_product(u, star * w)[0] - 1 + chord.dot(chord) / 2) == 0,
        )
        y = Q(5, 6) * w
        verify("radial predictor", (u - y).dot(u - y).diff(t).subs(t, 0) == 0)
        z = Matrix([0, 0, 0, 1])
        g = quaternion_product(u, quaternion_product(z, star * u))
        du = quaternion_product(v, w)
        dg = quaternion_product(
            du, quaternion_product(z, star * w)
        ) + quaternion_product(w, quaternion_product(z, star * du))
        verify("ordered variation", g.diff(t).subs(t, 0) == dg)
        verify("noncommuting variation", dg != zeros(4, 1))


def coupling():
    # Exact normalized exponential scaling, including zero entries.
    for k in range(1, 7):
        M = Matrix([[k, 1, 0], [1, 3, 2], [0, 2, k + 1]])
        b = Matrix([Q(2, k), 3, 1])
        masses = diag(*b) * M * diag(*b)
        M /= sum(masses)
        P = masses / sum(masses)
        p = P * Matrix([1, 1, 1])
        verify("both marginals", P.T * Matrix([1, 1, 1]) == p and sum(p) == 1)
        # log-ratio coefficient identity for arbitrary row/column potentials.
        u = Matrix([Symbol("u" + str(i)) for i in range(3)])
        verify(
            "two prices",
            expand(
                sum(P[i, j] * (u[i] + u[j]) for i, j in product(range(3), repeat=2))
                - 2 * p.dot(u)
            )
            == 0,
        )
        for i, j in product(range(3), repeat=2):
            verify("zero support", (M[i, j] == 0) == (P[i, j] == 0))
            verify("scale factors", P[i, j] == b[i] * b[j] * M[i, j])
        for a in product(range(1, 6), repeat=3):
            x = Matrix(a)
            verify(
                "diagonal retention",
                x.dot(M * x) >= min(M[i, i] for i in range(3)) * sum(x) ** 2 / 3,
            )
        Q0 = p * p.T
        for coeff in (Matrix([1, 3, -4]), Matrix([k, 2 * k, 4])):
            second = Matrix([j**2 for j in coeff])
            verify(
                "one half drops",
                expand(
                    sum(
                        (P[i, j] - Q0[i, j]) * (second[i] + second[j])
                        for i, j in product(range(3), repeat=2)
                    )
                )
                == 0,
            )
            verify(
                "mixed survives",
                sum(
                    (P[i, j] - Q0[i, j]) * (coeff[i] - coeff[j]) ** 2
                    for i, j in product(range(3), repeat=2)
                )
                == -2 * coeff.dot((P - Q0) * coeff),
            )


def rates():
    alpha, kappa = F(1, 1000), F(1, 100000)
    h0, h1 = 1 + alpha / 3, 1 + kappa
    verify("low response", min(1 + alpha / 2, F(5, 4), F(9, 8)) > h0 > h1)
    verify("regular remainder", 2 - 6 * alpha - 6 * alpha > h0)
    verify("truncated input", 1 + F("0.02") - 10 * alpha > h0)
    verify("class count", F(3, 2) - 6 * alpha > h0)
    verify("trace square", (1 + h0) / 2 > h1)
    verify("mixed continuation", F("0.11") > F("0.05") > F("0.04") + 2 * alpha)
    verify("two groups", min(h0 - 12 * kappa, 1 + 6 * kappa, 1 + 10 * kappa) > h1)
    verify("coordinates", min(1 + 2 * kappa, 1 + F("0.08") - 4 * alpha) > h1)
    r, length = F("0.05"), 2 * alpha
    far = length * F(3, 2) + F("0.003") - r / 2
    sup = 4 * r + F("0.016")
    verify("deep edge", far == F("-0.019"))
    verify("clip", F("0.003") + length * F(3, 2) - F("0.01") == F("-0.004"))
    verify("tags", 3 * r - 4 * F("0.3") < -1)
    verify("marked error", sup - F(3, 4) + 3 * r / 4 < F("-0.49"))
    verify("first variation", sup + 2 * r - F(1, 2) < F("-0.18"))
    verify("quadratic error", -F("0.26") + 4 * r + F("0.006") == -F("0.054"))
    verify("bump", sup + F("0.1") - F(1, 2) < F("-0.18"))
    verify("critical logarithm", F(3, 4) * F(4, 3) < h1)
    # Interlacing before flooring.
    for values in product(range(5), repeat=3):
        d = sorted([F(x, 4) for x in values], reverse=True)
        for r in range(4):
            for m in [F(1, 2), F(1, 7), F(1, 100)]:
                shifted = [m**2 + (1 - m**2) * x**2 for x in d]
                verify(
                    "mass floor",
                    all(y >= max(x**2, m**2) for y, x in zip(shifted, d, strict=True)),
                )
                verify(
                    "rank and mass",
                    prod(d[: 3 - r]) ** 2 * m ** (2 * r) <= prod(shifted),
                )


if __name__ == "__main__":
    regulated_columns()
    six_rows()
    complementary_weights()
    strip()
    gauge()
    coupling()
    rates()
    for name, count in sorted(hits.items()):
        print(f"{name}: {count}")
    print("PASS", sum(hits.values()), "exact checks")
