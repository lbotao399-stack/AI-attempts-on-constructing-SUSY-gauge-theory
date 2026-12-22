"""Issue #305. Exact finite checks for the repeated thermal joins.

Li Botao, human operator. OpenAI Codex GPT-6. No limit is tested.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

from sympy import (
    I,
    Matrix,
    QQ_I,
    Rational as Q,
    Symbol,
    cancel,
    diag,
    diff,
    expand,
    eye,
    simplify,
    zeros,
)

hits = Counter()


def verify(name, value):
    if not value:
        raise AssertionError(name)
    hits[name] += 1


def matrix(name, a, b):
    verify(name, a.shape == b.shape and all(expand(x) == 0 for x in a - b))


def det(a):
    return QQ_I.to_sympy(a.applyfunc(expand).to_DM().convert_to(QQ_I).det())


def rotation(k):
    a = Q(k, 7)
    return Matrix([[1 - a**2, -2 * a], [2 * a, 1 - a**2]]) / (1 + a**2)


def full(k):
    phase = diag(1, I, -I, -1)
    v = Matrix([1, k, 1 + k, k - 2])
    reflection = eye(4) - 2 * v * v.H / (v.H * v)[0]
    return diag(rotation(k), rotation(3 - k)) * phase * reflection


def single_join():
    two = eye(2)
    z = zeros(2)
    j = Matrix.vstack(Matrix.hstack(z, two), Matrix.hstack(-two, z))
    raw = zeros(8)
    raw[:2, 4:6] = two
    raw[2:4, 2:4] = -two
    raw[4:6, :2] = -two
    raw[6:, 6:] = -two
    exchange = Matrix.vstack(raw[4:, :], raw[:4, :])
    for side in (0, 1):
        extract = zeros(4, 8)
        extract[:2, 2 * side : 2 * side + 2] = two
        extract[2:, 4 + 2 * side : 6 + 2 * side] = two
        s = eye(8) + extract.H * (j - eye(4)) * extract
        if side:
            matrix("outer left signs", diag(-eye(4), eye(4)) * exchange, s)
        else:
            matrix("outer right signs", -raw, s.H)
        matrix("antisymmetric exchange", j**2, -eye(4))
        a = (eye(8) + s) / 2
        matrix("uncoupled inverse", a * (eye(8) - extract.H * j * extract), eye(8))
        for x, y in product(range(-2, 4), repeat=2):
            u = diag(full(x), full(y))
            matrix("noncommuting unitaries", u.H * u, eye(8))
            c = extract * u * extract.H
            cx, cy = c[:2, :2], c[2:, 2:]
            mean = (u + s.H * u * s) / 2
            matrix("four-piece average", s * mean * u.H, (s + u * s * u.H) / 2)
            inner = eye(4) + (j - eye(4)) * (eye(4) - c.H * j * c) / 2
            b = two + cy.H * cx
            matrix("two adjoint factors", inner, (eye(4) + j) * diag(b, b.H) / 2)
            block = Matrix.vstack(Matrix.hstack(two, cx), Matrix.hstack(-cy.H, two))
            verify("linearization", det(block) == det(b))
            verify(
                "cycle modulus",
                expand(det(mean) / det(u) - det(b) * det(b.H) / 16) == 0,
            )
            if x == y:
                matrix(
                    "diagonal Gram",
                    block.H * block,
                    diag(two + cy * cy.H, two + cx.H * cx),
                )
    # Singular abstract compressions are allowed in the algebraic identity.
    verify("zero numerator", det(eye(2) + diag(-1, 1)) == 0)


def sandwich():
    for k in range(1, 10):
        vp = rotation(k)
        vm = rotation(1 - k) * diag(1, I)
        c = (vp + vm) / 2
        tx, ty = Matrix([[1, 0], [k, 1]]) / 3, Matrix([[0, 1], [1, 2]]) / 4
        t = diag(tx, ty)
        a, b = diag(1, -2), Matrix([[1, I], [-I, 3]])
        bx, by = a + I * tx * tx.H, b + I * ty * ty.H
        baseline = diag(bx, -by)
        w = (t.H * baseline.inv() * t).applyfunc(expand)
        left = Matrix.vstack(eye(2), I * vm) * c.inv()
        right = Matrix.hstack(-I * vp, eye(2))
        core = eye(2) + right * w * left
        wx, wy = w[:2, :2], -w[2:, 2:]
        matrix(
            "ordered central factor",
            core * (2 * c),
            vp * (eye(2) - 2 * I * wx) + (eye(2) - 2 * I * wy) * vm,
        )
        m = baseline + t * left * right * t.H
        matrix(
            "inverse sandwich", t.H * m.inv() * t, w - w * left * core.inv() * right * w
        )
        verify("two-size cycle", expand(det(m) / det(baseline) - det(core)) == 0)
        f = tx * tx.H
        double = Matrix.vstack(Matrix.hstack(a, f), Matrix.hstack(f, -a))
        plus = Matrix.vstack(eye(2), I * eye(2))
        minus = Matrix.vstack(eye(2), -I * eye(2))
        matrix(
            "joined doubled compression", plus.H * double.inv() * minus / 2, bx.inv()
        )


def ordered_rows():
    for k in range(1, 12):
        # The reference is invertible but need not be unitary.
        z = Matrix([[1, Q(1, 5)], [-Q(1, 5), 1]])
        r = Matrix([[1, I / 3], [I / 3, 1]])
        b = [Matrix([[0, Q(k, 100)], [0, 0]]), Matrix([[0, 0], [Q(2 - k, 71), 0]])]
        v = [Matrix([[0, Q(1, 30)], [0, 0]]), Matrix([[0, 0], [-I / 41, 0]])]
        u0 = [v[0] * Q(31, 30), v[1] * Q(21, 20)]
        terms, residuals, cs, ls, regular = [], [], [], [], []
        for i in (0, 1):
            s = b[i] * z.inv()
            c = s * (eye(2) + s).inv() + b[i] * (r.inv() - z.inv())
            lin = v[i] * r.inv()
            t = (c + lin).applyfunc(expand)
            factor = t * (eye(2) - t).inv()
            f = c + lin - s * (eye(2) + s).inv()
            matrix("nonunitary cancellation", (s + f) * r, b[i] + v[i])
            matrix("regular factor", factor - s, (eye(2) - t).inv() * f * (eye(2) + s))
            terms.append(t)
            cs.append(c)
            ls.append(lin)
            regular.append(factor)
            residuals.append(b[i] + u0[i] - factor * r)
        inv = ((eye(2) + regular[0] + regular[1]) * r).inv()
        for i, j in ((0, 1), (1, 0)):
            kr = (eye(2) - terms[i] * terms[j]).inv()
            matrix(
                "inverse order",
                inv,
                r.inv() * (eye(2) - terms[j]) * kr * (eye(2) - terms[i]),
            )
            ai = residuals[i] * r.inv() * (eye(2) - terms[i])
            ni = ai * (eye(2) - cs[j] * kr * (eye(2) - terms[i]))
            matrix(
                "row elimination",
                residuals[i] * inv,
                ni - ai * ls[j] * kr * (eye(2) - cs[i] - ls[i]),
            )
        outer = r + sum(b, zeros(2)) + sum(u0, zeros(2))
        matrix("both residuals", outer * inv, eye(2) + sum(residuals, zeros(2)) * inv)


def scalar():
    # Check the real Hessian of the log ratio at an exactly matched end.
    t = Symbol("t", real=True)
    for p, q in product(range(-2, 3), repeat=2):
        x = (1 + I * p * t) / (1 - I * p * t)
        y = (1 + I * q * t) / (1 - I * q * t)
        norm = cancel((1 + x) * (1 + 1 / x) / ((1 + y) * (1 + 1 / y)))
        scalar_coefficient = cancel(diff(norm, t, 2).subs(t, 0) / 8)
        response = I * (p - q)
        cross = (-2 * I * q) * response
        prediction = -(response.conjugate() * response + cross) / 4
        verify("quadratic sign", simplify(scalar_coefficient - prediction) == 0)


def cycles():
    # The doubled matrix can be entrywise smaller than K^2 off diagonal.
    # A positive quadratic-form comparison is enough at nonnegative columns.
    for x, y, z in product(range(1, 4), repeat=3):
        k = Matrix([[x, y], [y, z]])
        for scalar in (Q(1, 3), Q(2, 3)):
            b = scalar * (k**2 + Matrix([[1, -1], [-1, 1]]))
            verify("off-diagonal does fall", b[0, 1] < scalar * (k**2)[0, 1])
            for p in (4, 8, 16):
                u = k ** ((p - 2) // 2)
                verify(
                    "sum of column squares",
                    (u.T * b * u).trace() == (b * k ** (p - 2)).trace(),
                )
                verify(
                    "power lower bound",
                    (b * k ** (p - 2)).trace() >= scalar * (k**p).trace(),
                )
                verify(
                    "dyadic propagation",
                    (b ** (p // 2)).trace() >= scalar ** (p // 2) * (k**p).trace(),
                )
    kernels = [
        Matrix([[2, 1], [1, 0]]),
        Matrix([[0, 3], [3, 1]]),
        Matrix([[2, 1], [1, 3]]),
    ]
    for p in (2, 4, 8):
        powers = [(a**p).trace() for a in kernels]
        for seq in product(range(3), repeat=p):
            op = eye(2)
            bound = 1
            for i in seq:
                op = op * kernels[i]
                bound *= powers[i]
            verify("mixed length trace", 0 <= op.trace() ** p <= bound)


def lengths():
    for i in range(1, 12):
        n = 32 * 3**i
        q = 2
        while 3 * q <= n:
            short, count = divmod(n, q)
            verify(
                "pooled physical length", (q - count) * short + count * (short + 1) == n
            )
            for a in (short, short + 1):
                u = q * a - n
                if abs(u) > n / 4 or not u:
                    continue
                coefficient = Fraction(1)
                cost = Fraction(0)
                while 4 * abs(u) <= n:
                    left, right = n // 2, n // 2 + u
                    verify(
                        "midpoint lengths", left + right == n + u and (n + u) % 2 == 0
                    )
                    verify(
                        "midpoint range",
                        3 * min(left, right) >= n + u
                        and 3 * max(left, right) <= 2 * (n + u),
                    )
                    cost += coefficient
                    coefficient /= 2
                    u *= 2
                verify("endpoint coefficient", coefficient * n <= 4 * q)
                verify("error budget", cost < 2)
            q *= 2


def finite_exponents():
    # Exponents of beta. Strict inequalities absorb every fixed log power.
    alpha = Fraction(1, 1000)
    kappa = alpha / 100
    h = Fraction(3, 4) - Fraction(3, 8)
    verify("propagated inverse", 1 + h > Fraction(9, 8) > 1 + alpha / 3)
    verify("length exception", 3 * Fraction(9, 10) - 1 > 1 + alpha / 3)
    verify("mixed scalar", alpha / 6 > kappa and alpha / 3 > 13 * kappa)
    verify("third power", Fraction(11, 100) > kappa)
    verify("frequency weight", 2 * 20 - 16 - 2 > 1 + kappa)
    verify("rounding error", Fraction(1, 15) > kappa)
    verify("conditional strip", Fraction(3, 2) - Fraction(1, 20) > 1)
    for inv_eps in range(1, 60):
        for root in range(0, inv_eps + 1):
            eps = Fraction(1, inv_eps)
            # root stands for sqrt(r)/N. Normalize the dyadic q by beta.
            goal = max(1, root / eps)
            factor = 1
            while factor < goal:
                factor *= 2
            verify("power range", goal <= factor < 2 * goal)
            verify(
                "rank optimization",
                factor * eps**2 + Fraction(root**2, factor)
                <= 3 * (eps**2 + root * eps),
            )


if __name__ == "__main__":
    single_join()
    sandwich()
    ordered_rows()
    scalar()
    cycles()
    lengths()
    finite_exponents()
    for label in sorted(hits):
        print(label, hits[label])
    print("PASS", sum(hits.values()), "checks")
