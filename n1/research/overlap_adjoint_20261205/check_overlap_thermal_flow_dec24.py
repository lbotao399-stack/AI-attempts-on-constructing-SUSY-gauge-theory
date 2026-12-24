"""Finite checks for Issue 305, thermal flow and the regularized bands.

Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
No sampling of a normalized gauge integral or test of uniformity.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

from sympy import I, Matrix, Rational, cancel, diff, eye, log, symbols, zeros

counts = Counter()


def check(tag, test):
    if not test:
        raise AssertionError((tag, counts[tag]))
    counts[tag] += 1


def heat():
    # Free Fourier differences. The curl has one row per increasing face.
    for phases in product((1, -1, I, -I), repeat=4):
        d = Matrix([z - 1 for z in phases])
        b = zeros(6, 4)
        for row, (i, j) in enumerate(combinations(range(4), 2)):
            b[row, i], b[row, j] = -d[j], d[i]
        check("curl", (b * d).expand() == zeros(6, 1))
        check("heat", (b.H * b + d * d.H - eye(4) * (d.H * d)[0]).expand() == zeros(4))
    # Differentiate gx^{-1} U gy in the moving frame without commuting factors.
    for z, w in product((1, -1, I, -I), repeat=2):
        u = Matrix([[0, z], [-z.conjugate(), 0]]) if z in (I, -I) else z * eye(2)
        gx = Matrix([[I, 0], [0, -I]])
        gy = Matrix([[0, w], [-1 / w, 0]]) if w in (I, -I) else w * eye(2)
        bx, by = Matrix([[0, I], [I, 0]]), Matrix([[0, 1], [-1, 0]])
        original = (bx - by) * u
        velocity = original + bx * u - u * by
        moved = -gx.H * bx * u * gy + gx.H * velocity * gy + gx.H * u * by * gy
        check("moving frame", (moved - gx.H * original * gy).expand() == zeros(2))
    for n in (3, 7, 12, 17):
        x = [i * i - 3 * i for i in range(n)]
        for h, j in product((1, 2, 4, 8), range(n)):

            def mean(start, length):
                return Q(sum(x[i % n] for i in range(start, start + length)), length)

            check(
                "axial mean",
                2 * (mean(j, h) - mean(j, 2 * h)) == mean(j, h) - mean(j + h, h),
            )


def chains():
    # Square the chain identity, including equal lengths and both endpoints.
    for n in range(7):
        for lengths in product((1, 2, 4, 8), repeat=n + 1):
            pairs = tuple(zip(lengths, lengths[1:]))
            a = prod(lengths) ** 2
            b = prod(min(i, j) for i, j in pairs)
            end = lengths[0] * lengths[-1]
            check("chain", a == b * end * prod(max(i, j) for i, j in pairs))
            d = max(lengths)
            check("single inverse", a <= b * d ** (n + 2))
            for length in lengths:
                check("double inverse", length**2 * a <= b * d ** (n + 4))
    for j, n in product((1, 2), range(2, 65)):
        check("placements", comb(n + 2 * j - 1, n) <= (n + 3) ** 3)
        # Ordered Schatten bound on a noncommuting contraction and a
        # diagonal positive modulus. Keep the four trace factors exactly.
        y = Rational(1, 2 + n % 5)
        g = Matrix.diag(1 / y, 1 / (1 + y))
        rotation = Matrix([[3, -4], [4, 3]]) / 5
        word = eye(2)
        for position in range(2 * j):
            count = (n + position) // (2 * j)
            word = word * g * (rotation * g) ** count
        lhs = y ** (2 * j) * abs(word.trace())
        rhs = (g**4).trace() * y**2 / y ** (n - 2)
        check("four moduli", lhs <= rhs)


def band():
    z, y = symbols("z y", positive=True)
    b = y**2 / (z + y**2)
    f = (log(z + y**2) - b - b**2 / 2) / 4
    check("height derivative", cancel(y * diff(f, y) - b**3 / 2) == 0)
    check("slot derivative", cancel(4 * (z + y**2) * diff(f, z) - 1 - b - b**2) == 0)
    # Compare the seven-resolvent insertion with direct differentiation
    # of the cube, with a nonconstant site weight and noncommuting data.
    phi = Matrix.diag(1, -1)
    e = Matrix([[1, 2], [2, 0]])
    for a, t in product((0, 1, 3), (Rational(1, 2), Rational(1, 4))):
        m = Matrix([[a, I], [-I, 1]])
        p = (m - I * t * eye(2)).inv()
        q = (m + I * t * eye(2)).inv()
        row = [p, q] * 3
        v = (m * m + t**2 * eye(2)).inv()
        dv = -v * (m * e + e * m) * v
        direct = (phi * (dv * v * v + v * dv * v + v * v * dv)).trace()
        insertions = 0
        for j in range(6):
            factors = row[: j + 1] + [e] + row[j:]
            ordered = phi
            for factor in factors:
                ordered = (ordered * factor).expand()
            insertions -= ordered.trace()
        check("ordered derivative", cancel(insertions - direct) == 0)
    for k in range(1, 33):
        check(
            "tail",
            sum(Q(2 ** (4 * (j + 1)), 2 ** (6 * j)) for j in range(k))
            == Q(64, 3) * (1 - Q(1, 4**k)),
        )


def mass():
    for k in range(1, 10):
        m, v = Q(1, 2 ** (4 * k)), Q(1, 2 ** (2 * k))
        cut = Q(1, 2 ** (3 * k))
        for x in (0, m, cut / 2, cut, cut * 2, v, 1):
            a = m**2 + (1 - m**2) * x**2
            b = v**2 + (1 - v**2) * x**2
            check("monotonicity", a <= b <= x**2 + v**2)
            if x <= cut:
                check("low ratio", 2 * b >= 2 ** (2 * k) * a)
            else:
                check("high filter", m**2 / a <= Q(2, 2 ** (2 * k)))
    r, h = Q(7, 10), Q(19, 25)
    check("heated endpoint", 1 + 3 * r == Q(31, 10))
    check("floor comparison", 4 * h == Q(76, 25) > 3)
    check("Neumann margin", (1 + r) / 2 - h == Q(9, 100))
    check("range", 0 < r < h < Q(4, 5))


if __name__ == "__main__":
    heat()
    chains()
    band()
    mass()
    for name, count in sorted(counts.items()):
        print(f"{name}: {count}")
    print(f"PASS {sum(counts.values())} exact checks")
