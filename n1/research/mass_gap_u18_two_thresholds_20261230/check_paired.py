"""Exact small examples for the two-geometry tests. No lattice estimates."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product


def require(ok):
    if not ok:
        raise ValueError("failed joint word comparison")


@dataclass(frozen=True)
class C:
    """Gaussian rationals with no conjugation in field interpolation."""

    x: Q = Q(0)
    y: Q = Q(0)

    def __add__(self, b):
        return C(self.x + b.x, self.y + b.y)

    def __neg__(self):
        return C(-self.x, -self.y)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        return C(self.x * b.x - self.y * b.y, self.y * b.x + self.x * b.y)

    def norm2(self):
        return self.x ** 2 + self.y ** 2


ZERO, ONE, I = C(), C(1), C(0, 1)


def unit(m, j):
    return tuple(ONE if i == j else ZERO for i in range(m))


def dot(a, b):
    require(len(a) == len(b))
    return sum((x * y for x, y in zip(a, b)), ZERO)


def read(v):
    """Three unused directions. The lower level maps to the first two slots."""
    require(len(v) in (5, 6))
    a, b, u, t, w = v[:5]
    return (a + I * u + t + w, b + u - t + I * w) + v[5:]


def panel(d, shear):
    """A complex shear of the measured columns and an unadapted complement."""
    m = 3 + d
    row = (0, 1, 5) if d == 3 else (0, 1)
    cols = tuple(unit(m, j) for j in row)
    cols = (cols[0], (shear,) + cols[1][1:]) + cols[2:]

    def probes(v):
        coeff = read(v)
        return (coeff[0] - shear * coeff[1],) + coeff[1:]

    require(all(probes(v) == unit(d, i) for i, v in enumerate(cols)))
    extra = tuple(unit(m, j) for j in (2, 3, 4))
    require(all(any(x != ZERO for x in read(v)) for v in extra))
    return cols, extra, probes


def ordinary(T, p):
    x, extra, probe = T
    return tuple(p(v) - dot(tuple(map(p, x)), probe(v)) for v in extra)


def derivative(mu, v):
    a, b = read(v)
    y = (C(mu + 1) * a + I * b, a - C(mu) * b, I * a + b)
    # Add a kernel component invisible to the upper probes.
    return y[0] - I * a, y[1] - a, a, ZERO, ZERO, y[2]


def slopes(T, U, q, dp):
    x, _, _ = T
    y, _, probe = U
    fitted = tuple(map(q, y))
    # Integration by parts on A gives the minus sign.
    return tuple(dp(mu, v) - dot(fitted, tuple(-c for c in probe(derivative(mu, v))))
                 for mu in range(4) for v in x)


def descent():
    # d = 0 has no derivative comparisons, but every raw direction is tested.
    empty = ((), tuple(unit(3, j) for j in range(3)), lambda v: ())
    require(ordinary(empty, lambda v: v[1]) == (ZERO, ONE, ZERO))
    values = (I, C(1, 2), C(Q(1, 2), Q(-3, 4)))
    tests = 0
    for a, b, c in product(values, repeat=3):
        T, U = panel(2, a), panel(3, b)

        def q(v):
            return dot((c, I, ONE), read(v))

        def p(v):
            return q(v + (ZERO,))

        def dp(mu, v):
            return -q(derivative(mu, v))

        residuals = ordinary(T, p) + slopes(T, U, q, dp)
        require(residuals == (ZERO,) * 11 and ordinary(U, q) == (ZERO,) * 3)
        require(slopes(T, U, q, lambda mu, v: -dp(mu, v))[0] != ZERO)
        require(ordinary(T, lambda v: p(v) + v[2]) == (ONE, ZERO, ZERO))

        def wrong(mu, v):
            return dp(mu, v) + (T[2](v)[1] if mu == 3 else ZERO)

        require(slopes(T, U, q, wrong) == (ZERO,) * 7 + (ONE,))

        def leak(v):
            return q(v) + v[2]

        # The derivative columns pass even when the upper quotient fails.
        require(slopes(T, U, leak, dp) == (ZERO,) * 8)
        require(ordinary(U, leak)[0] == ONE)
        v = T[0][0]
        require(leak(derivative(0, v)) + dp(0, v) == ONE)
        tests += 1
    return tests


def disks():
    # Three closed unit disks in one complex coordinate. Each pair has a fit.
    centers = (ONE, -ONE, C(0, Q(3, 2)))
    for u, v in combinations(centers, 2):
        midpoint = C(Q(1, 2)) * (u + v)
        require(max((u - midpoint).norm2(), (v - midpoint).norm2()) <= 1)
    # The first two inequalities summed give 2 |z|^2 + 2 <= 2.
    # Their common point must be zero, outside the third disk.
    require(centers[0] + centers[1] == ZERO)
    require(sum(z.norm2() for z in centers[:2]) == 2 and centers[2].norm2() > 1)
    # A bound at fixed scale is essential. The unbounded exact solutions
    # c_N=N to (1/N)c_N=1 have limiting equation 0*c=1.
    for n in (4, 16, 64, 256):
        require(C(Q(1, n)) * C(n) == ONE and C(n).norm2() > 9)
        require((ONE - C(Q(3, n))).norm2() >= Q(1, 16))
    # With no coefficient, even one failed row must be detected.
    require(ONE - dot((), ()) == ONE)
    # An empty spectator on P. Subtracting the P pair in place of the A
    # pair erases a nonzero one-field reading.
    pair_a, pair_p = C(1, 2), C(3, -1)
    field_p = C(2, -3)
    require(pair_p - pair_a - field_p == ZERO and pair_p - pair_p - field_p != ZERO)


if __name__ == "__main__":
    disks()
    print(f"PASS {descent()} complex panel tests, level leakage and sign checks")
    print("PASS empty panels, three-disk obstruction, escape and A subtraction")
