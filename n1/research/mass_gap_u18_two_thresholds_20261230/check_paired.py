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


def det(rows):
    """Laplace expansion. In dimension zero the determinant is one."""
    if not rows:
        return ONE
    return sum((C((-1) ** j) * c * det(tuple(row[:j] + row[j + 1:] for row in rows[1:]))
                for j, c in enumerate(rows[0])), ZERO)


def inverse(z):
    require(z != ZERO)
    return C(Q(z.x, z.norm2()), -Q(z.y, z.norm2()))


def magnitude(z):
    # All tested minors have rational length and lie on the two axes.
    require(z.x * z.y == 0)
    return abs(z.x) + abs(z.y)


def minor_check(base, extra):
    b, row = extra
    m = tuple(r for _, r in base)
    delta = det(m)
    minors = tuple(det(m[:k] + (row,) + m[k + 1:]) for k in range(len(m)))
    # Check the transposed Cramer rule, also at repeated and singular rows.
    for k in range(len(m)):
        require(dot(minors, tuple(r[k] for r in m)) == delta * row[k])
    diff = delta * b - dot(minors, tuple(y for y, _ in base))
    return diff.norm2() <= (magnitude(delta) + sum(map(magnitude, minors))) ** 2


def normalized(d, data, radius):
    require(radius > 0)
    system = []
    for b, row, cost in data:
        require(cost > 0 and len(row) == d)
        system.append((C(Q(1, cost)) * b, tuple(C(Q(radius, cost)) * c for c in row)))
    return tuple(system) + tuple((ZERO, unit(d, k)) for k in range(d))


def interpolate(d, system):
    """Exercise the finite converse. Pick a maximum only after testing all tuples."""
    best = None
    count = 0
    for base in product(system, repeat=d):
        for z in system:
            require(minor_check(base, z))
            count += 1
        m = tuple(row for _, row in base)
        delta = det(m)
        if best is None or best[0].norm2() < delta.norm2():
            best = (delta, m, tuple(y for y, _ in base))
    delta, m, b = best
    require(delta.norm2() >= 1)
    v = tuple(inverse(delta) * det(tuple(row[:k] + (y,) + row[k + 1:]
                  for row, y in zip(m, b))) for k in range(d))
    require(all(dot(row, v) == y for row, y in zip(m, b)))
    require(all((y - dot(row, v)).norm2() <= (d + 1) ** 2 for y, row in system))
    return v, count


def determinants():
    count = 0
    for d in range(4):
        v, steps = interpolate(d, normalized(d, (), 1))
        require(v == (ZERO,) * d)
        count += steps
    require(minor_check((), (I, ())) and not minor_check((), (C(1, 1), ())))
    # The selected solution can really need the factor 2 at d=1.
    two = normalized(1, tuple((y, (ONE,), 1) for y in (ONE, -ONE)), 1)
    v, steps = interpolate(1, two)
    require(v == (ONE,) and (two[1][0] - dot(two[1][1], v)).norm2() == 4)
    count += steps
    three = two + ((C(0, Q(3, 2)), (ONE,)),)
    v, steps = interpolate(1, three)
    count += steps
    # Exact fits of a lone row may violate the coefficient radius.
    escape = normalized(1, ((C(2), (C(Q(1, 10)),), 1),), 3)
    require(not minor_check((escape[-1],), escape[0]))
    # Two distinct rows can be incompatible even though each passes alone.
    require(not minor_check(((I, (ONE,)),), (C(0, -2), (ONE,))))
    rows = ((C(2), I), (ONE, -I), (C(3), ZERO), (ZERO, ZERO), (-ONE, I))
    costs = (Q(1, 3), Q(1, 7), Q(2), Q(1, 5), Q(1, 7))
    radius = Q(5, 2)
    for phase in (ONE, I, -ONE, -I):
        # Rotate entire complex rows and vary the error independently of the columns.
        source = (phase * C(0, radius), C(1, 2))
        data = []
        for j, (m, cost) in enumerate(zip(rows, costs)):
            w = tuple((phase if j % 2 else I) * x for x in m)
            data.append((dot(w, source) + C(cost) * (I if j % 2 else phase), w, cost))
        system = normalized(2, data, radius)
        v, steps = interpolate(2, system)
        sol = tuple(C(radius) * x for x in v)
        require(all(x.norm2() <= (3 * radius) ** 2 for x in sol))
        require(all((b - dot(row, sol)).norm2() <= (3 * t) ** 2 for b, row, t in data))
        count += steps
        # Opposite rows 1 and 4 have proportional columns. An inconsistent
        # target at a singular base is still detected by replacing a row.
        y, m = system[4]
        require(det((system[1][1], m)) == ZERO)
        require(not minor_check((system[1], (y + C(5), m)), system[-1]))
    return count


if __name__ == "__main__":
    print(f"PASS {determinants()} ordered minor tests, boundary, escape and singular controls")
    disks()
    print(f"PASS {descent()} complex panel tests, level leakage and sign checks")
    print("PASS empty panels, three-disk obstruction, escape and A subtraction")
