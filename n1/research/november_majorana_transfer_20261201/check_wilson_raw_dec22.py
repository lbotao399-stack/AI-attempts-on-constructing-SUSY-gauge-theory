"""Exact finite checks for the two-ended clover calculation on nested cells."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

counts = Counter()


def verify(category, condition):
    if not condition:
        raise AssertionError((category, counts[category]))
    counts[category] += 1


def multiply(left, right):
    a, b, c, d = left
    x, y, z, w = right
    return (
        a * x - b * y - c * z - d * w,
        a * y + b * x + c * w - d * z,
        a * z - b * w + c * x + d * y,
        a * w + b * z - c * y + d * x,
    )


def conjugate(q):
    return (q[0], -q[1], -q[2], -q[3])


def cross(x, y):
    return tuple(x[i - 2] * y[i - 1] - x[i - 1] * y[i - 2] for i in range(3))


def face_checks():
    units = [(1, 0, 0, 0)]
    for i, j in combinations(range(4), 2):
        for sign in (1, -1):
            units.append(
                tuple(Fraction(3 * (k == i) + 4 * sign * (k == j), 5) for k in range(4))
            )
    vectors = [(1, 1, -2), (0, 1, 0), (2, 0, -1)]
    for u, v in product(units, repeat=2):
        q = multiply(u, conjugate(v))
        for y in vectors:
            x = multiply(multiply(q, (0, *y)), conjugate(q))[1:]
            first = cross(q[1:], y)
            second = cross(q[1:], first)
            verify(
                "adjoint",
                all(x[i] - y[i] == 2 * (q[0] * first[i] + second[i]) for i in range(3)),
            )
        for i, j in product(range(1, 4), repeat=2):
            # q0 of exp(t Ti) U V^{-1} exp(-w Tj), differentiated at 0.
            ei = tuple(Fraction(int(k == i), 2) for k in range(4))
            ej = tuple(Fraction(int(k == j), 2) for k in range(4))
            dt = multiply(ei, q)[0]
            dw = -multiply(q, ej)[0]
            dtw = -multiply(multiply(ei, q), ej)[0]
            beta = 13
            mixed = beta**2 * dt * dw + beta * dtw
            verify(
                "mixed-leaf",
                (mixed - beta * dtw) / (4 * beta) == -beta * q[i] * q[j] / 16,
            )
            if i == j:
                verify("repeated", dtw == q[0] / 4)
    # Independently lift a path with two excursions by telescoping noncommuting links.
    one = units[0]

    def word(letters):
        value = one
        for u in letters:
            value = multiply(value, u)
        return value

    def act(q, y):
        return multiply(multiply(q, y), conjugate(q))

    def difference(x, y):
        return tuple(i - j for i, j in zip(x, y, strict=True))

    def add(x, y):
        return tuple(i + j for i, j in zip(x, y, strict=True))

    y = (0, *vectors[0])
    for n in range(1, 9):
        old = [units[(5 * i + 1) % len(units)] for i in range(n)]
        new = [units[(3 * i + 4) % len(units)] for i in range(n)]
        delta = (0, 0, 0, 0)
        for i in range(n):
            q = multiply(old[i], conjugate(new[i]))
            tail = act(word([new[i]] + old[i + 1 :]), y)
            delta = add(delta, act(word(new[:i]), difference(act(q, tail), tail)))
        verify("ordered-lift", add(act(word(new), y), delta) == act(word(old), y))


def contact_counts():
    for k in range(7):
        for p in range(0, 11, 2):
            for r in range(11):
                for components in range((2 * k + p + r) // 2 + 1):
                    exponent = 4 * k + Fraction(5 * p, 2) + 2 * r - 4 * components
                    verify(
                        "power",
                        exponent >= 0
                        and (exponent == 0) == (p == 0 and 2 * components == 2 * k + r),
                    )
    for a, b in product((1, 3, 9, 27), repeat=2):
        periods = 3 * max(a, b)
        equal = sum(u // a * a == u // b * b for u in range(-periods, periods))
        verify(
            "mixed",
            Fraction(equal, 2 * periods) ** 4 == Fraction(min(a, b), max(a, b)) ** 4,
        )
    for n in range(1, 10):
        # Enumerate nested cells per axis. Distinct coordinate choices then tensor.
        a = 3 ** (n % 3)
        b = 3 ** (1 + n % 3)
        side = 3 * b
        indicators = Counter(
            (u // a * a, v // b * b) for u in range(side) for v in range(side)
        )
        total = sum(count for (x, y), count in indicators.items() if x == y)
        verify("pair-weight", Fraction(total, side) ** 4 == Fraction(a * b, b) ** 4)


def momentum_check(period):
    # In Z[z], z = exp(2 pi i /period), z^2 = k z - 1.
    k = {3: -1, 4: 0, 6: 1}[period]
    zero = (0, 0)
    one = (1, 0)

    def add(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def neg(x):
        return (-x[0], -x[1])

    def mul(x, y):
        a, b = x
        c, d = y
        return (a * c - b * d, a * d + b * c + k * b * d)

    def bar(x):
        return (x[0] + k * x[1], -x[1])

    def multiply_list(items):
        x = one
        for item in items:
            x = mul(x, item)
        return x

    powers = [one]
    for _ in range(period):
        powers.append(mul(powers[-1], (0, 1)))
    verify("cyclotomic", powers[-1] == one and one not in powers[1:-1])
    planes = list(combinations(range(4), 2))
    pairs = ((1, 1), (3, 3), (1, 3), (3, 1))
    table = {(a, b): [Fraction(0)] * 36 for a, b in pairs}
    for modes in product(range(period), repeat=4):
        phase = [powers[i] for i in modes]
        z = [add(x, neg(one)) for x in phase]
        d = [mul(x, bar(x))[0] for x in z]
        if not sum(d):
            continue
        factors = [add(one, bar(x)) for x in phase]
        # Complex curl rows from the original four oriented face leaves, times four.
        rows = []
        for mu, nu in planes:
            f = mul(factors[mu], factors[nu])
            rows.append({mu: neg(mul(z[nu], f)), nu: mul(z[mu], f)})
        # Conjugate box product. Offsets start at zero at both scales.
        cubes = {1: one, 3: multiply_list(add(add(one, x), mul(x, x)) for x in phase)}
        weights = {}
        for a, b in pairs:
            term = mul(cubes[a], bar(cubes[b]))
            weights[a, b] = Fraction(
                2 * term[0] + k * term[1], 2 * period**4 * max(a, b) ** 4 * 16 * sum(d)
            )
        for i, (mu, nu) in enumerate(planes):
            for j, (rho, sigma) in enumerate(planes):
                x = zero
                for axis in rows[i].keys() & rows[j].keys():
                    x = add(x, mul(rows[i][axis], bar(rows[j][axis])))
                verify("real", x[1] == 0)
                if i == j:
                    verify(
                        "projection",
                        x[0] == (4 - d[mu]) * (4 - d[nu]) * (d[mu] + d[nu]),
                    )
                if (i, j) == (0, 1):
                    left = add(phase[1], neg(bar(phase[1])))
                    right = add(phase[2], neg(bar(phase[2])))
                    verify("oriented", x[0] == -(4 - d[0]) * mul(left, right)[0])
                for sizes in pairs:
                    table[sizes][i * 6 + j] += weights[sizes] * x[0]
    for a, b in pairs:
        for i, j in product(range(6), repeat=2):
            value = table[a, b][i * 6 + j]
            verify("reversal", value == table[b, a][j * 6 + i])
            verify(
                "diagonal-minor", value**2 <= table[a, a][7 * i] * table[b, b][7 * j]
            )
            if i != j and (a == b or not set(planes[i]).intersection(planes[j])):
                verify("zero", value == 0)
            if i == j and a == b:
                upper = (1 - Fraction(a, period) ** 4) / 2
                verify("same-plane", 0 <= upper - value <= Fraction(1, a))
    if period > 3:
        verify("negative", table[1, 3][1] < 0)
    print(
        "period",
        period,
        "same 3x3",
        str(table[3, 3][0]),
        "01/02 at sides 1,3",
        str(table[1, 3][1]),
    )


def main():
    face_checks()
    contact_counts()
    for period in (3, 4, 6):
        momentum_check(period)
    print(dict(counts))
    print("PASS", sum(counts.values()))


if __name__ == "__main__":
    main()
